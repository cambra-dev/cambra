//! The commit threads: the threads that write a durable run's checkpoint batches to storage and
//! make them durable, several batches of one file to one commit (`docs/durability.md`,
//! "Checkpoints").
//!
//! [`CheckpointCommitter`] writes over a [`CheckpointStorage`] that holds its records in files
//! ([`CheckpointFile`]). Its `write` queues the batch for its file with the tokens it covers, hands
//! out the batch's [`Written`] handle, and returns, so no step of a run waits for the storage. Each
//! file's batches queue in a lane of their own. A commit thread commits a lane when a caller waits
//! for one of its batches, when a quiescent run asks for the queued batches, or once the lane's
//! oldest queued batch has waited [`COMMIT_INTERVAL`]. It then takes every batch queued in the lane
//! since the lane's last commit and commits them to the file in one commit. Then it marks each
//! batch durable, covers the tokens each batch carries ([`Tokens`]), and runs the durable run's
//! pass, which passes on what the durable records cover ([`CheckpointCommitter::after_commit`]).
//! [`COMMIT_THREADS`] threads commit lanes beside each other, and at most one commits a lane at a
//! time, so a lane's commits follow the order its batches were written in.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use super::records::{Batch, CheckpointError, CheckpointFile, CheckpointKey, check_batch};

/// Storage that keeps records in files and makes the batches committed to one file durable in the
/// order committed: a crash keeps, of each file, a prefix of the batches committed to it, each
/// batch whole or not at all. Of each key it keeps the latest durable record, and none where the
/// latest durable write deletes it, as [`CheckpointCommitter`] requires. A key's records are in one
/// file.
pub(crate) trait CheckpointStorage: Send + Sync {
    /// Take the storage for one process running `program`, as [`CheckpointCommitter::open`] does,
    /// and answer the records of every file. Answers [`CheckpointError::OtherProgram`] where the
    /// storage holds another program's records, and [`CheckpointError::Storage`] where the storage
    /// fails.
    fn open(&self, program: u64) -> Result<HashMap<CheckpointKey, Vec<u8>>, CheckpointError>;

    /// Write `batches` to `file`, in order, and return once every one of them is durable. Answers
    /// [`CheckpointError::Storage`] where the storage fails. Commits to different files may run
    /// beside each other.
    fn commit(&self, file: CheckpointFile, batches: Vec<Batch>) -> Result<(), CheckpointError>;
}

/// Where a run's checkpoints are written, through threads of its own (the module doc), as batches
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
    threads: Vec<JoinHandle<()>>,
    /// The storage, where it is a [`MemoryStorage`] a test reads back
    /// ([`in_memory`](Self::in_memory)).
    #[cfg(test)]
    memory: Option<Arc<MemoryStorage>>,
}

struct CheckpointCommitterState {
    storage: Arc<dyn CheckpointStorage>,
    // shared-state-ok: the committer's queue, which every write and the commit threads reach; no
    // operator reads it.
    queue: Mutex<Queue>,
    /// Signalled when a batch is queued, a lane's commit ends, or the committer closes.
    queued: Condvar,
    /// Signalled when a thread has committed the batches it took, been refused, or stopped.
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
    /// The file the batch is written to.
    file: CheckpointFile,
    /// The batch's place in the order the committer took its batches. A file's batches commit in
    /// this order.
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

    /// The later of two batches of one file: the one whose durability implies the other's.
    pub(crate) fn later<'a>(a: &'a Arc<Written>, b: &'a Arc<Written>) -> &'a Arc<Written> {
        debug_assert!(
            a.file == b.file,
            "only batches of one file commit in a known order: {:?} and {:?}",
            a.file,
            b.file
        );
        if a.seq >= b.seq { a } else { b }
    }
}

/// A durable run's pass over its gates after a commit. It answers whether it left work, which a
/// commit thread then runs it again for after [`PASS_AGAIN`].
pub(crate) type AfterCommit = Box<dyn Fn() -> bool + Send + Sync>;

/// How long the commit threads wait before they run an after-commit pass again that left work,
/// such as a store a reader held.
const PASS_AGAIN: Duration = Duration::from_millis(10);

/// How many threads commit lanes beside each other.
const COMMIT_THREADS: usize = 4;

struct Queue {
    /// Each file's lane, from the file's first write on.
    lanes: BTreeMap<CheckpointFile, Lane>,
    /// The number of the last batch written.
    last: u64,
    /// Whether the committer is dropping: the threads stop once every lane is empty.
    closed: bool,
    /// Whether the committer's one open has succeeded. It takes writes only after.
    opened: bool,
    /// Whether a thread has stopped: a commit panicked, or a test halted the committer
    /// ([`CheckpointCommitter::halt_with_at_least`]). Every write and wait after it is refused with
    /// [`CheckpointError::Stopped`].
    stopped: bool,
    /// The storage failure a commit answered ([`CheckpointError::Storage`]). The threads commit
    /// nothing after it, and every write and wait after it is refused with it.
    failed: Option<CheckpointError>,
    /// Whether the threads leave the queued batches for a test to commit
    /// ([`CheckpointCommitter::flush_first`]), except in a lane a caller waits for.
    #[cfg(test)]
    held: bool,
    /// How many callers wait for every lane to be committed
    /// ([`CheckpointCommitter::wait_until_committed`]).
    waiting_all: usize,
    /// Whether an after-commit pass is running. The thread that runs it runs it again before it
    /// clears the flag where a commit ended meanwhile (`pass_due`).
    forwarding: Option<std::thread::ThreadId>,
    /// Whether a commit ended while a pass ran, so that pass runs again.
    pass_due: bool,
    /// When a thread runs the after-commit pass again with no commit, where the last pass left
    /// work.
    again_at: Option<Instant>,
    /// The bytes of every record written, committed or not.
    #[cfg(test)]
    written: usize,
}

/// One file's queued batches.
#[derive(Default)]
struct Lane {
    /// The batches queued and not committed yet, in the order written.
    batches: Vec<(Arc<Written>, Batch)>,
    /// How many batches a commit in flight holds, `0` where none is.
    in_flight: usize,
    /// Whether a thread is committing batches it has taken from `batches`.
    committing: Option<std::thread::ThreadId>,
    /// How many callers wait for a batch of the lane to become durable.
    waiting: usize,
    /// When the oldest batch in `batches` was queued, `None` while it is empty.
    oldest: Option<Instant>,
    /// Whether a quiescent run asked for the lane's queued batches now
    /// ([`CheckpointCommitter::settling`]). A thread clears it as it takes them.
    hurried: bool,
}

/// How long a queued batch waits for a commit that no caller asks for. A transaction writer's wait
/// commits its lane at once, so the batches its step wrote to that lane before it go out in the
/// wait's commit rather than in one of their own; any other batch becomes eligible to commit after this
/// interval.
pub(crate) const COMMIT_INTERVAL: Duration = Duration::from_millis(10);

impl Queue {
    /// Why a write is refused, where it is.
    fn refusal(&self) -> Option<CheckpointError> {
        if self.stopped {
            return Some(CheckpointError::Stopped);
        }
        self.failed.clone()
    }

    /// Whether a thread commits `lane`'s queued batches at `now`: a caller waits for one or for
    /// every lane, a quiescent run asked for them, the oldest has waited [`COMMIT_INTERVAL`], or
    /// the committer is closing.
    fn demanded(&self, lane: &Lane, now: Instant) -> bool {
        lane.waiting > 0
            || self.waiting_all > 0
            || lane.hurried
            || self.closed
            || lane
                .oldest
                .is_some_and(|oldest| now.duration_since(oldest) >= COMMIT_INTERVAL)
    }

    /// Whether a thread can take `lane`'s batches into a commit now or later: it holds some, no
    /// commit of it is in flight, and no test holds them.
    fn takeable(&self, lane: &Lane) -> bool {
        !lane.batches.is_empty() && lane.committing.is_none() && !self.held_back(lane)
    }

    /// Whether any lane has a commit in flight.
    fn committing(&self) -> bool {
        self.lanes.values().any(|lane| lane.committing.is_some())
    }

    /// Whether every lane is empty, with no commit in flight.
    fn drained(&self) -> bool {
        self.lanes
            .values()
            .all(|lane| lane.batches.is_empty() && lane.committing.is_none())
    }

    /// Whether a commit or an after-commit pass can still pass a release on: a batch a thread will
    /// commit, a commit in flight, or a pass due, running or scheduled again.
    fn settling(&self) -> bool {
        self.committing()
            || self.forwarding.is_some()
            || self.again_at.is_some()
            || (self.refusal().is_none()
                && self
                    .lanes
                    .values()
                    .any(|lane| !lane.batches.is_empty() && !self.held_back(lane)))
    }

    /// Whether the threads leave `lane`'s queued batches where they are: a test holds them, no
    /// caller waits for one, and the committer is not closing.
    fn held_back(&self, lane: &Lane) -> bool {
        #[cfg(test)]
        {
            self.held && !self.closed && lane.waiting == 0 && self.waiting_all == 0
        }
        #[cfg(not(test))]
        {
            let _ = lane;
            false
        }
    }

    /// Release only this thread's reservations. Other threads may still be writing a file
    /// or passing a durable release when this thread stops.
    fn cancel_owned_work(&mut self) {
        let owner = Some(std::thread::current().id());
        if self.forwarding == owner {
            self.forwarding = None;
        }
        for lane in self
            .lanes
            .values_mut()
            .filter(|lane| lane.committing == owner)
        {
            lane.committing = None;
            lane.in_flight = 0;
        }
    }

    /// Drop every queued batch: a refusal or a stop means none of them becomes durable.
    fn drop_queued(&mut self) {
        self.again_at = None;
        self.pass_due = false;
        for lane in self.lanes.values_mut() {
            lane.batches.clear();
            lane.oldest = None;
            lane.hurried = false;
        }
    }
}

impl CheckpointCommitter {
    /// A committer that writes through `storage` on threads it starts.
    pub(crate) fn new(storage: Arc<dyn CheckpointStorage>) -> Self {
        let state = Arc::new(CheckpointCommitterState {
            storage,
            queue: Mutex::new(Queue {
                lanes: BTreeMap::new(),
                last: 0,
                closed: false,
                opened: false,
                stopped: false,
                failed: None,
                #[cfg(test)]
                held: false,
                waiting_all: 0,
                forwarding: None,
                pass_due: false,
                again_at: None,
                #[cfg(test)]
                written: 0,
            }),
            queued: Condvar::new(),
            committed: Condvar::new(),
            tokens: Arc::new(Tokens::default()),
            after_commit: std::sync::OnceLock::new(),
        });
        let threads = (0..COMMIT_THREADS)
            .map(|at| {
                std::thread::Builder::new()
                    .name(format!("checkpoint-commit-{at}"))
                    .spawn({
                        let state = state.clone();
                        move || state.run()
                    })
                    .expect("a checkpoint commit thread starts")
            })
            .collect();
        Self {
            state,
            threads,
            #[cfg(test)]
            memory: None,
        }
    }

    /// Run `pass` after each commit, on the thread that committed: a commit thread, or a test's
    /// [`flush_first`](Self::flush_first). One pass runs at a time, and a commit that ends while
    /// one runs has it run again. A pass that answers `true` left work, and a commit thread runs it
    /// again after [`PASS_AGAIN`], commit or not.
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
    /// the threads commit every lane's queued batches at once rather than after
    /// [`COMMIT_INTERVAL`].
    pub(crate) fn settling(&self) -> bool {
        let mut queue = self.state.queue();
        let mut hurried = false;
        for lane in queue.lanes.values_mut() {
            if !lane.batches.is_empty() && !lane.hurried {
                lane.hurried = true;
                hurried = true;
            }
        }
        if hurried {
            self.state.queued.notify_all();
        }
        queue.settling()
    }

    /// Wait until the storage has committed or refused every batch written so far. Answers
    /// [`CheckpointError::Stopped`] where a thread has stopped, and the storage's failure where it
    /// failed: the batches it refused never become durable.
    pub(crate) fn wait_until_committed(&self) -> Result<(), CheckpointError> {
        let mut queue = self.state.queue();
        queue.waiting_all += 1;
        self.state.queued.notify_all();
        while !queue.stopped && queue.failed.is_none() && !queue.drained() {
            queue = self
                .state
                .committed
                .wait(queue)
                .unwrap_or_else(PoisonError::into_inner);
        }
        queue.waiting_all -= 1;
        if queue.stopped {
            return Err(CheckpointError::Stopped);
        }
        queue.failed.clone().map_or(Ok(()), Err)
    }

    /// How many batches are written and not committed yet.
    #[cfg(test)]
    pub(crate) fn uncommitted(&self) -> usize {
        self.state
            .queue()
            .lanes
            .values()
            .map(|lane| lane.batches.len() + lane.in_flight)
            .sum()
    }

    /// A committer over `storage` whose threads commit nothing until the test commits it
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

    /// Commit every batch queued so far, and wait for the commits.
    #[cfg(test)]
    pub(crate) fn flush(&self) {
        self.flush_first(usize::MAX);
    }

    /// Commit the first `count` batches queued and not committed, in the order written, as a
    /// committer that stops partway through committing them does. Each file's batches among them
    /// are one commit. A commit the storage refuses drops them.
    #[cfg(test)]
    pub(crate) fn flush_first(&self, count: usize) {
        self.flush_prefixes(|queue| {
            let mut seqs: Vec<u64> = queue
                .lanes
                .values()
                .flat_map(|lane| lane.batches.iter().map(|(written, _)| written.seq))
                .collect();
            if seqs.is_empty() || count == 0 {
                return vec![0; queue.lanes.len()];
            }
            seqs.sort_unstable();
            let through = seqs[count.min(seqs.len()) - 1];
            queue
                .lanes
                .values()
                .map(|lane| {
                    lane.batches
                        .iter()
                        .take_while(|(written, _)| written.seq <= through)
                        .count()
                })
                .collect()
        });
    }

    /// How many files hold batches queued and not committed.
    #[cfg(test)]
    pub(crate) fn queued_files(&self) -> usize {
        self.quiet()
            .lanes
            .values()
            .filter(|lane| !lane.batches.is_empty())
            .count()
    }

    /// Commit every batch queued and not committed except those of one file, the `skipped`-th of
    /// the files that hold queued batches ([`queued_files`](Self::queued_files)), as a crash that
    /// stops the commit threads with that file's commit not yet durable does. Each file keeps a
    /// prefix of its own batches, so a crash can keep one file further than another.
    #[cfg(test)]
    pub(crate) fn halt_with_all_but(&self, skipped: usize) -> bool {
        let mut lost = None;
        let mut kept = None;
        self.flush_prefixes(|queue| {
            let mut at = 0;
            queue
                .lanes
                .values()
                .map(|lane| {
                    if lane.batches.is_empty() {
                        return 0;
                    }
                    at += 1;
                    if at - 1 == skipped {
                        lost = lane.batches.first().map(|(written, _)| written.clone());
                        0
                    } else {
                        kept = lane.batches.first().map(|(written, _)| written.clone());
                        lane.batches.len()
                    }
                })
                .collect()
        });
        self.halt_with_at_least(0)
            .expect("a crash always halts the committer");
        lost.is_some_and(|batch| !batch.durable()) && kept.is_some_and(|batch| batch.durable())
    }

    /// Commit, of each lane in file order, the first as many queued batches as `prefixes` answers
    /// for it, each file's in one commit. A commit the storage refuses drops them.
    #[cfg(test)]
    fn flush_prefixes(&self, prefixes: impl FnOnce(&Queue) -> Vec<usize>) {
        let taken = {
            let mut queue = self.quiet();
            if queue.refusal().is_some() {
                return;
            }
            let counts = prefixes(&queue);
            debug_assert_eq!(counts.len(), queue.lanes.len(), "a prefix per lane");
            let mut taken = Vec::new();
            for ((file, lane), count) in queue.lanes.iter_mut().zip(counts) {
                if count > 0 {
                    taken.push((*file, lane.batches.drain(..count).collect::<Vec<_>>()));
                    lane.committing = Some(std::thread::current().id());
                    lane.in_flight = count;
                    if lane.batches.is_empty() {
                        lane.oldest = None;
                    }
                }
            }
            taken
        };
        // A commit that panics here, on the test's thread, stops the committer as one on a commit
        // thread does, so its drop does not wait for a lane whose commit never ended.
        let _stop = StopOnUnwind(&self.state);
        let mut pass = false;
        for (file, batches) in taken {
            let committed = self.state.commit(file, batches);
            let (stop, run_pass) = self.state.committed(file, committed);
            if stop {
                self.state.queue().cancel_owned_work();
                self.state.committed.notify_all();
                self.state.queued.notify_all();
                return;
            }
            pass |= run_pass;
        }
        if pass {
            self.state.run_after_commit();
        }
    }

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
    pub(crate) fn halt_with_at_least(&self, minimum: usize) -> Option<usize> {
        let mut queue = self.quiet();
        let lost = queue.lanes.values().map(|lane| lane.batches.len()).sum();
        if lost < minimum {
            return None;
        }
        queue.stopped = true;
        queue.drop_queued();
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

    /// The queue, once no commit and no after-commit pass is in flight. The threads start neither
    /// while the caller holds it, so a copy of the storage taken under it holds no commit in part,
    /// and the gates read under it hold no pass in part.
    #[cfg(test)]
    fn quiet(&self) -> MutexGuard<'_, Queue> {
        let mut queue = self.state.queue();
        while queue.committing() || queue.forwarding.is_some() {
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
        let mut batches: Vec<&(Arc<Written>, Batch)> = queue
            .lanes
            .values()
            .flat_map(|lane| &lane.batches)
            .collect();
        batches.sort_unstable_by_key(|(written, _)| written.seq);
        for (_, batch) in batches.into_iter().rev() {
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

/// What a commit thread leaves if a commit unwinds: the committer stopped, so that no write or
/// wait expects the threads again.
struct StopOnUnwind<'a>(&'a CheckpointCommitterState);

impl Drop for StopOnUnwind<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            let mut queue = self.0.queue();
            queue.stopped = true;
            queue.cancel_owned_work();
            queue.drop_queued();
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

    /// A commit thread: commit a demanded lane's queued batches in one commit per wait, until the
    /// committer closes with every lane empty.
    fn run(&self) {
        let _stop = StopOnUnwind(self);
        loop {
            let (file, taken) = {
                let mut queue = self.queue();
                let file = loop {
                    let now = Instant::now();
                    let ready = queue
                        .lanes
                        .iter()
                        .filter(|(_, lane)| queue.takeable(lane) && queue.demanded(lane, now))
                        .min_by_key(|(_, lane)| lane.batches[0].0.seq)
                        .map(|(file, _)| *file);
                    if let Some(file) = ready {
                        break file;
                    }
                    if queue.refusal().is_some()
                        || (queue.closed
                            && queue.lanes.values().all(|lane| lane.batches.is_empty()))
                    {
                        return;
                    }
                    if queue.forwarding.is_none()
                        && queue.again_at.is_some_and(|again| now >= again)
                    {
                        queue.again_at = None;
                        queue.forwarding = Some(std::thread::current().id());
                        drop(queue);
                        self.run_after_commit();
                        queue = self.queue();
                        continue;
                    }
                    // A lane's queued batches nobody waits for are due once the oldest has waited
                    // the interval, and a pass that left work once its retry is due; the thread
                    // sleeps until the first of them, or until a write, a wait or a commit's end
                    // wakes it.
                    let commit_due = queue
                        .lanes
                        .values()
                        .filter(|lane| queue.takeable(lane))
                        .filter_map(|lane| lane.oldest)
                        .min()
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
                };
                let lane = queue.lanes.get_mut(&file).expect("a ready lane is queued");
                lane.committing = Some(std::thread::current().id());
                lane.in_flight = lane.batches.len();
                lane.oldest = None;
                lane.hurried = false;
                (file, std::mem::take(&mut lane.batches))
            };
            let committed = self.commit(file, taken);
            let (stop, pass) = self.committed(file, committed);
            if stop {
                return;
            }
            if pass {
                self.run_after_commit();
            }
        }
    }

    /// Run the after-commit pass where a durable run set one, again while a commit ended during
    /// it, and schedule it again where it left work. The caller set `forwarding`. The queue's lock
    /// is not held: the pass writes batches.
    fn run_after_commit(&self) {
        loop {
            let again = self.after_commit.get().is_some_and(|pass| pass());
            let mut queue = self.queue();
            if queue.refusal().is_none() && std::mem::take(&mut queue.pass_due) {
                continue;
            }
            queue.again_at =
                (again && queue.refusal().is_none()).then(|| Instant::now() + PASS_AGAIN);
            queue.forwarding = None;
            drop(queue);
            self.committed.notify_all();
            self.queued.notify_all();
            return;
        }
    }

    /// Record the end of `file`'s commit that answered `committed`, and wake every waiter.
    /// Answers whether the thread stops, the storage having failed, and whether it runs the
    /// after-commit pass: the commit made batches durable, a durable run set a pass, and no other
    /// thread runs it now.
    fn committed(
        &self,
        file: CheckpointFile,
        committed: Result<(), CheckpointError>,
    ) -> (bool, bool) {
        let mut queue = self.queue();
        let lane = queue
            .lanes
            .get_mut(&file)
            .expect("a committed lane is queued");
        lane.committing = None;
        lane.in_flight = 0;
        let mut pass = false;
        let stop = match committed {
            Ok(()) => {
                if queue.refusal().is_none() && self.after_commit.get().is_some() {
                    queue.again_at = None;
                    if queue.forwarding.is_some() {
                        queue.pass_due = true;
                    } else {
                        queue.forwarding = Some(std::thread::current().id());
                        pass = true;
                    }
                }
                queue.refusal().is_some()
            }
            Err(failed) => {
                queue.failed.get_or_insert(failed);
                queue.drop_queued();
                true
            }
        };
        drop(queue);
        self.committed.notify_all();
        // A thread waits on `queued` while another thread's commit of a lane is in flight.
        self.queued.notify_all();
        (stop, pass)
    }

    /// Commit `batches` to `file` in one commit, then mark each durable and cover the tokens it
    /// carries. Answers the storage failure after which the threads commit nothing more.
    ///
    /// # Panics
    ///
    /// Where the storage refuses a commit for a reason other than a storage failure.
    fn commit(
        &self,
        file: CheckpointFile,
        batches: Vec<(Arc<Written>, Batch)>,
    ) -> Result<(), CheckpointError> {
        let (written, batches): (Vec<Arc<Written>>, Vec<Batch>) = batches.into_iter().unzip();
        debug_assert!(
            !written.is_empty(),
            "a thread commits only where a batch is queued"
        );
        debug_assert!(
            written
                .windows(2)
                .all(|pair| pair[0].seq < pair[1].seq && pair[0].file == pair[1].file),
            "a commit takes one file's batches in the order written"
        );
        match self.storage.commit(file, batches) {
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
            "a committer opens once; a later open makes a new committer"
        );
        let records = self.state.storage.open(program)?;
        queue.opened = true;
        Ok(records)
    }

    /// Queue `batch` for `file`'s lane and hand out its handle, without waiting for the storage.
    /// The commit deletes the records `batch`'s removals name, then writes each record of `batch`
    /// as its key's latest checkpoint and deletes each record it deletes, all of them durable
    /// together, and then covers `tokens`. The caller passes a batch that holds at least one
    /// removal or write and names each key once in its writes, and writes each key to one file.
    /// Refuses every batch once the storage has failed a commit, and once a thread has stopped.
    ///
    /// # Panics
    ///
    /// Where the committer has not opened.
    pub(crate) fn write(
        &self,
        file: CheckpointFile,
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
            file,
            seq: queue.last,
            waiting: Mutex::new(Some(tokens)),
        });
        let lane = queue.lanes.entry(file).or_default();
        if lane.batches.is_empty() {
            lane.oldest = Some(Instant::now());
        }
        lane.batches.push((written.clone(), batch));
        drop(queue);
        self.state.queued.notify_all();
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

    /// Wait until `written` is durable, committing its lane at once. Answers the committer's
    /// refusal where it refuses the batch, or has refused a write before
    /// ([`failure`](Self::failure)) and the batch is not durable.
    pub(crate) fn wait_durable(&self, written: &Written) -> Result<(), CheckpointError> {
        let mut queue = self.state.queue();
        queue.lanes.entry(written.file).or_default().waiting += 1;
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
        queue
            .lanes
            .get_mut(&written.file)
            .expect("a waited lane stays queued")
            .waiting -= 1;
        waited
    }

    /// Why the committer refuses every write from now on, where it does: its storage failed, or a
    /// thread stopped.
    pub(crate) fn failure(&self) -> Option<CheckpointError> {
        self.state.queue().refusal()
    }
}

impl Drop for CheckpointCommitter {
    /// Commit what is queued, then stop the threads, and raise a panic a thread ended with.
    fn drop(&mut self) {
        self.state.queue().closed = true;
        self.state.queued.notify_all();
        // The last handle can drop on a commit thread itself, at the end of an after-commit pass
        // whose run ended meanwhile. That thread then stops on its own once the lanes drain.
        let mut raised = None;
        for thread in self.threads.drain(..) {
            if thread.thread().id() != std::thread::current().id()
                && let Err(panic) = thread.join()
            {
                raised.get_or_insert(panic);
            }
        }
        if let Some(panic) = raised
            && !std::thread::panicking()
        {
            std::panic::resume_unwind(panic);
        }
    }
}

/// Storage in memory that keeps every commit, for a test of a run through the commit threads
/// ([`crashed`](Self::crashed)). It checks that each breaker's records are written to one file,
/// and each root's record to the root's own.
#[cfg(test)]
#[derive(Default)]
pub(crate) struct MemoryStorage {
    // shared-state-ok: the storage's own records, which the commit threads and a test reach.
    state: Mutex<MemoryStorageState>,
}

#[cfg(test)]
#[derive(Default, Clone)]
struct MemoryStorageState {
    program: Option<u64>,
    /// Whether every commit fails from now on ([`fail_commits`](MemoryStorage::fail_commits)).
    failing: bool,
    durable: HashMap<CheckpointKey, Vec<u8>>,
    /// The file each breaker's records were committed to, by the breaker's position.
    files: HashMap<usize, CheckpointFile>,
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

    fn commit(&self, file: CheckpointFile, batches: Vec<Batch>) -> Result<(), CheckpointError> {
        let mut state = self.state();
        if state.failing {
            return Err(CheckpointError::Storage("the disk is full".into()));
        }
        for batch in &batches {
            for (key, _) in &batch.writes {
                if let CheckpointKey::Sink(root) = key {
                    assert_eq!(
                        file,
                        CheckpointFile::Sink(*root),
                        "a root's record is in the root's own file"
                    );
                }
            }
            let breakers = batch
                .removals
                .iter()
                .map(|removal| removal.breaker)
                .chain(batch.writes.iter().filter_map(|(key, _)| key.breaker()));
            for breaker in breakers {
                let first = *state.files.entry(breaker).or_insert(file);
                assert_eq!(
                    first, file,
                    "the records of the breaker at {breaker} are in one file"
                );
            }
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
    use crate::interpreter::durability::records::{CheckpointError, CheckpointFile, CheckpointKey};

    /// The file every test batch goes to.
    const FILE: CheckpointFile = CheckpointFile::Group(0);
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

        fn commit(
            &self,
            file: CheckpointFile,
            batches: Vec<super::Batch>,
        ) -> Result<(), CheckpointError> {
            let mut open = self.open.lock().expect("no test panics");
            while !*open {
                open = self.opened.wait(open).expect("no test panics");
            }
            drop(open);
            self.storage.commit(file, batches)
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
                        |q| q.lanes.values().all(|lane| lane.waiting == 0),
                    )
                    .unwrap();
                assert!(
                    queue.lanes.values().any(|lane| lane.waiting > 0),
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
        while !writer.state.queue().committing() {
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
            .write(FILE, record(0, 1), vec![])
            .expect("the committer takes the write");
        committing(&writer);
        let second = writer
            .write(FILE, record(1, 2), vec![])
            .expect("the committer takes the write");
        let third = writer
            .write(FILE, record(0, 3), vec![])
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
            .write(FILE, record(0, 1), vec![])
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
        writer.write(FILE, record(0, 1), vec![]).unwrap();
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
                queue.forwarding.is_some() && queue.again_at.is_none(),
                "a flush owns the pass exclusively and supersedes its pending retry"
            );
            false
        }));
        writer.state.queue().again_at = Some(Instant::now() + std::time::Duration::from_secs(3600));
        writer.write(FILE, record(0, 1), vec![]).unwrap();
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
        writer.write(FILE, record(0, 1), vec![]).unwrap();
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
            writer.write(FILE, record(0, 1), vec![]).unwrap();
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
                writer.write(FILE, record(0, 2), vec![]),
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
            fn commit(
                &self,
                _: CheckpointFile,
                _: Vec<super::Batch>,
            ) -> Result<(), CheckpointError> {
                Err(CheckpointError::Storage("refused".into()))
            }
        }
        let writer = CheckpointCommitter::held(Arc::new(Refuses));
        writer.open(7).unwrap();
        writer.state.queue().again_at = Some(Instant::now() + std::time::Duration::from_secs(3600));
        let token = writer.tokens().mint();
        let written = writer.write(FILE, record(0, 1), vec![token]).unwrap();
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
        let written = writer.write(FILE, record(0, 1), vec![first]).unwrap();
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
    #[should_panic(expected = "a committer opens once")]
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

        fn commit(&self, _: CheckpointFile, _: Vec<super::Batch>) -> Result<(), CheckpointError> {
            panic!("the storage fails");
        }
    }

    #[test]
    fn a_commit_that_panics_stops_the_committer_and_its_drop_raises_the_panic() {
        let writer = CheckpointCommitter::new(Arc::new(Panics));
        let _ = writer.open(7).expect("the storage opens");
        writer
            .write(FILE, record(0, 1), vec![])
            .expect("the write is queued");
        assert!(matches!(
            writer.wait_until_committed(),
            Err(CheckpointError::Stopped)
        ));
        assert!(matches!(
            writer.write(FILE, record(0, 2), vec![]),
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
            .write(FILE, record(0, 1), vec![])
            .expect("the committer takes the write");
        committer.flush();
        let queued = committer
            .write(FILE, record(0, 2), vec![])
            .expect("the committer takes the write");
        assert_eq!(committer.halt_with_at_least(1), Some(1));
        assert!(matches!(
            committer.wait_durable(&queued),
            Err(CheckpointError::Stopped)
        ));
        assert!(!queued.durable());
        assert!(matches!(
            committer.write(FILE, record(0, 3), vec![]),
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
                .write(FILE, record(0, value), vec![])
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
            .write(FILE, record(0, 1), vec![])
            .expect("the committer takes the write");
        assert!(!first.durable());
        committer.flush();
        assert!(first.durable());
        let second = committer
            .write(FILE, record(0, 2), vec![])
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
        // Two breakers of one group, whose records share its file.
        let batch = |value| {
            super::Batch::of(vec![
                (CheckpointKey::unkeyed(0), Some(vec![value])),
                (CheckpointKey::unkeyed(1), Some(vec![value])),
            ])
        };
        committer
            .write(FILE, batch(1), vec![])
            .expect("the committer takes the write");
        committer
            .write(FILE, batch(2), vec![])
            .expect("the committer takes the write");
        committer.flush_first(1);
        assert_eq!(committer.uncommitted(), 1);
        let records = committer.crashed().open(7).expect("the same program opens");
        assert_eq!(
            records,
            std::collections::HashMap::from([
                (CheckpointKey::unkeyed(0), vec![1]),
                (CheckpointKey::unkeyed(1), vec![1]),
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
            .write(FILE, record(0, 1), vec![])
            .expect("the committer takes the write");
        committer
            .wait_durable(&written)
            .expect("the wait lets the commit through");
        assert!(written.durable());
        committer
            .write(FILE, record(0, 2), vec![])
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
            .write(FILE, record(0, 1), vec![])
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

    /// Storage whose commits to one file wait until the test lets them through, while every other
    /// file commits at once.
    struct SlowFile {
        slow: CheckpointFile,
        entered: std::sync::mpsc::Sender<()>,
        held: Arc<Held>,
    }

    impl CheckpointStorage for SlowFile {
        fn open(
            &self,
            program: u64,
        ) -> Result<std::collections::HashMap<CheckpointKey, Vec<u8>>, CheckpointError> {
            self.held.storage.open(program)
        }

        fn commit(
            &self,
            file: CheckpointFile,
            batches: Vec<super::Batch>,
        ) -> Result<(), CheckpointError> {
            if file == self.slow {
                self.entered.send(()).unwrap();
                self.held.commit(file, batches)
            } else {
                self.held.storage.commit(file, batches)
            }
        }
    }

    /// A file whose commit is in flight holds back only its own batches: a batch of another file
    /// written after it becomes durable, and covers its token, while the slow commit waits.
    #[test]
    fn a_slow_file_holds_back_only_its_own_batches() {
        let slow = CheckpointFile::Group(1);
        let (entered, waiting) = std::sync::mpsc::channel();
        let storage = Arc::new(SlowFile {
            slow,
            entered,
            held: Arc::new(Held::default()),
        });
        let writer = CheckpointCommitter::new(storage.clone());
        let _release = LetThrough(storage.held.clone());
        let _ = writer.open(7).expect("empty storage opens");
        let slow_token = writer.tokens().mint();
        let slow_batch = writer
            .write(slow, record(1, 1), vec![slow_token])
            .expect("the committer takes the write");
        waiting
            .recv_timeout(std::time::Duration::from_secs(10))
            .expect("the slow commit starts");
        let fast_token = writer.tokens().mint();
        let fast_batch = writer
            .write(CheckpointFile::Group(2), record(2, 2), vec![fast_token])
            .expect("the committer takes the write");
        eventually(
            "the fast file commits while the slow commit is blocked",
            || fast_batch.durable(),
        );
        assert!(writer.tokens().covered(fast_token));
        assert!(
            !slow_batch.durable() && !writer.tokens().covered(slow_token),
            "the slow file's commit still waits"
        );
        storage.held.let_through();
        writer
            .wait_durable(&slow_batch)
            .expect("the slow file commits once let through");
        assert!(writer.tokens().covered(slow_token));
    }

    #[test]
    fn waiting_with_nothing_written_returns_at_once() {
        let writer = CheckpointCommitter::new(Arc::new(MemoryStorage::default()));
        writer.wait_until_committed().expect("nothing waits");
    }
}
