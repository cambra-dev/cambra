//! The commit threads: the threads that write a durable run's checkpoint batches to storage and
//! make them durable, several batches of one file to one commit (`docs/durability.md`,
//! "Checkpoints").
//!
//! [`CheckpointCommitter`] writes over a [`CheckpointStorage`] that holds its records in files
//! selected by storage for each logical [`CheckpointFile`]. A write queues the batch with its input guards, hands
//! out the batch's [`Written`] handle, and returns, so no step of a run waits for the storage. Each
//! file's batches queue in a lane of their own. A commit thread commits a lane when a subscriber or waiter
//! requests one of its batches or once the lane's
//! oldest queued batch has waited [`COMMIT_INTERVAL`]. It then takes every batch queued in the lane
//! since the lane's last commit and commits them to the file in one commit. Then it marks each
//! batch durable, advances the subscriptions each batch covers, and runs the durable run's
//! pass, which passes on what the durable records cover ([`CheckpointCommitter::after_commit`]).
//! [`COMMIT_THREADS`] threads commit lanes beside each other, and at most one commits a lane at a
//! time, so a lane's commits follow the order its batches were written in.

use std::collections::{BTreeMap, HashMap};

use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use super::records::{
    Batch, CheckpointError, CheckpointFile, CheckpointKey, Partition, check_batch,
};

/// Storage that keeps records in files and makes the batches committed to one file durable in the
/// order committed: a crash keeps, of each file, a prefix of the batches committed to it, each
/// batch whole or not at all. Of each key it keeps the latest durable record, and none where the
/// latest durable write deletes it, as [`CheckpointCommitter`] requires. A key's records are in one
/// file.
pub(crate) trait CheckpointStorage: Send + Sync {
    /// Stable from open until shutdown. All writes and waiters for an owner
    /// must use the same lane, including releases and terminal errors.
    fn partition(&self, owner: CheckpointFile) -> Partition {
        Partition::Dedicated(owner)
    }

    /// Initialize once before any mutable records or compare the entire graph on reopen.
    #[cfg(not(test))]
    fn manifest(
        &self,
        graph: &super::records::Manifest,
        restoring: bool,
    ) -> Result<(), CheckpointError>;
    #[cfg(test)]
    fn manifest(
        &self,
        _graph: &super::records::Manifest,
        _restoring: bool,
    ) -> Result<(), CheckpointError> {
        Ok(())
    }

    /// Take the storage for one process running `program`, as [`CheckpointCommitter::open`] does,
    /// and answer the records of every file. Answers [`CheckpointError::OtherProgram`] where the
    /// storage holds another program's records, and [`CheckpointError::Storage`] where the storage
    /// fails.
    fn open(&self, program: u64) -> Result<HashMap<CheckpointKey, Vec<u8>>, CheckpointError>;

    /// Write `batches` to `file`, in order, and return once every one of them is durable. Answers
    /// [`CheckpointError::Storage`] where the storage fails. Commits to different files may run
    /// beside each other.
    fn commit(&self, file: Partition, batches: Vec<Batch>) -> Result<(), CheckpointError>;
}

/// Where a run's checkpoints are written, through threads of its own (the module doc), as batches
/// of records that become durable whole: a crash keeps every record of a batch or none of them. A
/// write returns before its batch is durable, and the run learns which batches are from the
/// batch handles. The storage keeps, per key, only the latest durable
/// record, and none for a key whose latest durable write deletes it.
///
/// A committer opens once, and is the only committer over its storage: the caller opens no other
/// committer over the same storage while this one runs. The redb storage's file lock holds this
/// across processes. Once the storage fails a commit, the committer refuses every batch, and no
/// release in a refused batch advances.
pub(crate) struct CheckpointCommitter {
    state: Arc<CheckpointCommitterState>,
    threads: Vec<JoinHandle<()>>,
    /// The storage, where it is a [`MemoryStorage`] a test reads back
    /// ([`in_memory`](Self::in_memory)).
    #[cfg(test)]
    memory: Option<Arc<MemoryStorage>>,
}

#[derive(Default)]
pub(super) struct Deliveries {
    pub(super) ordinary: bool,
    pub(super) subscriptions: std::collections::HashSet<usize>,
}
struct CheckpointCommitterState {
    // shared-state-ok: the commit threads hand coverage to the serialized callback.
    delivered: Mutex<Deliveries>,
    storage: Arc<dyn CheckpointStorage>,
    // shared-state-ok: the committer's queue, which every write and the commit threads reach; no
    // operator reads it.
    queue: Mutex<Queue>,
    /// Signalled when a batch is queued, a lane's commit ends, or the committer closes.
    work_available: Condvar,
    /// Signalled when a thread has committed the batches it took, been refused, or stopped.
    commit_finished: Condvar,
    /// What runs after each commit, on the thread that committed
    /// ([`CheckpointCommitter::after_commit`]).
    after_commit: std::sync::OnceLock<AfterCommit>,
}

type Edge = (Arc<super::ReleaseGate>, crate::interpreter::TileGuard);
/// A batch holds its exact delivery guards only until its file commits.
pub(crate) struct Written {
    // shared-state-ok: the batch owns pending gate coverage until storage commits.
    edges: Mutex<Option<Vec<Edge>>>,
    subscription: Option<usize>,
    partition: Partition,
    /// Logical owner, retained for feedback and release ordering.
    file: CheckpointFile,
    /// The batch's place in the order the committer took its batches. A file's batches commit in
    /// this order.
    seq: u64,
}
impl Written {
    pub(crate) fn durable(&self) -> bool {
        self.edges.lock().unwrap().is_none()
    }
    #[cfg(test)]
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

type Progress = Box<dyn FnMut(Result<bool, String>) + Send>;

/// Closing drains the accepted writes. A failed queue refuses every later write,
/// including during shutdown. The first refusal is the one all subscribers see.
enum Lifecycle {
    Unopened,
    Open,
    Closing,
    Failed(CheckpointError),
}

struct Queue {
    /// A busy edge opens an external input. Only retirement of the last pending
    /// batch and its callbacks can close it. Delivery never calls storage.
    progress: Option<Progress>,
    busy: bool,
    /// Each file's lane, from the file's first write on.
    lanes: BTreeMap<Partition, Lane>,
    /// The number of the last batch written.
    last: u64,
    lifecycle: Lifecycle,
    /// Whether the threads leave the queued batches for a test to commit
    /// ([`CheckpointCommitter::flush_first`]), except in a lane a caller waits for.
    #[cfg(test)]
    held: bool,
    /// Single-worker crash replay drives notification commits at coordinator steps.
    #[cfg(test)]
    step_commits: bool,
    /// How many callers wait for every lane to be committed
    /// (tests only).
    #[cfg(test)]
    waiting_all: usize,
    /// Whether an after-commit pass is running. The thread that runs it runs it again before it
    /// clears the flag where a commit ended meanwhile (`pass_due`).
    forwarding: Option<std::thread::ThreadId>,
    /// Whether a commit ended while a pass ran, so that pass runs again.
    pass_due: bool,
    /// When a thread runs the after-commit pass again with no commit, where the last pass left
    /// work.
    again_at: Option<Instant>,
    /// Only groups that failed a nonblocking reservation have an input here.
    retry_inputs: BTreeMap<CheckpointFile, Delivery>,
    retry_at: Option<Instant>,
    /// The bytes of every record written, committed or not.
    #[cfg(test)]
    written: usize,
}

pub(crate) type Delivery = Box<dyn FnOnce(Result<(), CheckpointError>) + Send>;

/// One file's queued batches.
#[derive(Default)]
struct Lane {
    /// Each listener waits for its own actual checkpoint, even if the store clock
    /// did not advance. File commit order makes the durable listeners a prefix.
    listeners: std::collections::VecDeque<(Arc<Written>, Delivery)>,
    /// A validation is waiting for a complete group copy. Even before it
    /// owns a batch it must learn of terminal failure on any other lane.
    deferred_failure: BTreeMap<CheckpointFile, Delivery>,
    /// The batches queued and not committed yet, in the order written.
    batches: Vec<(Arc<Written>, Batch)>,
    /// How many batches a commit in flight holds, `0` where none is.
    in_flight: usize,
    /// Whether a thread is committing batches it has taken from `batches`.
    committing: Option<std::thread::ThreadId>,
    /// How many callers wait for a batch of the lane to become durable.
    #[cfg(test)]
    waiting: usize,
    /// When the oldest batch in `batches` was queued, `None` while it is empty.
    oldest: Option<Instant>,
    /// Whether a quiescent run asked for the lane's queued batches now
    /// ([`CheckpointCommitter::settling`]). A thread clears it as it takes them.
    #[cfg(test)]
    hurried: bool,
}

/// A queued batch with no subscriber or waiter becomes eligible after this
/// interval even if the coordinator is busy with other pipelines.
pub(crate) const COMMIT_INTERVAL: Duration = Duration::from_millis(10);

impl Lane {
    /// Called under the queue lock. A commit can finish before a subscriber
    /// registers, and stores on one partition register independently.
    fn deliver_prefix(&mut self) {
        while self
            .listeners
            .front()
            .is_some_and(|(batch, _)| batch.durable())
        {
            let (_, deliver) = self.listeners.pop_front().unwrap();
            deliver(Ok(()));
        }
    }
}

impl Queue {
    fn begin_work(&mut self) {
        if !self.busy {
            self.busy = true;
            if let Some(deliver) = &mut self.progress {
                deliver(Ok(true));
            }
        }
    }

    fn retire_work(&mut self) {
        if let Some(error) = self.refusal() {
            if let Some(mut deliver) = self.progress.take() {
                deliver(Err(format!("the durable run stopped: {error}")));
            }
        } else if self.busy && !self.settling() {
            self.busy = false;
            if let Some(deliver) = &mut self.progress {
                deliver(Ok(false));
            }
        }
    }

    /// Why a write is refused, where it is.
    fn refusal(&self) -> Option<CheckpointError> {
        match &self.lifecycle {
            Lifecycle::Failed(error) => Some(error.clone()),
            _ => None,
        }
    }

    fn fail(&mut self, reason: CheckpointError) {
        if !matches!(self.lifecycle, Lifecycle::Failed(_)) {
            self.lifecycle = Lifecycle::Failed(reason);
        }
    }

    /// A concurrent pass owns the deadline until it releases the callback.
    /// Idle threads sleep on its completion instead of an expired timeout.
    fn pass_deadline(&self) -> Option<Instant> {
        self.again_at.filter(|_| self.forwarding.is_none())
    }

    fn closing(&self) -> bool {
        matches!(self.lifecycle, Lifecycle::Closing)
    }

    /// Whether a thread commits `lane`'s queued batches at `now`: a caller waits for one or for
    /// every lane, a quiescent run asked for them, the oldest has waited [`COMMIT_INTERVAL`], or
    /// the committer is closing.
    fn demanded(&self, lane: &Lane, now: Instant) -> bool {
        #[cfg(test)]
        if lane.waiting > 0 || self.waiting_all > 0 || lane.hurried {
            return true;
        }
        !lane.listeners.is_empty()
            || self.closing()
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
    #[cfg(test)]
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
            || self.retry_at.is_some()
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
            self.held
                && (self.step_commits || lane.listeners.is_empty())
                && !self.closing()
                && lane.waiting == 0
                && self.waiting_all == 0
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
        self.retire_work();
        let failure = self.refusal().unwrap_or(CheckpointError::Stopped);
        for lane in self.lanes.values_mut() {
            for (_, failure_only) in std::mem::take(&mut lane.deferred_failure) {
                failure_only(Err(failure.clone()));
            }
            for (_, deliver) in lane.listeners.drain(..) {
                deliver(Err(failure.clone()));
            }
        }
        self.retry_at = None;
        for (_, deliver) in std::mem::take(&mut self.retry_inputs) {
            deliver(Err(failure.clone()));
        }
        self.again_at = None;
        self.pass_due = false;
        for lane in self.lanes.values_mut() {
            lane.batches.clear();
            lane.oldest = None;
            #[cfg(test)]
            {
                lane.hurried = false;
            }
        }
    }
}

/// A run must release its dispatcher on the caller's thread. The final progress
/// callback can still hold the dispatcher, session and database after waking
/// the caller. Detaching under the delivery lock lets that callback return
/// before the caller drops its own references, including on pause or failure.
#[must_use]
pub(crate) struct RunSubscription<'a>(&'a CheckpointCommitter);

impl Drop for RunSubscription<'_> {
    fn drop(&mut self) {
        let retired = self.0.state.queue().progress.take();
        drop(retired);
    }
}

impl CheckpointCommitter {
    pub(crate) fn subscribe_run(&self, mut deliver: Progress) -> RunSubscription<'_> {
        let mut queue = self.state.queue();
        assert!(
            queue.progress.is_none(),
            "only one dispatcher can subscribe to a durable run at a time"
        );
        if let Some(error) = queue.refusal() {
            deliver(Err(format!("the durable run stopped: {error}")));
        } else {
            queue.busy = queue.settling();
            if queue.busy {
                deliver(Ok(true));
            }
            queue.progress = Some(deliver);
        }
        RunSubscription(self)
    }

    pub(crate) fn subscribe(&self, batch: Arc<Written>, deliver: Delivery) {
        let mut queue = self.state.queue();
        if let Some(reason) = queue.refusal() {
            deliver(Err(reason));
            return;
        }
        queue.retry_inputs.remove(&batch.file);
        if queue.retry_inputs.is_empty() {
            queue.retry_at = None;
        }
        let lane = queue
            .lanes
            .get_mut(&batch.partition)
            .expect("a written batch belongs to a lane");
        lane.deferred_failure.remove(&batch.file);
        // Stores sharing a lane may register in a different order than
        // their writes. A later listener must never block a covered prefix.
        let at = lane.listeners.partition_point(|(w, _)| w.seq <= batch.seq);
        lane.listeners.insert(at, (batch, deliver));
        lane.deliver_prefix();
        // A late subscription can cancel the last retry after the commit
        // itself has finished. No later callback has to arrive.
        queue.retire_work();
        drop(queue);
        self.state.work_available.notify_all();
    }
    pub(crate) fn wait_for_releases(&self) -> Result<(), CheckpointError> {
        let mut queue = self.state.queue();
        while queue.refusal().is_none() && queue.settling() {
            queue = self
                .state
                .commit_finished
                .wait(queue)
                .unwrap_or_else(PoisonError::into_inner);
        }
        queue.refusal().map_or(Ok(()), Err)
    }
    pub(super) fn schedule_pass(&self) {
        let mut q = self.state.queue();
        if q.refusal().is_none() && self.state.after_commit.get().is_some() {
            q.begin_work();
            q.again_at.get_or_insert_with(Instant::now);
            self.state.work_available.notify_all();
        }
    }
    /// Deliver an ordinary retry input after the current group reservation unwinds.
    /// No continuous stream of commits can postpone the oldest request.
    pub(crate) fn retry_input(&self, file: CheckpointFile, deliver: Delivery) {
        let mut q = self.state.queue();
        if let Some(error) = q.refusal() {
            deliver(Err(error));
            return;
        }
        q.begin_work();
        q.retry_inputs.insert(file, deliver);
        q.retry_at
            .get_or_insert_with(|| Instant::now() + PASS_AGAIN);
        self.state.work_available.notify_all();
    }
    pub(super) fn schedule_retry(&self, file: CheckpointFile, failure_only: Delivery) {
        let mut q = self.state.queue();
        if let Some(error) = q.refusal() {
            failure_only(Err(error));
            return;
        }
        q.lanes
            .entry(self.state.storage.partition(file))
            .or_default()
            .deferred_failure
            .insert(file, failure_only);
        self.retry_group(&mut q);
    }

    fn retry_group(&self, q: &mut Queue) {
        if q.refusal().is_none() && self.state.after_commit.get().is_some() && q.again_at.is_none()
        {
            q.begin_work();
            q.again_at = Some(Instant::now() + PASS_AGAIN);
            self.state.work_available.notify_all();
        }
    }

    /// A committer that writes through `storage` on threads it starts.
    pub(crate) fn new(storage: Arc<dyn CheckpointStorage>) -> Self {
        let state = Arc::new(CheckpointCommitterState {
            storage,
            queue: Mutex::new(Queue {
                progress: None,
                busy: false,
                lanes: BTreeMap::new(),
                last: 0,
                lifecycle: Lifecycle::Unopened,
                #[cfg(test)]
                held: false,
                #[cfg(test)]
                step_commits: false,
                #[cfg(test)]
                waiting_all: 0,
                forwarding: None,
                pass_due: false,
                again_at: None,
                retry_inputs: Default::default(),
                retry_at: None,
                #[cfg(test)]
                written: 0,
            }),
            work_available: Condvar::new(),
            commit_finished: Condvar::new(),

            delivered: Mutex::default(),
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
    #[cfg(test)]
    pub(crate) fn settling(&self) -> bool {
        let mut queue = self.state.queue();
        #[cfg(test)]
        if queue.step_commits && queue.again_at.is_some() && queue.forwarding.is_none() {
            // At a drained boundary there may be no next coordinator step.
            // Run the pending pass without committing unrelated files.
            drop(queue);
            self.flush_prefixes(|q| vec![0; q.lanes.len()]);
            queue = self.state.queue();
        }
        let mut hurried = false;
        for lane in queue.lanes.values_mut() {
            if !lane.batches.is_empty() && !lane.hurried {
                lane.hurried = true;
                hurried = true;
            }
        }
        if hurried {
            self.state.work_available.notify_all();
        }
        queue.settling()
    }

    /// Wait until the storage has committed or refused every batch written so far. Answers
    /// [`CheckpointError::Stopped`] where a thread has stopped, and the storage's failure where it
    /// failed: the batches it refused never become durable.
    #[cfg(test)]
    pub(crate) fn wait_until_committed(&self) -> Result<(), CheckpointError> {
        let mut queue = self.state.queue();
        queue.waiting_all += 1;
        self.state.work_available.notify_all();
        while queue.refusal().is_none() && !queue.drained() {
            queue = self
                .state
                .commit_finished
                .wait(queue)
                .unwrap_or_else(PoisonError::into_inner);
        }
        queue.waiting_all -= 1;
        queue.refusal().map_or(Ok(()), Err)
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

    #[cfg(test)]
    pub(crate) fn commit_at_steps(&self) {
        let mut q = self.state.queue();
        assert!(
            q.held && !q.committing(),
            "only an idle held test committer can replay coordinator steps"
        );
        q.step_commits = true;
    }

    /// Keep the ordinary storage lag for unrelated files. A notification requested during
    /// the step can run after that step, including when another writer is still runnable.
    #[cfg(test)]
    pub(crate) fn commit_requested_at_step(&self) {
        let q = self.state.queue();
        if !q.step_commits
            || (q.again_at.is_none() && !q.lanes.values().any(|lane| !lane.listeners.is_empty()))
        {
            return;
        }
        drop(q);
        self.flush_prefixes(|q| {
            q.lanes
                .values()
                .map(|lane| {
                    if lane.listeners.is_empty() {
                        0
                    } else {
                        lane.batches.len()
                    }
                })
                .collect()
        });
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

    /// Enumerate only batches pending together. Already committed support
    /// (for example a reader release that allowed reclamation) stays durable.
    #[cfg(test)]
    pub(crate) fn independent_cuts(&self) -> (Vec<usize>, Vec<MemoryStorage>) {
        let queue = self.quiet();
        assert!(queue.held, "the crash matrix requires a frozen queue");
        let mut cuts = vec![self.memory().crashed()];
        let mut lengths = vec![];
        for (partition, lane) in &queue.lanes {
            if lane.batches.is_empty() {
                continue;
            }
            lengths.push(lane.batches.len());
            let mut next = Vec::new();
            for db in cuts {
                next.push(db.crashed());
                for (_, batch) in &lane.batches {
                    db.commit(
                        *partition,
                        vec![Batch {
                            writes: batch.writes.clone(),
                            ranges: batch.ranges.clone(),
                        }],
                    )
                    .unwrap();
                    next.push(db.crashed());
                }
            }
            cuts = next;
        }
        (lengths, cuts)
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

    /// Advance other partitions without acknowledging a single write of
    /// the held group. Include follow-up captures requested after commit.
    #[cfg(test)]
    pub(crate) fn crash_before_partition(&self, held: Partition) {
        let mut kept = false;
        for _ in 0..64 {
            let mut work = false;
            self.flush_prefixes(|queue| {
                queue
                    .lanes
                    .iter()
                    .map(|(lane, state)| {
                        if *lane == held {
                            return 0;
                        }
                        work |= !state.batches.is_empty();
                        state.batches.len()
                    })
                    .collect()
            });
            if !work {
                assert!(kept, "a split cut must persist another partition");
                assert!(
                    self.halt_with_at_least(1).is_some(),
                    "the held partition must lose a pending batch"
                );
                return;
            }
            kept = true;
        }
        panic!("a paused graph must stop producing follow-up writes");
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
                self.state.commit_finished.notify_all();
                self.state.work_available.notify_all();
                return;
            }
            pass |= run_pass;
        }
        if !pass {
            let mut queue = self.state.queue();
            if queue
                .again_at
                .is_some_and(|at| queue.step_commits || at <= Instant::now())
                && queue.forwarding.is_none()
            {
                queue.again_at = None;
                queue.forwarding = Some(std::thread::current().id());
                pass = true;
            }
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
        queue.fail(CheckpointError::Stopped);
        queue.drop_queued();
        drop(queue);
        self.state.commit_finished.notify_all();
        self.state.work_available.notify_all();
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
                .commit_finished
                .wait(queue)
                .unwrap_or_else(PoisonError::into_inner);
        }
        queue
    }

    /// The latest write of `key`: the last batch written that names it, committed or not, or
    /// else the in-memory storage's record. `None` where that write deletes the record or nothing wrote it.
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
            queue.fail(CheckpointError::Stopped);
            queue.cancel_owned_work();
            queue.drop_queued();
            drop(queue);
            self.0.commit_finished.notify_all();
            self.0.work_available.notify_all();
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
                    if queue.retry_at.is_some_and(|at| at <= now) && queue.refusal().is_none() {
                        queue.retry_at = None;
                        for (_, deliver) in std::mem::take(&mut queue.retry_inputs) {
                            deliver(Ok(()));
                        }
                        queue.retire_work();
                    }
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
                        || (queue.closing()
                            && queue.lanes.values().all(|lane| lane.batches.is_empty()))
                    {
                        return;
                    }
                    // Numbered single-worker crashes replay the same steps for
                    // each file prefix. A timer racing the observer can reclaim
                    // a row at a different step on the next replay.
                    let retry = queue.pass_deadline();
                    #[cfg(test)]
                    let retry = retry.filter(|_| !queue.step_commits || queue.closing());
                    if retry.is_some_and(|again| now >= again) {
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
                    let due = [commit_due, retry, queue.retry_at]
                        .into_iter()
                        .flatten()
                        .min()
                        .map(|at| at.saturating_duration_since(now));
                    queue = match due {
                        Some(due) => {
                            self.work_available
                                .wait_timeout(queue, due)
                                .unwrap_or_else(PoisonError::into_inner)
                                .0
                        }
                        None => self
                            .work_available
                            .wait(queue)
                            .unwrap_or_else(PoisonError::into_inner),
                    };
                };
                let lane = queue.lanes.get_mut(&file).expect("a ready lane is queued");
                lane.committing = Some(std::thread::current().id());
                lane.in_flight = lane.batches.len();
                lane.oldest = None;
                #[cfg(test)]
                {
                    lane.hurried = false;
                }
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
            // A deferred copy can request another pass after this pass has
            // inspected its group but before the pass retires.
            if again && queue.refusal().is_none() {
                queue
                    .again_at
                    .get_or_insert_with(|| Instant::now() + PASS_AGAIN);
            }
            queue.forwarding = None;
            queue.retire_work();
            drop(queue);
            self.commit_finished.notify_all();
            self.work_available.notify_all();
            return;
        }
    }

    /// Record the end of `file`'s commit that answered `committed`, and wake every waiter.
    /// Answers whether the thread stops, the storage having failed, and whether it runs the
    /// after-commit pass: the commit made batches durable, a durable run set a pass, and no other
    /// thread runs it now.
    fn committed(&self, file: Partition, committed: Result<(), CheckpointError>) -> (bool, bool) {
        let mut queue = self.queue();
        let lane = queue
            .lanes
            .get_mut(&file)
            .expect("a committed lane is queued");
        lane.committing = None;
        lane.in_flight = 0;
        // Deliver in file order while the lane remains reserved. The callbacks
        // only deposit a value and queue an ordinary subscription arrival.
        if committed.is_ok() {
            lane.deliver_prefix();
        }
        let mut pass = false;
        let stop = match committed {
            Ok(()) => {
                if queue.refusal().is_none() && self.after_commit.get().is_some() {
                    // A direct delivery may replace the timer, but it must also
                    // retry the deferred groups that scheduled that pass.
                    if queue.again_at.take().is_some() {
                        self.delivered.lock().unwrap().ordinary = true;
                    }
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
                queue.fail(failed);
                queue.drop_queued();
                true
            }
        };
        queue.retire_work();
        drop(queue);
        self.commit_finished.notify_all();
        // A thread waits on `queued` while another thread's commit of a lane is in flight.
        self.work_available.notify_all();
        (stop, pass)
    }

    /// Commit `batches` to `file` in one commit, then mark each durable and advance the releases it
    /// carries. Answers the storage failure after which the threads commit nothing more.
    ///
    /// # Panics
    ///
    /// Where the storage refuses a commit for a reason other than a storage failure.
    fn commit(
        &self,
        file: Partition,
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
                .all(|pair| pair[0].seq < pair[1].seq && pair[0].partition == pair[1].partition),
            "a commit takes one file's batches in the order written"
        );
        debug_assert!(
            written.iter().all(|w| w.partition == file),
            "every batch in a commit belongs to its storage partition"
        );
        match self.storage.commit(file, batches) {
            Ok(()) => {
                let mut delivered = self.delivered.lock().unwrap();
                for written in written {
                    let mut pending = written.edges.lock().unwrap();
                    for (gate, g) in pending.take().expect("a batch commits once") {
                        gate.cover(&g);
                    }
                    if let Some(key) = written.subscription {
                        delivered.subscriptions.insert(key);
                    } else {
                        delivered.ordinary = true;
                    }
                }
                Ok(())
            }
            Err(failed @ CheckpointError::Storage(_)) => Err(failed),
            Err(other) => panic!("the storage refuses a commit with {other:?}"),
        }
    }
}

impl CheckpointCommitter {
    pub(super) fn manifest(
        &self,
        graph: &super::records::Manifest,
        restoring: bool,
    ) -> Result<(), CheckpointError> {
        self.state.storage.manifest(graph, restoring)
    }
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
            matches!(queue.lifecycle, Lifecycle::Unopened),
            "a committer opens once; a later open makes a new committer"
        );
        let records = self.state.storage.open(program)?;
        queue.lifecycle = Lifecycle::Open;
        Ok(records)
    }

    /// Queue `batch` for `file`'s lane and hand out its handle, without waiting for the storage.
    /// The commit writes each record of `batch`
    /// as its key's latest checkpoint and deletes each record it deletes, all of them durable
    /// together. The caller passes a batch that holds at least one
    /// write and names each key once in its writes, and writes each key to one file.
    /// Refuses every batch once the storage has failed a commit, and once a thread has stopped.
    ///
    /// # Panics
    ///
    /// Where the committer has not opened.
    #[cfg(test)]
    pub(crate) fn write(
        &self,
        file: CheckpointFile,
        batch: Batch,
    ) -> Result<Arc<Written>, CheckpointError> {
        self.write_for(file, batch, None, vec![])
    }
    pub(super) fn take_deliveries(&self) -> Deliveries {
        std::mem::take(&mut *self.state.delivered.lock().unwrap())
    }
    pub(crate) fn write_for(
        &self,
        file: CheckpointFile,
        batch: Batch,

        subscription: Option<usize>,
        edges: Vec<(Arc<super::ReleaseGate>, crate::interpreter::TileGuard)>,
    ) -> Result<Arc<Written>, CheckpointError> {
        check_batch(&batch);
        let mut queue = self.state.queue();
        assert!(
            !matches!(queue.lifecycle, Lifecycle::Unopened),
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
        let partition = self.state.storage.partition(file);
        let written = Arc::new(Written {
            partition,
            edges: Mutex::new(Some(edges)),
            subscription,
            file,
            seq: queue.last,
        });
        let lane = queue.lanes.entry(partition).or_default();
        if lane.batches.is_empty() {
            lane.oldest = Some(Instant::now());
        }
        lane.batches.push((written.clone(), batch));
        queue.begin_work();
        drop(queue);
        self.state.work_available.notify_all();
        Ok(written)
    }

    /// Wait until `written` is durable, committing its lane at once. Answers the committer's
    /// refusal where it refuses the batch, or has refused a write before
    /// ([`failure`](Self::failure)) and the batch is not durable.
    #[cfg(test)]
    pub(crate) fn wait_durable(&self, written: &Written) -> Result<(), CheckpointError> {
        let mut queue = self.state.queue();
        queue.lanes.entry(written.partition).or_default().waiting += 1;
        self.state.work_available.notify_all();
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
                .commit_finished
                .wait(queue)
                .unwrap_or_else(PoisonError::into_inner);
        };
        queue
            .lanes
            .get_mut(&written.partition)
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
        {
            let mut queue = self.state.queue();
            if queue.refusal().is_none() {
                queue.lifecycle = Lifecycle::Closing;
            }
        }
        self.state.work_available.notify_all();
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
    graph: Option<super::records::Manifest>,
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
    fn manifest(
        &self,
        graph: &super::records::Manifest,
        _restoring: bool,
    ) -> Result<(), CheckpointError> {
        let mut state = self.state();
        if state.graph.get_or_insert_with(|| graph.clone()) != graph {
            return Err(CheckpointError::Mismatch(
                "different checkpoint graph".into(),
            ));
        }
        Ok(())
    }

    fn open(&self, program: u64) -> Result<HashMap<CheckpointKey, Vec<u8>>, CheckpointError> {
        let mut state = self.state();
        if state.program.is_some_and(|recorded| recorded != program) {
            return Err(CheckpointError::OtherProgram);
        }
        state.program = Some(program);
        Ok(state.durable.clone())
    }

    fn commit(&self, file: Partition, batches: Vec<Batch>) -> Result<(), CheckpointError> {
        let Partition::Dedicated(file) = file else {
            unreachable!("memory crash tests keep independent logical groups")
        };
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
            for breaker in batch
                .writes
                .iter()
                .filter_map(|(key, _)| key.breaker())
                .chain(batch.ranges.iter().map(|(owner, _)| *owner))
            {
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
    use crate::interpreter::durability::records::{
        CheckpointError, CheckpointFile, CheckpointKey, Partition,
    };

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
            file: Partition,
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
                    .work_available
                    .wait_timeout_while(
                        waiting.state.queue(),
                        std::time::Duration::from_secs(10),
                        |q| q.lanes.values().all(|lane| lane.listeners.is_empty()),
                    )
                    .unwrap();
                assert!(
                    queue.lanes.values().any(|lane| !lane.listeners.is_empty()),
                    "a validated store subscribes to its group checkpoint"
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
        super::Batch::of(vec![(CheckpointKey::State(key), Some(vec![value]))])
    }

    /// Wait until the commit thread has taken the queued batches into a commit.
    fn committing(writer: &CheckpointCommitter) {
        while !writer.state.queue().committing() {
            std::thread::yield_now();
        }
    }

    #[test]
    fn detaching_run_progress_releases_the_callback_before_the_next_run() {
        let writer = CheckpointCommitter::new(Arc::new(MemoryStorage::default()));
        writer.open(7).unwrap();
        use std::sync::mpsc::{RecvTimeoutError, TryRecvError, channel};
        use std::time::Duration;
        let timeout = Duration::from_secs(5);
        let (send, receive) = channel();
        let (release, held) = channel();
        let subscription = writer.subscribe_run(Box::new(move |edge| {
            let retiring = edge == Ok(false);
            send.send(edge).unwrap();
            if retiring {
                held.recv_timeout(timeout)
                    .expect("the test releases the retiring callback");
            }
        }));
        writer.write(FILE, record(0, 1)).unwrap();
        assert_eq!(receive.recv_timeout(timeout).unwrap(), Ok(true));
        assert_eq!(receive.recv_timeout(timeout).unwrap(), Ok(false));
        std::thread::scope(|scope| {
            let (start, started) = channel();
            let (done, detached) = channel();
            scope.spawn(move || {
                start.send(()).unwrap();
                drop(subscription);
                done.send(()).unwrap();
            });
            started.recv_timeout(timeout).unwrap();
            let early = detached.recv_timeout(Duration::from_millis(20));
            release.send(()).unwrap();
            assert_eq!(
                early,
                Err(RecvTimeoutError::Timeout),
                "a run must retain its dispatcher until the final progress callback returns"
            );
            detached.recv_timeout(timeout).unwrap();
        });
        assert!(
            matches!(receive.try_recv(), Err(TryRecvError::Disconnected)),
            "the outgoing dispatcher must release its callback before returning"
        );
        let _next = writer.subscribe_run(Box::new(|_| panic!("the next run starts idle")));
    }

    #[test]
    fn run_progress_covers_a_followup_write_and_the_last_pass() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let writer = Arc::new(CheckpointCommitter::new(Arc::new(MemoryStorage::default())));
        writer.open(7).unwrap();
        let passes = Arc::new(AtomicUsize::new(0));
        let weak = Arc::downgrade(&writer);
        let count = passes.clone();
        writer.after_commit(Box::new(move || {
            match count.fetch_add(1, Ordering::SeqCst) {
                0 => {
                    weak.upgrade().unwrap().write(FILE, record(1, 2)).unwrap();
                    false
                }
                1 => true,
                _ => false,
            }
        }));
        let (send, receive) = std::sync::mpsc::channel();
        let _subscription = writer.subscribe_run(Box::new(move |edge| send.send(edge).unwrap()));
        writer.write(FILE, record(0, 1)).unwrap();
        let next = || {
            receive
                .recv_timeout(std::time::Duration::from_secs(5))
                .unwrap()
        };
        assert_eq!(next(), Ok(true));
        assert_eq!(next(), Ok(false));
        assert_eq!(
            passes.load(Ordering::SeqCst),
            3,
            "a follow-up write and a retry belong to one uninterrupted interval"
        );
        assert!(receive.try_recv().is_err());
    }

    #[test]
    fn a_run_subscribing_during_a_commit_observes_its_completion() {
        let held = Arc::new(Held::default());
        let writer = CheckpointCommitter::new(held.clone());
        let release = LetThrough(held);
        writer.open(7).unwrap();
        writer.write(FILE, record(0, 1)).unwrap();
        committing(&writer);
        let (send, receive) = std::sync::mpsc::channel();
        let _subscription = writer.subscribe_run(Box::new(move |edge| send.send(edge).unwrap()));
        assert_eq!(receive.try_recv().unwrap(), Ok(true));
        drop(release);
        assert_eq!(
            receive
                .recv_timeout(std::time::Duration::from_secs(5))
                .unwrap(),
            Ok(false)
        );
    }

    #[test]
    fn a_write_returns_before_its_commit_and_batches_queued_behind_one_commit_together() {
        let held = Arc::new(Held::default());
        let writer = CheckpointCommitter::new(held.clone());
        let _let_through = LetThrough(held.clone());
        let _ = writer.open(7).expect("empty storage opens");
        let first = writer
            .write(FILE, record(0, 1))
            .expect("the committer takes the write");
        committing(&writer);
        let second = writer
            .write(FILE, record(1, 2))
            .expect("the committer takes the write");
        let third = writer
            .write(FILE, record(0, 3))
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
                (CheckpointKey::State(0), vec![3]),
                (CheckpointKey::State(1), vec![2]),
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
            .write(FILE, record(0, 1))
            .expect("the write is queued");
        writer.wait_until_committed().expect("the batch commits");
        eventually("the passes run until one leaves no work", || {
            passes.load(Ordering::SeqCst) == 3 && !writer.settling()
        });
        assert!(written.durable());
    }

    #[test]
    fn a_late_subscription_retires_the_last_retry() {
        let writer = CheckpointCommitter::in_memory();
        writer.open(7).unwrap();
        let (send, events) = std::sync::mpsc::channel();
        let _subscription =
            writer.subscribe_run(Box::new(move |result| send.send(result).unwrap()));
        let written = writer.write(FILE, record(0, 1)).unwrap();
        {
            let mut queue = writer.state.queue();
            queue.retry_inputs.insert(
                FILE,
                Box::new(|_| panic!("the completed capture cancels its retry")),
            );
            queue.retry_at = Some(Instant::now() + std::time::Duration::from_secs(60));
        }
        writer.flush();
        assert_eq!(events.try_recv(), Ok(Ok(true)));
        assert!(
            events.try_recv().is_err(),
            "the pending retry keeps the run active"
        );
        writer.subscribe(written, Box::new(|result| result.unwrap()));
        assert_eq!(
            events.try_recv(),
            Ok(Ok(false)),
            "canceling the last retry retires the run without another commit"
        );
    }

    #[test]
    fn a_running_pass_owns_the_expired_deadline_while_a_group_can_still_retry() {
        let writer = CheckpointCommitter::in_memory();
        writer.open(7).unwrap();
        let (entered, take) = std::sync::mpsc::channel();
        let resume = Arc::new(std::sync::Barrier::new(2));
        let next = resume.clone();
        let first = std::sync::atomic::AtomicBool::new(true);
        writer.after_commit(Box::new(move || {
            if first.swap(false, std::sync::atomic::Ordering::Relaxed) {
                entered.send(()).unwrap();
                next.wait();
            }
            false
        }));
        writer.schedule_pass();
        take.recv_timeout(std::time::Duration::from_secs(5))
            .unwrap();
        writer.schedule_pass();
        let deadline = writer.state.queue().pass_deadline();
        let (retry, receive) = std::sync::mpsc::channel();
        writer.retry_input(FILE, Box::new(move |result| retry.send(result).unwrap()));
        let delivered = receive.recv_timeout(std::time::Duration::from_secs(5));
        resume.wait();
        assert!(deadline.is_none(), "an active pass owns the retry deadline");
        delivered
            .expect("a deferred input does not wait for the gate pass")
            .unwrap();
    }

    #[test]
    fn numbered_crash_replay_owns_retries_even_without_a_commit() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let writer = CheckpointCommitter::in_memory();
        writer.open(7).unwrap();
        writer.commit_at_steps();
        let n = Arc::new(AtomicUsize::new(0));
        let coordinator = std::thread::current().id();
        writer.after_commit(Box::new({
            let n = n.clone();
            move || {
                assert_eq!(
                    std::thread::current().id(),
                    coordinator,
                    "only the step coordinator advances replay"
                );
                n.fetch_add(1, Ordering::SeqCst) == 0
            }
        }));
        let pending = writer.write(FILE, record(0, 1)).unwrap();
        writer.schedule_pass();
        writer.commit_requested_at_step();
        assert_eq!(n.load(Ordering::SeqCst), 1, "one step advances one pass");
        writer.state.queue().again_at = Some(Instant::now() + std::time::Duration::from_secs(3600));
        let _ = writer.settling();
        assert_eq!(
            n.load(Ordering::SeqCst),
            2,
            "a drained boundary runs a pending retry independently of wall time"
        );
        assert!(
            !pending.durable(),
            "replaying a pass preserves the requested file lag"
        );
        writer.halt_with_at_least(0).unwrap();
    }

    #[test]
    fn halting_cancels_the_pass_a_callback_scheduled() {
        let writer = CheckpointCommitter::in_memory();
        writer.open(7).unwrap();
        writer.after_commit(Box::new(|| true));
        writer.write(FILE, record(0, 1)).unwrap();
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
        writer.write(FILE, record(0, 1)).unwrap();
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
        writer.write(FILE, record(0, 1)).unwrap();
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
            writer.write(FILE, record(0, 1)).unwrap();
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
                writer.write(FILE, record(0, 2)),
                Err(CheckpointError::Stopped)
            ));
        }
    }

    #[test]
    fn a_refused_commit_cancels_the_scheduled_pass_and_leaves_the_batch_pending() {
        struct Refuses;
        impl CheckpointStorage for Refuses {
            fn open(
                &self,
                _: u64,
            ) -> Result<std::collections::HashMap<CheckpointKey, Vec<u8>>, CheckpointError>
            {
                Ok(std::collections::HashMap::new())
            }
            fn commit(&self, _: Partition, _: Vec<super::Batch>) -> Result<(), CheckpointError> {
                Err(CheckpointError::Storage("refused".into()))
            }
        }
        let writer = CheckpointCommitter::held(Arc::new(Refuses));
        writer.open(7).unwrap();
        writer.state.queue().again_at = Some(Instant::now() + std::time::Duration::from_secs(3600));

        let written = writer.write(FILE, record(0, 1)).unwrap();
        writer.flush();
        assert!(matches!(
            writer.failure(),
            Some(CheckpointError::Storage(_))
        ));
        assert!(!writer.settling(), "a refused commit leaves no pass to run");
        assert!(
            !written.durable(),
            "a storage refusal leaves the batch pending"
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

        fn commit(&self, _: Partition, _: Vec<super::Batch>) -> Result<(), CheckpointError> {
            panic!("the storage fails");
        }
    }

    #[test]
    fn a_commit_that_panics_stops_the_committer_and_its_drop_raises_the_panic() {
        let writer = CheckpointCommitter::new(Arc::new(Panics));
        let _ = writer.open(7).expect("the storage opens");
        writer
            .write(FILE, record(0, 1))
            .expect("the write is queued");
        assert!(matches!(
            writer.wait_until_committed(),
            Err(CheckpointError::Stopped)
        ));
        assert!(matches!(
            writer.write(FILE, record(0, 2)),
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
            .write(FILE, record(0, 1))
            .expect("the committer takes the write");
        committer.flush();
        let queued = committer
            .write(FILE, record(0, 2))
            .expect("the committer takes the write");
        assert_eq!(committer.halt_with_at_least(1), Some(1));
        assert!(matches!(
            committer.wait_durable(&queued),
            Err(CheckpointError::Stopped)
        ));
        assert!(!queued.durable());
        assert!(matches!(
            committer.write(FILE, record(0, 3)),
            Err(CheckpointError::Stopped)
        ));
        let records = committer.crashed().open(7).expect("the same program opens");
        assert_eq!(
            records,
            std::collections::HashMap::from([(CheckpointKey::State(0), vec![1])]),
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
                .write(FILE, record(0, value))
                .expect("the committer takes the write");
        }
        drop(writer);
        let records = storage.crashed().open(7).expect("the same program opens");
        assert_eq!(records.get(&CheckpointKey::State(0)), Some(&vec![4]));
    }

    #[test]
    fn a_batch_is_read_back_once_durable_and_lost_before() {
        let committer = CheckpointCommitter::in_memory();
        let records = committer
            .open(7)
            .expect("a committer over empty storage opens");
        assert!(records.is_empty());
        let first = committer
            .write(FILE, record(0, 1))
            .expect("the committer takes the write");
        assert!(!first.durable());
        committer.flush();
        assert!(first.durable());
        let second = committer
            .write(FILE, record(0, 2))
            .expect("the committer takes the write");
        assert!(!second.durable());
        let records = committer.crashed().open(7).expect("the same program opens");
        assert_eq!(
            records,
            std::collections::HashMap::from([(CheckpointKey::State(0), vec![1])]),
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
                (CheckpointKey::State(0), Some(vec![value])),
                (CheckpointKey::State(1), Some(vec![value])),
            ])
        };
        committer
            .write(FILE, batch(1))
            .expect("the committer takes the write");
        committer
            .write(FILE, batch(2))
            .expect("the committer takes the write");
        committer.flush_first(1);
        assert_eq!(committer.uncommitted(), 1);
        let records = committer.crashed().open(7).expect("the same program opens");
        assert_eq!(
            records,
            std::collections::HashMap::from([
                (CheckpointKey::State(0), vec![1]),
                (CheckpointKey::State(1), vec![1]),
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
            .write(FILE, record(0, 1))
            .expect("the committer takes the write");
        committer
            .wait_durable(&written)
            .expect("the wait lets the commit through");
        assert!(written.durable());
        committer
            .write(FILE, record(0, 2))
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
            .write(FILE, record(0, 1))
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
            file: Partition,
            batches: Vec<super::Batch>,
        ) -> Result<(), CheckpointError> {
            if file == Partition::Dedicated(self.slow) {
                self.entered.send(()).unwrap();
                self.held.commit(file, batches)
            } else {
                self.held.storage.commit(file, batches)
            }
        }
    }

    /// A file whose commit is in flight holds back only its own batches: a batch of another file
    /// written after it becomes durable while the slow commit waits.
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

        let slow_batch = writer
            .write(slow, record(1, 1))
            .expect("the committer takes the write");
        waiting
            .recv_timeout(std::time::Duration::from_secs(10))
            .expect("the slow commit starts");

        let fast_batch = writer
            .write(CheckpointFile::Group(2), record(2, 2))
            .expect("the committer takes the write");
        let (send, recv) = std::sync::mpsc::channel();
        writer.subscribe(
            fast_batch.clone(),
            Box::new(move |result| send.send(result).unwrap()),
        );
        recv.recv_timeout(std::time::Duration::from_secs(10))
            .expect("an unrelated file does not delay a checkpoint notification")
            .unwrap();
        eventually(
            "the fast file commits while the slow commit is blocked",
            || fast_batch.durable(),
        );
        assert!(fast_batch.durable());
        assert!(!slow_batch.durable(), "the slow file's commit still waits");
        storage.held.let_through();
        writer
            .wait_durable(&slow_batch)
            .expect("the slow file commits once let through");
        assert!(slow_batch.durable());
    }

    #[test]
    fn a_direct_commit_preserves_a_deferred_groups_retry() {
        let held = Arc::new(Held::default());
        let writer = Arc::new(CheckpointCommitter::new(held.clone()));
        let _release = LetThrough(held.clone());
        writer.open(7).unwrap();
        let weak = Arc::downgrade(&writer);
        let (send, receive) = std::sync::mpsc::channel();
        writer.after_commit(Box::new(move || {
            let ready = weak.upgrade().unwrap().take_deliveries();
            send.send((ready.ordinary, ready.subscriptions.contains(&3)))
                .unwrap();
            false
        }));
        writer
            .write_for(FILE, record(0, 1), Some(3), vec![])
            .unwrap();
        committing(&writer);
        // Force the direct commit to win the race with the timer.
        writer.state.queue().again_at = Some(Instant::now() + std::time::Duration::from_secs(3600));
        writer.schedule_retry(CheckpointFile::Group(1), Box::new(|_| {}));
        held.let_through();
        assert_eq!(
            receive
                .recv_timeout(std::time::Duration::from_secs(10))
                .unwrap(),
            (true, true),
            "the direct delivery must also visit the deferred group before the queue goes idle"
        );
    }

    #[test]
    fn a_deferred_subscription_receives_another_files_failure() {
        let c = CheckpointCommitter::in_memory();
        c.open(7).unwrap();
        let (send, recv) = std::sync::mpsc::channel();
        c.schedule_retry(
            CheckpointFile::Group(1),
            Box::new(move |failure| send.send(failure).unwrap()),
        );
        c.fail_commits();
        c.write(CheckpointFile::Group(2), record(2, 2)).unwrap();
        assert!(
            c.wait_until_committed().is_err(),
            "the other file really fails"
        );
        assert!(
            matches!(
                recv.recv_timeout(std::time::Duration::from_secs(10)),
                Ok(Err(CheckpointError::Storage(_)))
            ),
            "the deferred group fails without another copy or commit"
        );
    }
    #[test]
    fn waiting_with_nothing_written_returns_at_once() {
        let writer = CheckpointCommitter::new(Arc::new(MemoryStorage::default()));
        writer.wait_until_committed().expect("nothing waits");
    }
}
