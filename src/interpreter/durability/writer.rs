//! The writer thread: the one thread that writes a durable run's checkpoint batches to storage and
//! makes them durable, several batches to one commit (`docs/durability.md`, "The implementation").
//!
//! [`WriterThread`] is a [`CheckpointStore`] over a [`Log`]. Its `write` queues the batch, hands
//! out its LSN, and returns, so no step of a run waits for the log. The thread takes every
//! batch queued since its last commit and commits them to the log in one commit, under the fence
//! its open answered. Then it advances [`durable_through`](CheckpointStore::durable_through) to the
//! last of them. A run reads that at its step and passes on what the durable records cover, as it
//! does over any store. LSNs are a `WriterThread`'s own: a new one over the same log starts
//! again at the first.

use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread::JoinHandle;

use super::store::{Batch, CheckpointKey, CheckpointStore, Fence, Lsn, StoreError, check_batch};

/// Storage that makes batches durable in the order committed: a crash keeps a prefix of the
/// batches committed, each batch whole or not at all. Of each key it keeps the latest durable
/// record, and a batch that writes a breaker's base removes the breaker's earlier delta records,
/// as [`CheckpointStore`] requires.
pub(crate) trait Log: Send + Sync {
    /// Take the log for one process running `program`, as [`CheckpointStore::open`] does.
    /// Answers [`StoreError::Storage`] where the storage fails.
    fn open(&self, program: u64) -> Result<(Fence, HashMap<CheckpointKey, Vec<u8>>), StoreError>;

    /// Write `batches`, in order, and return once every one of them is durable. Refuses the
    /// batches of a fence an open has replaced ([`StoreError::Fenced`]), and answers
    /// [`StoreError::Storage`] where the storage fails.
    fn commit(&self, fence: Fence, batches: Vec<Batch>) -> Result<(), StoreError>;
}

/// A [`CheckpointStore`] that writes through a thread of its own (the module doc).
pub(crate) struct WriterThread {
    shared: Arc<Shared>,
    thread: Option<JoinHandle<()>>,
}

struct Shared {
    log: Arc<dyn Log>,
    // shared-state-ok: the writer's queue, which every write and the writer thread reach; no
    // operator reads it.
    queue: Mutex<Queue>,
    /// Signalled when a batch is queued or the store closes.
    queued: Condvar,
    /// Signalled when the thread has committed a group, been refused, or stopped.
    committed: Condvar,
    /// The last LSN the log has made durable, `0` before the first.
    durable: AtomicU64,
}

struct Queue {
    /// The batches queued and not committed yet, in LSN order.
    batches: Vec<(Lsn, Batch)>,
    /// The last LSN handed out.
    last: u64,
    /// Whether the thread is committing a group it has taken from `batches`.
    committing: bool,
    /// Whether the store is dropping: the thread stops once the queue is empty.
    closed: bool,
    /// The fence the store's one open answered, which every write carries. `None` before it.
    fence: Option<Fence>,
    /// Whether the log refused a commit under the fence: another store's open of the log replaced
    /// it. Every write after it is refused, and the thread drops the queued batches.
    fenced: bool,
    /// Whether the thread has stopped: a commit panicked. Every write and wait after it is
    /// refused with [`StoreError::Stopped`].
    stopped: bool,
    /// The storage failure a commit answered ([`StoreError::Storage`]). The thread commits nothing
    /// after it, and every write and wait after it is refused with it.
    failed: Option<StoreError>,
}

impl Queue {
    /// Why a write is refused, where it is.
    fn refusal(&self) -> Option<StoreError> {
        if self.stopped {
            return Some(StoreError::Stopped);
        }
        if let Some(failed) = &self.failed {
            return Some(failed.clone());
        }
        self.fenced.then_some(StoreError::Fenced)
    }
}

impl WriterThread {
    /// A store that writes through `log` on a thread it starts.
    pub(crate) fn new(log: Arc<dyn Log>) -> Self {
        let shared = Arc::new(Shared {
            log,
            queue: Mutex::new(Queue {
                batches: Vec::new(),
                last: 0,
                committing: false,
                closed: false,
                fence: None,
                fenced: false,
                stopped: false,
                failed: None,
            }),
            queued: Condvar::new(),
            committed: Condvar::new(),
            durable: AtomicU64::new(0),
        });
        let thread = std::thread::Builder::new()
            .name("checkpoint-writer".to_owned())
            .spawn({
                let shared = shared.clone();
                move || shared.run()
            })
            .expect("the checkpoint writer thread starts");
        Self {
            shared,
            thread: Some(thread),
        }
    }

    /// Wait until the log has committed or refused every batch written so far. Answers
    /// [`StoreError::Stopped`] where the thread has stopped.
    #[cfg(test)]
    pub(crate) fn wait_until_committed(&self) -> Result<(), StoreError> {
        let mut queue = self.shared.queue();
        while !queue.stopped
            && queue.failed.is_none()
            && (!queue.batches.is_empty() || queue.committing)
        {
            queue = self
                .shared
                .committed
                .wait(queue)
                .unwrap_or_else(PoisonError::into_inner);
        }
        if queue.stopped {
            return Err(StoreError::Stopped);
        }
        queue.failed.clone().map_or(Ok(()), Err)
    }

    /// How many batches are written and not committed yet.
    #[cfg(test)]
    pub(crate) fn uncommitted(&self) -> usize {
        let queue = self.shared.queue();
        let durable = self.shared.durable.load(Ordering::SeqCst);
        usize::try_from(queue.last - durable).expect("a count of batches fits a usize")
    }
}

/// What the writer thread leaves if a commit unwinds: the store stopped, so that no write or
/// wait expects the thread again.
struct StopOnUnwind<'a>(&'a Shared);

impl Drop for StopOnUnwind<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            let mut queue = self.0.queue();
            queue.stopped = true;
            queue.committing = false;
            queue.batches.clear();
            drop(queue);
            self.0.committed.notify_all();
        }
    }
}

impl Shared {
    fn queue(&self) -> MutexGuard<'_, Queue> {
        self.queue.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The writer thread: commit every batch queued, one group per wait, until the store closes
    /// with nothing queued.
    fn run(&self) {
        let _stop = StopOnUnwind(self);
        loop {
            let group = {
                let mut queue = self.queue();
                while queue.batches.is_empty() && !queue.closed {
                    queue = self
                        .queued
                        .wait(queue)
                        .unwrap_or_else(PoisonError::into_inner);
                }
                if queue.batches.is_empty() {
                    return;
                }
                queue.committing = true;
                let fence = queue
                    .fence
                    .expect("a store takes writes only after its open");
                (fence, std::mem::take(&mut queue.batches))
            };
            let committed = self.commit(group.0, group.1);
            let mut queue = self.queue();
            queue.committing = false;
            let stop = match committed {
                Ok(true) => false,
                Ok(false) => {
                    queue.fenced = true;
                    queue.batches.clear();
                    false
                }
                Err(failed) => {
                    queue.failed = Some(failed);
                    queue.batches.clear();
                    true
                }
            };
            drop(queue);
            self.committed.notify_all();
            if stop {
                return;
            }
        }
    }

    /// Commit `group` to the log in one commit under `fence`, and advance `durable` past its last
    /// LSN. Answers whether the log committed it, `false` where the log refused the fence, or
    /// the storage failure after which the thread commits nothing more.
    ///
    /// # Panics
    ///
    /// Where the log refuses a commit for a reason other than a fence or a storage failure.
    fn commit(&self, fence: Fence, group: Vec<(Lsn, Batch)>) -> Result<bool, StoreError> {
        let (lsns, batches): (Vec<Lsn>, Vec<Batch>) = group.into_iter().unzip();
        let (Some(first), Some(last)) = (lsns.first(), lsns.last()) else {
            unreachable!("the thread commits a group only where a batch is queued")
        };
        debug_assert!(
            first.0 > self.durable.load(Ordering::SeqCst),
            "a group's LSNs lie past the durable one"
        );
        debug_assert!(
            lsns.windows(2).all(|pair| pair[1].0 == pair[0].0 + 1),
            "a group's LSNs are consecutive"
        );
        match self.log.commit(fence, batches) {
            Ok(()) => {
                self.durable.store(last.0, Ordering::SeqCst);
                Ok(true)
            }
            Err(StoreError::Fenced) => Ok(false),
            Err(failed @ StoreError::Storage(_)) => Err(failed),
            Err(other) => panic!("the log refuses a commit with {other:?}"),
        }
    }
}

impl CheckpointStore for WriterThread {
    /// Open the log, and record the fence every write of this store carries.
    fn open(&self, program: u64) -> Result<(Fence, HashMap<CheckpointKey, Vec<u8>>), StoreError> {
        let mut queue = self.shared.queue();
        assert!(
            queue.fence.is_none(),
            "a writer thread opens once; a later open makes a new writer thread"
        );
        let (fence, records) = self.shared.log.open(program)?;
        queue.fence = Some(fence);
        Ok((fence, records))
    }

    /// Queue `batch` for the thread and hand out its LSN, without waiting for the log. Refuses
    /// every batch once the log has refused the store's fence, and once the thread has stopped.
    ///
    /// # Panics
    ///
    /// Where `fence` is not the one the store's open answered.
    fn write(&self, fence: Fence, batch: Batch) -> Result<Lsn, StoreError> {
        check_batch(&batch);
        let mut queue = self.shared.queue();
        assert!(
            queue.fence == Some(fence),
            "a write carries the fence its store's open answered"
        );
        if let Some(refusal) = queue.refusal() {
            return Err(refusal);
        }
        queue.last += 1;
        let lsn = Lsn(queue.last);
        queue.batches.push((lsn, batch));
        drop(queue);
        self.shared.queued.notify_one();
        Ok(lsn)
    }

    fn durable_through(&self) -> Option<Lsn> {
        match self.shared.durable.load(Ordering::SeqCst) {
            0 => None,
            durable => Some(Lsn(durable)),
        }
    }
}

impl Drop for WriterThread {
    /// Commit what is queued, then stop the thread, and raise a panic the thread ended with.
    fn drop(&mut self) {
        self.shared.queue().closed = true;
        self.shared.queued.notify_all();
        if let Some(thread) = self.thread.take()
            && let Err(panic) = thread.join()
            && !std::thread::panicking()
        {
            std::panic::resume_unwind(panic);
        }
    }
}

/// A log in memory that keeps every commit, for a test of a run through the writer thread
/// ([`crashed`](Self::crashed)).
#[cfg(test)]
#[derive(Default)]
pub(crate) struct MemoryLog {
    // shared-state-ok: the log's own records, which the writer thread and a test reach.
    state: Mutex<MemoryLogState>,
}

#[cfg(test)]
#[derive(Default, Clone)]
struct MemoryLogState {
    program: Option<u64>,
    fence: u64,
    durable: HashMap<CheckpointKey, Vec<u8>>,
    /// How many commits the log has taken, and how many batches.
    commits: usize,
    batches: usize,
}

#[cfg(test)]
impl MemoryLog {
    fn state(&self) -> MutexGuard<'_, MemoryLogState> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The log a crash leaves now: every record committed so far, and nothing written later.
    pub(crate) fn crashed(&self) -> MemoryLog {
        MemoryLog {
            state: Mutex::new(self.state().clone()),
        }
    }

    /// How many commits the log has taken, and how many batches they held.
    pub(crate) fn commits(&self) -> (usize, usize) {
        let state = self.state();
        (state.commits, state.batches)
    }
}

#[cfg(test)]
impl Log for MemoryLog {
    fn open(&self, program: u64) -> Result<(Fence, HashMap<CheckpointKey, Vec<u8>>), StoreError> {
        let mut state = self.state();
        if state.program.is_some_and(|recorded| recorded != program) {
            return Err(StoreError::OtherProgram);
        }
        state.program = Some(program);
        state.fence += 1;
        Ok((Fence(state.fence), state.durable.clone()))
    }

    fn commit(&self, fence: Fence, batches: Vec<Batch>) -> Result<(), StoreError> {
        let mut state = self.state();
        if fence.0 != state.fence {
            return Err(StoreError::Fenced);
        }
        state.commits += 1;
        state.batches += batches.len();
        for batch in batches {
            super::store::make_durable(&mut state.durable, batch);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::{Log, MemoryLog, WriterThread};
    use crate::interpreter::durability::store::{
        CheckpointKey, CheckpointStore, Fence, StoreError,
    };

    /// A log whose commits wait until the test lets them through, so batches queue behind a
    /// commit in flight.
    #[derive(Default)]
    struct Held {
        log: MemoryLog,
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

    impl Log for Held {
        fn open(
            &self,
            program: u64,
        ) -> Result<(Fence, std::collections::HashMap<CheckpointKey, Vec<u8>>), StoreError>
        {
            self.log.open(program)
        }

        fn commit(&self, fence: Fence, batches: Vec<super::Batch>) -> Result<(), StoreError> {
            let mut open = self.open.lock().expect("no test panics");
            while !*open {
                open = self.opened.wait(open).expect("no test panics");
            }
            drop(open);
            self.log.commit(fence, batches)
        }
    }

    /// Lets a held log's commits through when dropped, so a test that fails while the writer
    /// thread waits in a commit fails rather than hangs in the writer's drop.
    struct LetThrough(Arc<Held>);

    impl Drop for LetThrough {
        fn drop(&mut self) {
            self.0.let_through();
        }
    }

    fn record(key: usize, value: u8) -> super::Batch {
        vec![(CheckpointKey::Breaker(key), vec![value])]
    }

    /// Wait until the writer thread has taken the queued batches into a commit.
    fn committing(writer: &WriterThread) {
        while !writer.shared.queue().committing {
            std::thread::yield_now();
        }
    }

    #[test]
    fn a_write_returns_before_its_commit_and_batches_queued_behind_one_commit_together() {
        let held = Arc::new(Held::default());
        let writer = WriterThread::new(held.clone());
        let _let_through = LetThrough(held.clone());
        let (fence, _) = writer.open(7).expect("an empty log opens");
        let first = writer.write(fence, record(0, 1)).expect("the fence writes");
        committing(&writer);
        let second = writer.write(fence, record(1, 2)).expect("the fence writes");
        let third = writer.write(fence, record(0, 3)).expect("the fence writes");
        assert!(first < second && second < third, "LSNs rise in write order");
        assert!(writer.durable_through().is_none(), "nothing is durable yet");
        held.let_through();
        writer.wait_until_committed().expect("the log commits");
        assert!(writer.durable_through() == Some(third));
        assert_eq!(
            held.log.commits(),
            (2, 3),
            "the batches queued behind the first commit commit together"
        );
        let (_, records) = held.log.crashed().open(7).expect("the same program opens");
        assert_eq!(
            records,
            std::collections::HashMap::from([
                (CheckpointKey::Breaker(0), vec![3]),
                (CheckpointKey::Breaker(1), vec![2]),
            ]),
            "each key keeps its latest record"
        );
    }

    #[test]
    fn a_commit_refused_as_fenced_refuses_every_later_write() {
        let log = Arc::new(MemoryLog::default());
        let writer = WriterThread::new(log.clone());
        let (earlier, _) = writer.open(7).expect("an empty log opens");
        log.open(7).expect("another process opens the log");
        writer
            .write(earlier, record(0, 1))
            .expect("the write is queued");
        writer
            .wait_until_committed()
            .expect("a refused batch is dropped");
        assert!(writer.durable_through().is_none());
        assert!(matches!(
            writer.write(earlier, record(0, 2)),
            Err(StoreError::Fenced)
        ));
    }

    #[test]
    fn a_later_writer_writes_after_an_earlier_writers_fence_is_refused() {
        let held = Arc::new(Held::default());
        let _let_through = LetThrough(held.clone());
        let earlier_writer = WriterThread::new(held.clone());
        let (earlier, _) = earlier_writer.open(7).expect("an empty log opens");
        earlier_writer
            .write(earlier, record(0, 1))
            .expect("the write is queued");
        let later_writer = WriterThread::new(held.clone());
        let (later, _) = later_writer.open(7).expect("the same program opens again");
        let first = later_writer
            .write(later, record(1, 2))
            .expect("the later fence writes");
        held.let_through();
        earlier_writer
            .wait_until_committed()
            .expect("the log refuses the earlier fence's batch");
        later_writer
            .wait_until_committed()
            .expect("the later fence's batch commits");
        assert!(
            earlier_writer.durable_through().is_none(),
            "the earlier writer's refused batch is never durable"
        );
        assert!(
            matches!(
                earlier_writer.write(earlier, record(0, 9)),
                Err(StoreError::Fenced)
            ),
            "the earlier writer refuses every write after its fence's refusal"
        );
        assert!(later_writer.durable_through() == Some(first));
        let (_, records) = held.log.crashed().open(7).expect("the same program opens");
        assert_eq!(
            records,
            std::collections::HashMap::from([(CheckpointKey::Breaker(1), vec![2])]),
            "the earlier fence's batch never became durable"
        );
    }

    #[test]
    #[should_panic(expected = "a writer thread opens once")]
    fn a_writer_thread_refuses_a_second_open() {
        let writer = WriterThread::new(Arc::new(MemoryLog::default()));
        writer.open(7).expect("an empty log opens");
        let _ = writer.open(7);
    }

    /// A log whose commits panic.
    struct Panics;

    impl Log for Panics {
        fn open(
            &self,
            _: u64,
        ) -> Result<(Fence, std::collections::HashMap<CheckpointKey, Vec<u8>>), StoreError>
        {
            Ok((Fence(1), std::collections::HashMap::new()))
        }

        fn commit(&self, _: Fence, _: Vec<super::Batch>) -> Result<(), StoreError> {
            panic!("the log fails");
        }
    }

    #[test]
    fn a_commit_that_panics_stops_the_store_and_its_drop_raises_the_panic() {
        let writer = WriterThread::new(Arc::new(Panics));
        let (fence, _) = writer.open(7).expect("the log opens");
        writer
            .write(fence, record(0, 1))
            .expect("the write is queued");
        assert!(matches!(
            writer.wait_until_committed(),
            Err(StoreError::Stopped)
        ));
        assert!(matches!(
            writer.write(fence, record(0, 2)),
            Err(StoreError::Stopped)
        ));
        let dropped = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| drop(writer)));
        assert!(dropped.is_err(), "the drop raises the thread's panic");
    }

    #[test]
    fn dropping_the_store_commits_what_is_queued() {
        let log = Arc::new(MemoryLog::default());
        let writer = WriterThread::new(log.clone());
        let (fence, _) = writer.open(7).expect("an empty log opens");
        for value in 0..5 {
            writer
                .write(fence, record(0, value))
                .expect("the fence writes");
        }
        drop(writer);
        let (_, records) = log.crashed().open(7).expect("the same program opens");
        assert_eq!(records.get(&CheckpointKey::Breaker(0)), Some(&vec![4]));
    }

    #[test]
    fn waiting_with_nothing_written_returns_at_once() {
        let writer = WriterThread::new(Arc::new(MemoryLog::default()));
        writer.wait_until_committed().expect("nothing waits");
    }
}
