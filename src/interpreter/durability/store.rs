//! The storage a run's checkpoints are written to, behind a trait that no breaker sees.

use std::collections::HashMap;

/// A batch's log sequence number (LSN): its place in the order a store makes batches durable. A batch is durable once the
/// store's [`durable_through`](CheckpointStore::durable_through) has reached its LSN, and every
/// batch with an earlier LSN is durable with it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Lsn(pub(super) u64);

/// Which open of the storage a store's batches come from. A store refuses its batches once another
/// store's open of the same storage has replaced its fence, so a process that another one has
/// replaced writes nothing.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Fence(pub(super) u64);

/// What a checkpoint record is of: a breaker, by its position in the durable run's walk of the
/// graph (`crate::interpreter::durability`), or a sink, by its root's index among the run's roots.
#[derive(Debug, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Clone))]
pub(crate) enum CheckpointKey {
    /// A breaker's base record: its whole state.
    Breaker(usize),
    /// A sink's record, by the index of the root it pulls among the run's roots.
    Sink(usize),
    /// The delta at position `at` of the chain on the base of `breaker`. The record names the
    /// generation of the base it follows. The batch that writes the breaker's next base removes
    /// it ([`CheckpointKey::superseded_chain`]).
    Delta { breaker: usize, at: u64 },
}

impl CheckpointKey {
    /// The breaker whose delta records a batch that writes this key removes: the breaker of a
    /// base. A base holds the breaker's whole state, so recovery reads no delta written before it.
    pub(super) fn superseded_chain(&self) -> Option<usize> {
        match self {
            Self::Breaker(breaker) => Some(*breaker),
            Self::Sink(_) | Self::Delta { .. } => None,
        }
    }
}

/// Records that become durable together, each the latest checkpoint of its key.
pub(crate) type Batch = Vec<(CheckpointKey, Vec<u8>)>;

/// Why a store refuses an open or a batch.
#[derive(Clone, Debug)]
pub(crate) enum StoreError {
    /// A later open has fenced the writer out.
    Fenced,
    /// The store holds the checkpoints of another program text.
    OtherProgram,
    /// The store's writer has stopped: its log panicked in a commit
    /// ([`WriterThread`](super::WriterThread)).
    Stopped,
    /// The storage beneath the log failed, as the message says. The writer commits nothing after
    /// it.
    Storage(std::sync::Arc<str>),
}

impl std::fmt::Display for StoreError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Fenced => write!(
                f,
                "a later open of the checkpoint store fenced this run out"
            ),
            Self::OtherProgram => {
                write!(
                    f,
                    "the checkpoint store holds the checkpoints of another program"
                )
            }
            Self::Stopped => write!(f, "the checkpoint store's writer stopped"),
            Self::Storage(message) => write!(f, "the checkpoint storage failed: {message}"),
        }
    }
}

/// Check that `batch` holds a record and names each key once, as
/// [`CheckpointStore::write`] requires.
pub(super) fn check_batch(batch: &Batch) {
    assert!(!batch.is_empty(), "a batch holds a record");
    assert!(
        batch
            .iter()
            .enumerate()
            .all(|(at, (key, _))| batch[..at].iter().all(|(earlier, _)| earlier != key)),
        "a batch holds one record per key"
    );
}

/// Where a run's checkpoints are written, as batches of records that become durable whole: a crash
/// keeps every record of a batch or none of them. A write returns before its batch is durable, and
/// the run reads [`durable_through`](Self::durable_through) to learn which batches are. An
/// implementation keeps, per key, only the latest durable record. A batch that writes a breaker's
/// base removes every delta record of that breaker written before it, atomically with the base
/// ([`CheckpointKey::superseded_chain`]), so a store holds at most one chain per breaker.
///
/// A store opens once, and a process that opens the storage again makes a new store over it, so
/// every batch a store takes carries the one fence its open answered. An open by another store of
/// the same storage replaces that fence. From then on the store refuses every batch, at the write
/// or at the commit that would have made it durable, and a batch refused at its commit never
/// becomes durable. No batch of the store becomes durable after a refused one, so
/// `durable_through` never reaches a batch that is not durable.
pub(crate) trait CheckpointStore: Send + Sync {
    /// Take the store for one process running `program`, a digest of the program's text. Answers
    /// the fence every write of this process carries, and the latest durable record of each key.
    /// The first open of the storage records `program`, and every later open refuses another.
    ///
    /// # Panics
    ///
    /// Where an earlier open of this store succeeded.
    fn open(&self, program: u64) -> Result<(Fence, HashMap<CheckpointKey, Vec<u8>>), StoreError>;

    /// Write each record of `batch` as its key's latest checkpoint, all of them durable together.
    /// Answers the LSN that makes the batch durable. The caller passes a batch that holds at
    /// least one record and names each key once.
    fn write(&self, fence: Fence, batch: Batch) -> Result<Lsn, StoreError>;

    /// The LSN through which every batch is durable, `None` before the first is.
    fn durable_through(&self) -> Option<Lsn>;
}

/// Make `batch` durable in `durable`, as a store does ([`CheckpointStore`]): remove the delta
/// records each base of the batch supersedes, then write each record as its key's latest.
#[cfg(test)]
pub(super) fn make_durable(durable: &mut HashMap<CheckpointKey, Vec<u8>>, batch: Batch) {
    for breaker in batch.iter().filter_map(|(key, _)| key.superseded_chain()) {
        durable.retain(
            |key, _| !matches!(key, CheckpointKey::Delta { breaker: of, .. } if *of == breaker),
        );
    }
    durable.extend(batch);
}

/// A store in memory whose batches become durable when a test says so
/// ([`flush`](Self::flush)), and whose crash keeps only the durable ones
/// ([`crashed`](Self::crashed)). Another process's store over the same storage is
/// [`another_process`](Self::another_process).
#[cfg(test)]
#[derive(Default)]
pub(crate) struct MemoryStore {
    // shared-state-ok: the storage every store over it opens, writes and reads.
    storage: std::sync::Arc<std::sync::Mutex<MemoryStorage>>,
    // shared-state-ok: this store's own open, LSNs and batches not yet durable.
    own: std::sync::Mutex<MemoryOwn>,
}

/// What the storage keeps across stores: the program, the latest fence and the durable records.
#[cfg(test)]
#[derive(Default, Clone)]
struct MemoryStorage {
    program: Option<u64>,
    fence: u64,
    durable: HashMap<CheckpointKey, Vec<u8>>,
}

/// What one store keeps of its own.
#[cfg(test)]
#[derive(Default)]
struct MemoryOwn {
    /// The fence this store's open answered, `None` before it opens. A store opens once.
    fence: Option<u64>,
    next: u64,
    /// The batches not yet durable, in LSN order.
    pending: Vec<(Lsn, Batch)>,
    durable_through: Option<Lsn>,
    /// The bytes of every record written, durable or not.
    written: usize,
}

#[cfg(test)]
impl MemoryStore {
    fn storage(&self) -> std::sync::MutexGuard<'_, MemoryStorage> {
        self.storage
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    fn own(&self) -> std::sync::MutexGuard<'_, MemoryOwn> {
        self.own
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// Make every batch so far durable.
    pub(crate) fn flush(&self) {
        self.flush_first(usize::MAX);
    }

    /// Make durable the first `count` batches that are not durable yet, in LSN order, as a store
    /// that stops partway through making them durable does. A batch under a fence a later open
    /// replaced is refused and dropped instead.
    pub(crate) fn flush_first(&self, count: usize) {
        let mut own = self.own();
        let mut storage = self.storage();
        let count = count.min(own.pending.len());
        let pending: Vec<_> = own.pending.drain(..count).collect();
        if own.fence != Some(storage.fence) {
            return;
        }
        if let Some((last, _)) = pending.last() {
            own.durable_through = Some(*last);
        }
        for (_, batch) in pending {
            make_durable(&mut storage.durable, batch);
        }
    }

    /// How many bytes the records written so far hold.
    pub(crate) fn written(&self) -> usize {
        self.own().written
    }

    /// How many batches are not durable yet.
    pub(crate) fn pending(&self) -> usize {
        self.own().pending.len()
    }

    /// The store a crash leaves: a new store over a copy of the storage, which holds the durable
    /// batches, the program and the fence, without the batches not yet durable.
    pub(crate) fn crashed(&self) -> MemoryStore {
        MemoryStore {
            storage: std::sync::Arc::new(std::sync::Mutex::new(self.storage().clone())),
            own: std::sync::Mutex::default(),
        }
    }

    /// A store of another process over the same storage, while this one still runs.
    pub(crate) fn another_process(&self) -> MemoryStore {
        MemoryStore {
            storage: self.storage.clone(),
            own: std::sync::Mutex::default(),
        }
    }
}

#[cfg(test)]
impl CheckpointStore for MemoryStore {
    fn open(&self, program: u64) -> Result<(Fence, HashMap<CheckpointKey, Vec<u8>>), StoreError> {
        let mut own = self.own();
        assert!(
            own.fence.is_none(),
            "a store opens once; a later open makes a new store"
        );
        let mut storage = self.storage();
        if storage.program.is_some_and(|recorded| recorded != program) {
            return Err(StoreError::OtherProgram);
        }
        storage.program = Some(program);
        storage.fence += 1;
        own.fence = Some(storage.fence);
        Ok((Fence(storage.fence), storage.durable.clone()))
    }

    fn write(&self, fence: Fence, batch: Batch) -> Result<Lsn, StoreError> {
        check_batch(&batch);
        let mut own = self.own();
        if fence.0 != self.storage().fence || own.fence != Some(fence.0) {
            return Err(StoreError::Fenced);
        }
        own.next += 1;
        own.written += batch.iter().map(|(_, record)| record.len()).sum::<usize>();
        let lsn = Lsn(own.next);
        own.pending.push((lsn, batch));
        Ok(lsn)
    }

    fn durable_through(&self) -> Option<Lsn> {
        self.own().durable_through
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_batch_is_read_back_once_durable_and_lost_before() {
        let store = MemoryStore::default();
        let (fence, records) = store.open(7).expect("an empty store opens");
        assert!(records.is_empty());
        let first = store
            .write(fence, vec![(CheckpointKey::Breaker(0), vec![1])])
            .expect("the open's fence writes");
        assert!(store.durable_through().is_none());
        store.flush();
        assert!(store.durable_through() == Some(first));
        let second = store
            .write(fence, vec![(CheckpointKey::Breaker(0), vec![2])])
            .expect("the open's fence writes");
        assert!(second > first);
        let (_, records) = store.crashed().open(7).expect("the same program opens");
        assert_eq!(
            records,
            HashMap::from([(CheckpointKey::Breaker(0), vec![1])]),
            "a crash keeps the latest durable record"
        );
    }

    #[test]
    fn a_crash_keeps_a_batch_whole_or_not_at_all() {
        let store = MemoryStore::default();
        let (fence, _) = store.open(7).expect("an empty store opens");
        let batch = |value| {
            vec![
                (CheckpointKey::Breaker(0), vec![value]),
                (CheckpointKey::Sink(0), vec![value]),
            ]
        };
        store
            .write(fence, batch(1))
            .expect("the open's fence writes");
        store
            .write(fence, batch(2))
            .expect("the open's fence writes");
        store.flush_first(1);
        let (_, records) = store.crashed().open(7).expect("the same program opens");
        assert_eq!(
            records,
            HashMap::from([
                (CheckpointKey::Breaker(0), vec![1]),
                (CheckpointKey::Sink(0), vec![1]),
            ]),
            "a crash keeps each record of the durable batch and none of the later one"
        );
    }

    #[test]
    fn a_later_open_fences_the_earlier_writer_out() {
        let store = MemoryStore::default();
        let (earlier, _) = store.open(7).expect("an empty store opens");
        store
            .another_process()
            .open(7)
            .expect("the same program opens again");
        assert!(matches!(
            store.write(earlier, vec![(CheckpointKey::Sink(0), vec![])]),
            Err(StoreError::Fenced)
        ));
    }

    #[test]
    fn a_store_refuses_another_program() {
        let store = MemoryStore::default();
        store.open(7).expect("an empty store opens");
        assert!(matches!(
            store.another_process().open(8),
            Err(StoreError::OtherProgram)
        ));
    }

    #[test]
    #[should_panic(expected = "a store opens once")]
    fn a_store_refuses_a_second_open() {
        let store = MemoryStore::default();
        store.open(7).expect("an empty store opens");
        let _ = store.open(7);
    }

    #[test]
    fn a_batch_written_before_another_process_opens_is_refused_at_its_commit() {
        let store = MemoryStore::default();
        let (fence, _) = store.open(7).expect("an empty store opens");
        store
            .write(fence, vec![(CheckpointKey::Breaker(0), vec![1])])
            .expect("the open's fence writes");
        let other = store.another_process();
        other.open(7).expect("the same program opens again");
        store.flush();
        assert!(
            store.durable_through().is_none(),
            "the refused batch is never durable"
        );
        assert!(matches!(
            store.write(fence, vec![(CheckpointKey::Breaker(0), vec![2])]),
            Err(StoreError::Fenced)
        ));
        let (_, records) = store.crashed().open(7).expect("the same program opens");
        assert!(records.is_empty(), "the refused batch left no record");
    }
}
