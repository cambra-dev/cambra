//! A [`Log`] in a redb database file: the checkpoint log a [`WriterThread`](super::WriterThread)
//! writes to disk (`docs/durability.md`, "The implementation").
//!
//! The file holds two tables:
//!
//! - `records` maps an encoded [`CheckpointKey`] to the key's latest durable record ([`encode`]).
//!   The delta records of one breaker are one contiguous range of keys, which the commit of the
//!   breaker's next base deletes ([`CheckpointKey::superseded_chain`]). The table holds at most a
//!   base and one chain per breaker, and a record per root.
//! - `meta` maps `"program"` to the digest of the program the first open recorded, and `"fence"`
//!   to the latest fence an open answered.
//!
//! Each open and each commit is one write transaction, committed with
//! [`redb::Durability::Immediate`]: the transaction is durable when its commit returns. redb
//! promises that a crash keeps every transaction committed and nothing of a later one; the
//! tests check it against a disk that loses every write since its last sync.

use std::collections::HashMap;
use std::path::Path;

use redb::{Database, ReadableTable, TableDefinition, WriteTransaction};

use super::store::{Batch, CheckpointKey, Fence, StoreError};
use super::writer::Log;

const RECORDS: TableDefinition<&[u8], &[u8]> = TableDefinition::new("records");
const META: TableDefinition<&str, u64> = TableDefinition::new("meta");
const PROGRAM: &str = "program";
const FENCE: &str = "fence";

const BREAKER: u8 = 0;
const SINK: u8 = 1;
const DELTA: u8 = 2;

/// A [`Log`] in a redb database file (the module doc). A storage error in [`open`](Log::open) or
/// [`commit`](Log::commit) is answered as [`StoreError::Storage`].
pub(crate) struct RedbLog {
    database: Database,
}

/// What a transaction of the log answers: a storage error, or else the [`Log`] answer.
type Stored<T> = Result<Result<T, StoreError>, redb::Error>;

impl RedbLog {
    /// The log in the file at `path`, created empty where the file does not exist.
    pub(crate) fn create(path: impl AsRef<Path>) -> Result<Self, StoreError> {
        Ok(Self {
            database: Database::create(path).map_err(storage)?,
        })
    }

    /// The log over `backend`, created empty where the backend holds no database.
    #[cfg(test)]
    fn with_backend(backend: impl redb::StorageBackend) -> Result<Self, redb::DatabaseError> {
        Ok(Self {
            database: Database::builder().create_with_backend(backend)?,
        })
    }

    /// A write transaction that is durable once its commit returns.
    fn begin(&self) -> Result<WriteTransaction, redb::Error> {
        let mut transaction = self.database.begin_write()?;
        transaction.set_durability(redb::Durability::Immediate)?;
        Ok(transaction)
    }

    /// [`Log::open`], with a storage error answered rather than raised.
    fn try_open(&self, program: u64) -> Stored<(Fence, HashMap<CheckpointKey, Vec<u8>>)> {
        let transaction = self.begin()?;
        let (fence, records) = {
            let mut meta = transaction.open_table(META)?;
            let recorded = meta.get(PROGRAM)?.map(|recorded| recorded.value());
            if recorded.is_some_and(|recorded| recorded != program) {
                // Dropping the transaction aborts it: the refused open leaves the file as it was.
                return Ok(Err(StoreError::OtherProgram));
            }
            let fence = meta.get(FENCE)?.map_or(0, |fence| fence.value()) + 1;
            meta.insert(PROGRAM, program)?;
            meta.insert(FENCE, fence)?;
            let records = transaction
                .open_table(RECORDS)?
                .iter()?
                .map(|entry| {
                    let (key, record) = entry?;
                    Ok((decode(key.value()), record.value().to_vec()))
                })
                .collect::<Result<_, redb::StorageError>>()?;
            (Fence(fence), records)
        };
        transaction.commit()?;
        Ok(Ok((fence, records)))
    }

    /// [`Log::commit`], with a storage error answered rather than raised. The batches are one
    /// write transaction, so a crash keeps all of them or none, and the latest record of each key
    /// wins. A batch's bases delete their breakers' delta records before the batch's records are
    /// written, so a delta of the new chain in a later batch of the group survives. The fence is
    /// checked inside the transaction, so no open commits between the check and the writes.
    fn try_commit(&self, fence: Fence, batches: &[Batch]) -> Stored<()> {
        let transaction = self.begin()?;
        {
            let latest = transaction
                .open_table(META)?
                .get(FENCE)?
                .map(|latest| latest.value());
            if latest != Some(fence.0) {
                return Ok(Err(StoreError::Fenced));
            }
            let mut table = transaction.open_table(RECORDS)?;
            for batch in batches {
                for breaker in batch.iter().filter_map(|(key, _)| key.superseded_chain()) {
                    let (first, last) = chain_bounds(breaker);
                    table.retain_in(first.as_slice()..=last.as_slice(), |_, _| false)?;
                }
                for (key, record) in batch {
                    table.insert(encode(key).as_slice(), record.as_slice())?;
                }
            }
        }
        transaction.commit()?;
        Ok(Ok(()))
    }
}

/// A key's encoding: its tag, then its numbers as big-endian `u64`s, the breaker's or the root's
/// index and, for a delta, its place in the breaker's chain. Keys of one tag sort by their numbers.
fn encode(key: &CheckpointKey) -> Vec<u8> {
    let number = |index: usize| u64::try_from(index).expect("a checkpoint key's index fits a u64");
    let (tag, numbers) = match key {
        CheckpointKey::Breaker(index) => (BREAKER, vec![number(*index)]),
        CheckpointKey::Sink(index) => (SINK, vec![number(*index)]),
        CheckpointKey::Delta { breaker, at } => (DELTA, vec![number(*breaker), *at]),
    };
    let mut bytes = vec![tag];
    for number in numbers {
        bytes.extend_from_slice(&number.to_be_bytes());
    }
    bytes
}

/// The first and the last encoded key of `breaker`'s delta records: every delta key of the
/// breaker, and no other key, sorts between them ([`encode`]).
fn chain_bounds(breaker: usize) -> (Vec<u8>, Vec<u8>) {
    let at = |at| encode(&CheckpointKey::Delta { breaker, at });
    (at(0), at(u64::MAX))
}

/// The key `bytes` encodes ([`encode`]).
///
/// # Panics
///
/// Where `bytes` is not an encoding of a key: the log writes only encoded keys.
fn decode(bytes: &[u8]) -> CheckpointKey {
    let (&tag, rest) = bytes
        .split_first()
        .expect("an encoded checkpoint key holds a tag");
    let numbers: Vec<u64> = rest
        .chunks(8)
        .map(|chunk| {
            u64::from_be_bytes(
                chunk
                    .try_into()
                    .expect("an encoded checkpoint key holds eight-byte numbers"),
            )
        })
        .collect();
    let index =
        |number: u64| usize::try_from(number).expect("a checkpoint key's index fits a usize");
    match (tag, numbers.as_slice()) {
        (BREAKER, &[breaker]) => CheckpointKey::Breaker(index(breaker)),
        (SINK, &[root]) => CheckpointKey::Sink(index(root)),
        (DELTA, &[breaker, at]) => CheckpointKey::Delta {
            breaker: index(breaker),
            at,
        },
        _ => panic!("an encoded checkpoint key is a breaker's, a root's or a delta's: {bytes:?}"),
    }
}

impl Log for RedbLog {
    fn open(&self, program: u64) -> Result<(Fence, HashMap<CheckpointKey, Vec<u8>>), StoreError> {
        self.try_open(program).map_err(storage)?
    }

    fn commit(&self, fence: Fence, batches: Vec<Batch>) -> Result<(), StoreError> {
        self.try_commit(fence, &batches).map_err(storage)?
    }
}

/// A failure of the storage beneath the log, as a [`StoreError`].
fn storage(failed: impl std::fmt::Display) -> StoreError {
    StoreError::Storage(failed.to_string().into())
}

/// A path in the system's temporary directory that no other test names, and whose file the
/// drop removes.
#[cfg(test)]
pub(crate) struct TempFile(pub(crate) std::path::PathBuf);

#[cfg(test)]
impl TempFile {
    /// A fresh path. A file left there by an earlier process with the same id is removed.
    pub(crate) fn new() -> Self {
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "cambra-redb-log-{}-{}.redb",
            std::process::id(),
            NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        ));
        let _ = std::fs::remove_file(&path);
        Self(path)
    }
}

#[cfg(test)]
impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use redb::StorageBackend;

    use super::{RedbLog, TempFile, decode, encode};
    use crate::interpreter::durability::store::{
        Batch, CheckpointKey, CheckpointStore, StoreError,
    };
    use crate::interpreter::durability::writer::{Log, WriterThread};

    fn record(key: usize, value: u8) -> Batch {
        vec![(CheckpointKey::Breaker(key), vec![value])]
    }

    #[test]
    fn a_key_decodes_from_its_encoding() {
        for key in [
            CheckpointKey::Breaker(0),
            CheckpointKey::Breaker(usize::MAX),
            CheckpointKey::Sink(3),
            CheckpointKey::Delta {
                breaker: 2,
                at: u64::MAX,
            },
        ] {
            assert_eq!(decode(&encode(&key)), key);
        }
        assert_ne!(
            encode(&CheckpointKey::Breaker(3)),
            encode(&CheckpointKey::Sink(3))
        );
    }

    #[test]
    fn records_survive_reopening_the_file() {
        let file = TempFile::new();
        {
            let log = RedbLog::create(&file.0).expect("the file is created");
            let (fence, records) = log.open(7).expect("an empty log opens");
            assert!(records.is_empty());
            log.commit(
                fence,
                vec![
                    vec![
                        (CheckpointKey::Breaker(0), vec![1]),
                        (CheckpointKey::Sink(0), vec![2]),
                    ],
                    record(0, 3),
                ],
            )
            .expect("the open's fence commits");
        }
        let log = RedbLog::create(&file.0).expect("the file reopens");
        let (_, records) = log.open(7).expect("the same program opens");
        assert_eq!(
            records,
            HashMap::from([
                (CheckpointKey::Breaker(0), vec![3]),
                (CheckpointKey::Sink(0), vec![2]),
            ]),
            "each key keeps the latest record of the commit"
        );
    }

    #[test]
    fn a_later_open_fences_the_earlier_writer() {
        let file = TempFile::new();
        let earlier = {
            let log = RedbLog::create(&file.0).expect("the file is created");
            let (earlier, _) = log.open(7).expect("an empty log opens");
            let (later, _) = log.open(7).expect("the same program opens again");
            assert!(matches!(
                log.commit(earlier, vec![record(0, 1)]),
                Err(StoreError::Fenced)
            ));
            log.commit(later, vec![record(0, 2)])
                .expect("the later fence commits");
            earlier
        };
        let log = RedbLog::create(&file.0).expect("the file reopens");
        let (reopened, records) = log.open(7).expect("the same program opens");
        assert!(reopened > earlier, "the fence persists across reopening");
        assert_eq!(
            records,
            HashMap::from([(CheckpointKey::Breaker(0), vec![2])])
        );
    }

    #[test]
    fn a_log_refuses_another_program() {
        let file = TempFile::new();
        let log = RedbLog::create(&file.0).expect("the file is created");
        let (fence, _) = log.open(7).expect("an empty log opens");
        assert!(matches!(log.open(8), Err(StoreError::OtherProgram)));
        log.commit(fence, vec![record(0, 1)])
            .expect("a refused open leaves the fence as it was");
        drop(log);
        let log = RedbLog::create(&file.0).expect("the file reopens");
        assert!(
            matches!(log.open(8), Err(StoreError::OtherProgram)),
            "the program persists across reopening"
        );
    }

    /// A breaker's base and its chain, cycled many times with chains of varying length: each base
    /// deletes the earlier chain in its commit, so the file holds the latest base and its chain
    /// alone, every delta of it names the latest generation, and the file stops growing.
    #[test]
    fn a_base_deletes_the_earlier_chain_and_the_file_stays_bounded() {
        let file = TempFile::new();
        let log = RedbLog::create(&file.0).expect("the file is created");
        let (mut fence, _) = log.open(7).expect("an empty log opens");
        let mut sizes = Vec::new();
        for generation in 1..=200u8 {
            let chain = u64::from(generation) * 37 % 64;
            let mut batches = vec![vec![(CheckpointKey::Breaker(0), vec![generation; 4096])]];
            batches.extend((0..chain).map(|at| {
                vec![(
                    CheckpointKey::Delta { breaker: 0, at },
                    vec![generation; 512],
                )]
            }));
            // The base commits with the first half of its chain, the rest one delta per commit.
            let split = batches.len() / 2;
            let rest = batches.split_off(split.max(1));
            log.commit(fence, batches).expect("the fence commits");
            for batch in rest {
                log.commit(fence, vec![batch]).expect("the fence commits");
            }
            // Each cycle recovers, as a new process would, and writes on under the new fence.
            let records;
            (fence, records) = log.open(7).expect("the same program opens");
            assert_eq!(
                records.len(),
                1 + usize::try_from(chain).expect("a chain's length fits a usize"),
                "the latest base and its chain, at generation {generation}"
            );
            assert!(
                records.values().all(|record| record[0] == generation),
                "every record is of generation {generation}"
            );
            assert!(
                (0..chain).all(|at| records.contains_key(&CheckpointKey::Delta { breaker: 0, at }))
            );
            sizes.push(std::fs::metadata(&file.0).expect("the file exists").len());
        }
        // redb reuses the pages a commit frees, so the file stays near its size after the first
        // cycle rather than growing with the records written.
        assert!(
            sizes.iter().all(|size| *size <= 2 * sizes[0]),
            "the file stays within twice its size after the first cycle: {sizes:?}"
        );
    }

    /// A change to a [`Failing`] disk's bytes.
    #[derive(Debug)]
    enum Change {
        Len(usize),
        Write(usize, Vec<u8>),
    }

    impl Change {
        fn apply(&self, bytes: &mut Vec<u8>) {
            match self {
                Self::Len(len) => bytes.resize(*len, 0),
                Self::Write(offset, data) => {
                    bytes[*offset..*offset + data.len()].copy_from_slice(data);
                }
            }
        }
    }

    /// The bytes of a [`Failing`] disk.
    #[derive(Debug, Default)]
    struct Bytes {
        /// What a read finds: every change so far.
        written: Vec<u8>,
        /// What a crash keeps: the changes up to the last sync.
        synced: Vec<u8>,
        /// The changes since the last sync, in order.
        unsynced: Vec<Change>,
    }

    /// A disk in memory whose changes and syncs fail once `left` reaches zero, as a disk that
    /// stops partway through a commit.
    #[derive(Debug)]
    struct Failing {
        bytes: std::sync::Mutex<Bytes>,
        left: AtomicUsize,
    }

    impl Failing {
        fn over(written: Vec<u8>) -> Self {
            Self {
                bytes: std::sync::Mutex::new(Bytes {
                    synced: written.clone(),
                    written,
                    unsynced: Vec::new(),
                }),
                left: AtomicUsize::new(usize::MAX),
            }
        }

        fn bytes(&self) -> std::sync::MutexGuard<'_, Bytes> {
            self.bytes
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
        }

        /// Spend one of the operations left, or fail where none is.
        fn spend(&self) -> Result<(), redb::BackendError> {
            self.left
                .fetch_update(Ordering::SeqCst, Ordering::SeqCst, |left| {
                    left.checked_sub(1)
                })
                .map(drop)
                .map_err(|_| std::io::Error::other("the disk fails").into())
        }

        fn change(&self, change: Change) -> Result<(), redb::BackendError> {
            self.spend()?;
            let mut bytes = self.bytes();
            change.apply(&mut bytes.written);
            bytes.unsynced.push(change);
            Ok(())
        }
    }

    /// A [`Failing`] disk shared with the test, which reads it once the database is dropped.
    #[derive(Debug)]
    struct Shared(Arc<Failing>);

    impl StorageBackend for Shared {
        fn len(&self) -> Result<u64, redb::BackendError> {
            Ok(u64::try_from(self.0.bytes().written.len()).expect("a length fits a u64"))
        }

        fn read(&self, offset: u64, out: &mut [u8]) -> Result<(), redb::BackendError> {
            let offset = usize::try_from(offset).expect("an offset fits a usize");
            let bytes = self.0.bytes();
            let source = bytes
                .written
                .get(offset..offset + out.len())
                .ok_or_else(|| std::io::Error::other("a read past the end"))?;
            out.copy_from_slice(source);
            Ok(())
        }

        fn set_len(&self, len: u64) -> Result<(), redb::BackendError> {
            let len = usize::try_from(len).expect("a length fits a usize");
            self.0.change(Change::Len(len))
        }

        fn sync_data(&self) -> Result<(), redb::BackendError> {
            self.0.spend()?;
            let mut bytes = self.0.bytes();
            let Bytes {
                synced, unsynced, ..
            } = &mut *bytes;
            for change in unsynced.drain(..) {
                change.apply(synced);
            }
            Ok(())
        }

        fn write(&self, offset: u64, data: &[u8]) -> Result<(), redb::BackendError> {
            let offset = usize::try_from(offset).expect("an offset fits a usize");
            self.0.change(Change::Write(offset, data.to_vec()))
        }
    }

    /// The records of the log on `bytes`.
    fn reopened(bytes: Vec<u8>) -> HashMap<CheckpointKey, Vec<u8>> {
        let log =
            RedbLog::with_backend(Shared(Arc::new(Failing::over(bytes)))).expect("the log reopens");
        let (_, records) = log.open(7).expect("the same program opens");
        records
    }

    /// A commit whose disk fails at any operation leaves either every record of the commit or none
    /// of them: on the disk as it stopped, and on the disk a crash leaves, which loses every change
    /// since the last sync.
    #[test]
    fn a_commit_is_all_or_nothing_wherever_its_disk_fails() {
        let before = HashMap::from([(CheckpointKey::Breaker(0), vec![0])]);
        let batches: Vec<Batch> = (0..2)
            .map(|batch| {
                (0..200)
                    .map(|key| (CheckpointKey::Breaker(key), vec![batch + 1; 512]))
                    .collect()
            })
            .collect();
        let after: HashMap<_, _> = (0..200)
            .map(|key| (CheckpointKey::Breaker(key), vec![2; 512]))
            .collect();
        let mut kept_none = false;
        for failing in 0.. {
            assert!(
                failing < 10_000,
                "a commit takes a bounded number of operations"
            );
            let disk = Arc::new(Failing::over(Vec::new()));
            let log = RedbLog::with_backend(Shared(disk.clone())).expect("the log is created");
            let (fence, _) = log.open(7).expect("an empty log opens");
            log.commit(fence, vec![record(0, 0)])
                .expect("the first commit succeeds");
            disk.left.store(failing, Ordering::SeqCst);
            let committed = log.try_commit(fence, &batches);
            drop(log);
            let (stopped, crashed) = {
                let bytes = disk.bytes();
                (bytes.written.clone(), bytes.synced.clone())
            };
            let (stopped, crashed) = (reopened(stopped), reopened(crashed));
            match committed {
                Ok(Ok(())) => {
                    assert_eq!(crashed, after, "a commit that returns is durable");
                    assert_eq!(stopped, after);
                    assert!(kept_none, "some failing operation fails the commit");
                    return;
                }
                Ok(Err(refused)) => panic!("the fence commits: {refused:?}"),
                Err(_) => {
                    for records in [&stopped, &crashed] {
                        assert!(
                            *records == before || *records == after,
                            "a commit failing at operation {failing} keeps all or nothing of it"
                        );
                    }
                    kept_none |= crashed == before;
                }
            }
        }
    }

    #[test]
    fn a_failing_disk_stops_the_writer_thread_with_a_storage_error() {
        let disk = Arc::new(Failing::over(Vec::new()));
        let log = RedbLog::with_backend(Shared(disk.clone())).expect("the log is created");
        let writer = WriterThread::new(Arc::new(log));
        let (fence, _) = writer.open(7).expect("an empty log opens");
        disk.left.store(0, Ordering::SeqCst);
        writer
            .write(fence, record(0, 1))
            .expect("the write is queued");
        assert!(
            matches!(writer.wait_until_committed(), Err(StoreError::Storage(_))),
            "a disk failure is answered, not raised"
        );
        assert!(writer.durable_through().is_none());
        assert!(matches!(
            writer.write(fence, record(0, 2)),
            Err(StoreError::Storage(_))
        ));
    }

    #[test]
    fn records_written_through_the_writer_thread_survive_reopening_the_file() {
        let file = TempFile::new();
        {
            let log = Arc::new(RedbLog::create(&file.0).expect("the file is created"));
            let writer = WriterThread::new(log);
            let (fence, _) = writer.open(7).expect("an empty log opens");
            let mut last = None;
            for value in 0..5 {
                last = Some(
                    writer
                        .write(fence, record(usize::from(value % 2), value))
                        .expect("the fence writes"),
                );
            }
            writer.wait_until_committed().expect("the log commits");
            assert!(writer.durable_through() == last);
        }
        let writer = WriterThread::new(Arc::new(
            RedbLog::create(&file.0).expect("the file reopens"),
        ));
        let (_, records) = writer.open(7).expect("the same program opens");
        assert_eq!(
            records,
            HashMap::from([
                (CheckpointKey::Breaker(0), vec![4]),
                (CheckpointKey::Breaker(1), vec![3]),
            ])
        );
    }
}
