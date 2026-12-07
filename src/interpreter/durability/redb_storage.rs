//! A [`CheckpointStorage`] in a redb database file: the checkpoint storage a
//! [`CheckpointCommitter`](super::CheckpointCommitter) writes to disk (`docs/durability.md`, "The
//! implementation").
//!
//! The file holds two tables:
//!
//! - `records` maps an encoded [`CheckpointKey`] to the key's latest durable record. A key encodes
//!   as nine bytes: a tag byte, `0` for [`CheckpointKey::Breaker`] and `1` for
//!   [`CheckpointKey::Sink`], then the index as a big-endian `u64`.
//! - `meta` maps `"program"` to the digest of the program the first open recorded.
//!
//! Each open and each commit is one write transaction, committed with
//! [`redb::Durability::Immediate`]. Every successful commit survives a crash. An interrupted
//! commit survives in full or leaves the previous records intact.

use std::collections::HashMap;
use std::path::Path;

use redb::{Database, ReadableTable, TableDefinition, WriteTransaction};

use super::committer::CheckpointStorage;
use super::records::{Batch, CheckpointError, CheckpointKey};

const RECORDS: TableDefinition<&[u8], &[u8]> = TableDefinition::new("records");
const META: TableDefinition<&str, u64> = TableDefinition::new("meta");
const PROGRAM: &str = "program";

const BREAKER: u8 = 0;
const SINK: u8 = 1;

/// A [`CheckpointStorage`] in a redb database file (the module doc). A storage error in
/// [`open`](CheckpointStorage::open) or [`commit`](CheckpointStorage::commit) is answered as
/// [`CheckpointError::Storage`].
pub(crate) struct RedbStorage {
    database: Database,
}

/// What a transaction of the storage answers: a storage error, or else the [`CheckpointStorage`]
/// answer.
type Stored<T> = Result<Result<T, CheckpointError>, redb::Error>;

impl RedbStorage {
    /// The storage in the file at `path`, created empty where the file does not exist.
    pub(crate) fn create(path: impl AsRef<Path>) -> Result<Self, CheckpointError> {
        let path = path.as_ref();
        let database = Database::create(path).map_err(storage)?;
        let directory = path
            .parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        // redb syncs the database file. Its directory entry must also survive the first commit.
        std::fs::File::open(directory)
            .and_then(|directory| directory.sync_all())
            .map_err(storage)?;
        Ok(Self { database })
    }

    /// The storage over `backend`, created empty where the backend holds no database.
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

    /// [`CheckpointStorage::open`], with a storage error answered rather than raised.
    fn try_open(&self, program: u64) -> Stored<HashMap<CheckpointKey, Vec<u8>>> {
        let transaction = self.begin()?;
        let records = {
            let mut meta = transaction.open_table(META)?;
            let recorded = meta.get(PROGRAM)?.map(|recorded| recorded.value());
            if recorded.is_some_and(|recorded| recorded != program) {
                // Dropping the transaction aborts it: the refused open leaves the file as it was.
                return Ok(Err(CheckpointError::OtherProgram));
            }
            meta.insert(PROGRAM, program)?;
            let mut records = HashMap::new();
            for entry in transaction.open_table(RECORDS)?.iter()? {
                let (key, record) = entry?;
                let Some(key) = decode(key.value()) else {
                    return Ok(Err(CheckpointError::Mismatch(
                        "unknown redb checkpoint key encoding".into(),
                    )));
                };
                records.insert(key, record.value().to_vec());
            }
            records
        };
        transaction.commit()?;
        Ok(Ok(records))
    }

    /// [`CheckpointStorage::commit`], with a storage error answered rather than raised. The batches
    /// are one write transaction, so a crash keeps all of them or none, and the latest record of
    /// each key wins.
    fn try_commit(&self, batches: &[Batch]) -> Stored<()> {
        let transaction = self.begin()?;
        {
            let mut table = transaction.open_table(RECORDS)?;
            for (key, record) in batches.iter().flatten() {
                table.insert(encode(key).as_slice(), record.as_slice())?;
            }
        }
        transaction.commit()?;
        Ok(Ok(()))
    }
}

fn encode(key: &CheckpointKey) -> [u8; 9] {
    let (tag, index) = match key {
        CheckpointKey::Breaker(index) => (BREAKER, index),
        CheckpointKey::Sink(index) => (SINK, index),
    };
    let index = u64::try_from(*index).expect("a checkpoint key's index fits a u64");
    let mut bytes = [0; 9];
    bytes[0] = tag;
    bytes[1..].copy_from_slice(&index.to_be_bytes());
    bytes
}

/// The checkpoint key encoded by this version of the storage.
fn decode(bytes: &[u8]) -> Option<CheckpointKey> {
    let (&tag, index) = bytes.split_first()?;
    let index = usize::try_from(u64::from_be_bytes(index.try_into().ok()?)).ok()?;
    match tag {
        BREAKER => Some(CheckpointKey::Breaker(index)),
        SINK => Some(CheckpointKey::Sink(index)),
        _ => None,
    }
}

impl CheckpointStorage for RedbStorage {
    fn open(&self, program: u64) -> Result<HashMap<CheckpointKey, Vec<u8>>, CheckpointError> {
        self.try_open(program).map_err(storage)?
    }

    fn commit(&self, batches: Vec<Batch>) -> Result<(), CheckpointError> {
        self.try_commit(&batches).map_err(storage)?
    }
}

/// A failure of the redb database, as a [`CheckpointError`].
fn storage(failed: impl std::fmt::Display) -> CheckpointError {
    CheckpointError::Storage(failed.to_string().into())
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
            "cambra-redb-storage-{}-{}.redb",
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

    use redb::{ReadableTable, StorageBackend};

    use super::{RedbStorage, TempFile, decode, encode};
    use crate::interpreter::durability::committer::{CheckpointCommitter, CheckpointStorage};
    use crate::interpreter::durability::records::{Batch, CheckpointError, CheckpointKey};

    fn record(key: usize, value: u8) -> Batch {
        vec![(CheckpointKey::Breaker(key), vec![value])]
    }

    #[test]
    fn a_key_decodes_from_its_encoding() {
        for key in [
            CheckpointKey::Breaker(0),
            CheckpointKey::Breaker(usize::MAX),
            CheckpointKey::Sink(3),
        ] {
            assert_eq!(decode(&encode(&key)), Some(key));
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
            let storage = RedbStorage::create(&file.0).expect("the file is created");
            let records = storage.open(7).expect("empty storage opens");
            assert!(records.is_empty());
            storage
                .commit(vec![
                    vec![
                        (CheckpointKey::Breaker(0), vec![1]),
                        (CheckpointKey::Sink(0), vec![2]),
                    ],
                    record(0, 3),
                ])
                .expect("the storage commits");
        }
        let storage = RedbStorage::create(&file.0).expect("the file reopens");
        let records = storage.open(7).expect("the same program opens");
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
    fn opening_an_unknown_key_format_refuses_the_run_before_recording_its_program() {
        let file = TempFile::new();
        let storage = RedbStorage::create(&file.0).unwrap();
        let raw_key = [0_u8; 10];
        let tx = storage.begin().unwrap();
        tx.open_table(super::RECORDS)
            .unwrap()
            .insert(raw_key.as_slice(), &[17_u8][..])
            .unwrap();
        tx.commit().unwrap();
        assert!(
            matches!(storage.open(9), Err(CheckpointError::Mismatch(_))),
            "opening an unknown format returns a checkpoint mismatch"
        );
        let tx = storage.begin().unwrap();
        assert!(
            tx.open_table(super::META)
                .unwrap()
                .get(super::PROGRAM)
                .unwrap()
                .is_none(),
            "a refused open leaves the program unclaimed"
        );
        assert_eq!(
            tx.open_table(super::RECORDS)
                .unwrap()
                .get(raw_key.as_slice())
                .unwrap()
                .unwrap()
                .value(),
            &[17],
            "a refused open preserves the unknown record"
        );
    }

    #[test]
    fn a_storage_refuses_another_program() {
        let file = TempFile::new();
        let storage = RedbStorage::create(&file.0).expect("the file is created");
        let _ = storage.open(7).expect("empty storage opens");
        assert!(matches!(
            storage.open(8),
            Err(CheckpointError::OtherProgram)
        ));
        storage
            .commit(vec![record(0, 1)])
            .expect("a refused open leaves the storage as it was");
        drop(storage);
        let storage = RedbStorage::create(&file.0).expect("the file reopens");
        assert!(
            matches!(storage.open(8), Err(CheckpointError::OtherProgram)),
            "the program persists across reopening"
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

    /// A [`Failing`] disk shared with the test, which reads it once the storage is dropped.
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

    /// The records of the storage on `bytes`.
    fn reopened(bytes: Vec<u8>) -> HashMap<CheckpointKey, Vec<u8>> {
        let storage = RedbStorage::with_backend(Shared(Arc::new(Failing::over(bytes))))
            .expect("the storage reopens");
        storage.open(7).expect("the same program opens")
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
            let storage =
                RedbStorage::with_backend(Shared(disk.clone())).expect("the storage is created");
            let _ = storage.open(7).expect("empty storage opens");
            storage
                .commit(vec![record(0, 0)])
                .expect("the first commit succeeds");
            disk.left.store(failing, Ordering::SeqCst);
            let committed = storage.try_commit(&batches);
            drop(storage);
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
                Ok(Err(refused)) => panic!("the storage commits: {refused:?}"),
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
        let storage =
            RedbStorage::with_backend(Shared(disk.clone())).expect("the storage is created");
        let writer = CheckpointCommitter::new(Arc::new(storage));
        let _ = writer.open(7).expect("empty storage opens");
        disk.left.store(0, Ordering::SeqCst);
        let written = writer
            .write(record(0, 1), vec![])
            .expect("the write is queued");
        assert!(
            matches!(
                writer.wait_until_committed(),
                Err(CheckpointError::Storage(_))
            ),
            "a disk failure is answered, not raised"
        );
        assert!(!written.durable());
        assert!(matches!(
            writer.write(record(0, 2), vec![]),
            Err(CheckpointError::Storage(_))
        ));
    }

    #[test]
    fn records_written_through_the_writer_thread_survive_reopening_the_file() {
        let file = TempFile::new();
        {
            let storage = Arc::new(RedbStorage::create(&file.0).expect("the file is created"));
            let writer = CheckpointCommitter::new(storage);
            let _ = writer.open(7).expect("empty storage opens");
            let mut last = None;
            for value in 0..5 {
                last = Some(
                    writer
                        .write(record(usize::from(value % 2), value), vec![])
                        .expect("the committer takes the write"),
                );
            }
            writer.wait_until_committed().expect("the storage commits");
            assert!(last.is_some_and(|last| last.durable()));
        }
        let writer = CheckpointCommitter::new(Arc::new(
            RedbStorage::create(&file.0).expect("the file reopens"),
        ));
        let records = writer.open(7).expect("the same program opens");
        assert_eq!(
            records,
            HashMap::from([
                (CheckpointKey::Breaker(0), vec![4]),
                (CheckpointKey::Breaker(1), vec![3]),
            ])
        );
    }
}
