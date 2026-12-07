//! A [`CheckpointStorage`] in a redb database file: the checkpoint storage a
//! [`CheckpointCommitter`](super::CheckpointCommitter) writes to disk (`docs/durability.md`, "The
//! implementation").
//!
//! The file holds two tables:
//!
//! - `records` maps an encoded [`CheckpointKey`] to the key's latest durable record ([`encode`]).
//!   The parts of one breaker are one contiguous range of keys, its unkeyed part first. A commit
//!   writes each part a batch writes in place and deletes each part a batch deletes, so the table
//!   holds one record per part a breaker holds, and one per root.
//! - `meta` maps `"program"` to the digest of the program the first open recorded, `"fence"` to
//!   the latest fence an open answered, and `"format"` to the version of the key encoding
//!   ([`KEY_FORMAT`]). An open refuses a file that holds a program and no format, or another
//!   format, rather than decoding keys it did not encode.
//!
//! Each open and each commit is one write transaction, committed with
//! [`redb::Durability::Immediate`]: the transaction is durable when its commit returns. redb
//! promises that a crash keeps every transaction committed and nothing of a later one; the
//! tests check it against a disk that loses every write since its last sync.

use std::collections::HashMap;
use std::path::Path;

use redb::{Database, ReadableTable, TableDefinition, WriteTransaction};

use super::committer::CheckpointStorage;
use super::records::{Batch, CheckpointError, CheckpointKey, Fence};
use crate::interpreter::tile_operators::Part;

const RECORDS: TableDefinition<&[u8], &[u8]> = TableDefinition::new("records");
const META: TableDefinition<&str, u64> = TableDefinition::new("meta");
const PROGRAM: &str = "program";
const FENCE: &str = "fence";
const FORMAT: &str = "format";
/// The version of the key encoding ([`encode`]) that `meta` records under `"format"`.
const KEY_FORMAT: u64 = 1;

const PART: u8 = 0;
const SINK: u8 = 1;
/// The byte after a breaker's index in the key of its unkeyed part, which sorts before its keyed
/// parts.
const UNKEYED: u8 = 0;
/// The byte after a breaker's index in the key of a keyed part, before the part's key.
const KEYED: u8 = 1;
/// The byte after a breaker's index in the key of its identity, past its keyed parts.
const IDENTITY: u8 = 2;
/// The byte after a breaker's index in the key of its released guards, past its identity.
const RELEASED: u8 = 3;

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
        Ok(Self {
            database: Database::create(path).map_err(storage)?,
        })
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
    fn try_open(&self, program: u64) -> Stored<(Fence, HashMap<CheckpointKey, Vec<u8>>)> {
        let transaction = self.begin()?;
        let (fence, records) = {
            let mut meta = transaction.open_table(META)?;
            let recorded = meta.get(PROGRAM)?.map(|recorded| recorded.value());
            let format = meta.get(FORMAT)?.map(|format| format.value());
            // Dropping the transaction aborts it: a refused open leaves the file as it was.
            if recorded.is_some() && format != Some(KEY_FORMAT) {
                return Ok(Err(CheckpointError::OtherFormat));
            }
            if recorded.is_some_and(|recorded| recorded != program) {
                return Ok(Err(CheckpointError::OtherProgram));
            }
            let fence = meta.get(FENCE)?.map_or(0, |fence| fence.value()) + 1;
            meta.insert(PROGRAM, program)?;
            meta.insert(FENCE, fence)?;
            meta.insert(FORMAT, KEY_FORMAT)?;
            let mut records = HashMap::new();
            for entry in transaction.open_table(RECORDS)?.iter()? {
                let (key, record) = entry?;
                let Some(decoded) = decode(key.value()) else {
                    return Ok(Err(CheckpointError::Mismatch(
                        format!(
                            "the storage holds a record under no checkpoint key: {:?}",
                            key.value()
                        )
                        .into(),
                    )));
                };
                records.insert(decoded, record.value().to_vec());
            }
            (Fence(fence), records)
        };
        transaction.commit()?;
        Ok(Ok((fence, records)))
    }

    /// [`CheckpointStorage::commit`], with a storage error answered rather than raised. The batches
    /// are one write transaction, so a crash keeps all of them or none, and the latest write of
    /// each key wins. The fence is checked inside the transaction, so no open commits between the
    /// check and the writes.
    fn try_commit(&self, fence: Fence, batches: &[Batch]) -> Stored<()> {
        let transaction = self.begin()?;
        {
            let latest = transaction
                .open_table(META)?
                .get(FENCE)?
                .map(|latest| latest.value());
            if latest != Some(fence.0) {
                return Ok(Err(CheckpointError::Fenced));
            }
            let mut table = transaction.open_table(RECORDS)?;
            for batch in batches {
                for removal in &batch.removals {
                    // A breaker's keyed records sort together, so the read stays within them.
                    let first = keyed_prefix(removal.breaker);
                    let mut past = first.clone();
                    *past.last_mut().expect("a keyed prefix ends in its marker") += 1;
                    let mut doomed = Vec::new();
                    for entry in table.range(first.as_slice()..past.as_slice())? {
                        let (key, _) = entry?;
                        // The open refused storage that holds a record under no key.
                        let decoded = decode(key.value())
                            .expect("an opened storage holds every record under a checkpoint key");
                        if removal.deletes(&decoded) {
                            doomed.push(key.value().to_vec());
                        }
                    }
                    for key in doomed {
                        table.remove(key.as_slice())?;
                    }
                }
                for (key, record) in &batch.writes {
                    match record {
                        Some(record) => {
                            table.insert(encode(key).as_slice(), record.as_slice())?;
                        }
                        None => {
                            table.remove(encode(key).as_slice())?;
                        }
                    }
                }
            }
        }
        transaction.commit()?;
        Ok(Ok(()))
    }
}

/// A key's encoding: its tag and its breaker's or root's index as a big-endian `u64`, then, for a
/// breaker, [`UNKEYED`], [`KEYED`] and the part's key, [`IDENTITY`] or [`RELEASED`]. A breaker's
/// records sort together: its unkeyed part, its keyed parts, its identity, its released guards.
fn encode(key: &CheckpointKey) -> Vec<u8> {
    let number = |index: usize| u64::try_from(index).expect("a checkpoint key's index fits a u64");
    let (tag, index) = match key {
        CheckpointKey::Identity(breaker)
        | CheckpointKey::Released(breaker)
        | CheckpointKey::Part { breaker, .. } => (PART, *breaker),
        CheckpointKey::Sink(index) => (SINK, *index),
    };
    let mut bytes = vec![tag];
    bytes.extend_from_slice(&number(index).to_be_bytes());
    match key {
        CheckpointKey::Identity(_) => bytes.push(IDENTITY),
        CheckpointKey::Released(_) => bytes.push(RELEASED),
        CheckpointKey::Part { part, .. } => match part {
            Part::Unkeyed => bytes.push(UNKEYED),
            Part::Key(key) => {
                bytes.push(KEYED);
                bytes.extend_from_slice(key);
            }
        },
        CheckpointKey::Sink(_) => {}
    }
    bytes
}

/// The bytes every encoded key of `breaker`'s keyed parts starts with ([`encode`]).
fn keyed_prefix(breaker: usize) -> Vec<u8> {
    let mut bytes = vec![PART];
    bytes.extend_from_slice(
        &u64::try_from(breaker)
            .expect("a checkpoint key's index fits a u64")
            .to_be_bytes(),
    );
    bytes.push(KEYED);
    bytes
}

/// The key `bytes` encodes ([`encode`]), or `None` where `bytes` encodes no key: the storage
/// writes only encoded keys, so the file is damaged.
fn decode(bytes: &[u8]) -> Option<CheckpointKey> {
    let (&tag, rest) = bytes.split_first()?;
    let (number, rest) = rest.split_first_chunk::<8>()?;
    let index = usize::try_from(u64::from_be_bytes(*number)).ok()?;
    Some(match (tag, rest.split_first()) {
        (SINK, None) => CheckpointKey::Sink(index),
        (PART, Some((&UNKEYED, []))) => CheckpointKey::unkeyed(index),
        (PART, Some((&IDENTITY, []))) => CheckpointKey::Identity(index),
        (PART, Some((&RELEASED, []))) => CheckpointKey::Released(index),
        (PART, Some((&KEYED, key))) => CheckpointKey::Part {
            breaker: index,
            part: Part::Key(key.to_vec()),
        },
        _ => return None,
    })
}

impl CheckpointStorage for RedbStorage {
    fn open(
        &self,
        program: u64,
    ) -> Result<(Fence, HashMap<CheckpointKey, Vec<u8>>), CheckpointError> {
        self.try_open(program).map_err(storage)?
    }

    fn commit(&self, fence: Fence, batches: Vec<Batch>) -> Result<(), CheckpointError> {
        self.try_commit(fence, &batches).map_err(storage)?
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

    use redb::StorageBackend;

    use super::{RedbStorage, TempFile, decode, encode};
    use crate::interpreter::durability::committer::{CheckpointCommitter, CheckpointStorage};
    use crate::interpreter::durability::records::{Batch, CheckpointError, CheckpointKey};
    use crate::interpreter::tile_operators::Part;

    fn record(key: usize, value: u8) -> Batch {
        Batch::of(vec![(CheckpointKey::unkeyed(key), Some(vec![value]))])
    }

    /// A record under bytes that encode no checkpoint key, as a damaged file holds, refuses the
    /// open instead of panicking.
    #[test]
    fn a_record_under_no_key_refuses_the_open() {
        let file = TempFile::new();
        let storage = RedbStorage::create(&file.0).expect("the file opens");
        storage.open(1).expect("an empty storage opens");
        let transaction = storage.begin().expect("a write begins");
        transaction
            .open_table(super::RECORDS)
            .expect("the records table opens")
            .insert([0xff_u8, 1].as_slice(), [7_u8].as_slice())
            .expect("the record is written");
        transaction.commit().expect("the write commits");
        assert!(decode(&[0xff, 1]).is_none());
        assert!(matches!(storage.open(1), Err(CheckpointError::Mismatch(_))));
    }

    #[test]
    fn a_key_decodes_from_its_encoding() {
        for key in [
            CheckpointKey::unkeyed(0),
            CheckpointKey::unkeyed(usize::MAX),
            CheckpointKey::Sink(3),
            CheckpointKey::Part {
                breaker: 2,
                part: Part::Key(vec![0, 255, 7]),
            },
            CheckpointKey::Part {
                breaker: 2,
                part: Part::Key(Vec::new()),
            },
            CheckpointKey::Identity(2),
            CheckpointKey::Released(2),
        ] {
            assert_eq!(decode(&encode(&key)), Some(key));
        }
        assert_ne!(
            encode(&CheckpointKey::unkeyed(3)),
            encode(&CheckpointKey::Sink(3))
        );
        // A breaker's identity and released guards sort past its keyed parts, outside the range a
        // removal reads.
        let mut past_keyed = super::keyed_prefix(2);
        *past_keyed
            .last_mut()
            .expect("a keyed prefix ends in its marker") += 1;
        for key in [CheckpointKey::Identity(2), CheckpointKey::Released(2)] {
            assert!(
                encode(&key) >= past_keyed,
                "{key:?} sorts past the keyed parts"
            );
        }
    }

    #[test]
    fn records_survive_reopening_the_file() {
        let file = TempFile::new();
        {
            let storage = RedbStorage::create(&file.0).expect("the file is created");
            let (fence, records) = storage.open(7).expect("empty storage opens");
            assert!(records.is_empty());
            storage
                .commit(
                    fence,
                    vec![
                        Batch::of(vec![
                            (CheckpointKey::unkeyed(0), Some(vec![1])),
                            (CheckpointKey::Sink(0), Some(vec![2])),
                        ]),
                        record(0, 3),
                    ],
                )
                .expect("the open's fence commits");
        }
        let storage = RedbStorage::create(&file.0).expect("the file reopens");
        let (_, records) = storage.open(7).expect("the same program opens");
        assert_eq!(
            records,
            HashMap::from([
                (CheckpointKey::unkeyed(0), vec![3]),
                (CheckpointKey::Sink(0), vec![2]),
            ]),
            "each key keeps the latest record of the commit"
        );
    }

    #[test]
    fn a_later_open_fences_the_earlier_writer() {
        let file = TempFile::new();
        let earlier = {
            let storage = RedbStorage::create(&file.0).expect("the file is created");
            let (earlier, _) = storage.open(7).expect("empty storage opens");
            let (later, _) = storage.open(7).expect("the same program opens again");
            assert!(matches!(
                storage.commit(earlier, vec![record(0, 1)]),
                Err(CheckpointError::Fenced)
            ));
            storage
                .commit(later, vec![record(0, 2)])
                .expect("the later fence commits");
            earlier
        };
        let storage = RedbStorage::create(&file.0).expect("the file reopens");
        let (reopened, records) = storage.open(7).expect("the same program opens");
        assert!(
            reopened.0 > earlier.0,
            "the fence persists across reopening"
        );
        assert_eq!(
            records,
            HashMap::from([(CheckpointKey::unkeyed(0), vec![2])])
        );
    }

    #[test]
    fn a_storage_refuses_another_program() {
        let file = TempFile::new();
        let storage = RedbStorage::create(&file.0).expect("the file is created");
        let (fence, _) = storage.open(7).expect("empty storage opens");
        assert!(matches!(
            storage.open(8),
            Err(CheckpointError::OtherProgram)
        ));
        storage
            .commit(fence, vec![record(0, 1)])
            .expect("a refused open leaves the fence as it was");
        drop(storage);
        let storage = RedbStorage::create(&file.0).expect("the file reopens");
        assert!(
            matches!(storage.open(8), Err(CheckpointError::OtherProgram)),
            "the program persists across reopening"
        );
    }

    /// A file that holds a program and no key format, or another key format, holds keys in an
    /// encoding the storage does not decode, and an open refuses it before reading a key.
    #[test]
    fn a_storage_refuses_a_file_without_its_key_format() {
        let file = TempFile::new();
        let storage = RedbStorage::create(&file.0).expect("the file is created");
        let (fence, _) = storage.open(7).expect("empty storage opens");
        storage
            .commit(fence, vec![record(0, 1)])
            .expect("the record commits");
        let transaction = storage.begin().expect("a write transaction begins");
        {
            let mut meta = transaction.open_table(super::META).expect("meta opens");
            meta.remove(super::FORMAT).expect("the format is removed");
            let mut records = transaction
                .open_table(super::RECORDS)
                .expect("records open");
            // A key without the marker byte after the index, which `decode` rejects.
            let old: &[u8] = &[super::PART, 0, 0, 0, 0, 0, 0, 0, 0];
            records
                .insert(old, [1u8].as_slice())
                .expect("the key is written");
        }
        transaction.commit().expect("the transaction commits");
        assert!(matches!(storage.open(7), Err(CheckpointError::OtherFormat)));
        let transaction = storage.begin().expect("a write transaction begins");
        transaction
            .open_table(super::META)
            .expect("meta opens")
            .insert(super::FORMAT, super::KEY_FORMAT + 1)
            .expect("another format is written");
        transaction.commit().expect("the transaction commits");
        assert!(matches!(storage.open(7), Err(CheckpointError::OtherFormat)));
    }

    /// A removal deletes the keyed records of its breaker that its filter names, and nothing of
    /// another breaker or of an unkeyed part. The batch's writes follow it, so a key it names and
    /// the batch writes stays.
    #[test]
    fn a_removal_deletes_the_named_keys_of_its_breaker_before_the_writes() {
        let part = |breaker: usize, key: u8| CheckpointKey::Part {
            breaker,
            part: Part::Key(vec![key]),
        };
        let file = TempFile::new();
        let storage = RedbStorage::create(&file.0).expect("the file is created");
        let (fence, _) = storage.open(7).expect("empty storage opens");
        let mut writes = vec![
            (CheckpointKey::unkeyed(0), Some(vec![0])),
            (CheckpointKey::unkeyed(1), Some(vec![0])),
        ];
        writes.extend((0..4).flat_map(|key| {
            [
                (part(0, key), Some(vec![key])),
                (part(1, key), Some(vec![key])),
            ]
        }));
        storage
            .commit(fence, vec![Batch::of(writes)])
            .expect("the fence commits");
        let below_two: crate::interpreter::tile_operators::KeyFilter =
            Arc::new(|key: &[u8]| key[0] < 2);
        storage
            .commit(
                fence,
                vec![Batch {
                    removals: vec![super::super::records::Removal {
                        breaker: 0,
                        covers: below_two,
                    }],
                    writes: vec![(part(0, 1), Some(vec![9]))],
                }],
            )
            .expect("the fence commits");
        let (_, records) = storage.open(7).expect("the same program opens");
        let mut expected: HashMap<CheckpointKey, Vec<u8>> = HashMap::from([
            (CheckpointKey::unkeyed(0), vec![0]),
            (CheckpointKey::unkeyed(1), vec![0]),
            (part(0, 1), vec![9]),
            (part(0, 2), vec![2]),
            (part(0, 3), vec![3]),
        ]);
        expected.extend((0..4).map(|key| (part(1, key), vec![key])));
        assert_eq!(records, expected);
    }

    /// A breaker's keyed parts, written, rewritten and deleted many times: the file holds the
    /// parts the latest commit left, each with its latest record, and stops growing.
    #[test]
    fn parts_are_rewritten_and_deleted_in_place_and_the_file_stays_bounded() {
        let part = |key: u8| CheckpointKey::Part {
            breaker: 0,
            part: Part::Key(vec![key]),
        };
        let file = TempFile::new();
        let storage = RedbStorage::create(&file.0).expect("the file is created");
        let (mut fence, _) = storage.open(7).expect("empty storage opens");
        let mut sizes = Vec::new();
        for round in 1..=200u8 {
            // Each round writes the parts below its count and deletes the rest.
            let count = round % 64;
            let batch = Batch::of(
                (0..64u8)
                    .map(|key| (part(key), (key < count).then(|| vec![round; 512])))
                    .chain([(CheckpointKey::unkeyed(0), Some(vec![round]))])
                    .collect(),
            );
            storage
                .commit(fence, vec![batch])
                .expect("the fence commits");
            let records;
            (fence, records) = storage.open(7).expect("the same program opens");
            assert_eq!(
                records.len(),
                1 + usize::from(count),
                "the unkeyed part and the parts below {count}, in round {round}"
            );
            assert!(
                records.values().all(|record| record[0] == round),
                "every record is of round {round}"
            );
            sizes.push(std::fs::metadata(&file.0).expect("the file exists").len());
        }
        // redb reuses the pages a commit frees, so the file stays near its size after the first
        // round rather than growing with the records written.
        assert!(
            sizes
                .iter()
                .all(|size| *size <= 2 * sizes[0].max(sizes[63])),
            "the file stays within twice its size at its largest early round: {sizes:?}"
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
        let (_, records) = storage.open(7).expect("the same program opens");
        records
    }

    /// A commit whose disk fails at any operation leaves either every record of the commit or none
    /// of them: on the disk as it stopped, and on the disk a crash leaves, which loses every change
    /// since the last sync.
    #[test]
    fn a_commit_is_all_or_nothing_wherever_its_disk_fails() {
        let before = HashMap::from([(CheckpointKey::unkeyed(0), vec![0])]);
        let batches: Vec<Batch> = (0..2)
            .map(|batch| {
                Batch::of(
                    (0..200)
                        .map(|key| (CheckpointKey::unkeyed(key), Some(vec![batch + 1; 512])))
                        .collect(),
                )
            })
            .collect();
        let after: HashMap<_, _> = (0..200)
            .map(|key| (CheckpointKey::unkeyed(key), vec![2; 512]))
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
            let (fence, _) = storage.open(7).expect("empty storage opens");
            storage
                .commit(fence, vec![record(0, 0)])
                .expect("the first commit succeeds");
            disk.left.store(failing, Ordering::SeqCst);
            let committed = storage.try_commit(fence, &batches);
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
        let storage =
            RedbStorage::with_backend(Shared(disk.clone())).expect("the storage is created");
        let writer = CheckpointCommitter::new(Arc::new(storage));
        let _ = writer.open(7).expect("empty storage opens");
        disk.left.store(0, Ordering::SeqCst);
        writer.write(record(0, 1)).expect("the write is queued");
        assert!(
            matches!(
                writer.wait_until_committed(),
                Err(CheckpointError::Storage(_))
            ),
            "a disk failure is answered, not raised"
        );
        assert!(writer.durable_through().is_none());
        assert!(matches!(
            writer.write(record(0, 2)),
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
                        .write(record(usize::from(value % 2), value))
                        .expect("the fence writes"),
                );
            }
            writer.wait_until_committed().expect("the storage commits");
            assert!(writer.durable_through() == last);
        }
        let writer = CheckpointCommitter::new(Arc::new(
            RedbStorage::create(&file.0).expect("the file reopens"),
        ));
        let records = writer.open(7).expect("the same program opens");
        assert_eq!(
            records,
            HashMap::from([
                (CheckpointKey::unkeyed(0), vec![4]),
                (CheckpointKey::unkeyed(1), vec![3]),
            ])
        );
    }
}
