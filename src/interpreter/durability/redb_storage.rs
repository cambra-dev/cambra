//! A [`CheckpointStorage`] in a directory of redb database files: the checkpoint storage a
//! [`CheckpointCommitter`](super::CheckpointCommitter) writes to disk (`docs/durability.md`, "The
//! implementation").
//!
//! The directory holds `run.redb`, the run's file, and one record file per [`CheckpointFile`]:
//! `group-<n>.redb` for the group of the breaker at position `n`, and `sink-<i>.redb` for the root
//! at index `i`, each created at its first commit. A record file holds a `records` table, which
//! maps an encoded [`CheckpointKey`] to the key's latest durable record ([`encode`]). The parts of
//! one breaker are one contiguous range of keys, its unkeyed part first. A commit writes each part
//! a batch writes in place and deletes each part a batch deletes, so a file holds one record per
//! part its breakers hold, or the root's one record.
//!
//! Every file holds a `meta` table, which maps `"format"` to the version of the key encoding
//! ([`KEY_FORMAT`]). An open refuses a file that holds records in no format or in another format,
//! rather than decoding keys it did not encode. The run's file holds no records. Its `meta` also
//! maps `"program"` to the digest of the program the first open recorded.
//!
//! Each file commits independently with immediate durability. An interrupted commit survives in
//! full or leaves the previous records intact.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};

use redb::{Database, ReadableTable, ReadableTableMetadata, TableDefinition, WriteTransaction};

use super::committer::CheckpointStorage;
use super::records::{Batch, CheckpointError, CheckpointFile, CheckpointKey};
use crate::interpreter::tile_operators::Part;

const RECORDS: TableDefinition<&[u8], &[u8]> = TableDefinition::new("records");
const META: TableDefinition<&str, u64> = TableDefinition::new("meta");
const PROGRAM: &str = "program";
const FORMAT: &str = "format";
/// The version of the key encoding ([`encode`]) that `meta` records under `"format"`.
const KEY_FORMAT: u64 = 1;
/// The name of the run's file in the directory.
const RUN_FILE: &str = "run.redb";
/// The extension a record file has while it is created ([`RedbStorage::create_file`]).
const CREATING: &str = "creating";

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

/// A [`CheckpointStorage`] in a directory of redb files (the module doc). A storage error in
/// [`open`](CheckpointStorage::open) or [`commit`](CheckpointStorage::commit) is answered as
/// [`CheckpointError::Storage`].
pub(crate) struct RedbStorage {
    /// The run's file, which holds the program's digest and the key format, and no records.
    run: Arc<RedbFile>,
    /// The directory, `None` where every record is in the run's file (a test's storage over one
    /// backend).
    directory: Option<PathBuf>,
    // shared-state-ok: the storage's open record files, which every commit thread reaches; no
    // operator reads it.
    files: Mutex<HashMap<CheckpointFile, Arc<FileSlot>>>,
}

type FileSlot = std::sync::OnceLock<Result<Arc<RedbFile>, CheckpointError>>;

/// One redb file of the storage.
struct RedbFile {
    database: Database,
}

/// What a transaction of the storage answers: a storage error, or else the [`CheckpointStorage`]
/// answer.
type Stored<T> = Result<Result<T, CheckpointError>, redb::Error>;

impl RedbStorage {
    /// The storage in the directory at `path`, created empty where the directory or its run's file
    /// does not exist.
    pub(crate) fn create(path: impl AsRef<Path>) -> Result<Self, CheckpointError> {
        let directory = path.as_ref().to_path_buf();
        let missing: Vec<_> = directory
            .ancestors()
            .take_while(|p| !p.as_os_str().is_empty() && !p.exists())
            .collect();
        std::fs::create_dir_all(&directory).map_err(storage)?;
        for path in missing {
            let parent = path
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or(Path::new("."));
            std::fs::File::open(parent)
                .and_then(|dir| dir.sync_all())
                .map_err(storage)?;
        }
        let run = Arc::new(RedbFile::create(&directory.join(RUN_FILE)).map_err(storage)?);
        std::fs::File::open(&directory)
            .and_then(|dir| dir.sync_all())
            .map_err(storage)?;
        Ok(Self {
            run,
            directory: Some(directory),
            files: Mutex::new(HashMap::new()),
        })
    }

    /// The storage over `backend`, created empty where the backend holds no database, which holds
    /// the records of every file.
    #[cfg(test)]
    fn with_backend(backend: impl redb::StorageBackend) -> Result<Self, redb::DatabaseError> {
        Ok(Self {
            run: Arc::new(RedbFile {
                database: Database::builder().create_with_backend(backend)?,
            }),
            directory: None,
            files: Mutex::new(HashMap::new()),
        })
    }

    /// The name of `file`'s file in the directory.
    fn file_name(file: CheckpointFile) -> String {
        match file {
            CheckpointFile::Group(head) => format!("group-{head}.redb"),
            CheckpointFile::Sink(root) => format!("sink-{root}.redb"),
        }
    }

    /// The file a name in the directory names, `None` for any other name.
    fn file_of(name: &str) -> Option<CheckpointFile> {
        let stem = name.strip_suffix(".redb")?;
        if let Some(head) = stem.strip_prefix("group-") {
            return head.parse().ok().map(CheckpointFile::Group);
        }
        stem.strip_prefix("sink-")?
            .parse()
            .ok()
            .map(CheckpointFile::Sink)
    }

    /// The redb file that holds `file`'s records, opened or created at its first use. Without a
    /// directory, the run's file holds every record.
    fn file(&self, file: CheckpointFile) -> Result<Arc<RedbFile>, CheckpointError> {
        let Some(directory) = &self.directory else {
            return Ok(self.run.clone());
        };
        let slot = self
            .files
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .entry(file)
            .or_default()
            .clone();
        slot.get_or_init(|| {
            let path = directory.join(Self::file_name(file));
            if path.try_exists().map_err(storage)? {
                Database::open(path)
                    .map(|database| Arc::new(RedbFile { database }))
                    .map_err(storage)
            } else {
                Self::create_file(directory, &path)
                    .map(Arc::new)
                    .map_err(storage)
            }
        })
        .clone()
    }

    /// Create the record file at `path` in `directory`, where none exists yet. redb writes a new
    /// file's header before `Database::create` returns, so a crash inside the call can leave a file
    /// redb refuses. The file is created under a temporary name and renamed into place, and the
    /// directory is synced, so the file's name names a whole database once its first commit is
    /// durable. An open removes what a crash left under the temporary name
    /// ([`try_open`](Self::try_open)).
    fn create_file(directory: &Path, path: &Path) -> Result<RedbFile, redb::Error> {
        let creating = path.with_extension(CREATING);
        let file = RedbFile::create(&creating)?;
        std::fs::rename(&creating, path).map_err(redb::StorageError::Io)?;
        std::fs::File::open(directory)
            .and_then(|directory| directory.sync_all())
            .map_err(redb::StorageError::Io)?;
        Ok(file)
    }

    /// [`CheckpointStorage::open`], with a storage error answered rather than raised.
    fn try_open(&self, program: u64) -> Stored<HashMap<CheckpointKey, Vec<u8>>> {
        let transaction = self.run.begin()?;
        let mut records = match RedbFile::try_open_run(&transaction, program)? {
            Ok(opened) => opened,
            Err(refused) => return Ok(Err(refused)),
        };
        if let Some(directory) = &self.directory {
            let mut found = Vec::new();
            for entry in std::fs::read_dir(directory).map_err(redb::StorageError::Io)? {
                let entry = entry.map_err(redb::StorageError::Io)?;
                let name = entry.file_name();
                if let Some(file) = name.to_str().and_then(Self::file_of) {
                    if name.to_str() != Some(&Self::file_name(file)) {
                        return Ok(Err(CheckpointError::Mismatch(
                            format!("noncanonical checkpoint filename {name:?}").into(),
                        )));
                    }
                    found.push(file);
                } else if entry.path().extension().is_some_and(|ext| ext == CREATING)
                    && let Some(file) = entry
                        .path()
                        .with_extension("redb")
                        .file_name()
                        .and_then(|n| n.to_str())
                        .and_then(Self::file_of)
                    && Path::new(&Self::file_name(file)).with_extension(CREATING)
                        == Path::new(&name)
                {
                    // A record file a crash cut off while creating it holds no commit.
                    std::fs::remove_file(entry.path()).map_err(redb::StorageError::Io)?;
                }
            }
            found.sort_unstable();
            for found in found {
                let file = match self.file(found) {
                    Ok(file) => file,
                    Err(failed) => return Ok(Err(failed)),
                };
                let held = match file.try_open_records()? {
                    Ok(held) => held,
                    Err(refused) => return Ok(Err(refused)),
                };
                for (key, record) in held {
                    if records.insert(key.clone(), record).is_some() {
                        return Ok(Err(CheckpointError::Mismatch(
                            format!("two files hold a record of {key:?}").into(),
                        )));
                    }
                }
            }
        }
        transaction.commit()?;
        Ok(Ok(records))
    }

    /// [`CheckpointStorage::commit`], with a storage error answered rather than raised. The batches
    /// are one write transaction of `file`'s file, so a crash keeps all of them or none, and the
    /// latest write of each key wins.
    fn try_commit(&self, file: CheckpointFile, batches: &[Batch]) -> Stored<()> {
        let file = match self.file(file) {
            Ok(file) => file,
            Err(failed) => return Ok(Err(failed)),
        };
        file.try_commit(batches)
    }
}

impl RedbFile {
    /// The file at `path`, created empty where it does not exist.
    fn create(path: &Path) -> Result<Self, redb::DatabaseError> {
        Ok(Self {
            database: Database::create(path)?,
        })
    }

    /// A write transaction that is durable once its commit returns.
    fn begin(&self) -> Result<WriteTransaction, redb::Error> {
        let mut transaction = self.database.begin_write()?;
        transaction.set_durability(redb::Durability::Immediate)?;
        Ok(transaction)
    }

    /// Open the run's file for `program`: refuse another program or format, and answer the
    /// records.
    fn try_open_run(
        transaction: &WriteTransaction,
        program: u64,
    ) -> Stored<HashMap<CheckpointKey, Vec<u8>>> {
        let records = {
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
            meta.insert(PROGRAM, program)?;
            meta.insert(FORMAT, KEY_FORMAT)?;
            match read_records(transaction)? {
                Ok(records) => records,
                Err(error) => return Ok(Err(error)),
            }
        };
        Ok(Ok(records))
    }

    /// Open a record file: refuse a file whose records are in no format or another format, and
    /// answer its records.
    fn try_open_records(&self) -> Stored<HashMap<CheckpointKey, Vec<u8>>> {
        let transaction = self.begin()?;
        let records = {
            let mut meta = transaction.open_table(META)?;
            let format = meta.get(FORMAT)?.map(|format| format.value());
            let holds_records = !transaction.open_table(RECORDS)?.is_empty()?;
            if format.is_some_and(|format| format != KEY_FORMAT)
                || (holds_records && format.is_none())
            {
                return Ok(Err(CheckpointError::OtherFormat));
            }
            meta.insert(FORMAT, KEY_FORMAT)?;
            match read_records(&transaction)? {
                Ok(records) => records,
                Err(error) => return Ok(Err(error)),
            }
        };
        transaction.commit()?;
        Ok(Ok(records))
    }

    /// Write `batches` in one write transaction. A new file records its key format with the first
    /// commit.
    fn try_commit(&self, batches: &[Batch]) -> Stored<()> {
        let transaction = self.begin()?;
        {
            transaction.open_table(META)?.insert(FORMAT, KEY_FORMAT)?;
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
                        let Some(decoded) = decode(key.value()) else {
                            return Ok(Err(CheckpointError::Mismatch(
                                "unknown redb checkpoint key encoding".into(),
                            )));
                        };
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

/// The records a transaction's `records` table holds.
fn read_records(transaction: &WriteTransaction) -> Stored<HashMap<CheckpointKey, Vec<u8>>> {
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
    Ok(Ok(records))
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

/// The key encoded by this version of the storage.
fn decode(bytes: &[u8]) -> Option<CheckpointKey> {
    let (&tag, rest) = bytes.split_first()?;
    let (number, rest) = rest.split_first_chunk::<8>()?;
    let index = usize::try_from(u64::from_be_bytes(*number)).ok()?;
    match (tag, rest.split_first()) {
        (SINK, None) => Some(CheckpointKey::Sink(index)),
        (PART, Some((&UNKEYED, []))) => Some(CheckpointKey::unkeyed(index)),
        (PART, Some((&IDENTITY, []))) => Some(CheckpointKey::Identity(index)),
        (PART, Some((&RELEASED, []))) => Some(CheckpointKey::Released(index)),
        (PART, Some((&KEYED, key))) => Some(CheckpointKey::Part {
            breaker: index,
            part: Part::Key(key.to_vec()),
        }),
        _ => None,
    }
}

impl CheckpointStorage for RedbStorage {
    fn open(&self, program: u64) -> Result<HashMap<CheckpointKey, Vec<u8>>, CheckpointError> {
        self.try_open(program).map_err(storage)?
    }

    fn commit(&self, file: CheckpointFile, batches: Vec<Batch>) -> Result<(), CheckpointError> {
        self.try_commit(file, &batches).map_err(storage)?
    }
}

/// A failure of the redb database, as a [`CheckpointError`].
fn storage(failed: impl std::fmt::Display) -> CheckpointError {
    CheckpointError::Storage(failed.to_string().into())
}

/// A directory path in the system's temporary directory that no other test names, and whose
/// directory the drop removes.
#[cfg(test)]
pub(crate) struct TempDirectory(pub(crate) PathBuf);

#[cfg(test)]
impl TempDirectory {
    /// A fresh path. A directory left there by an earlier process with the same id is removed.
    pub(crate) fn new() -> Self {
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "cambra-redb-storage-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        ));
        let _ = std::fs::remove_dir_all(&path);
        Self(path)
    }

    /// A fresh directory holding a copy of each file of this one.
    pub(crate) fn copy(&self) -> Self {
        let copy = Self::new();
        std::fs::create_dir_all(&copy.0).expect("the copy's directory is created");
        for entry in std::fs::read_dir(&self.0).expect("the directory reads") {
            let entry = entry.expect("the directory reads");
            std::fs::copy(entry.path(), copy.0.join(entry.file_name()))
                .expect("a checkpoint file copies");
        }
        copy
    }
}

#[cfg(test)]
impl Drop for TempDirectory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use redb::{ReadableTable, StorageBackend};

    use super::{RedbStorage, TempDirectory, decode, encode};
    use crate::interpreter::durability::committer::{CheckpointCommitter, CheckpointStorage};
    use crate::interpreter::durability::records::{
        Batch, CheckpointError, CheckpointFile, CheckpointKey,
    };

    /// The file most test batches go to.
    const FILE: CheckpointFile = CheckpointFile::Group(0);
    use crate::interpreter::tile_operators::Part;

    fn record(key: usize, value: u8) -> Batch {
        Batch::of(vec![(CheckpointKey::unkeyed(key), Some(vec![value]))])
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

    /// Each file's records survive reopening the directory, each in its own file, and an open
    /// answers the records of every file.
    #[test]
    fn records_survive_reopening_the_directory_each_in_its_files() {
        let directory = TempDirectory::new();
        {
            let storage = RedbStorage::create(&directory.0).expect("the directory is created");
            let records = storage.open(7).expect("empty storage opens");
            assert!(records.is_empty());
            storage
                .commit(FILE, vec![record(0, 1), record(0, 3)])
                .expect("the storage commits");
            storage
                .commit(CheckpointFile::Group(5), vec![record(5, 4)])
                .expect("the storage commits");
            storage
                .commit(
                    CheckpointFile::Sink(0),
                    vec![Batch::of(vec![(CheckpointKey::Sink(0), Some(vec![2]))])],
                )
                .expect("the storage commits");
        }
        let mut names: Vec<String> = std::fs::read_dir(&directory.0)
            .expect("the directory reads")
            .map(|entry| {
                entry
                    .expect("the directory reads")
                    .file_name()
                    .into_string()
                    .expect("a file name is UTF-8")
            })
            .collect();
        names.sort();
        assert_eq!(
            names,
            ["group-0.redb", "group-5.redb", "run.redb", "sink-0.redb"]
        );
        let storage = RedbStorage::create(&directory.0).expect("the directory reopens");
        let records = storage.open(7).expect("the same program opens");
        assert_eq!(
            records,
            HashMap::from([
                (CheckpointKey::unkeyed(0), vec![3]),
                (CheckpointKey::unkeyed(5), vec![4]),
                (CheckpointKey::Sink(0), vec![2]),
            ]),
            "each key keeps the latest record of its file"
        );
    }

    #[test]
    fn opening_an_unknown_key_format_refuses_the_run_before_recording_its_program() {
        let file = TempDirectory::new();
        let storage = RedbStorage::create(&file.0).unwrap();
        let raw_key = [u8::MAX; 10];
        let tx = storage.run.begin().unwrap();
        tx.open_table(super::RECORDS)
            .unwrap()
            .insert(raw_key.as_slice(), &[17_u8][..])
            .unwrap();
        tx.commit().unwrap();
        assert!(
            matches!(storage.open(9), Err(CheckpointError::Mismatch(_))),
            "opening an unknown format returns a checkpoint mismatch"
        );
        let tx = storage.run.begin().unwrap();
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
    fn opening_removes_only_unpublished_checkpoint_files() {
        let directory = TempDirectory::new();
        let storage = RedbStorage::create(&directory.0).unwrap();
        for name in ["group-1.creating", "sink-0.creating", "notes.creating"] {
            std::fs::write(directory.0.join(name), b"unfinished").unwrap();
        }
        storage.open(7).unwrap();
        for name in ["group-1.creating", "sink-0.creating"] {
            assert!(
                !directory.0.join(name).exists(),
                "opening discards the unpublished {name}"
            );
        }
        assert_eq!(
            std::fs::read(directory.0.join("notes.creating")).unwrap(),
            b"unfinished"
        );
    }

    #[test]
    fn refusing_a_record_file_leaves_the_program_unclaimed() {
        let directory = TempDirectory::new();
        let storage = RedbStorage::create(&directory.0).unwrap();
        let file = storage.file(FILE).unwrap();
        let transaction = file.begin().unwrap();
        transaction
            .open_table(super::META)
            .unwrap()
            .insert(super::FORMAT, super::KEY_FORMAT + 1)
            .unwrap();
        transaction.commit().unwrap();
        assert!(matches!(storage.open(9), Err(CheckpointError::OtherFormat)));
        let transaction = storage.run.begin().unwrap();
        assert!(
            transaction
                .open_table(super::META)
                .unwrap()
                .get(super::PROGRAM)
                .unwrap()
                .is_none(),
            "validating all group files precedes recording the program"
        );
    }

    #[test]
    fn a_storage_refuses_another_program() {
        let file = TempDirectory::new();
        let storage = RedbStorage::create(&file.0).expect("the directory is created");
        let _ = storage.open(7).expect("empty storage opens");
        assert!(matches!(
            storage.open(8),
            Err(CheckpointError::OtherProgram)
        ));
        storage
            .commit(FILE, vec![record(0, 1)])
            .expect("a refused open leaves the storage as it was");
        drop(storage);
        let storage = RedbStorage::create(&file.0).expect("the directory reopens");
        assert!(
            matches!(storage.open(8), Err(CheckpointError::OtherProgram)),
            "the program persists across reopening"
        );
    }

    /// A file that holds a program and no key format, or another key format, holds keys in an
    /// encoding the storage does not decode, and an open refuses it before reading a key.
    #[test]
    fn a_storage_refuses_a_file_without_its_key_format() {
        let file = TempDirectory::new();
        let storage = RedbStorage::create(&file.0).expect("the directory is created");
        let _ = storage.open(7).expect("empty storage opens");
        storage
            .commit(FILE, vec![record(0, 1)])
            .expect("the record commits");
        let transaction = storage.run.begin().expect("a write transaction begins");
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
        let transaction = storage.run.begin().expect("a write transaction begins");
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
        let file = TempDirectory::new();
        let storage = RedbStorage::create(&file.0).expect("the directory is created");
        let _ = storage.open(7).expect("empty storage opens");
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
            .commit(FILE, vec![Batch::of(writes)])
            .expect("the storage commits");
        let below_two: crate::interpreter::tile_operators::KeyFilter =
            Arc::new(|key: &[u8]| key[0] < 2);
        storage
            .commit(
                FILE,
                vec![Batch {
                    removals: vec![super::super::records::Removal {
                        breaker: 0,
                        covers: below_two,
                    }],
                    writes: vec![(part(0, 1), Some(vec![9]))],
                }],
            )
            .expect("the storage commits");
        let records = storage.open(7).expect("the same program opens");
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
        let file = TempDirectory::new();
        let storage = RedbStorage::create(&file.0).expect("the directory is created");
        let _ = storage.open(7).expect("empty storage opens");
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
                .commit(FILE, vec![batch])
                .expect("the storage commits");
            let records = storage.open(7).expect("the same program opens");
            assert_eq!(
                records.len(),
                1 + usize::from(count),
                "the unkeyed part and the parts below {count}, in round {round}"
            );
            assert!(
                records.values().all(|record| record[0] == round),
                "every record is of round {round}"
            );
            sizes.push(
                std::fs::metadata(file.0.join("group-0.redb"))
                    .expect("the file exists")
                    .len(),
            );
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
    #[derive(Debug)]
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
            let _ = storage.open(7).expect("empty storage opens");
            storage
                .commit(FILE, vec![record(0, 0)])
                .expect("the first commit succeeds");
            disk.left.store(failing, Ordering::SeqCst);
            let committed = storage.try_commit(FILE, &batches);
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
            .write(FILE, record(0, 1), vec![])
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
            writer.write(FILE, record(0, 2), vec![]),
            Err(CheckpointError::Storage(_))
        ));
    }

    #[test]
    fn records_written_through_the_writer_thread_survive_reopening_the_file() {
        let file = TempDirectory::new();
        {
            let storage = Arc::new(RedbStorage::create(&file.0).expect("the directory is created"));
            let writer = CheckpointCommitter::new(storage);
            let _ = writer.open(7).expect("empty storage opens");
            let mut last = None;
            for value in 0..5 {
                last = Some(
                    writer
                        .write(FILE, record(usize::from(value % 2), value), vec![])
                        .expect("the committer takes the write"),
                );
            }
            writer.wait_until_committed().expect("the storage commits");
            assert!(last.is_some_and(|last| last.durable()));
        }
        let writer = CheckpointCommitter::new(Arc::new(
            RedbStorage::create(&file.0).expect("the directory reopens"),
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
