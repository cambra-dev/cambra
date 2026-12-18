//! Exercise an immediate redb transaction with the checkpoint record keys.
//! The child exits inside the storage thread without running destructors.
use std::collections::HashMap;
use std::path::Path;

use redb::{Database, ReadableTable, TableDefinition, WriteTransaction};

use super::committer::CheckpointCommitter;
use super::committer::CheckpointStorage;
use super::records::{Batch, CheckpointError, CheckpointFile, CheckpointKey, Partition};
use std::sync::Arc;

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
    stop: usize,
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
        Ok(Self { database, stop: 0 })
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
            for (i, (key, record)) in batches.iter().flat_map(|b| &b.writes).enumerate() {
                let key = encode(key);
                if let Some(record) = record {
                    table.insert(key.as_slice(), record.as_slice())?;
                } else {
                    table.remove(key.as_slice())?;
                }
                if self.stop == 1 && i == 0 {
                    std::process::exit(81)
                }
            }
        }
        if self.stop == 2 {
            std::process::exit(82)
        }
        transaction.commit()?;
        if self.stop == 3 {
            std::process::exit(83)
        }
        Ok(Ok(()))
    }
}

fn encode(key: &CheckpointKey) -> [u8; 9] {
    let (tag, index) = match key {
        CheckpointKey::State(index) => (BREAKER, index),
        CheckpointKey::Sink(index) => (SINK, index),
        CheckpointKey::Released(index) => (2, index),
        _ => panic!("only breaker, input and sink records in this fixture"),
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
        BREAKER => Some(CheckpointKey::State(index)),
        SINK => Some(CheckpointKey::Sink(index)),
        2 => Some(CheckpointKey::Released(index)),
        _ => None,
    }
}

impl CheckpointStorage for RedbStorage {
    fn open(&self, program: u64) -> Result<HashMap<CheckpointKey, Vec<u8>>, CheckpointError> {
        self.try_open(program).map_err(storage)?
    }

    fn commit(&self, _: Partition, batches: Vec<Batch>) -> Result<(), CheckpointError> {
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

pub(crate) type Frame = (Vec<(Vec<u8>, Vec<u8>)>, Vec<u8>);
fn write(path: &Path, frame: &Frame, stop: usize) {
    let mut storage = RedbStorage::create(path).unwrap();
    storage.stop = stop;
    let committer = CheckpointCommitter::new(Arc::new(storage));
    let old = committer.open(1125).unwrap();
    let mut batch = Batch::default();
    for (i, (state, release)) in frame.0.iter().enumerate() {
        batch
            .writes
            .push((CheckpointKey::State(i), Some(state.clone())));
        batch
            .writes
            .push((CheckpointKey::Released(i), Some(release.clone())));
    }
    batch
        .writes
        .push((CheckpointKey::Sink(0), Some(frame.1.clone())));
    if stop == 1 {
        let changed = batch
            .writes
            .iter()
            .position(|(key, data)| old.get(key) != data.as_ref())
            .expect("the interrupted write changes the previous checkpoint");
        batch.writes.swap(0, changed);
    }
    committer.write(CheckpointFile::Group(0), batch).unwrap();
    committer.wait_until_committed().unwrap();
}

#[test]
#[ignore = "launched by the crash test with a private file"]
fn crash_child() {
    let Some(path) = std::env::var_os("CAMBRA_CUT_FILE") else {
        return;
    };
    let frame = postcard::from_bytes::<Frame>(
        &std::fs::read(std::env::var_os("CAMBRA_CUT_FRAME").unwrap()).unwrap(),
    )
    .unwrap();
    let stop = std::env::var("CAMBRA_CUT_STOP").unwrap().parse().unwrap();
    write(Path::new(&path), &frame, stop);
    panic!("the child must terminate inside the storage commit")
}

pub(crate) fn crash(previous: &Frame, next: &Frame, stop: usize) -> Frame {
    let db = TempFile::new();
    let frame = TempFile::new();
    write(&db.0, previous, 0);
    std::fs::write(&frame.0, postcard::to_allocvec(next).unwrap()).unwrap();
    let child = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "interpreter::durability::disk_cuts::crash_child",
            "--ignored",
        ])
        .env("CAMBRA_CUT_FILE", &db.0)
        .env("CAMBRA_CUT_FRAME", &frame.0)
        .env("CAMBRA_CUT_STOP", stop.to_string())
        .output()
        .unwrap();
    assert_eq!(
        child.status.code(),
        Some(80 + stop as i32),
        "the child reached the intended crash point: {child:?}"
    );
    let mut records = RedbStorage::create(&db.0).unwrap().open(1125).unwrap();
    let parts = (0..next.0.len())
        .map(|i| {
            (
                records.remove(&CheckpointKey::State(i)).unwrap(),
                records.remove(&CheckpointKey::Released(i)).unwrap(),
            )
        })
        .collect();
    let result = (parts, records.remove(&CheckpointKey::Sink(0)).unwrap());
    assert!(records.is_empty());
    assert_eq!(
        &result,
        if stop == 3 { next } else { previous },
        "a transaction restores one whole durable cut"
    );
    result
}
