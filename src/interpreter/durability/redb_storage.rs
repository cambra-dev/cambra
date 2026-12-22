//! One redb transaction covers every batch dequeued together. All logical
//! groups use the same physical lane. Record keys start with the immutable
//! graph entity ID, followed by a field and the source offset when present.
pub(crate) mod directory;
use std::collections::HashMap;
use std::path::Path;

use redb::{Database, ReadableTable, TableDefinition, WriteTransaction};

use super::committer::CheckpointStorage;
use super::records::{BREAKER, CheckpointId, Manifest, SINK, SOURCE, TRANSLATION};
use super::records::{Batch, CheckpointError, CheckpointFile, CheckpointKey, Partition};
use redb::ReadableTableMetadata;

/// Sync parent directories too. A previous attempt may have created an
/// ancestor and stopped before syncing its entry in its own parent.
pub(crate) fn create_directory(path: &Path) -> Result<(), CheckpointError> {
    std::fs::create_dir_all(path).map_err(storage)?;
    let absolute = path.canonicalize().map_err(storage)?;
    for parent in absolute.ancestors().skip(1) {
        std::fs::File::open(parent)
            .and_then(|f| f.sync_all())
            .map_err(storage)?;
    }
    Ok(())
}

const KEYED: u8 = 3;
type RecordKey<'a> = (CheckpointId, u8, &'a [u8]);
const ENTITIES: TableDefinition<CheckpointId, &[u8]> = TableDefinition::new("entities");
const RECORDS: TableDefinition<RecordKey<'static>, &[u8]> = TableDefinition::new("records");
const META: TableDefinition<&str, u64> = TableDefinition::new("meta");
const PROGRAM: &str = "program";

/// A [`CheckpointStorage`] in a redb database file (the module doc). A storage error in
/// [`open`](CheckpointStorage::open) or [`commit`](CheckpointStorage::commit) is answered as
/// [`CheckpointError::Storage`].
pub(crate) struct RedbStorage {
    database: Database,
    #[cfg(test)]
    pub(super) stop: usize,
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
        Ok(Self {
            database,
            #[cfg(test)]
            stop: 0,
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
            for batch in batches {
                for (owner, bounds) in &batch.ranges {
                    let id = (BREAKER, *owner as u64);
                    assert!(
                        !bounds.is_empty(),
                        "a physical removal range has ordered endpoints"
                    );
                    table.retain_in(
                        (id, KEYED, bounds.start().as_slice())
                            ..=(id, KEYED, bounds.end().as_slice()),
                        |_, _| false,
                    )?;
                }
                for (key, record) in &batch.writes {
                    let key = encode(key);
                    if let Some(record) = record {
                        table.insert(key, record.as_slice())?;
                    } else {
                        table.remove(key)?;
                    }
                    #[cfg(test)]
                    if self.stop == 1 {
                        std::process::exit(81)
                    }
                }
            }
        }
        #[cfg(test)]
        if self.stop == 2 {
            std::process::exit(82)
        }
        transaction.commit()?;
        #[cfg(test)]
        if self.stop == 3 {
            std::process::exit(83)
        }
        Ok(Ok(()))
    }
}

fn encode(key: &CheckpointKey) -> RecordKey<'_> {
    use CheckpointKey::*;
    match *key {
        State(i) => ((BREAKER, i as u64), 0, &[]),
        Released(i) => ((BREAKER, i as u64), 1, &[]),
        Identity(i) => ((BREAKER, i as u64), 2, &[]),
        Sink(i) => ((SINK, i as u64), 0, &[]),
        Translation(i) => ((TRANSLATION, i as u64), 0, &[]),
        Source(i) => ((SOURCE, i as u64), 0, &[]),
        Part(i, ref k) => ((BREAKER, i as u64), KEYED, k),
        Input(i, ref k) => ((SOURCE, i as u64), 1, k),
    }
}
fn decode(((entity, index), field, key): RecordKey<'_>) -> Option<CheckpointKey> {
    use CheckpointKey::*;
    let i = usize::try_from(index).ok()?;
    if (entity, field) == (SOURCE, 1) {
        return Some(Input(i, key.try_into().ok()?));
    }
    if (entity, field) == (BREAKER, KEYED) {
        return Some(Part(i, key.to_vec()));
    }
    if !key.is_empty() {
        return None;
    }
    Some(match (entity, field) {
        (BREAKER, 0) => State(i),
        (BREAKER, 1) => Released(i),
        (BREAKER, 2) => Identity(i),
        (SINK, 0) => Sink(i),
        (TRANSLATION, 0) => Translation(i),
        (SOURCE, 0) => Source(i),
        _ => return None,
    })
}
impl CheckpointStorage for RedbStorage {
    fn partition(&self, _: CheckpointFile) -> Partition {
        Partition::Data(0)
    }
    fn manifest(&self, graph: &Manifest, restoring: bool) -> Result<(), CheckpointError> {
        let tx = self.begin().map_err(storage)?;
        {
            let mut entities = tx.open_table(ENTITIES).map_err(storage)?;
            let mut meta = tx.open_table(META).map_err(storage)?;
            let count = meta.get("entities").map_err(storage)?.map(|v| v.value());
            if let Some(count) = count {
                if count != graph.len() as u64 || entities.len().map_err(storage)? != count {
                    return Err(CheckpointError::Mismatch(
                        "different checkpoint entity count".into(),
                    ));
                }
                for (id, expected) in graph {
                    if !entities
                        .get(*id)
                        .map_err(storage)?
                        .is_some_and(|v| v.value() == expected.as_slice())
                    {
                        return Err(CheckpointError::Mismatch(
                            format!("different checkpoint entity {id:?}").into(),
                        ));
                    }
                }
                return Ok(());
            }
            if restoring
                || !entities.is_empty().map_err(storage)?
                || !tx
                    .open_table(RECORDS)
                    .map_err(storage)?
                    .is_empty()
                    .map_err(storage)?
            {
                return Err(CheckpointError::Mismatch(
                    "missing graph for existing records".into(),
                ));
            }
            for (id, identity) in graph {
                entities.insert(*id, identity.as_slice()).map_err(storage)?;
            }
            meta.insert("entities", graph.len() as u64)
                .map_err(storage)?;
        }
        tx.commit().map_err(storage)
    }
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
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn entity_ids_separate_equal_indices_across_record_kinds() {
        use CheckpointKey::*;
        for k in [
            Source(0),
            Input(0, [0; 8]),
            Input(0, [255; 8]),
            Translation(0),
            Sink(0),
            State(0),
            Released(0),
            Identity(0),
            Part(0, vec![]),
            Part(0, vec![0, 255, 1]),
            State(usize::MAX),
        ] {
            assert_eq!(decode(encode(&k)), Some(k));
        }
        assert_eq!(decode(((BREAKER, 1), 0, &[1; 8])), None);
        assert_eq!(decode(((SOURCE, 1), 2, &[0; 8])), None);
    }

    #[test]
    fn bounded_removals_precede_replacements_in_each_batch() {
        use CheckpointKey::{Part, State};
        let path = TempFile::new();
        let db = RedbStorage::create(&path.0).unwrap();
        db.open(7).unwrap();
        let keys = [
            State(0),
            Part(0, vec![]),
            Part(0, vec![1]),
            Part(0, vec![1, 0]),
            Part(0, vec![2]),
            Part(0, vec![2, 0]),
            Part(1, vec![1]),
        ];
        let seed = Batch::of(keys.iter().cloned().map(|k| (k, Some(vec![0]))).collect());
        let replace = Batch {
            ranges: vec![(0, vec![1]..=vec![2])],
            writes: vec![(Part(0, vec![1]), Some(vec![9]))],
        };
        let remove = Batch::of(vec![(Part(0, vec![2, 0]), None)]);
        db.commit(Partition::Data(0), vec![seed, replace, remove])
            .unwrap();
        drop(db);
        let saved = RedbStorage::create(&path.0).unwrap().open(7).unwrap();
        assert_eq!(
            saved,
            HashMap::from([
                (State(0), vec![0]),
                (Part(0, vec![]), vec![0]),
                (Part(0, vec![1]), vec![9]),
                (Part(1, vec![1]), vec![0])
            ]),
            "an inclusive range deletes only its owner's keys before replacements and later point deletions"
        );
    }

    #[test]
    fn reopening_validates_the_entire_graph_and_preserves_write_order() {
        let db = TempFile::new();
        let graph = Manifest::from([((BREAKER, 0), vec![1]), ((SINK, 0), vec![2])]);
        let initial = RedbStorage::create(&db.0).unwrap();
        assert!(initial.open(7).unwrap().is_empty());
        initial.manifest(&graph, false).unwrap();
        let k = CheckpointKey::State(0);
        let write = |v| Batch::of(vec![(k.clone(), v)]);
        initial
            .commit(
                Partition::Data(0),
                vec![write(Some(vec![2])), write(None), write(Some(vec![3]))],
            )
            .unwrap();
        drop(initial);
        let resumed = RedbStorage::create(&db.0).unwrap();
        assert!(matches!(
            resumed.open(8),
            Err(CheckpointError::OtherProgram)
        ));
        assert_eq!(resumed.open(7).unwrap()[&k], vec![3]);
        let mut changed = graph.clone();
        changed.insert((SINK, 0), vec![4]);
        assert!(resumed.manifest(&changed, true).is_err());
        changed.remove(&(SINK, 0));
        assert!(resumed.manifest(&changed, true).is_err());
        resumed.manifest(&graph, true).unwrap();
        resumed
            .commit(Partition::Data(0), vec![write(None)])
            .unwrap();
        assert!(resumed.open(7).unwrap().is_empty());
    }
}
