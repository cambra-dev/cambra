//! Storage assigns one lane to an entire logical owner. The run file holds
//! the graph and layout. Each data file has its own redb transaction stream.
use super::{BREAKER, ENTITIES};
use super::{
    Batch, CheckpointError, CheckpointFile, CheckpointKey, CheckpointStorage, HashMap, META,
    Manifest, PROGRAM, Partition, Path, RECORDS, ReadableTableMetadata, RedbStorage, storage,
};
use crate::interpreter::tile_operators::checkpoint;
use redb::ReadableTable;
use std::fs;

pub(crate) struct Directory {
    run: RedbStorage,
    data: Vec<RedbStorage>,
    initialized: bool,
}

fn mismatch(message: &str) -> CheckpointError {
    CheckpointError::Mismatch(message.into())
}

const COUNT: &str = "partitions";
const INDEX: &str = "partition";

impl Directory {
    pub(crate) fn create(path: &Path) -> Result<Self, CheckpointError> {
        Self::sharded(path, 1)
    }

    pub(crate) fn sharded(path: &Path, count: usize) -> Result<Self, CheckpointError> {
        assert!(
            count > 0,
            "checkpoint groups require at least one data partition"
        );
        super::create_directory(path)?;
        let run = RedbStorage::create(path.join("run.redb"))?;
        let tx = run.begin().map_err(storage)?;
        let recorded = tx
            .open_table(META)
            .map_err(storage)?
            .get(COUNT)
            .map_err(storage)?
            .map(|v| v.value());
        if recorded.is_some_and(|n| n != count as u64) {
            return Err(mismatch("different number of checkpoint partitions"));
        }
        if !tx
            .open_table(RECORDS)
            .map_err(storage)?
            .is_empty()
            .map_err(storage)?
        {
            return Err(mismatch("unexpected mutable records in the run file"));
        }
        let initialized = recorded.is_some();
        drop(tx);
        let mut present = vec![false; count];
        for entry in fs::read_dir(path).map_err(storage)? {
            let name = entry.map_err(storage)?.file_name();
            let Some(name) = name.to_str() else { continue };
            if !name.starts_with("data-") || !name.ends_with(".redb") {
                continue;
            }
            let i = name[5..name.len() - 5]
                .parse::<usize>()
                .map_err(|_| mismatch("invalid data file name"))?;
            if i >= count || name != format!("data-{i}.redb") {
                return Err(mismatch("unexpected checkpoint partition"));
            }
            present[i] = true;
        }
        if initialized && present.contains(&false) {
            return Err(mismatch("missing checkpoint partition"));
        }
        let mut data = Vec::with_capacity(count);
        for i in 0..count {
            let file = RedbStorage::create(path.join(format!("data-{i}.redb")))?;
            let tx = file.begin().map_err(storage)?;
            {
                let mut meta = tx.open_table(META).map_err(storage)?;
                let position = meta.get(INDEX).map_err(storage)?.map(|v| v.value());
                if position.is_some_and(|n| n != i as u64) || (initialized && position.is_none()) {
                    return Err(mismatch("missing or misplaced checkpoint partition"));
                }
                if !initialized
                    && !tx
                        .open_table(RECORDS)
                        .map_err(storage)?
                        .is_empty()
                        .map_err(storage)?
                {
                    return Err(mismatch(
                        "data records without a published checkpoint layout",
                    ));
                }
                if position.is_none() {
                    meta.insert(INDEX, i as u64).map_err(storage)?;
                }
            }
            tx.commit().map_err(storage)?;
            data.push(file);
        }
        Ok(Self {
            run,
            data,
            initialized,
        })
    }
}

impl CheckpointStorage for Directory {
    fn partition(&self, owner: CheckpointFile) -> Partition {
        let id = match owner {
            CheckpointFile::Group(i)
            | CheckpointFile::Sink(i)
            | CheckpointFile::Translation(i)
            | CheckpointFile::Source(i) => i,
        };
        Partition::Data(id % self.data.len())
    }
    fn manifest(&self, graph: &Manifest, restoring: bool) -> Result<(), CheckpointError> {
        self.run.manifest(graph, restoring)
    }
    fn open(&self, program: u64) -> Result<HashMap<CheckpointKey, Vec<u8>>, CheckpointError> {
        let tx = self.run.begin().map_err(storage)?;
        {
            let mut meta = tx.open_table(META).map_err(storage)?;
            let saved = meta.get(PROGRAM).map_err(storage)?.map(|v| v.value());
            if saved.is_some_and(|p| p != program) {
                return Err(CheckpointError::OtherProgram);
            }
            if self.initialized && saved.is_none() {
                return Err(mismatch("missing program identity"));
            }
            meta.insert(PROGRAM, program).map_err(storage)?;
            meta.insert(COUNT, self.data.len() as u64)
                .map_err(storage)?;
        }
        let mut records = HashMap::new();
        // A member's own ID can differ from its group's head. Recover
        // the routing table once, before forgetting the physical file.
        let mut heads = HashMap::new();
        if self.data.len() > 1 {
            for entry in tx
                .open_table(ENTITIES)
                .map_err(storage)?
                .iter()
                .map_err(storage)?
            {
                let (id, value) = entry.map_err(storage)?;
                let (kind, i) = id.value();
                if kind == BREAKER {
                    let (first, _, _): (usize, String, Vec<(String, String)>) =
                        checkpoint::try_decode("identity", value.value())
                            .map_err(|why| mismatch(&why))?;
                    heads.insert(i, first);
                }
            }
        }
        for (index, file) in self.data.iter().enumerate() {
            for (key, value) in file.open(program)? {
                if self.data.len() > 1 {
                    use CheckpointKey::*;
                    let owner = match &key {
                        Input(i, _) | Source(i) => CheckpointFile::Source(*i),
                        Sink(i) => CheckpointFile::Sink(*i),
                        Translation(i) => CheckpointFile::Translation(*i),
                        Part(i, _) | State(i) | Released(i) | Identity(i) => CheckpointFile::Group(
                            *heads
                                .get(&(*i as u64))
                                .ok_or_else(|| mismatch("missing checkpoint group"))?,
                        ),
                    };
                    if self.partition(owner) != Partition::Data(index) {
                        return Err(mismatch("misplaced checkpoint record"));
                    }
                }
                if records.insert(key, value).is_some() {
                    return Err(mismatch("duplicate record across checkpoint partitions"));
                }
            }
        }
        // A crash before publishing the count leaves only empty data files.
        tx.commit().map_err(storage)?;
        Ok(records)
    }
    fn commit(&self, file: Partition, batches: Vec<Batch>) -> Result<(), CheckpointError> {
        let Partition::Data(index) = file else {
            return Err(mismatch("unknown checkpoint partition"));
        };
        self.data
            .get(index)
            .ok_or_else(|| mismatch("unknown checkpoint partition"))?
            .commit(file, batches)
    }
}

#[cfg(test)]
impl Directory {
    /// Read the stored graph to locate each induction group and its body and source guards.
    pub(crate) fn loop_inputs(&self) -> std::collections::BTreeMap<usize, Vec<(usize, usize)>> {
        let tx = self.run.begin().unwrap();
        let mut groups = std::collections::BTreeMap::<usize, Vec<(usize, usize)>>::new();
        for entry in tx.open_table(ENTITIES).unwrap().iter().unwrap() {
            let (id, value) = entry.unwrap();
            let (kind, i) = id.value();
            if kind != BREAKER {
                continue;
            }
            let (first, name, roles): (usize, String, Vec<(String, String)>) =
                checkpoint::decode("identity", value.value());
            let edge = match name.as_str() {
                "InductionDriver" => "source",
                "InductionStore" => "body",
                _ => continue,
            };
            let at = roles.iter().position(|(role, _)| role == edge).unwrap();
            groups.entry(first).or_default().push((i as usize, at));
        }
        groups
    }
}

#[cfg(test)]
mod tests {
    use super::super::TempFile;
    use super::*;
    struct Scratch(TempFile);
    impl Scratch {
        fn path(&self) -> &Path {
            &self.0.0
        }
    }
    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(self.path());
        }
    }
    fn batch(keys: &[CheckpointKey], v: u8) -> Vec<Batch> {
        vec![Batch::of(
            keys.iter().map(|k| (k.clone(), Some(vec![v]))).collect(),
        )]
    }
    #[test]
    fn one_partition_keeps_every_logical_owner() {
        let scratch = Scratch(TempFile::new());
        let path = scratch.path();
        let db = Directory::create(path).unwrap();
        assert!(db.open(13).unwrap().is_empty());
        let mut graph = Manifest::new();
        graph.insert((BREAKER, 2), vec![4]);
        db.manifest(&graph, false).unwrap();
        for owner in [
            CheckpointFile::Group(2),
            CheckpointFile::Source(3),
            CheckpointFile::Sink(4),
            CheckpointFile::Translation(5),
        ] {
            assert_eq!(
                db.partition(owner),
                Partition::Data(0),
                "all default owners share one data transaction stream"
            );
        }
        db.commit(Partition::Data(0), batch(&[CheckpointKey::State(2)], 1))
            .unwrap();
        drop(db);
        let db = Directory::create(path).unwrap();
        assert!(matches!(db.open(12), Err(CheckpointError::OtherProgram)));
        assert_eq!(db.open(13).unwrap()[&CheckpointKey::State(2)], vec![1]);
        db.manifest(&graph, true).unwrap();
        assert!(db.manifest(&Manifest::new(), true).is_err());
    }
    #[test]
    fn split_cut_advances_the_sink_without_splitting_a_group() {
        let scratch = Scratch(TempFile::new());
        let path = scratch.path();
        let db = Directory::sharded(path, 2).unwrap();
        db.open(13).unwrap();
        let mut graph = Manifest::new();
        for i in [0, 1] {
            graph.insert(
                (BREAKER, i),
                checkpoint::encode(
                    "identity",
                    &(0usize, "test", Vec::<(String, String)>::new()),
                ),
            );
        }
        db.manifest(&graph, false).unwrap();
        let group = db.partition(CheckpointFile::Group(0));
        let sink = db.partition(CheckpointFile::Sink(1));
        assert_ne!(group, sink);
        let keys = [
            CheckpointKey::State(0),
            CheckpointKey::State(1),
            CheckpointKey::Released(1),
        ];
        db.commit(group, batch(&keys, 1)).unwrap();
        db.commit(sink, batch(&[CheckpointKey::Sink(1)], 2))
            .unwrap();
        drop(db);
        assert!(
            Directory::create(path).is_err(),
            "reopen cannot silently remap owners"
        );
        let db = Directory::sharded(path, 2).unwrap();
        let restored = db.open(13).unwrap();
        for k in keys {
            assert_eq!(restored[&k], vec![1], "the group survives at one cut");
        }
        assert_eq!(restored[&CheckpointKey::Sink(1)], vec![2]);
        drop(db);
        let (a, b, tmp) = (
            path.join("data-0.redb"),
            path.join("data-1.redb"),
            path.join("tmp"),
        );
        fs::rename(&a, &tmp).unwrap();
        assert!(Directory::sharded(path, 2).is_err());
        assert!(!a.exists(), "reopen cannot replace a missing file");
        fs::rename(&b, &a).unwrap();
        fs::rename(&tmp, &b).unwrap();
        assert!(
            Directory::sharded(path, 2).is_err(),
            "a swapped file has the wrong partition index"
        );
    }
    #[test]
    fn a_single_misplaced_record_is_rejected_before_it_can_be_replaced() {
        let scratch = Scratch(TempFile::new());
        let db = Directory::sharded(scratch.path(), 2).unwrap();
        db.open(13).unwrap();
        db.manifest(&Manifest::new(), false).unwrap();
        db.commit(Partition::Data(1), batch(&[CheckpointKey::Sink(0)], 1))
            .unwrap();
        drop(db);
        let db = Directory::sharded(scratch.path(), 2).unwrap();
        assert!(
            matches!(db.open(13),Err(CheckpointError::Mismatch(why)) if why.contains("misplaced checkpoint record"))
        );
    }
    #[test]
    fn only_empty_files_can_precede_layout_publication() {
        let scratch = Scratch(TempFile::new());
        let path = scratch.path();
        drop(Directory::sharded(path, 2).unwrap());
        fs::remove_file(path.join("data-1.redb")).unwrap();
        let db = Directory::sharded(path, 2).unwrap();
        db.open(1).unwrap();
        db.commit(Partition::Data(0), batch(&[CheckpointKey::State(0)], 1))
            .unwrap();
        drop(db);
        fs::remove_file(path.join("run.redb")).unwrap();
        assert!(
            Directory::sharded(path, 2).is_err(),
            "data without its run identity cannot initialize a fresh run"
        );
    }
}
