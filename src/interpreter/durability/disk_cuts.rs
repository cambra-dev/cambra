//! Controlled exits inside the real redb transaction.
use super::{
    committer::{CheckpointCommitter, CheckpointStorage},
    records::{Batch, CheckpointFile, CheckpointKey},
    redb_storage::{RedbStorage, TempFile},
};
use std::{path::Path, sync::Arc};
pub(crate) type Rows = std::collections::BTreeMap<Vec<u8>, Vec<u8>>;
pub(crate) type Part = (Vec<u8>, Vec<u8>, Rows);
pub(crate) type Frame = (Vec<Part>, Vec<u8>);

pub(crate) fn saved(records: &std::collections::HashMap<CheckpointKey, Vec<u8>>, i: usize) -> Part {
    let rows = records
        .iter()
        .filter_map(|(key, v)| match key {
            CheckpointKey::Part(owner, k) if *owner == i => Some((k.clone(), v.clone())),
            _ => None,
        })
        .collect();
    (
        records[&CheckpointKey::State(i)].clone(),
        records[&CheckpointKey::Released(i)].clone(),
        rows,
    )
}
fn write_parts(parts: &[Part], previous: Option<&[Part]>) -> Batch {
    let mut batch = Batch::default();
    for (i, (state, release, rows)) in parts.iter().enumerate() {
        if let Some(old) = previous {
            for key in old[i].2.keys().filter(|k| !rows.contains_key(*k)) {
                batch
                    .writes
                    .push((CheckpointKey::Part(i, key.clone()), None));
            }
        }
        for (key, value) in rows {
            batch
                .writes
                .push((CheckpointKey::Part(i, key.clone()), Some(value.clone())));
        }
        batch
            .writes
            .push((CheckpointKey::State(i), Some(state.clone())));
        batch
            .writes
            .push((CheckpointKey::Released(i), Some(release.clone())));
    }
    batch
}
// The crash test stores opaque frames. Give each part a stable position
// and validate the shape of the frame on every reopen.
fn entities(frame: &Frame) -> super::records::Manifest {
    (0..frame.0.len())
        .map(|i| ((super::records::BREAKER, i as u64), b"frame".to_vec()))
        .chain(std::iter::once((
            (super::records::SINK, 0),
            b"sink".to_vec(),
        )))
        .collect()
}
fn write(path: &Path, frame: &Frame, stop: usize) {
    let mut storage = RedbStorage::create(path).unwrap();
    storage.stop = stop;
    let committer = CheckpointCommitter::new(Arc::new(storage));
    let old = committer.open(1125).unwrap();
    committer
        .manifest(&entities(frame), !old.is_empty())
        .unwrap();
    let previous = (!old.is_empty()).then(|| {
        (0..frame.0.len())
            .map(|i| saved(&old, i))
            .collect::<Vec<_>>()
    });
    let mut batch = write_parts(&frame.0, previous.as_deref());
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
    let storage = RedbStorage::create(&db.0).unwrap();
    let mut records = storage.open(1125).unwrap();
    storage.manifest(&entities(next), true).unwrap();
    let parts: Vec<_> = (0..next.0.len()).map(|i| saved(&records, i)).collect();
    for (i, (_, _, rows)) in parts.iter().enumerate() {
        records.remove(&CheckpointKey::State(i));
        records.remove(&CheckpointKey::Released(i));
        for key in rows.keys() {
            records.remove(&CheckpointKey::Part(i, key.clone()));
        }
    }
    let result = (parts, records.remove(&CheckpointKey::Sink(0)).unwrap());
    assert!(records.is_empty());
    assert_eq!(
        &result,
        if stop == 3 { next } else { previous },
        "a transaction restores one whole durable cut"
    );
    result
}

/// Subscribe in reverse write order and advance storage one group
/// checkpoint at a time. A commit clock cannot identify the middle batch.
pub(crate) fn held_decisions(frames: [&[Part]; 3]) {
    let committer = CheckpointCommitter::in_memory();
    committer.open(1127).unwrap();
    committer.commit_at_steps();
    let (send, recv) = std::sync::mpsc::channel();
    let written = [0, 1, 2].map(|i: usize| {
        let batch = write_parts(frames[i], i.checked_sub(1).map(|p| frames[p]));
        committer.write(CheckpointFile::Group(0), batch).unwrap()
    });
    for (i, batch) in written.iter().enumerate().rev() {
        let notify = send.clone();
        committer.subscribe(
            batch.clone(),
            Box::new(move |result| {
                result.unwrap();
                notify.send(i).unwrap();
            }),
        );
    }
    assert!(
        recv.try_recv().is_err(),
        "an enqueued batch alone covers no decision"
    );
    for (index, frame) in frames.iter().enumerate() {
        committer.flush_first(1);
        assert_eq!(
            recv.try_recv().unwrap(),
            index,
            "only the committed prefix can notify"
        );
        assert!(recv.try_recv().is_err(), "a later decision stays pending");
        let records = committer.crashed().open(1127).unwrap();
        for (i, part) in frame.iter().enumerate() {
            assert_eq!(saved(&records, i), *part);
        }
        for (i, handle) in written.iter().enumerate() {
            assert_eq!(
                handle.durable(),
                i <= index,
                "coverage follows batch identity"
            );
        }
    }
}
