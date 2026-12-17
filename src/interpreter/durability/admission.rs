//! Admission for non-replayable streams. Each source commits its new positions and
//! values together before exposing them through its ordinary source subscription.
use super::{
    committer::CheckpointCommitter,
    records::{self, Batch, CheckpointFile, CheckpointKey},
};
use crate::interpreter::tile_operators::{
    ExternalSource,
    checkpoint::{encode, try_decode},
};
use std::{
    any::Any,
    collections::{BTreeMap, HashMap},
    sync::{
        Arc, Weak,
        atomic::{AtomicBool, Ordering},
    },
};

#[derive(serde::Serialize, serde::Deserialize, Default)]
pub(crate) struct Window {
    pub(crate) next: u64,
    pub(crate) eof: bool,
}

/// Source-owned recovery policy for a non-replayable input.
pub struct SourceAdmission<'a>(pub(crate) &'a mut dyn Restore);
pub(crate) trait Restore {
    fn needs_pull(&mut self, reader: String);
    fn finish_restore(&mut self);
    fn validate_retained(&self) -> Result<(), String>;
    fn decode(&self, values: BTreeMap<u64, Vec<u8>>) -> Result<Box<dyn Any>, String>;
    fn install(&mut self, values: Box<dyn Any>, writer: Writer);
}
pub(super) struct Prepared {
    source: ExternalSource,
    rows: BTreeMap<u64, Vec<u8>>,
    writer: Writer,
}
/// Keep the fresh-source check and installation under the same locks. Validate
/// every input before binding any, so a failed start leaves the others usable.
pub(super) fn install(prepared: Vec<Prepared>) -> Result<(), String> {
    let (sources, data): (Vec<_>, Vec<_>) = prepared
        .into_iter()
        .map(|p| (p.source, (p.rows, p.writer)))
        .unzip();
    let mut locked = sources
        .iter()
        .map(|s| {
            s.try_write()
                .map_err(|_| "a durable source is already in use")
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut decoded = Vec::new();
    for (source, (rows, writer)) in locked.iter_mut().zip(data) {
        let input = source
            .admission()
            .ok_or("source admission policy changed during startup")?
            .0;
        let values = input.decode(rows)?;
        decoded.push((input, values, writer));
    }
    for (input, values, writer) in decoded {
        input.install(values, writer);
    }
    Ok(())
}
pub(super) fn prepare(
    sources: &[ExternalSource],
    committer: &Arc<CheckpointCommitter>,
    graph: &mut records::Manifest,
    records: &mut HashMap<CheckpointKey, Vec<u8>>,
) -> Result<Vec<Prepared>, String> {
    let mut inputs = BTreeMap::<String, ExternalSource>::new();
    for source in sources {
        let name = source.read().unwrap().get_id().to_owned();
        if let Some(other) = inputs.insert(name, source.clone())
            && !Arc::ptr_eq(&other, source)
        {
            return Err("distinct sources share a checkpoint identity".into());
        }
    }
    // Group actual records once. A single outstanding row may be billions
    // of positions behind the cursor.
    let mut retained = BTreeMap::<usize, BTreeMap<u64, Vec<u8>>>::new();
    records.retain(|key, bytes| {
        if let CheckpointKey::Input(index, pos) = key {
            retained
                .entry(*index)
                .or_default()
                .insert(u64::from_be_bytes(*pos), std::mem::take(bytes));
            false
        } else {
            true
        }
    });
    let mut prepared = Vec::new();
    for (name, source) in inputs {
        let mut locked = source.write().unwrap();
        let kind = locked.output_value_extent().to_string();
        if locked.admission().is_none() {
            continue;
        }
        let index = prepared.len();
        graph.insert(
            (records::SOURCE, index as u64),
            encode("source identity", &(name, kind)),
        );
        let window: Window = records
            .remove(&CheckpointKey::Source(index))
            .map(|b| try_decode("source window", &b))
            .transpose()?
            .unwrap_or_default();
        let rows = retained.remove(&index).unwrap_or_default();
        if rows
            .last_key_value()
            .is_some_and(|(&pos, _)| pos >= window.next)
        {
            return Err(format!(
                "source {index} has a row beyond its admission cursor"
            ));
        }
        drop(locked);
        prepared.push(Prepared {
            source,
            rows,
            writer: Writer {
                committer: Arc::downgrade(committer),
                index,
                window,
            },
        });
    }
    if !retained.is_empty() {
        return Err("unknown input checkpoint owner".into());
    }
    Ok(prepared)
}

pub(crate) struct Writer {
    pub(crate) window: Window,
    pub(crate) index: usize,
    pub(crate) committer: Weak<CheckpointCommitter>,
}
impl Writer {
    fn submit(&self, batch: Batch, receipt: Option<Arc<AtomicBool>>) {
        let Some(committer) = self.committer.upgrade() else {
            return;
        };
        // A refusal is terminal for the run. Only success makes an admission visible.
        if let Ok(written) =
            committer.write_for(CheckpointFile::Source(self.index), batch, None, vec![])
            && let Some(receipt) = receipt
        {
            committer.subscribe(
                written,
                Box::new(move |result| {
                    if result.is_ok() {
                        receipt.store(true, Ordering::Release);
                    }
                }),
            );
        }
    }
    pub(crate) fn admit<T: serde::Serialize>(
        &mut self,
        rows: &[T],
        next: u64,
        eof: bool,
    ) -> Arc<AtomicBool> {
        let mut batch = Batch::default();
        for row in rows {
            let at = self.window.next;
            self.window.next = at.checked_add(1).expect("a source position fits in UInt");
            batch.writes.push((
                CheckpointKey::Input(self.index, at.to_be_bytes()),
                Some(encode("source item", row)),
            ));
        }
        if next != self.window.next {
            assert!(
                next > self.window.next && rows.is_empty(),
                "only a wholly released stream skips payloads when advancing its cursor"
            );
            self.window.next = next;
        }
        self.window.eof = eof;
        batch.writes.push((
            CheckpointKey::Source(self.index),
            Some(encode("source window", &self.window)),
        ));
        let receipt = Arc::new(AtomicBool::new(false));
        self.submit(batch, Some(receipt.clone()));
        receipt
    }
    // The durable subscriptions already justify each deletion. This batch
    // cannot move the cursor, even when an admission is still in flight.
    pub(crate) fn release(&self, positions: Vec<u64>) {
        if positions.is_empty() {
            return;
        }
        let writes = positions
            .into_iter()
            .map(|at| {
                assert!(
                    at < self.window.next,
                    "only admitted source positions can be reclaimed"
                );
                (CheckpointKey::Input(self.index, at.to_be_bytes()), None)
            })
            .collect();
        self.submit(Batch::of(writes), None);
    }
}
#[cfg(test)]
pub(crate) fn reopen(source: ExternalSource, writer: &Arc<CheckpointCommitter>) {
    // A listener would otherwise let a held commit run before the chosen cut.
    writer.commit_at_steps();
    let mut records = writer.open(1159).unwrap();
    let mut graph = records::Manifest::new();
    let restoring = !records.is_empty();
    let prepared = prepare(
        std::slice::from_ref(&source),
        writer,
        &mut graph,
        &mut records,
    )
    .unwrap();
    writer.manifest(&graph, restoring).unwrap();
    assert!(
        records.is_empty(),
        "every source record belongs to the restored window"
    );
    install(prepared).unwrap();
    source
        .write()
        .unwrap()
        .admission()
        .unwrap()
        .0
        .finish_restore();
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::{
        DataSourceDomainExtentImpl, Predicate, Tile, Value,
        stdio::{StdinDataSource, StdinMessage},
    };
    use std::sync::mpsc::{Sender, channel};
    fn stream(c: &Arc<CheckpointCommitter>) -> (StdinDataSource, Sender<StdinMessage>) {
        let (tx, rx) = channel();
        let source = Arc::new(std::sync::RwLock::new(StdinDataSource::reading(rx)));
        reopen(source.clone(), c);
        let mut source = Arc::into_inner(source).unwrap().into_inner().unwrap();
        source.release("slow", Predicate::False);
        source.release("fast", Predicate::False);
        (source, tx)
    }
    fn line(s: &Sender<StdinMessage>, text: &str) {
        s.send(StdinMessage::Line(text.into())).unwrap();
    }
    fn at(i: u64) -> Predicate {
        Predicate::point(Value::UInt(i))
    }
    #[test]
    fn a_source_admits_the_row_and_its_position_before_exposing_either() {
        let c = Arc::new(CheckpointCommitter::in_memory());
        let (mut input, tx) = stream(&c);
        line(&tx, "a");
        assert!(!input.check_for_new_data(), "a queued row is invisible");
        assert!(
            input.get_yield_predicate().is_false(),
            "the queued position is incomplete"
        );
        let (before, _) = stream(&Arc::new(c.crashed()));
        assert!(
            before.get_yield_predicate().is_false(),
            "an uncommitted admission is absent after a crash"
        );
        c.flush();
        let c = Arc::new(c.crashed());
        let (mut input, tx) = stream(&c);
        line(&tx, "b");
        assert!(
            input.check_for_new_data(),
            "restore announces retained input before accepting more"
        );
        assert_eq!(
            input.get(Tile::from_uints(vec![0])).index_at(0),
            Value::String("a".into()),
            "the committed row survives even before its first publication"
        );
        assert!(
            !input.check_for_new_data(),
            "the next position waits for its own commit"
        );
        assert!(
            !input.get_yield_predicate().contains(&Value::UInt(1)),
            "no early publication"
        );
        input.release("slow", at(0));
        input.release("fast", at(0));
        c.flush();
        let c = Arc::new(c.crashed());
        let (mut input, tx) = stream(&c);
        assert!(
            input.check_for_new_data(),
            "the second crash keeps the outstanding row"
        );
        assert_eq!(
            input.get_elements("slow"),
            Tile::from_uints(vec![1]),
            "reclaiming a prefix cannot roll back a pending admission"
        );
        assert_eq!(
            input.get(Tile::from_uints(vec![1])).index_at(0),
            Value::String("b".into()),
            "the next line gets the next position"
        );
        tx.send(StdinMessage::Eof).unwrap();
        assert!(!input.check_for_new_data(), "EOF waits for storage");
        assert!(
            !input.get_yield_predicate().is_true(),
            "EOF cannot overtake the rows"
        );
        c.flush();
        let c = Arc::new(c.crashed());
        let (mut input, tx) = stream(&c);
        line(&tx, "late");
        assert!(
            input.get_yield_predicate().is_true(),
            "recovered EOF is terminal"
        );
        input.check_for_new_data();
        assert!(!input.check_for_new_data(), "terminal input stays closed");
    }

    #[test]
    fn open_release_endpoints_survive_reclamation_and_replay() {
        let c = Arc::new(CheckpointCommitter::in_memory());
        let (mut input, tx) = stream(&c);
        for text in ["a", "b", "c", "d"] {
            line(&tx, text);
        }
        input.check_for_new_data();
        c.flush();
        assert!(input.check_for_new_data());
        use intervalsets::{Interval, IntervalSet};
        let outside = Predicate::Intervals(IntervalSet::new(vec![
            Interval::unbound_open(Value::UInt(0)),
            Interval::open_unbound(Value::UInt(2)),
        ]));
        input.release("fast", Predicate::True);
        input.release("slow", outside.clone());
        assert_eq!(
            input.retained_sample(4),
            Some((3, vec![0, 1, 2])),
            "an open bound must never delete its endpoint"
        );
        c.flush();
        let (mut after, _) = stream(&Arc::new(c.crashed()));
        after.release("fast", Predicate::True);
        after.release("slow", outside);
        after.admission().unwrap().0.validate_retained().unwrap();
        assert_eq!(after.retained_sample(4), Some((3, vec![0, 1, 2])));
    }

    #[test]
    fn a_row_at_the_next_position_is_rejected_before_installing_a_stream() {
        let c = Arc::new(CheckpointCommitter::in_memory());
        let (mut input, tx) = stream(&c);
        line(&tx, "first");
        line(&tx, "second");
        input.check_for_new_data();
        c.flush();
        let c = Arc::new(c.crashed());
        let mut records = c.open(1159).unwrap();
        let row = records
            .remove(&CheckpointKey::Input(0, 0u64.to_be_bytes()))
            .unwrap();
        records.insert(CheckpointKey::Input(0, 2u64.to_be_bytes()), row);
        let (_, rx) = channel();
        let source: ExternalSource = Arc::new(std::sync::RwLock::new(StdinDataSource::reading(rx)));
        let failure = prepare(&[source], &c, &mut records::Manifest::new(), &mut records)
            .err()
            .expect("every stored input key must precede the next position");
        assert!(failure.contains("beyond its admission cursor"), "{failure}");
    }

    #[test]
    fn sparse_redb_reopen_requires_every_readers_guard() {
        use crate::interpreter::durability::redb_storage::{RedbStorage, TempFile};
        let path = TempFile::new();
        let open = || {
            Arc::new(CheckpointCommitter::held(Arc::new(
                RedbStorage::create(&path.0).unwrap(),
            )))
        };
        {
            let c = open();
            let (mut input, tx) = stream(&c);
            for text in ["a", "b", "c", "d", "e"] {
                line(&tx, text);
            }
            input.check_for_new_data();
            c.flush();
            assert!(input.check_for_new_data());
            input.release("fast", at(1).union(&at(3)).union(&at(4)));
            input.release("slow", at(1).union(&at(3)).union(&at(2)));
            assert_eq!(
                input.retained_sample(2),
                Some((3, vec![2, 4])),
                "the inspector skips reclaimed keys and counts all retained rows"
            );
            c.flush();
        }
        let c = open();
        let (mut input, tx) = stream(&c);
        assert_eq!(
            input.retained_sample(8),
            Some((3, vec![0, 2, 4])),
            "only jointly released rows are absent from redb before replay"
        );
        input.release("fast", Predicate::True);
        input.release("slow", at(1));
        assert!(
            input
                .admission()
                .unwrap()
                .0
                .validate_retained()
                .unwrap_err()
                .contains("row 3"),
            "one reader cannot justify a missing row"
        );
        input.release("slow", at(3));
        input.admission().unwrap().0.validate_retained().unwrap();
        assert_eq!(
            input.get(Tile::from_uints(vec![4, 0, 2])).index_at(0),
            Value::String("e".into()),
            "sparse keys preserve source identity"
        );
        assert!(input.check_for_new_data());
        line(&tx, "f");
        input.check_for_new_data();
        c.flush();
        assert!(input.check_for_new_data());
        assert_eq!(
            input.retained_sample(2),
            Some((4, vec![4, 5])),
            "sparse reclamation never renumbers subsequent input"
        );
    }

    #[test]
    fn replay_trims_rows_when_a_crash_precedes_deletion() {
        let c = Arc::new(CheckpointCommitter::in_memory());
        let (mut input, tx) = stream(&c);
        for text in ["a", "b", "c"] {
            line(&tx, text);
        }
        input.check_for_new_data();
        c.flush();
        assert!(input.check_for_new_data());
        input.release("fast", at(1));
        input.release("slow", at(1));
        let c = Arc::new(c.crashed());
        let (mut input, _) = stream(&c);
        assert_eq!(input.retained_sample(3), Some((3, vec![0, 1, 2])));
        input.release("fast", at(1));
        input.release("slow", at(1));
        input.admission().unwrap().0.validate_retained().unwrap();
        c.flush();
        let (after, _) = stream(&Arc::new(c.crashed()));
        assert_eq!(
            after.retained_sample(3),
            Some((2, vec![0, 2])),
            "replay reclaims the exact intersection even without new input"
        );
    }

    #[test]
    fn sparse_input_release_retains_a_hole_across_a_second_crash() {
        let c = Arc::new(CheckpointCommitter::in_memory());
        let (mut input, tx) = stream(&c);
        for text in ["a", "b", "c"] {
            line(&tx, text);
        }
        input.check_for_new_data();
        c.flush();
        assert!(
            input.check_for_new_data(),
            "a committed batch is visible on the next poll"
        );
        input.release("fast", Predicate::True);
        input.release("slow", at(0).union(&at(2)));
        assert_eq!(
            input.get_elements("slow"),
            Tile::from_uints(vec![1]),
            "only the gap remains visible to the slow reader"
        );
        c.flush();
        let c = Arc::new(c.crashed());
        let (mut input, _tx) = stream(&c);
        input.release("fast", Predicate::True);
        input.release("slow", at(0).union(&at(2)));
        assert_eq!(
            input.get_elements("slow"),
            Tile::from_uints(vec![1]),
            "release replay preserves the exact gap"
        );
        input.release("slow", at(1));
        c.flush();
        let c = Arc::new(c.crashed());
        let (mut input, tx) = stream(&c);
        line(&tx, "d");
        input.check_for_new_data();
        c.flush();
        input.check_for_new_data();
        assert_eq!(
            input.get_elements("slow"),
            Tile::from_uints(vec![3]),
            "reclaiming every row preserves the next source position"
        );
    }

    #[test]
    fn universal_release_discards_payloads_but_still_commits_the_cursor_and_eof() {
        let c = Arc::new(CheckpointCommitter::in_memory());
        let (mut input, tx) = stream(&c);
        line(&tx, "first");
        assert!(!input.check_for_new_data());
        input.release("slow", Predicate::True);
        input.release("fast", Predicate::True);
        c.flush();
        assert!(input.check_for_new_data());
        line(&tx, "discarded");
        tx.send(StdinMessage::Eof).unwrap();
        assert!(
            !input.check_for_new_data(),
            "a closed buffer still waits for the cursor commit"
        );
        assert_eq!(
            input.get_yield_predicate(),
            Predicate::at_or_below(Value::UInt(0))
        );
        assert!(
            !input.get_yield_predicate().is_true(),
            "discarded payloads cannot publish EOF early"
        );
        let (before, _) = stream(&Arc::new(c.crashed()));
        assert_eq!(
            before.get_yield_predicate(),
            Predicate::at_or_below(Value::UInt(0))
        );
        assert!(!before.get_yield_predicate().is_true());
        c.flush();
        let (after, _) = stream(&Arc::new(c.crashed()));
        let saved = c.crashed().open(1159).unwrap();
        let cursor: Window = try_decode("window", &saved[&CheckpointKey::Source(0)]).unwrap();
        assert_eq!(
            (cursor.eof, cursor.next, saved.len()),
            (true, 2, 1),
            "only the terminal cursor survives"
        );
        assert!(
            after.get_yield_predicate().is_true(),
            "the terminal cursor survives a crash"
        );
    }

    #[test]
    fn release_before_publication_trims_the_newly_visible_prefix() {
        let c = Arc::new(CheckpointCommitter::in_memory());
        let (mut input, tx) = stream(&c);
        line(&tx, "first");
        line(&tx, "second");
        assert!(!input.check_for_new_data());
        input.release("slow", at(0));
        input.release("fast", at(0));
        c.flush();
        assert!(input.check_for_new_data());
        assert_eq!(
            input.retained_sample(8),
            Some((1, vec![1])),
            "arrival applies the earlier intersection"
        );
        c.flush();
        let (after, _) = stream(&Arc::new(c.crashed()));
        assert_eq!(
            after.retained_sample(8),
            Some((1, vec![1])),
            "the prefix deletion also reaches storage"
        );
    }

    #[test]
    fn a_poll_before_install_cannot_be_overwritten() {
        let c = Arc::new(CheckpointCommitter::in_memory());
        let (tx, rx) = channel();
        let source: ExternalSource = Arc::new(std::sync::RwLock::new(StdinDataSource::reading(rx)));
        let prepared = prepare(
            std::slice::from_ref(&source),
            &c,
            &mut records::Manifest::new(),
            &mut c.open(1159).unwrap(),
        )
        .unwrap();
        line(&tx, "live");
        assert!(source.write().unwrap().check_for_new_data());
        assert!(
            install(prepared).is_err(),
            "an intervening poll invalidates a fresh binding"
        );
        assert_eq!(
            source
                .read()
                .unwrap()
                .get(Tile::from_uints(vec![0]))
                .index_at(0),
            Value::String("live".into())
        );
    }

    #[test]
    fn a_refused_admission_never_exposes_the_row() {
        let c = Arc::new(CheckpointCommitter::in_memory());
        let (mut input, tx) = stream(&c);
        c.fail_commits();
        line(&tx, "a");
        input.check_for_new_data();
        c.flush();
        assert!(
            c.failure().is_some(),
            "storage refusal ends the durable run"
        );
        assert!(!input.check_for_new_data(), "a refused row stays hidden");
        assert!(
            input.get_yield_predicate().is_false(),
            "a refused source position is incomplete"
        );
    }
}
