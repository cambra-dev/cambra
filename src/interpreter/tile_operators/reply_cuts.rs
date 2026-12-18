//! One worker stops at each morsel boundary. Restore all upstream state and
//! ordinary input releases into a new graph, check both sides of the output
//! Memo before polling and run to completion. The test replays the same source
//! data and models the sink's persisted prefix with its exact release guard.
//! No other worker can mutate the graph during this test's serial capture.
use super::*;
use crate::interpreter::{
    Predicate, Tile, TileGuard,
    dispatcher::{Dispatcher, RunObserver, Targets},
    sinks::ProducerSlot,
};
use std::sync::{Arc, Mutex};

use crate::interpreter::{
    dispatcher::BreakerHandle,
    tile_operators::{BreakingProducer, StoreCell, checkpoint},
};

use crate::interpreter::durability::disk_cuts::{Part, saved};

fn apply_changes(
    previous: &[Part],
    snapshots: impl IntoIterator<Item = checkpoint::Snapshot>,
) -> Vec<Part> {
    snapshots
        .into_iter()
        .enumerate()
        .map(|(i, snapshot)| {
            let mut rows = previous.get(i).map(|p| p.2.clone()).unwrap_or_default();
            for range in snapshot.ranges {
                rows.retain(|key, _| !range.contains(key));
            }
            for (key, value) in snapshot.parts {
                if let Some(value) = value {
                    rows.insert(key, value);
                } else {
                    rows.remove(&key);
                }
            }
            (snapshot.state, snapshot.guards, rows)
        })
        .collect()
}
struct Cut {
    parts: Vec<Part>,
    answer: Tile,
    sink_input: Tile,
    sink_release: TileGuard,
}

#[derive(Default)]
struct Graph {
    store: Option<StoreCell>,
    handles: Vec<BreakerHandle>,
}
impl Graph {
    fn detach(&self) -> Option<Vec<checkpoint::Detached>> {
        checkpoint::detach_group(self.store.as_ref()?, &self.handles)
    }

    fn walk(&mut self, reader: &dyn TileProducer) {
        if reader.recurrence_of().is_some() {
            return;
        }
        if let Some(owner) = reader.store_read() {
            if let Some(existing) = &self.store {
                assert!(Arc::ptr_eq(existing, &owner.store));
                return;
            }
            self.store = Some(owner.store.clone());
            self.walk(&**owner.store.read());
            return;
        }
        if let Some(handle) = reader.shared_breaker() {
            if self.handles.iter().any(|other| Arc::ptr_eq(handle, other)) {
                return;
            }
            self.handles.push(handle.clone());
        }
        reader.visit_chain_inputs(&mut |_, p| self.walk(p));
    }
    fn each(&self, mut f: impl FnMut(&dyn BreakingProducer)) {
        for handle in &self.handles {
            f(&**handle);
        }
        let store = self.store.as_ref().unwrap().write();
        f(store.as_breaking().unwrap());
    }
}

fn read(p: &dyn TileProducer) -> Tile {
    p.get(p.tiling().universal_guard()).in_key_order()
}

// A conditional reply passes through an independently checkpointed Memo.
// Compare the writer's publication at its own output, before that Memo.
fn at_reply<T>(reader: &dyn TileProducer, f: &mut impl FnMut(&dyn TileProducer) -> T) -> T {
    if reader.store_read().is_some() {
        return f(reader);
    }
    let mut result = None;
    reader.visit_chain_inputs(&mut |_, input| {
        assert!(result.is_none(), "one path from the test sink to its reply");
        result = Some(at_reply(input, f));
    });
    result.expect("a reply has a store publisher")
}

fn capture(slot: &ProducerSlot, previous: &[Part]) -> Cut {
    let root = slot.read().unwrap();
    let reader = &**root.as_ref().unwrap();
    let mut graph = Graph::default();
    graph.walk(reader);
    let parts = apply_changes(
        previous,
        graph
            .detach()
            .expect("a serial cut reserves every state")
            .into_iter()
            .map(|copy| copy()),
    );
    Cut {
        parts,
        answer: at_reply(reader, &mut |p| read(p)),
        sink_input: read(reader),
        sink_release: reader.obsolete_guard(),
    }
}
fn install(slot: &ProducerSlot, parts: &[Part], released: TileGuard) {
    let root = slot.read().unwrap();
    let reader = &**root.as_ref().unwrap();
    let mut graph = Graph::default();
    graph.walk(reader);
    let decoded: Vec<Vec<TileGuard>> = parts
        .iter()
        .map(|(_, guards, _)| checkpoint::decode("input guards", guards))
        .collect();
    let mut records = parts.iter().zip(&decoded);
    graph.each(|p| {
        let ((state, _, rows), guards) = records.next().unwrap();
        p.restore_parts(state, rows.clone().into_iter().collect(), guards)
            .unwrap()
    });
    assert!(records.next().is_none());
    if let Some(tx) = graph.store.as_ref().unwrap().read().as_transaction_store() {
        tx.restore_attempt_rows(&graph.handles);
    }
    let mut records = decoded.into_iter();
    graph.each(|p| {
        let guards = records.next().unwrap();
        let mut guards = guards.into_iter();
        p.visit_input_producers(&mut |_, input| {
            let guard = guards.next().unwrap();
            if !guard.is_empty() {
                input.release(guard);
            }
        });
        assert!(guards.next().is_none());
    });
    reader.release(released);
    graph.each(|p| p.recovered());
    drop(root);
    crate::interpreter::durability::protect_versions(std::slice::from_ref(slot));
}
fn verify(slot: &ProducerSlot, cut: Cut) {
    install(slot, &cut.parts, cut.sink_release);
    let root = slot.read().unwrap();
    let reader = &**root.as_ref().unwrap();
    compare(cut.answer, at_reply(reader, &mut |p| read(p)));
    compare(cut.sink_input, read(reader));
}
#[track_caller]
fn compare(expected: Tile, recovered: Tile) {
    let want = expected.level_statement();
    let got = recovered.level_statement();
    assert!(
        want.minus(&got).is_false() && got.minus(&want).is_false(),
        "recovered completion covers all published keys and preserves every unfinished hole: {want:?} vs {got:?}"
    );
    let rows = |tile: Tile| {
        let Tile::DataFunction {
            domain, codomain, ..
        } = tile
        else {
            panic!()
        };
        (domain, codomain)
    };
    assert_eq!(
        rows(expected),
        rows(recovered),
        "every unreleased reply retains its source key and value"
    );
}

#[cfg(test)]
struct Trace {
    root: ProducerSlot,
    cuts: Arc<Mutex<Vec<Cut>>>,
    pause: bool,
}
impl RunObserver for Trace {
    fn configure_dispatcher(&mut self, dispatcher: &mut Dispatcher) {
        let root = self.root.clone();
        let cuts = self.cuts.clone();
        let mut initial = cuts.lock().unwrap();
        if initial.is_empty() {
            initial.push(capture(&root, &[]));
        }
        drop(initial);
        dispatcher.after_morsel = Some(Arc::new(move || {
            let mut cuts = cuts.lock().unwrap();
            let next = capture(&root, &cuts.last().unwrap().parts);
            cuts.push(next);
        }));
    }
    fn drained(&mut self, _: bool) -> std::ops::ControlFlow<()> {
        if self.pause {
            std::ops::ControlFlow::Break(())
        } else {
            std::ops::ControlFlow::Continue(())
        }
    }
}

#[rstest_log::rstest]
fn reply_cuts(#[values(false, true)] tagged: bool, #[values(false, true)] conflict: bool) {
    let input = if tagged {
        "source1() ++ source2()"
    } else {
        "[x for x in source1() if x > 0]"
    };
    let mut text = formatdoc! {"
        out = test_sink()
        pool: Cell(Int) := 100
        for r in {input}:
            with begin():
                pool := pool - r
                if r > 1:
                    out << pool
    "};
    if conflict {
        text=text.replace("out << pool","out << r").replace("pool - r","pool - r - sum(gate())").replace("for r in ", "for v in source2():\n    with begin():\n        pool := pool - v - sum(gate())\nfor r in ");
    }
    let build = || {
        let mut ctx = GlobalContext::default();
        let feeds = live_int_sources(&mut ctx, &["source1", "source2", "gate"]);
        let sink = ctx.register_test_sink("out");
        let program = compile_program(&mut ctx, &LoadedProgram::test(&text)).unwrap();
        let root = program
            .outputs
            .iter()
            .find(|o| o.name == "out")
            .unwrap()
            .sink_consumer
            .as_ref()
            .unwrap()
            .producer_slot()
            .clone();
        for feed in &feeds[..2] {
            let mut source = feed.write().unwrap();
            source.add_data(&[
                (Value::UInt(2), Value::int(30)),
                (Value::UInt(5), Value::int(1)),
                (Value::UInt(8), Value::int(0)),
                (Value::UInt(12), Value::int(20)),
            ]);
            source.set_yield_predicate(Predicate::True);
        }
        (program, feeds, sink, root)
    };
    let (program, feeds, sink, root) = build();
    let mut targets = Targets::default();
    targets.add_sinks(&program);
    let mut trace = Trace {
        pause: false,
        root: root.clone(),
        cuts: Default::default(),
    };
    if conflict {
        targets.run_with_workers(1, 1, &mut PauseAtOnce).unwrap();
    }
    feeds[2]
        .write()
        .unwrap()
        .set_yield_predicate(Predicate::True);
    targets.run_with_workers(1, 1, &mut trace).unwrap();
    let mut cuts = trace.cuts.lock().unwrap();
    let last = capture(&root, &cuts.last().unwrap().parts);
    let guards: Vec<TileGuard> =
        checkpoint::decode("store input releases", &last.parts.last().unwrap().1);
    let writers = 1 + usize::from(conflict);
    assert!(
        guards[..writers].iter().all(TileGuard::is_universal),
        "the final store pull releases every writer whole"
    );
    cuts.push(last);
    let mut crash_indices = vec![cuts.len() - 1];
    let mut stale = 0;
    let mut pending_commit = 0;
    let mut previous_step = None;
    for (i, cut) in cuts.iter().enumerate() {
        let bytes = &cut.parts.last().unwrap().0;
        let outcomes = crate::interpreter::commit_operator::saved_attempts(bytes);
        // The competing writer precedes the writer with the conditional tap.
        // On one worker the first cut after validation precedes the driver's acknowledgement.
        if let Some(attempt) = &outcomes[usize::from(conflict)] {
            let just_validated = previous_step.replace(attempt.step) != Some(attempt.step);
            let key = attempt.item.value();
            if !attempt.committed {
                if stale == 0 {
                    crash_indices.push(i);
                    let before = &cuts[i - 1];
                    let through = |c: &Cut| {
                        crate::interpreter::commit_operator::saved_frontier(
                            &c.parts.last().unwrap().0,
                        )
                        .unwrap()
                    };
                    assert_eq!(
                        through(before),
                        through(cut),
                        "a stale rejection consumes no tick"
                    );
                    assert!(
                        through(cut) > attempt.snapshot,
                        "a retry needs a newer visible snapshot"
                    );
                    crate::interpreter::durability::disk_cuts::held_decisions([
                        &before.parts,
                        &cut.parts,
                        &cuts.last().unwrap().parts,
                    ]);
                }
                stale += 1;
                assert!(
                    !cut.answer.level_statement().contains(key),
                    "a rejected item remains incomplete while waiting for retry"
                );
            } else if just_validated {
                if pending_commit == 0 {
                    crash_indices.push(i);
                }
                pending_commit += 1;
                assert!(
                    cut.answer.level_statement().contains(key),
                    "a published reply is complete before its driver acknowledges"
                );
            }
        }
    }
    eprintln!(
        "tagged {tagged} conflict {conflict} cuts {} stale {stale} pre-ack {pending_commit}",
        cuts.len()
    );
    assert!(pending_commit > 0);
    if conflict {
        assert!(stale > 0, "two writers exercise an actual stale decision");
    }
    assert!(cuts.len() > 3);
    assert_eq!(
        sink.value().unwrap().as_function().len(),
        if tagged { 4 } else { 2 }
    );
    for index in crash_indices {
        let frame = |cut: &Cut| {
            (
                cut.parts.clone(),
                checkpoint::encode("sink", &cut.sink_release),
            )
        };
        let next = frame(&cuts[index]);
        let prior = (0..index)
            .rev()
            .find(|&j| frame(&cuts[j]) != next)
            .expect("a crash crosses a changed checkpoint");
        for phase in 1..=3 {
            let (parts, sink) = crate::interpreter::durability::disk_cuts::crash(
                &frame(&cuts[prior]),
                &next,
                phase,
            );
            let expected = &cuts[if phase == 3 { index } else { prior }];
            let (_program, _feeds, _sink, fresh) = build();
            verify(
                &fresh,
                Cut {
                    parts,
                    sink_release: checkpoint::decode("sink", &sink),
                    answer: expected.answer.clone(),
                    sink_input: expected.sink_input.clone(),
                },
            );
        }
    }
    let all = sink.value().unwrap();
    for (index, cut) in cuts.drain(..).enumerate() {
        let released = cut.sink_release.whole_keys();
        let wanted: Vec<_> = all
            .as_function()
            .iter()
            .filter(|b| !released.contains(&b.input))
            .cloned()
            .collect();
        let (fresh_program, fresh_feeds, fresh_sink, fresh) = build();
        fresh_feeds[2]
            .write()
            .unwrap()
            .set_yield_predicate(Predicate::True);
        verify(&fresh, cut);
        let mut restart = Targets::default();
        restart.add_sinks(&fresh_program);
        let end = restart
            .run_with_workers(1, if index % 2 == 0 { 1 } else { 4 }, &mut PauseAtOnce)
            .unwrap();
        assert!(
            matches!(end, crate::interpreter::dispatcher::Ended::Done(_)),
            "cut {index} drains every restored transaction"
        );
        let answer = fresh_sink.value().unwrap();
        let got = answer.as_function();
        assert!(
            wanted.len() == got.len() && wanted.iter().all(|b| got.contains(b)),
            "cut {index} delivers precisely the unreleased replies: {wanted:?} vs {got:?}"
        );
    }
}

#[rstest_log::rstest]
fn filtered_progress_on_an_open_source_survives_without_a_tick(#[values(false, true)] gated: bool) {
    let text = indoc! {"
        out = test_sink()
        pool: Cell(Int) := 100
        for r in [x for x in source1() if x > 0]:
            with begin():
                pool := pool - r
                if r > 1:
                    out << pool
    "};
    let build = || {
        let mut ctx = GlobalContext::default();
        let feeds = live_int_sources(&mut ctx, &["source1"]);
        let sink = ctx.register_test_sink("out");
        let program = compile_program(&mut ctx, &LoadedProgram::test(text)).unwrap();
        let root = program
            .outputs
            .iter()
            .find(|o| o.name == "out")
            .unwrap()
            .sink_consumer
            .as_ref()
            .unwrap()
            .producer_slot()
            .clone();
        (program, feeds, sink, root)
    };
    let (program, feeds, _sink, root) = build();
    let mut targets = Targets::default();
    targets.add_sinks(&program);
    let gated = if gated {
        use crate::interpreter::durability::{bind_transactions, committer::CheckpointCommitter};
        let writer = Arc::new(CheckpointCommitter::in_memory());
        writer.open(1127).unwrap();
        let mut graph = Graph::default();
        graph.walk(&**root.read().unwrap().as_ref().unwrap());
        bind_transactions(writer.clone(), &[(graph.store.unwrap(), graph.handles)]);
        Some(writer)
    } else {
        None
    };
    let mut decided = Predicate::False;
    let mut previous = None;
    let mut acknowledged = root
        .read()
        .unwrap()
        .as_ref()
        .unwrap()
        .tiling()
        .empty_guard();
    let mut previous_parts = Vec::new();
    for (offset, value) in [(7, 30), (3, 1), (5, 0)] {
        let key = Value::UInt(offset);
        decided = decided.union(&Predicate::point(key.clone()));
        {
            let mut source = feeds[0].write().unwrap();
            source.add_data(&[(key, Value::int(value))]);
            source.set_yield_predicate(decided.clone());
        }
        let cut = if let Some(writer) = &gated {
            targets.run_with_workers(1, 1, &mut PauseAtOnce).unwrap();
            // The bound committer owns the delta stream. A second capture
            // would drain pending deletions without writing them to its file.
            let stored = writer.crashed().open(1127).unwrap();
            let root = root.read().unwrap();
            let reader = &**root.as_ref().unwrap();
            let mut graph = Graph::default();
            graph.walk(reader);
            Cut {
                parts: (0..=graph.handles.len())
                    .map(|i| saved(&stored, i))
                    .collect(),
                answer: at_reply(reader, &mut |p| read(p)),
                sink_input: read(reader),
                sink_release: reader.obsolete_guard(),
            }
        } else {
            let mut trace = Trace {
                root: root.clone(),
                cuts: Arc::new(Mutex::new(vec![capture(&root, &previous_parts)])),
                pause: true,
            };
            targets.run_with_workers(1, 1, &mut trace).unwrap();
            let cuts = trace.cuts.lock().unwrap();
            if value == 0 {
                // Both cuts have the same validated steps. Only the second store
                // publication includes the filtered item, which has no proposal.
                let pair = cuts
                    .windows(2)
                    .find(|pair| {
                        !pair[0]
                            .answer
                            .level_statement()
                            .contains(&Value::UInt(offset))
                            && pair[1]
                                .answer
                                .level_statement()
                                .contains(&Value::UInt(offset))
                    })
                    .expect("one store pull publishes the filtered gap");
                let releases = |cut: &Cut| {
                    checkpoint::decode::<Vec<TileGuard>>(
                        "store input releases",
                        &cut.parts.last().unwrap().1,
                    )
                };
                assert_eq!(
                    releases(&pair[0]),
                    releases(&pair[1]),
                    "filtered progress consumes no proposal"
                );
                for cut in pair {
                    let (_program, _feeds, _sink, fresh) = build();
                    install(&fresh, &cut.parts, cut.sink_release.clone());
                    let restored = fresh.read().unwrap();
                    compare(
                        cut.answer.clone(),
                        at_reply(&**restored.as_ref().unwrap(), &mut |p| read(p)),
                    );
                }
            }
            let cut = capture(&root, &cuts.last().unwrap().parts);
            previous_parts = cut.parts.clone();
            cut
        };
        let got = cut.answer.level_statement();
        assert!(
            decided.minus(&got).is_false() && got.minus(&decided).is_false(),
            "the open writer decides only the published holes, including an unfired tap and a filtered key: {got:?} vs {decided:?}"
        );
        let attempts =
            crate::interpreter::commit_operator::saved_attempts(&cut.parts.last().unwrap().0);
        if value == 0 {
            assert_eq!(
                previous.as_ref(),
                Some(&attempts),
                "filtered progress requires no new decision"
            );
        }
        previous = Some(attempts);
        let (program, _feeds, fresh_sink, fresh) = build();
        if gated.is_some() {
            // Crash before the sink persists this delivery. Startup must
            // deliver the new position even if it carries no row.
            let (pending, _feeds, sink, other) = build();
            install(&other, &cut.parts, acknowledged);
            let mut run = Targets::default();
            run.add_sinks(&pending);
            run.run_with_workers(1, 1, &mut PauseAtOnce).unwrap();
            let expected = if offset == 7 { vec![(7, 70)] } else { vec![] };
            assert_eq!(
                keyed_ints(&sink.written_so_far().unwrap()),
                expected,
                "startup delivers exactly the unreleased reply values"
            );
            let delivered = other
                .read()
                .unwrap()
                .as_ref()
                .unwrap()
                .obsolete_guard()
                .whole_keys();
            assert!(
                decided.minus(&delivered).is_false() && delivered.minus(&decided).is_false(),
                "startup delivers every decided position and preserves the holes"
            );
            acknowledged = cut.sink_release.clone();
            // The durable group precedes publication. Its downstream Memo can
            // still be waiting for the very announcement this checkpoint covers.
            install(&fresh, &cut.parts, cut.sink_release);
            {
                let restored = fresh.read().unwrap();
                compare(
                    cut.answer,
                    at_reply(&**restored.as_ref().unwrap(), &mut |p| read(p)),
                );
            }
            let mut restart = Targets::default();
            restart.add_sinks(&program);
            restart.run_with_workers(1, 1, &mut PauseAtOnce).unwrap();
            assert_eq!(
                fresh_sink.written_so_far(),
                Err(crate::interpreter::SinkReadError::NothingWritten),
                "a persisted delivery must not be sent again after recovery"
            );
        } else {
            verify(&fresh, cut);
        }
    }
}

// Mutations continue on other workers. Only the test sink slot and the
// participating states are reserved. Keep the unencoded copies until the
// live run has reclaimed its rows, then replay them against the final answer.
#[cfg(test)]
type DetachedFrame = (Vec<checkpoint::Detached>, TileGuard);

#[cfg(test)]
struct Concurrent {
    root: ProducerSlot,
    frames: Arc<Mutex<Vec<DetachedFrame>>>,
    busy: Arc<std::sync::atomic::AtomicUsize>,
}
impl RunObserver for Concurrent {
    fn configure_dispatcher(&mut self, dispatcher: &mut Dispatcher) {
        let root = self.root.clone();
        let frames = self.frames.clone();
        let busy = self.busy.clone();
        let mut graph = Graph::default();
        graph.walk(&**root.read().unwrap().as_ref().unwrap());
        dispatcher.after_morsel = Some(Arc::new(move || {
            let attempt = || {
                let mut out = frames.try_lock().ok()?;
                let sink = root.try_write().ok()?;
                let parts = graph.detach()?;
                out.push((parts, sink.as_ref().unwrap().obsolete_guard()));
                Some(())
            };
            if attempt().is_none() {
                busy.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            }
        }));
    }
    fn drained(&mut self, _: bool) -> std::ops::ControlFlow<()> {
        std::ops::ControlFlow::Continue(())
    }
}

#[rstest_log::rstest]
fn concurrent_reply_cuts(#[values(1, 4)] workers: usize) {
    let text = indoc! {"
        out = test_sink()
        pool: Cell(Int) := 500
        for r in [x for x in source1() if x > 0]:
            with begin():
                pool := pool - r
                if r > 1:
                    out << pool
    "};
    let build = || {
        let mut ctx = GlobalContext::default();
        let feeds = live_int_sources(&mut ctx, &["source1"]);
        let sink = ctx.register_test_sink("out");
        let program = compile_program(&mut ctx, &LoadedProgram::test(text)).unwrap();
        let root = program
            .outputs
            .iter()
            .find(|o| o.name == "out")
            .unwrap()
            .sink_consumer
            .as_ref()
            .unwrap()
            .producer_slot()
            .clone();
        {
            let mut source = feeds[0].write().unwrap();
            source.add_data(
                &(0..16)
                    .map(|k| (Value::UInt(k * 3), Value::int((k % 5) as i64)))
                    .collect::<Vec<_>>(),
            );
            source.set_yield_predicate(Predicate::True);
        }
        (program, feeds, sink, root)
    };
    let (program, _feeds, sink, root) = build();
    let mut targets = Targets::default();
    targets.add_sinks(&program);
    let mut observer = Concurrent {
        root,
        frames: Default::default(),
        busy: Default::default(),
    };
    targets.run_with_workers(1, workers, &mut observer).unwrap();
    let all = sink.value().unwrap();
    assert_eq!(all.as_function().len(), 9);
    let mut frames = observer.frames.lock().unwrap();
    eprintln!(
        "workers {workers} detached {} busy {}",
        frames.len(),
        observer.busy.load(std::sync::atomic::Ordering::Relaxed)
    );
    let mut last = None;
    let mut changes = 0;
    for (_, release) in frames.iter() {
        if last.is_none_or(|old: &TileGuard| !old.subsumes(release)) {
            changes += 1;
            last = Some(release);
        }
    }
    eprintln!("workers {workers} distinct advancing releases {changes}");
    assert!(
        changes >= 3,
        "copies cover distinct advancing releases during traffic"
    );
    let mut prior = None;
    let mut disk = false;
    for (index, (parts, released)) in frames.drain(..).enumerate() {
        let mut frame: crate::interpreter::durability::disk_cuts::Frame = (
            apply_changes(
                prior.as_ref().map_or(
                    &[][..],
                    |old: &crate::interpreter::durability::disk_cuts::Frame| &old.0,
                ),
                parts.into_iter().map(|encode| encode()),
            ),
            checkpoint::encode("sink", &released),
        );
        if !disk
            && !released.is_empty()
            && !released.is_universal()
            && let Some(old) = prior.as_ref()
        {
            frame = crate::interpreter::durability::disk_cuts::crash(old, &frame, 3);
            disk = true;
        }
        let (program, _feeds, sink, slot) = build();
        install(&slot, &frame.0, checkpoint::decode("sink", &frame.1));
        let mut restart = Targets::default();
        restart.add_sinks(&program);
        assert!(
            matches!(
                restart
                    .run_with_workers(1, workers, &mut PauseAtOnce)
                    .unwrap(),
                crate::interpreter::dispatcher::Ended::Done(_)
            ),
            "snapshot {index} finishes after restart"
        );
        let remaining = sink.value().unwrap();
        let expected: Vec<_> = all
            .as_function()
            .iter()
            .filter(|b| !released.whole_keys().contains(&b.input))
            .cloned()
            .collect();
        let got = remaining.as_function();
        assert!(
            expected.len() == got.len() && expected.iter().all(|b| got.contains(b)),
            "snapshot {index} delivers each unreleased item exactly once: {expected:?} vs {got:?}"
        );
        prior = Some(frame);
    }
    assert!(
        disk,
        "at least one partial sink release survives a process exit"
    );
}

type LoopFrame = (Vec<checkpoint::Snapshot>, TileGuard);
#[cfg(test)]
struct LoopTrace {
    root: ProducerSlot,
    cuts: Arc<Mutex<Vec<LoopFrame>>>,
}
impl RunObserver for LoopTrace {
    fn configure_dispatcher(&mut self, dispatcher: &mut Dispatcher) {
        let root = self.root.clone();
        let cuts = self.cuts.clone();
        dispatcher.after_morsel = Some(Arc::new(move || {
            let slot = root.read().unwrap();
            let reader = &**slot.as_ref().unwrap();
            let mut graph = Graph::default();
            graph.walk(reader);
            let parts = graph
                .detach()
                .expect("a serial loop cut reserves all state")
                .into_iter()
                .map(|copy| copy())
                .collect();
            cuts.lock().unwrap().push((parts, reader.obsolete_guard()));
        }));
    }
    fn drained(&mut self, _: bool) -> std::ops::ControlFlow<()> {
        std::ops::ControlFlow::Break(())
    }
}

#[rstest_log::rstest]
fn loop_body_at_each_boundary(#[values(false, true)] live: bool) {
    let input = if live { "source1()" } else { "[1, 2, 3]" };
    let text = formatdoc! {"
 out = test_sink()
 total := 0
 for x in {input}:
     total += sum([x * y for y in [1, 2]])
 out << total
 "};
    let build = |open: bool| {
        let mut ctx = GlobalContext::default();
        let feeds = live_int_sources(&mut ctx, &["source1"]);
        let sink = ctx.register_test_sink("out");
        let program = compile_program(&mut ctx, &LoadedProgram::test(&text)).unwrap();
        let root = program
            .outputs
            .iter()
            .find(|o| o.name == "out")
            .unwrap()
            .sink_consumer
            .as_ref()
            .unwrap()
            .producer_slot()
            .clone();
        let mut f = feeds[0].write().unwrap();
        f.add_data(&[
            (Value::UInt(0), Value::int(1)),
            (Value::UInt(1), Value::int(2)),
            (Value::UInt(2), Value::int(3)),
        ]);
        if live && !open {
            f.add_data(&[
                (Value::UInt(3), Value::int(4)),
                (Value::UInt(4), Value::int(5)),
            ]);
        }
        f.set_yield_predicate(if open {
            Predicate::at_or_below(Value::UInt(2))
        } else {
            Predicate::True
        });
        drop(f);
        (program, feeds, sink, root)
    };
    let (program, feeds, sink, root) = build(live);
    let mut targets = Targets::default();
    targets.add_sinks(&program);
    let mut trace = LoopTrace {
        root,
        cuts: Default::default(),
    };
    if live {
        let end = targets.run_with_workers(1, 1, &mut trace).unwrap();
        assert!(
            matches!(end, crate::interpreter::dispatcher::Ended::Paused(_)),
            "an open source keeps the loop alive"
        );
        let mut f = feeds[0].write().unwrap();
        f.add_data(&[
            (Value::UInt(3), Value::int(4)),
            (Value::UInt(4), Value::int(5)),
        ]);
        f.set_yield_predicate(Predicate::True);
    }
    targets.run_with_workers(1, 1, &mut trace).unwrap();
    let full = sink.value().unwrap();
    assert_eq!(
        full.as_function()[0].output,
        Value::int(if live { 45 } else { 18 })
    );
    let mut cuts = trace.cuts.lock().unwrap();
    assert!(cuts.len() > 1);
    eprintln!("loop live {live} cuts {}", cuts.len());
    let mut parts = Vec::new();
    for (index, (changes, guard)) in cuts.drain(..).enumerate() {
        parts = apply_changes(&parts, changes);
        let (program, _feeds, sink, root) = build(false);
        let released = guard.whole_keys();
        install(&root, &parts, guard);
        let mut restart = Targets::default();
        restart.add_sinks(&program);
        let ended = restart.run_with_workers(1, 1, &mut PauseAtOnce).unwrap();
        assert!(
            matches!(ended, crate::interpreter::dispatcher::Ended::Done(_)),
            "loop cut {index} finishes without another delivery"
        );
        let expected = full
            .as_function()
            .iter()
            .filter(|b| !released.contains(&b.input))
            .cloned()
            .collect::<Vec<_>>();
        assert_eq!(
            &expected,
            sink.value().unwrap().as_function(),
            "loop cut {index} replays only the remaining answer"
        );
    }
}
enum Workload {
    Integrated(usize),
    Run(usize),
    Refuse,
}
fn ahead_run(
    writers: usize,
    conflict: bool,
    workers: usize,
    rows: usize,
    disk: bool,
    serial: bool,
    workload: Workload,
) {
    let (count, fail) = match workload {
        Workload::Run(n) | Workload::Integrated(n) => (n, false),
        Workload::Refuse => (8, true),
    };
    use crate::interpreter::durability::{
        committer::{CheckpointCommitter, CheckpointStorage, MemoryStorage},
        records::{Batch, CheckpointError, CheckpointKey, Partition},
        redb_storage::{RedbStorage, TempFile},
    };
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    struct Storage {
        inner: Arc<dyn CheckpointStorage>,
        calls: AtomicUsize,
        batches: AtomicUsize,
    }
    impl CheckpointStorage for Storage {
        fn manifest(
            &self,
            graph: &crate::interpreter::durability::records::Manifest,
            restoring: bool,
        ) -> Result<(), CheckpointError> {
            self.inner.manifest(graph, restoring)
        }
        fn open(
            &self,
            key: u64,
        ) -> Result<std::collections::HashMap<CheckpointKey, Vec<u8>>, CheckpointError> {
            self.inner.open(key)
        }
        fn commit(&self, file: Partition, batches: Vec<Batch>) -> Result<(), CheckpointError> {
            self.calls.fetch_add(1, Relaxed);
            self.batches.fetch_add(batches.len(), Relaxed);
            self.inner.commit(file, batches)
        }
        fn partition(
            &self,
            owner: crate::interpreter::durability::records::CheckpointFile,
        ) -> Partition {
            self.inner.partition(owner)
        }
    }
    let mut text = String::from("out = test_sink()\n");
    let keys = if conflict { 1 } else { writers };
    for k in 0..keys {
        text += &format!("pool{k}: Cell(Int) := 0\n");
    }
    if !conflict {
        text += "audit: Cell(Int) := 0\n";
    }
    for j in 0..writers {
        let k = j % keys;
        let data = vec!["1"; count / writers].join(", ");
        text += &formatdoc! {"
            for x in [{data}]:
                with begin():
                    pool{k} := pool{k} + x
        "};
        if !conflict {
            text += "        audit := x\n";
        }
    }
    text += "out << (";
    text += &(0..keys)
        .map(|k| format!("await_final(pool{k})"))
        .collect::<Vec<_>>()
        .join(" + ");
    if !conflict {
        text += " + await_final(audit) - 1";
    }
    text += ")\n";
    let mut ctx = GlobalContext::default();
    let sink = ctx.register_test_sink("out");
    let program = compile_program(&mut ctx, &LoadedProgram::test(&text)).unwrap();
    let root = program
        .outputs
        .iter()
        .find(|o| o.name == "out")
        .unwrap()
        .sink_consumer
        .as_ref()
        .unwrap()
        .producer_slot()
        .clone();
    let mut graph = Graph::default();
    graph.walk(&**root.read().unwrap().as_ref().unwrap());
    let store = graph.store.unwrap();
    let file = disk.then(TempFile::new);
    let memory = Arc::new(MemoryStorage::default());
    let inner: Arc<dyn CheckpointStorage> = if let Some(file) = &file {
        Arc::new(RedbStorage::create(&file.0).unwrap())
    } else {
        memory.clone()
    };
    let storage = Arc::new(Storage {
        inner,
        calls: AtomicUsize::new(0),
        batches: AtomicUsize::new(0),
    });
    let committer = Arc::new(CheckpointCommitter::new(storage.clone()));
    struct Measure(StoreCell, usize, bool);
    impl RunObserver for Measure {
        fn configure_dispatcher(&mut self, _: &mut Dispatcher) {
            self.0
                .read()
                .as_transaction_store()
                .unwrap()
                .measure_ahead(self.1, self.2);
        }
        fn drained(&mut self, _: bool) -> std::ops::ControlFlow<()> {
            std::ops::ControlFlow::Break(())
        }
    }
    let mut targets = Targets::default();
    targets.add_sinks(&program);
    let mut measure = Measure(store.clone(), writers, serial);
    let start = std::time::Instant::now();
    let end = if matches!(workload, Workload::Integrated(_)) {
        std::mem::take(&mut targets)
            .bind(committer.clone(), 1127)
            .unwrap()
            .run(rows, workers, &mut measure)
    } else {
        committer.open(1127).unwrap();
        if fail {
            memory.fail_commits();
        }
        crate::interpreter::durability::bind_transactions(
            committer.clone(),
            &[(store.clone(), graph.handles)],
        );
        targets.run_with_workers(rows, workers, &mut measure)
    };
    let us = start.elapsed().as_micros();
    if fail {
        let Err(reason) = end else {
            panic!("storage refusal terminates the run")
        };
        assert!(reason.to_string().contains("disk is full"), "{reason}");
        for again in [1, 4] {
            let Err(next) = targets.run_with_workers(rows, again, &mut PauseAtOnce) else {
                panic!("a failed checkpoint ends this graph permanently")
            };
            assert_eq!(
                next.to_string(),
                reason.to_string(),
                "every re-entry reports the first storage error"
            );
        }
        return;
    }
    assert!(matches!(
        end.unwrap(),
        crate::interpreter::dispatcher::Ended::Done(_)
    ));
    assert_eq!(
        sink.value().unwrap().as_function()[0].output,
        Value::int(count as i64),
        "each increment commits exactly once"
    );
    let (peak, attempts, held, lag, waited) =
        store.read().as_transaction_store().unwrap().ahead_stats();
    eprintln!(
        "VALIDATE {writers} {conflict} {workers} {rows} {disk} {serial} {count} {us} {} {} {peak} {attempts} {held} {lag} {waited}",
        storage.calls.load(Relaxed),
        storage.batches.load(Relaxed)
    );
}

#[test]
fn ahead_refusal() {
    for workers in [1, 4] {
        ahead_run(2, false, workers, 1, false, false, Workload::Refuse);
    }
}

#[test]
fn integrated_ahead_progress() {
    for workers in [1, 4] {
        for conflict in [false, true] {
            ahead_run(
                4,
                conflict,
                workers,
                1,
                false,
                false,
                Workload::Integrated(32),
            );
        }
    }
}

#[test]
fn ahead_progress() {
    for workers in [1, 4] {
        for conflict in [false, true] {
            ahead_run(2, conflict, workers, 1, false, false, Workload::Run(8));
        }
    }
}

#[test]
#[ignore = "release comparison on cambra-mac"]
fn ahead_benchmark() {
    for trial in 0..5 {
        for disk in [false, true] {
            for workers in [1, 4] {
                for rows in [1, 32] {
                    for writers in [4, 2, 1] {
                        for conflict in [false, true] {
                            if writers == 1 && conflict {
                                continue;
                            }
                            for serial in [trial % 2 == 0, trial % 2 != 0] {
                                ahead_run(
                                    writers,
                                    conflict,
                                    workers,
                                    rows,
                                    disk,
                                    serial,
                                    Workload::Integrated(96),
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}
#[cfg(test)]
type TransactionFrame = Vec<Part>;
#[cfg(test)]
struct HoldDecisions {
    store: StoreCell,
    writer: Arc<crate::interpreter::durability::committer::CheckpointCommitter>,
    seen: Arc<Mutex<Vec<TransactionFrame>>>,
    members: usize,
}
impl RunObserver for HoldDecisions {
    fn configure_dispatcher(&mut self, dispatcher: &mut Dispatcher) {
        let writer = self.writer.clone();
        let store = self.store.clone();
        let seen = self.seen.clone();
        let members = self.members;
        dispatcher.after_morsel = Some(Arc::new(move || {
            let mut seen = seen.lock().unwrap();
            let producer = store.read();
            let tx = producer.as_transaction_store().unwrap();
            let (attempts, visible) = tx.attempt_counts();
            if seen.is_empty() && attempts == 1 {
                assert_eq!(
                    visible, 0,
                    "a validation cannot publish before its checkpoint commits"
                );
                return;
            }
            if attempts >= 2 && seen.is_empty() {
                assert_eq!(
                    visible, 0,
                    "one worker validates both proposals while the disk is held"
                );
                assert_eq!(writer.uncommitted(), 2);
                writer.flush_first(1);
            } else if seen.len() == 1 {
                if visible == 0 {
                    return;
                }
                assert_eq!(
                    visible, 1,
                    "only the covered decision is visible while the next is held"
                );
                assert_eq!(
                    attempts, 2,
                    "a stale item cannot retry on an earlier checkpoint at the same tick"
                );
                writer.flush_first(1);
            } else {
                writer.flush();
                return;
            }
            let records = writer.crashed().open(1127).unwrap();
            seen.push((0..members).map(|i| saved(&records, i)).collect());
        }));
    }
    fn drained(&mut self, _: bool) -> std::ops::ControlFlow<()> {
        std::ops::ControlFlow::Break(())
    }
}

#[test]
fn ahead_held_stale_retry() {
    use crate::interpreter::durability::{bind_transactions, committer::CheckpointCommitter};
    let text = indoc::indoc! {r#"
        out = test_sink()
        pool: Cell(Int) := 0
        for x in [1]:
            with begin():
                pool := pool + x
        for y in [2]:
            with begin():
                pool := pool + y
        out << await_final(pool)
    "#};
    let build = || {
        let mut ctx = GlobalContext::default();
        let sink = ctx.register_test_sink("out");
        let program = compile_program(&mut ctx, &LoadedProgram::test(text)).unwrap();
        let root = program
            .outputs
            .iter()
            .find(|o| o.name == "out")
            .unwrap()
            .sink_consumer
            .as_ref()
            .unwrap()
            .producer_slot()
            .clone();
        (program, sink, root)
    };
    let (program, sink, root) = build();
    let mut graph = Graph::default();
    graph.walk(&**root.read().unwrap().as_ref().unwrap());
    let store = graph.store.unwrap();
    let writer = Arc::new(CheckpointCommitter::in_memory());
    writer.open(1127).unwrap();
    writer.commit_at_steps();
    let mut observer = HoldDecisions {
        store: store.clone(),
        writer: writer.clone(),
        seen: Default::default(),
        members: graph.handles.len() + 1,
    };
    bind_transactions(writer, &[(store, graph.handles)]);
    let mut targets = Targets::default();
    targets.add_sinks(&program);
    targets.run_with_workers(1, 1, &mut observer).unwrap();
    assert_eq!(sink.value().unwrap().as_function()[0].output, Value::int(3));
    let seen = observer.seen.lock().unwrap();
    assert_eq!(
        seen.len(),
        2,
        "both increments reached the store before either was durable"
    );
    let released = root
        .read()
        .unwrap()
        .as_ref()
        .unwrap()
        .tiling()
        .empty_guard();
    let disk_frame = |i: usize| (seen[i].clone(), checkpoint::encode("release", &released));
    for stop in 1..=3 {
        let (frame, _) =
            crate::interpreter::durability::disk_cuts::crash(&disk_frame(0), &disk_frame(1), stop);
        assert_eq!(
            frame,
            seen[usize::from(stop == 3)],
            "redb exposes exactly the last committed outcome at the unchanged clock"
        );
    }
    for (i, frame) in seen.iter().enumerate() {
        let bytes = &frame.last().unwrap().0;
        let outcomes = crate::interpreter::commit_operator::saved_attempts(bytes);
        assert_eq!(
            outcomes.iter().flatten().filter(|a| !a.committed).count(),
            i,
            "the second batch covers one rejection"
        );
        assert_eq!(
            crate::interpreter::commit_operator::saved_frontier(bytes),
            crate::interpreter::commit_operator::saved_frontier(&seen[0].last().unwrap().0),
            "a rejected attempt consumes no tick"
        );
        let (fresh, answer, slot) = build();
        let released = slot
            .read()
            .unwrap()
            .as_ref()
            .unwrap()
            .tiling()
            .empty_guard();
        install(&slot, frame, released);
        let mut resumed = Graph::default();
        resumed.walk(&**slot.read().unwrap().as_ref().unwrap());
        let next = Arc::new(CheckpointCommitter::in_memory());
        next.open(1127).unwrap();
        bind_transactions(next.clone(), &[(resumed.store.unwrap(), resumed.handles)]);
        let mut restart = Targets::default();
        restart.add_sinks(&fresh);
        restart.run_with_workers(1, 4, &mut PauseAtOnce).unwrap();
        assert!(
            next.written() > 0 && next.uncommitted() == 0,
            "restart covers its offline retry before returning"
        );
        use crate::interpreter::durability::records::CheckpointKey;
        let durable = next.crashed().open(1127).unwrap();
        let accepted = crate::interpreter::commit_operator::saved_attempts(
            &durable[&CheckpointKey::State(frame.len() - 1)],
        );

        assert_eq!(
            accepted.len(),
            2,
            "the recovered group retains both writers"
        );
        for (prior, final_outcome) in outcomes.iter().zip(&accepted) {
            let done = final_outcome.as_ref().unwrap();
            assert!(
                done.committed,
                "both writes are durable after offline retry"
            );
            // A crash before the rejection can let the second writer start
            // on the newer snapshot without ever making a stale attempt.
            let Some(prior) = prior else { continue };
            assert_eq!(done.item, prior.item, "retry preserves the original item");
            assert_eq!(
                done.step,
                prior.step + u64::from(!prior.committed),
                "only the rejected writer advances its proposal step"
            );
        }
        assert_eq!(
            answer.value().unwrap().as_function()[0].output,
            Value::int(3),
            "both crash cuts retry the unfinished item without new input"
        );
    }
}

#[rstest_log::rstest]
#[case::sum("out << sum([1, 2, 3])", 6)]
#[case::loop_body(
    indoc! {"
        total := 0
        for x in [1, 2, 3]:
            total += sum([x * y for y in [1, 2]])
        out << total
    "},
    18
)]
#[case::transaction(
    indoc! {"
        n: Cell(Int) := 0
        for x in [1, 2, 3]:
            with begin():
                n := n + x
        out << await_final(n)
    "},
    6
)]
#[case::two_stores(
    indoc! {"
        n: Cell(Int) := 0
        m: Cell(Int) := 10
        for x in [1, 2, 3]:
            with begin():
                n := n + x
        for y in [2,3]:
            with begin():
                m := m - y
        out << (await_final(n) + await_final(m))
    "},
    11
)]
fn durable_targets_reopen(
    #[case] body: &str,
    #[case] expected: i64,
    #[values(1, 4)] workers: usize,
) {
    use crate::interpreter::{
        SinkReadError, dispatcher::Ended, durability::redb_storage::TempFile,
    };
    let path = TempFile::new();
    let text = format!("out = test_sink()\n{body}\n");
    for restart in [false, true] {
        let mut ctx = GlobalContext::default();
        let sink = ctx.register_test_sink("out");
        let p = compile_program(&mut ctx, &LoadedProgram::test(&text)).unwrap();
        let mut targets = Targets::default();
        targets.add_sinks(&p);
        let mut run = targets.checkpointed(&path.0, 1128).unwrap();
        assert!(matches!(
            run.run(1, workers, &mut PauseAtOnce).unwrap(),
            Ended::Done(_)
        ));
        if restart {
            assert_eq!(
                sink.written_so_far(),
                Err(SinkReadError::NothingWritten),
                "a terminal checkpoint suppresses the complete sink delivery"
            );
        } else {
            assert_eq!(
                sink.value().unwrap().as_function()[0].output,
                Value::int(expected)
            );
        }
    }
}

#[rstest_log::rstest]
fn durable_targets_resume_holes(#[values(1, 4)] workers: usize) {
    use crate::interpreter::{dispatcher::Ended, durability::redb_storage::TempFile};
    let path = TempFile::new();
    let text = indoc! {"
        out = test_sink()
        n: Cell(Int) := 0
        for x in [item for item in source1() if item > 0]:
            with begin():
                n := n + x
                if x > 1:
                    out << n
    "};
    for restart in [false, true] {
        let mut ctx = GlobalContext::default();
        let feeds = live_int_sources(&mut ctx, &["source1"]);
        let sink = ctx.register_test_sink("out");
        let p = compile_program(&mut ctx, &LoadedProgram::test(text)).unwrap();
        let mut targets = Targets::default();
        targets.add_sinks(&p);
        let mut run = targets.checkpointed(&path.0, 1128).unwrap();
        let mut decided = Predicate::False;
        for (i, n) in [(7, 30), (3, 1), (5, 0), (2, 9)] {
            if i == 2 && !restart {
                break;
            }
            let k = Value::UInt(i);
            decided = decided.union(&Predicate::point(k.clone()));
            let mut feed = feeds[0].write().unwrap();
            feed.add_data(&[(k, Value::int(n))]);
            feed.set_yield_predicate(decided.clone());
            drop(feed);
            if !restart || i == 2 {
                assert!(matches!(
                    run.run(1, workers, &mut PauseAtOnce).unwrap(),
                    Ended::Paused(_)
                ));
            }
        }
        let expected = if restart {
            vec![(2, 40)]
        } else {
            vec![(7, 30)]
        };
        assert_eq!(
            keyed_ints(&sink.written_so_far().unwrap()),
            expected,
            "the next attempt uses the recovered mutation and original source key"
        );
    }
}

#[rstest_log::rstest]
fn a_partial_store_resumes_after_a_commit_before_the_last_initializer(
    #[values(1, 4)] workers: usize,
    #[values(false, true)] blind: bool,
) {
    use crate::interpreter::{dispatcher::Ended, durability::redb_storage::TempFile};
    let text = if blind {
        indoc! {"
            out = test_sink()
            settled = test_sink()
            a: Cell(Int) := 0
            c: Cell(Int) := sum(source1())
            for x in [7]:
                with begin():
                    a := x
                    out << x
            for z in [0]:
                with begin():
                    c := a + z
                    settled << a + z
        "}
    } else {
        indoc! {"
            out = test_sink()
            settled = test_sink()
            a: Cell(Int) := 10
            b: Cell(Int) := 100
            c: Cell(Int) := sum(source1())
            for x in [1]:
                with begin():
                    b := b + a + x
                    out << b
            for y in [2]:
                with begin():
                    b := b + c + y
            settled << await_final(b)
        "}
    };
    let path = TempFile::new();
    for restart in [false, true] {
        let mut ctx = GlobalContext::default();
        let feeds = live_int_sources(&mut ctx, &["source1"]);
        let commits = ctx.register_test_sink("out");
        let settled = ctx.register_test_sink("settled");
        let program = compile_program(&mut ctx, &LoadedProgram::test(text)).unwrap();
        let mut targets = Targets::default();
        targets.add_sinks(&program);
        let mut run = targets.checkpointed(&path.0, 1270).unwrap();
        if !restart {
            assert!(matches!(
                run.run(1, workers, &mut PauseAtOnce).unwrap(),
                Ended::Paused(_)
            ));
            assert_eq!(
                single_value(&commits.written_so_far().unwrap()),
                Value::int(if blind { 7 } else { 111 }),
                "the covered writer must publish before the missing seed arrives"
            );
            assert!(
                settled
                    .written_so_far()
                    .ok()
                    .is_none_or(|v| v.as_function().is_empty()),
                "the second writer waits even for a cell it only writes"
            );
        } else {
            let mut feed = feeds[0].write().unwrap();
            feed.add_data(&[(Value::UInt(0), Value::int(20))]);
            feed.set_yield_predicate(Predicate::True);
            drop(feed);
            assert!(matches!(
                run.run(1, workers, &mut PauseAtOnce).unwrap(),
                Ended::Done(_)
            ));
            assert!(
                commits
                    .written_so_far()
                    .ok()
                    .is_none_or(|v| v.as_function().is_empty()),
                "the acknowledged reply is never replayed"
            );
            assert_eq!(
                single_value(&settled.value().unwrap()),
                Value::int(if blind { 7 } else { 133 }),
                "the waiting writer reads the recovered value"
            );
        }
    }
}

#[rstest_log::rstest]
fn filtered_driver_releases_without_a_reply_or_later_commit(
    #[values(1, 4)] workers: usize,
    #[values(false, true)] delayed_seed: bool,
) {
    use crate::interpreter::{dispatcher::Ended, durability::redb_storage::TempFile};
    let seed = if delayed_seed { "sum(source2())" } else { "0" };
    let text = formatdoc! {"
        out = test_sink()
        n: Cell(Int) := {seed}
        for x in [item for item in source1() if item > 0]:
            with begin():
                n := n + x
        out << await_final(n)
    "};
    let path = TempFile::new();
    let mut before_restart = None;
    for restart in [false, true] {
        let mut ctx = GlobalContext::default();
        let feeds = live_int_sources(&mut ctx, &["source1", "source2"]);
        let sink = ctx.register_test_sink("out");
        let p = compile_program(&mut ctx, &LoadedProgram::test(&text)).unwrap();
        let mut targets = Targets::default();
        targets.add_sinks(&p);
        let mut graph = Graph::default();
        let root = p
            .outputs
            .iter()
            .find(|o| o.name == "out")
            .unwrap()
            .sink_consumer
            .as_ref()
            .unwrap()
            .producer_slot();
        graph.walk(&**root.read().unwrap().as_ref().unwrap());
        let mut run = targets.checkpointed(&path.0, 1128).unwrap();
        let mut decided = Predicate::False;
        for (i, n) in [(7, 0), (3, 0), (5, 9), (2, 0)] {
            if !restart && i == 5 {
                break;
            }
            if i == 5 && delayed_seed {
                let mut seed = feeds[1].write().unwrap();
                seed.add_data(&[(Value::UInt(0), Value::int(17))]);
                seed.set_yield_predicate(Predicate::True);
            }
            let k = Value::UInt(i);
            decided = decided.union(&Predicate::point(k.clone()));
            let mut feed = feeds[0].write().unwrap();
            feed.add_data(&[(k, Value::int(n))]);
            feed.set_yield_predicate(decided.clone());
            drop(feed);
            if restart && i == 7 {
                continue;
            }
            assert!(matches!(
                run.run(1, workers, &mut PauseAtOnce).unwrap(),
                Ended::Paused(_)
            ));
            let mut checked = false;
            for handle in &graph.handles {
                let mut driver = false;
                handle.visit_input_producers(&mut |role, input| {
                    if role != "source" {
                        return;
                    }
                    driver = true;
                    let gate = input.base().release_gate.get().unwrap();
                    assert_eq!(
                        gate.issued().whole_keys(),
                        decided,
                        "the driver finishes exactly the decided items"
                    );
                    assert_eq!(
                        gate.forwarded(),
                        gate.issued(),
                        "key {i} retires without another commit"
                    );
                });
                if driver {
                    checked = true;
                    let complete = handle.complete();
                    if restart {
                        let gaps = before_restart.as_ref().unwrap();
                        assert!(
                            complete.subsumes(gaps),
                            "a new attempt preserves every filtered gap across recovery"
                        );
                    } else {
                        assert!(
                            !complete.is_empty(),
                            "a filtered gap closes attempts without a proposal"
                        );
                        before_restart = Some(complete);
                    }
                }
            }
            assert!(checked, "the graph contains a source subscription");
        }

        if restart {
            feeds[0]
                .write()
                .unwrap()
                .set_yield_predicate(Predicate::True);
            assert!(matches!(
                run.run(1, workers, &mut PauseAtOnce).unwrap(),
                Ended::Done(_)
            ));
            assert_eq!(
                sink.value().unwrap().as_function()[0].output,
                Value::int(if delayed_seed { 26 } else { 9 }),
                "recovery preserves the unresolved seed and applies the one live input once"
            );
        }
    }
}

#[rstest_log::rstest]
fn durable_stdin_reopens_before_publication_and_after_release(#[values(1, 4)] workers: usize) {
    use crate::interpreter::{
        SinkReadError,
        dispatcher::Ended,
        durability::redb_storage::TempFile,
        stdio::{StdinDataSource, StdinMessage},
    };
    let path = TempFile::new();
    let text = indoc! {"
        import std::io::stdin
        out = test_sink()
        total = test_sink()
        total << sum([1 for line in stdin::lines()])
        for line in stdin::lines():
            out << (1 if line == \"a\" else 2)
    "};
    for phase in 0..4 {
        let (tx, rx) = std::sync::mpsc::channel();
        let mut ctx = GlobalContext::default();
        ctx.register_source(Arc::new(std::sync::RwLock::new(StdinDataSource::reading(
            rx,
        ))));
        let sink = ctx.register_test_sink("out");
        let total = ctx.register_test_sink("total");
        let p = compile_program(&mut ctx, &LoadedProgram::test(text)).unwrap();
        let mut targets = Targets::default();
        targets.add_sinks(&p);
        let mut run = targets.checkpointed(&path.0, 1159).unwrap();
        if phase != 1 {
            tx.send(StdinMessage::Line(
                if phase == 0 { "a" } else { "b" }.into(),
            ))
            .unwrap();
        }
        if phase == 2 {
            tx.send(StdinMessage::Eof).unwrap();
        }
        let mut end = run.run(1, workers, &mut PauseAtOnce).unwrap();
        if phase == 2 {
            assert!(
                matches!(end, Ended::Paused(_)),
                "new input and EOF must wait for durable admission"
            );
            end = run.run(1, workers, &mut PauseAtOnce).unwrap();
        }
        assert_eq!(
            matches!(end, Ended::Done(_)),
            phase >= 2,
            "only committed EOF closes the stream at phase {phase}"
        );
        if phase == 2 {
            assert_eq!(
                total.value().unwrap().as_function()[0].output,
                Value::int(2),
                "the terminal reader counts each input once across two restarts"
            );
        }
        match phase {
            0 | 3 => assert_eq!(
                sink.written_so_far(),
                Err(SinkReadError::NothingWritten),
                "queued and post-EOF input stay invisible"
            ),
            1 => assert_eq!(
                keyed_ints(&sink.written_so_far().unwrap()),
                vec![(0, 1)],
                "offline recovery publishes the retained row"
            ),
            _ => assert_eq!(
                keyed_ints(&sink.written_so_far().unwrap()),
                vec![(1, 2)],
                "a reclaimed prefix preserves the next source key"
            ),
        }
    }
}

/// Construct the redb cut after a sink saved an out-of-order release.
/// Reopen with just the sink record as evidence for the deleted row.
#[rstest_log::rstest]
fn durable_stdin_sparse_guard_replay(
    #[values(1, 4)] workers: usize,
    #[values(false, true)] missing_guard: bool,
) {
    use crate::interpreter::{
        durability::{
            committer::CheckpointStorage,
            records::{Batch, CheckpointKey, Partition},
            redb_storage::{RedbStorage, TempFile},
        },
        stdio::{StdinDataSource, StdinMessage},
    };
    let path = TempFile::new();
    for phase in 0..2 {
        if phase == 1 {
            let storage = RedbStorage::create(&path.0).unwrap();
            let saved = storage.open(1159).unwrap();
            let key = CheckpointKey::Input(0, 1u64.to_be_bytes());
            assert!(
                saved.contains_key(&key),
                "the admission persisted the middle row before publication"
            );
            let released = if missing_guard { 0 } else { 1 };
            let guard = TileGuard::Function(crate::interpreter::FunctionGuard::Domain(
                Predicate::point(Value::UInt(released)),
            ));
            let changes = vec![
                (key, None),
                (
                    CheckpointKey::Sink(0),
                    Some(checkpoint::encode("sink", &(guard, false))),
                ),
            ];
            storage
                .commit(Partition::Data(0), vec![Batch::of(changes)])
                .unwrap();
        }
        let (tx, rx) = std::sync::mpsc::channel();
        let mut ctx = GlobalContext::default();
        ctx.register_source(Arc::new(std::sync::RwLock::new(StdinDataSource::reading(
            rx,
        ))));
        let sink = ctx.register_test_sink("out");
        let p = compile_program(
            &mut ctx,
            &LoadedProgram::test(indoc! {"
                import std::io::stdin
                out = test_sink()
                for line in stdin::lines():
                    out << (1 if line == \"a\" else 2)
            "}),
        )
        .unwrap();
        let mut targets = Targets::default();
        targets.add_sinks(&p);
        let mut run = targets.checkpointed(&path.0, 1159).unwrap();
        if phase == 0 {
            for s in ["a", "b", "c"] {
                tx.send(StdinMessage::Line(s.into())).unwrap();
            }
        }
        let result = run.run(1, workers, &mut PauseAtOnce);
        if phase == 1 && missing_guard {
            let err = result
                .err()
                .expect("a missing row requires a persisted release");
            assert!(
                format!("{err:?}").contains("missing source row 1"),
                "{err:?}"
            );
        } else {
            result.unwrap();
            if phase == 1 {
                assert_eq!(
                    keyed_ints(&sink.written_so_far().unwrap()),
                    vec![(0, 1), (2, 2)],
                    "guard replay preserves the exact outstanding keys without another input"
                );
            }
        }
    }
    if missing_guard {
        let storage = RedbStorage::create(&path.0).unwrap();
        assert!(
            storage
                .open(1159)
                .unwrap()
                .contains_key(&CheckpointKey::Input(0, 0u64.to_be_bytes())),
            "a refused recovery must not delete even a row covered by the replayed guard"
        );
    }
}

#[rstest_log::rstest]
fn durable_targets_reopen_grouped_input(#[values(1, 4)] workers: usize) {
    use crate::interpreter::{dispatcher::Ended, durability::redb_storage::TempFile};
    let path = TempFile::new();
    let text = indoc! {r"
        out = test_sink()
        out << sum([sum(g) for g in groupby(source1(), \x -> x > 2)])
    "};
    for phase in 0..3 {
        let mut ctx = GlobalContext::default();
        let feeds = live_int_sources(&mut ctx, &["source1"]);
        let sink = ctx.register_test_sink("out");
        let p = compile_program(&mut ctx, &LoadedProgram::test(text)).unwrap();
        let mut targets = Targets::default();
        targets.add_sinks(&p);
        let mut run = targets.checkpointed(&path.0, 1130).unwrap();
        let items = [(5, 4), (1, 1), (3, 3), (7, 2), (2, 5)];
        let rows: Vec<_> = items
            .iter()
            .take(phase * 2 + 1)
            .map(|&(i, n)| (Value::UInt(i), Value::int(n)))
            .collect();
        let mut source = feeds[0].write().unwrap();
        source.add_data(&rows);
        source.set_yield_predicate(if phase == 2 {
            Predicate::True
        } else {
            Predicate::union_all(rows.into_iter().map(|(i, _)| Predicate::point(i)).collect())
        });
        drop(source);
        let end = run.run(1, workers, &mut PauseAtOnce).unwrap();
        assert_eq!(matches!(end, Ended::Done(_)), phase == 2);
        if phase == 2 {
            assert_eq!(
                sink.value().unwrap().as_function()[0].output,
                Value::int(15),
                "reopening twice preserves both groups without counting old rows twice"
            );
        }
    }
}

#[rstest_log::rstest]
fn split_nested_accumulator(
    #[values(1, 4)] workers: usize,
    #[values(false, true)] inner_behind: bool,
    #[values(false, true)] missing: bool,
) {
    use crate::interpreter::{
        dispatcher::Ended,
        durability::{
            committer::{CheckpointCommitter, CheckpointStorage},
            records::{CheckpointFile, CheckpointKey},
            redb_storage::{TempFile, directory::Directory},
        },
    };
    use std::fs;
    struct Scratch(TempFile);
    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0.0);
        }
    }
    let scratch = Scratch(TempFile::new());
    let path = &scratch.0.0;
    let open = || Directory::sharded(path, 16).unwrap();
    let text = indoc! {"
        out = test_sink()
        total := 0
        for a in source1():
            inner := 0
            for b in [1, 2, 3, 4]:
                inner += a + b
            total += inner * a
        out << total
    "};
    let phase = |n: usize, crash: bool| {
        let mut ctx = GlobalContext::default();
        let feeds = live_int_sources(&mut ctx, &["source1"]);
        let sink = ctx.register_test_sink("out");
        let p = compile_program(&mut ctx, &LoadedProgram::test(text)).unwrap();
        let mut targets = Targets::default();
        targets.add_sinks(&p);
        let db = Arc::new(open());
        let writer = Arc::new(if crash {
            CheckpointCommitter::held(db.clone())
        } else {
            CheckpointCommitter::new(db.clone())
        });
        let mut run = targets.bind(writer.clone(), 1165).unwrap();
        let mut feed = feeds[0].write().unwrap();
        let rows = [
            (Value::UInt(0), Value::int(1)),
            (Value::UInt(1), Value::int(2)),
            (Value::UInt(2), Value::int(3)),
        ];
        feed.add_data(&rows[..n]);
        feed.set_yield_predicate(if n == 3 {
            Predicate::True
        } else {
            Predicate::at_or_below(rows[n - 1].0.clone())
        });
        drop(feed);
        let end = run.run(1, workers, &mut PauseAtOnce).unwrap();
        assert_eq!(matches!(end, Ended::Done(_)), n == 3);
        if crash {
            let groups = db.loop_inputs();
            let behind = *groups.keys().nth(usize::from(inner_behind)).unwrap();
            writer.crash_before_partition(db.partition(CheckpointFile::Group(behind)));
        }
        if n == 3 {
            assert_eq!(
                sink.value().unwrap().as_function()[0].output,
                Value::int(116),
                "each nested row contributes its sum exactly once across two restarts"
            );
        }
    };
    if !missing {
        phase(1, false);
    }
    phase(2, true);
    let groups = open().loop_inputs();
    let heads: Vec<_> = groups.keys().copied().collect();
    assert_eq!(
        heads.len(),
        2,
        "each recurrence has a separate checkpoint group: {groups:?}"
    );
    let inner = heads[1];
    let behind = heads[usize::from(inner_behind)];
    assert!(inner < 16 && heads[0] != inner);

    let records = open().open(1165).unwrap();
    assert_eq!(
        records.contains_key(&CheckpointKey::State(behind)),
        !missing,
        "the crash retains the selected prefix"
    );
    phase(2, false);
    let records = open().open(1165).unwrap();
    assert_eq!(
        groups[&inner].len(),
        2,
        "the store body and driver source belong to the same group"
    );
    for &(id, input) in &groups[&inner] {
        let guards: Vec<TileGuard> =
            checkpoint::decode("inputs", &records[&CheckpointKey::Released(id)]);
        assert!(
            guards[input].covers_path(&[Value::UInt(0)]),
            "the first nested row is durably discharged before the second crash: {id} {guards:?}"
        );
    }
    phase(3, false);
}

// Each lane can finish a different prefix while the graph is paused.
// Keep the source open so a terminal answer cannot mask missing work.
#[rstest_log::rstest]
fn independent_file_prefixes(#[values(1, 4)] workers: usize) {
    use crate::interpreter::{dispatcher::Ended, durability::committer::CheckpointCommitter};
    let text = indoc! {"
        out = test_sink()
        total := 0
        for a in source1():
            inner := 0
            for b in [1, 2]:
                inner += a + b
            total += inner * a
        out << total
    "};
    let run = |writer: Arc<CheckpointCommitter>, finish: bool| {
        let mut ctx = GlobalContext::default();
        let feeds = live_int_sources(&mut ctx, &["source1"]);
        let sink = ctx.register_test_sink("out");
        let p = compile_program(&mut ctx, &LoadedProgram::test(text)).unwrap();
        let mut targets = Targets::default();
        targets.add_sinks(&p);
        let mut run = targets.bind(writer, 1165).unwrap();
        let mut feed = feeds[0].write().unwrap();
        let rows = [
            (Value::UInt(0), Value::int(1)),
            (Value::UInt(1), Value::int(2)),
        ];
        feed.add_data(&rows[..if finish { 2 } else { 1 }]);
        feed.set_yield_predicate(if finish {
            Predicate::True
        } else {
            Predicate::at_or_below(Value::UInt(0))
        });
        drop(feed);
        let end = run.run(1, workers, &mut PauseAtOnce).unwrap();
        assert_eq!(matches!(end, Ended::Done(_)), finish);
        if finish {
            assert_eq!(
                sink.value().unwrap().as_function()[0].output,
                Value::int(19),
                "every combination must count each inner round once"
            );
        }
        run
    };
    let writer = Arc::new(CheckpointCommitter::in_memory());
    let _paused = run(writer.clone(), false);
    let (lengths, cuts) = writer.independent_cuts();
    assert!(
        lengths.len() >= 2,
        "at least two files must have pending writes"
    );
    assert_eq!(
        cuts.len(),
        lengths.iter().map(|n| n + 1).product::<usize>(),
        "every independent prefix, including empty and full, must be restored"
    );
    eprintln!("workers={workers} queued={lengths:?} cuts={}", cuts.len());
    writer.halt_with_at_least(1).unwrap();
    for db in cuts {
        run(Arc::new(CheckpointCommitter::new(Arc::new(db))), true);
    }
}

// The original two_writers_replying_on_one_store case has ten replies.
// Check keys and balances directly, independent of rendering and delivery order.
#[rstest_log::rstest]
fn both_writers_recover_their_replies(
    #[values(1, 4)] workers: usize,
    #[values(1, usize::MAX)] rows: usize,
) {
    use crate::interpreter::{
        dispatcher::Ended,
        durability::{
            committer::{CheckpointCommitter, MemoryStorage},
            records::CheckpointKey,
        },
    };
    struct Restart {
        db: MemoryStorage,
        released: Predicate,
        delivered: usize,
        persisted: Option<(TileGuard, Value)>,
    }
    #[cfg(test)]
    struct Capture {
        db: Arc<MemoryStorage>,
        cuts: Arc<Mutex<Vec<Restart>>>,
        feed: crate::ccl::SourceDefinition<TestDataSource>,
        sink: Arc<crate::interpreter::TestSink>,
        delivered: usize,
    }
    impl RunObserver for Capture {
        fn configure_dispatcher(&mut self, dispatcher: &mut Dispatcher) {
            let db = self.db.clone();
            let cuts = self.cuts.clone();
            let feed = self.feed.runtime();
            let sink = self.sink.clone();
            let delivered = self.delivered;
            dispatcher.after_morsel = Some(Arc::new(move || {
                let mut cuts = cuts.lock().unwrap();
                // Read the release first. Its checkpoint must already be in this snapshot.
                let released = feed.read().unwrap().get_released_predicate();
                let snapshot = db.crashed();
                if snapshot.commits().0 == 0
                    || cuts.last().is_some_and(|last| {
                        last.db.commits() == snapshot.commits() && last.delivered == delivered
                    })
                {
                    return;
                }
                let saved = snapshot.record(&CheckpointKey::Sink(0)).map(|bytes| {
                    checkpoint::try_decode::<(TileGuard, bool)>("sink", &bytes).unwrap()
                });
                if !matches!(saved, Some((_, true))) {
                    // Only replies already delivered at this cut can support the
                    // saved release. Never borrow rows from the completed run.
                    let persisted = saved.and_then(|(guard, _)| match sink.written_so_far() {
                        Ok(value) => Some((guard, value)),
                        Err(crate::interpreter::SinkReadError::NothingWritten) => None,
                        Err(error) => panic!("a partial sink answer must be valid: {error:?}"),
                    });
                    cuts.push(Restart {
                        db: snapshot,
                        released,
                        delivered,
                        persisted,
                    });
                }
            }));
        }
        fn drained(&mut self, _: bool) -> std::ops::ControlFlow<()> {
            std::ops::ControlFlow::Break(())
        }
    }
    let text = indoc! {"
        out: Feed(_)
        pool: Cell(Int) := 100
        for x in source1():
            with begin():
                pool := pool - x
                out << pool
        for y in source1():
            with begin():
                pool := pool + 10 * y
                out << pool
        out
    "};
    let cuts = Arc::new(Mutex::new(Vec::new()));
    let run = |restart: Restart, record: bool| {
        let Restart {
            db,
            released,
            delivered,
            persisted,
        } = restart;
        let db = Arc::new(db);
        let mut ctx = GlobalContext::default();
        let feeds = live_int_sources(&mut ctx, &["source1"]);
        let mut program = compile_program(&mut ctx, &LoadedProgram::test(text)).unwrap();
        let producer = program.main_mut().unwrap().producer.take().unwrap();
        let sink = Arc::new(crate::interpreter::TestSink::default());
        let mut targets = Targets::default();
        targets.add_main(
            &program,
            Arc::new(std::sync::RwLock::new(Some(producer))),
            sink.clone(),
        );
        let mut run = targets
            .bind(Arc::new(CheckpointCommitter::new(db.clone())), 1125)
            .unwrap();
        let batches = two_batches();
        for end in delivered..=2 {
            let mut feed = feeds[0].write().unwrap();
            let start = if end == delivered { 0 } else { end - 1 };
            let kept = batches[start..end]
                .iter()
                .flat_map(|(items, _)| items)
                .filter(|(k, _)| !released.contains(k))
                .cloned()
                .collect::<Vec<_>>();
            feed.add_data(&kept);
            feed.set_yield_predicate(batches[end - 1].1.clone());
            drop(feed);
            let mut capture = Capture {
                db: db.clone(),
                cuts: cuts.clone(),
                feed: feeds[0].clone(),
                sink: sink.clone(),
                delivered: end,
            };
            let mut pause = PauseAtOnce;
            let observer: &mut dyn RunObserver = if record { &mut capture } else { &mut pause };
            let status = run.run(rows, workers, observer).unwrap();
            assert_eq!(matches!(status, Ended::Done(_)), end == 2);
        }
        let written = sink.value().unwrap();
        // Keep only rows covered by the crashed sink's durable release. Any
        // other row must come from the restored graph, even if sent before.
        let prior = persisted.iter().flat_map(|(guard, value)| {
            value
                .as_function()
                .iter()
                .filter(move |b| guard.covers_path(std::slice::from_ref(&b.input)))
        });
        let mut replies = [[None; 5]; 2];
        for binding in prior.chain(written.as_function().iter()) {
            let Value::Union { tag, inner } = &binding.input else {
                panic!("each reply carries its writer tag")
            };
            let Value::UInt(item) = **inner else {
                panic!("each reply carries its source position")
            };
            let site = match tag.to_string().as_str() {
                "out<<" => 0,
                "out<<#1" => 1,
                other => panic!("unexpected writer {other}"),
            };
            assert!(
                replies[site][item as usize]
                    .replace(binding.output.as_int().to_i64().unwrap())
                    .is_none(),
                "a writer replies only once per source item"
            );
        }
        // A deposit can return the balance to a previous value. Try every
        // matching continuation so a valid detour is never mistaken for a loss.
        fn serial(pool: i64, left: [[Option<i64>; 5]; 2]) -> bool {
            if left.iter().flatten().all(Option::is_none) {
                return pool == 100 - 15 + 150;
            }
            left.iter()
                .zip([-1, 10])
                .enumerate()
                .any(|(site, (writer, scale))| {
                    writer.iter().enumerate().any(|(item, reply)| {
                        let expected = pool + scale * (i64::try_from(item).unwrap() + 1);
                        if *reply != Some(expected) {
                            return false;
                        }
                        let mut rest = left;
                        rest[site][item] = None;
                        serial(expected, rest)
                    })
                })
        }
        assert!(
            replies.iter().flatten().all(Option::is_some),
            "both writers must reply to all five source items: {replies:?}"
        );
        assert!(
            serial(100, replies),
            "all ten replies must share one serial history: {replies:?}"
        );
    };
    run(
        Restart {
            db: MemoryStorage::default(),
            released: Predicate::False,
            delivered: 1,
            persisted: None,
        },
        true,
    );
    let cuts = std::mem::take(&mut *cuts.lock().unwrap());
    for end in [1, 2] {
        assert!(
            cuts.iter().any(|c| c.delivered == end),
            "both input deliveries must contribute crash cuts"
        );
    }
    let reclaimed = cuts
        .iter()
        .filter(|c| c.released.contains(&Value::UInt(0)))
        .count();
    assert!(
        reclaimed > 0,
        "a restart must omit a reclaimed source position"
    );
    eprintln!(
        "workers={workers} rows={rows} restores={} reclaimed={reclaimed}",
        cuts.len()
    );
    for cut in cuts {
        run(cut, false);
    }
}

#[rstest_log::rstest]
#[case::conflict("sum(gate())", 0, false, 55)]
#[case::partial_sum("sum([v + x for v in gate()])", 1, false, 30)]
#[case::replayed_sum("sum([v + x for v in gate()])", 1, true, 30)]
fn a_pending_map_increment_resumes_without_its_source(
    #[case] aggregate: &str,
    #[case] other_key: i64,
    #[case] replay: bool,
    #[case] expected: i64,
    #[values(1, 4)] workers: usize,
) {
    use crate::interpreter::durability::redb_storage::TempFile;
    let path = TempFile::new();
    let text = formatdoc! {"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v): v
                case Option::none: 0
        out = test_sink()
        m: Cell(Map(Int, Int)) := box(map([(0, 10)]))
        for x in source1():
            with begin():
                n = or_zero(m[0]) + {aggregate} + x
                m[0] := n
                out << n
        for y in source2():
            with begin():
                m[{other_key}] := y
    "};
    for phase in 0..3 {
        let mut ctx = GlobalContext::default();
        let feeds = live_int_sources(&mut ctx, &["source1", "source2", "gate"]);
        let sink = ctx.register_test_sink("out");
        let p = compile_program(&mut ctx, &LoadedProgram::test(&text)).unwrap();
        let mut targets = Targets::default();
        targets.add_sinks(&p);
        let mut run = targets.checkpointed(&path.0, 1133).unwrap();
        let send = |i: usize, k: u64, n: i64, done: bool| {
            let mut feed = feeds[i].write().unwrap();
            feed.add_data(&[(Value::UInt(k), Value::int(n))]);
            feed.set_yield_predicate(if done {
                Predicate::True
            } else {
                Predicate::point(Value::UInt(k))
            });
        };
        let partial = other_key == 1;
        if phase == 0 {
            send(0, 7, 3, false);
            if partial {
                send(2, 0, 9, false);
            }
            run.run(1, workers, &mut PauseAtOnce).unwrap();
            // The other writer’s commit captures the waiting attempt at the earlier tick.
            send(1, 0, 50, false);
        } else if phase == 1 {
            if replay {
                send(2, 0, 9, false);
            }
            send(2, u64::from(partial), 2, true);
        }
        run.run(1, workers, &mut PauseAtOnce).unwrap();
        let values = sink
            .written_so_far()
            .ok()
            .map(|t| keyed_ints(&t))
            .unwrap_or_default();
        assert_eq!(
            values,
            if phase == 1 {
                vec![(7, expected)]
            } else {
                vec![]
            },
            "the retained item replies once at its original key when the body completes, phase {phase}"
        );
    }
}

#[rstest_log::rstest]
fn offline_readers_recover_distinct_ticks_of_the_same_map(#[values(1, 4)] workers: usize) {
    use crate::interpreter::durability::redb_storage::TempFile;
    let path = TempFile::new();
    let text = formatdoc! {"
        def or_zero(o: Option(Int)) => Int:
            match o:
                case Option::some(v): v
                case Option::none: 0
        left = test_sink()
        right = test_sink()
        m: Cell(Map(Int, Int)) := box(map([(0, 10), (1, 20)]))
        offset: Cell(Int) := 3
        prices: Cell(Map(Int, Int)) := box(map([(0, 7), (1, 9)]))
        for x in first():
            with begin():
                i = x + sum(block1())
                n = or_zero(m[i]) + offset + or_zero(prices[i])
                m[x] := n
                offset := offset + 1
                left << n
        for y in second():
            with begin():
                n = or_zero(m[y + sum(block2())]) + 2
                m[y] := n
                right << n
        for k in updates():
            with begin():
                m[k] := 50
    "};
    for phase in 0..2 {
        let mut ctx = GlobalContext::default();
        let feeds = live_int_sources(
            &mut ctx,
            &["first", "second", "updates", "block1", "block2"],
        );
        let left = ctx.register_test_sink("left");
        let right = ctx.register_test_sink("right");
        let p = compile_program(&mut ctx, &LoadedProgram::test(&text)).unwrap();
        let root = p
            .outputs
            .iter()
            .find(|o| o.name == "left")
            .unwrap()
            .sink_consumer
            .as_ref()
            .unwrap()
            .producer_slot()
            .clone();
        let mut graph = Graph::default();
        graph.walk(&**root.read().unwrap().as_ref().unwrap());
        let store = graph.store.unwrap();
        let mut targets = Targets::default();
        targets.add_sinks(&p);
        let mut run = targets.checkpointed(&path.0, 1133).unwrap();
        if phase == 1 {
            run.run(1, workers, &mut PauseAtOnce).unwrap();
        }
        let mut send = |i: usize, k: u64, n: i64| {
            let mut feed = feeds[i].write().unwrap();
            feed.add_data(&[(Value::UInt(k), Value::int(n))]);
            feed.set_yield_predicate(if i >= 3 {
                Predicate::True
            } else {
                Predicate::point(Value::UInt(k))
            });
            drop(feed);
            run.run(1, workers, &mut PauseAtOnce).unwrap();
        };
        if phase == 0 {
            send(0, 7, 0);
            send(2, 0, 1);
            send(1, 8, 1);
            send(2, 1, 2);
        } else {
            {
                let producer = store.read();
                let tile = producer.get_impl(producer.tiling().universal_guard());
                assert!(
                    tile.store_change_positions().is_empty(),
                    "the first restored tile omits edits held only for recovery"
                );
                let Tile::Store { decided, .. } = &tile else {
                    unreachable!()
                };
                assert!(
                    crate::interpreter::commit_operator::store_decided_positions(decided, 0)
                        .is_empty(),
                    "the first restored tile omits released decisions"
                );
                let Value::Function(rows) = tile
                    .store_base("m")
                    .expect("the restored store publishes the initialized map")
                    .index_at(0)
                else {
                    unreachable!()
                };
                assert!(
                    rows.iter()
                        .any(|r| r.input == Value::int(1) && r.output == Value::int(50)),
                    "the restored tile starts from the released value"
                );
            }
            send(4, 0, 0);
            assert_eq!(
                keyed_ints(&right.written_so_far().unwrap()),
                vec![(8, 52)],
                "the later snapshot includes the update to key one"
            );
            send(3, 0, 0);
            assert_eq!(
                keyed_ints(&left.written_so_far().unwrap()),
                vec![(7, 20)],
                "the first reader can still finish from the base"
            );
        }
    }
}
