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

struct Cut {
    parts: Vec<(Vec<u8>, Vec<u8>)>,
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

fn capture(slot: &ProducerSlot) -> Cut {
    let root = slot.read().unwrap();
    let reader = &**root.as_ref().unwrap();
    let mut graph = Graph::default();
    graph.walk(reader);
    let parts = graph
        .detach()
        .expect("a serial cut reserves every state")
        .into_iter()
        .map(|copy| copy())
        .collect();
    Cut {
        parts,
        answer: at_reply(reader, &mut |p| read(p)),
        sink_input: read(reader),
        sink_release: reader.obsolete_guard(),
    }
}
fn install(slot: &ProducerSlot, parts: &[(Vec<u8>, Vec<u8>)], released: TileGuard) {
    let root = slot.read().unwrap();
    let reader = &**root.as_ref().unwrap();
    let mut graph = Graph::default();
    graph.walk(reader);
    let decoded: Vec<Vec<TileGuard>> = parts
        .iter()
        .map(|(_, guards)| checkpoint::decode("input guards", guards))
        .collect();
    let mut records = parts.iter().zip(&decoded);
    graph.each(|p| {
        let ((state, _), guards) = records.next().unwrap();
        p.restore(state, guards)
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
}
impl RunObserver for Trace {
    fn configure_dispatcher(&mut self, dispatcher: &mut Dispatcher) {
        let root = self.root.clone();
        let cuts = self.cuts.clone();
        cuts.lock().unwrap().push(capture(&root));
        dispatcher.after_morsel = Some(Arc::new(move || cuts.lock().unwrap().push(capture(&root))));
    }
    fn drained(&mut self, _: bool) -> std::ops::ControlFlow<()> {
        std::ops::ControlFlow::Continue(())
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
    cuts.push(capture(&root));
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

#[test]
fn filtered_progress_on_an_open_source_survives_without_a_tick() {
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
    let mut decided = Predicate::False;
    let mut previous = None;
    for (offset, value) in [(7, 30), (3, 1), (5, 0)] {
        let key = Value::UInt(offset);
        decided = decided.union(&Predicate::point(key.clone()));
        {
            let mut source = feeds[0].write().unwrap();
            source.add_data(&[(key, Value::int(value))]);
            source.set_yield_predicate(decided.clone());
        }
        targets.run_with_workers(1, 1, &mut PauseAtOnce).unwrap();
        let cut = capture(&root);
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
        let (_program, _feeds, _sink, fresh) = build();
        verify(&fresh, cut);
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
            parts.into_iter().map(|encode| encode()).collect(),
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

type LoopFrame = (Vec<(Vec<u8>, Vec<u8>)>, TileGuard);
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
    for (index, (parts, guard)) in cuts.drain(..).enumerate() {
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
