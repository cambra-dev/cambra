//! A sink as a pipeline breaker, for `crate::interpreter::dispatcher::run_program`.
//! See `src/interpreter/design-dispatcher.md`, "Running a compiled program".

use crate::interpreter::Tile;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ConsumeInPipeline as _;
use std::collections::VecDeque;
use std::sync::Arc;
use std::sync::PoisonError;

use super::*;
use crate::interpreter::durability::Capture;
use crate::interpreter::sinks::{ProducerSlot, live_rows};
use crate::interpreter::{DataSink, SinkError};

/// What a finish read can still see after a delivered group's members are released.
#[cfg(debug_assertions)]
#[derive(PartialEq)]
enum DeliveredIdentity {
    Key,
    Tag(crate::ccl::FieldKey),
}

#[cfg(debug_assertions)]
impl DeliveredIdentity {
    fn from_entry(entry: EntryValue) -> Option<Self> {
        match entry {
            EntryValue::Key => Some(Self::Key),
            EntryValue::Tag(tag) => Some(Self::Tag(tag)),
            _ => None,
        }
    }
}

/// One sink subscription, shared by its successive runs and its finish check.
#[derive(Clone)]
pub(crate) struct SinkOutput {
    pub(crate) target: Arc<dyn DataSink>,
    #[cfg(debug_assertions)]
    // shared-state-ok: this sink subscription remembers delivered paths for its debug finish check.
    delivered: Arc<Mutex<HashMap<EntryKey, DeliveredIdentity>>>,
}

impl SinkOutput {
    pub(crate) fn new(target: Arc<dyn DataSink>) -> Self {
        Self {
            target,
            #[cfg(debug_assertions)]
            delivered: Default::default(),
        }
    }

    #[cfg(debug_assertions)]
    fn record(&self, tile: &Tile, release: &TileGuard) {
        let retired = release.whole_keys();
        // A package releasing every row it carries adds no identities. Its release can
        // still retire history from earlier packages, even if this tile has no rows.
        let open_rows = !retired.is_true()
            && tile
                .live_keys()
                .is_none_or(|mut keys| keys.any(|(_, key)| !retired.contains(&key)));
        let entries = open_rows.then(|| completion_view(tile).1);
        let mut delivered = self
            .delivered
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if retired.is_true() {
            delivered.clear();
            return;
        }
        if !retired.is_false() {
            delivered.retain(|(_, path), _| !retired.contains(&path[0]));
        }
        if let Some(entries) = entries {
            for (key, entry) in entries {
                if let Some(outer) = key.1.first()
                    && !retired.contains(outer)
                    && let Some(identity) = DeliveredIdentity::from_entry(entry.value)
                {
                    delivered.insert(key, identity);
                }
            }
        }
    }

    #[cfg(debug_assertions)]
    pub(crate) fn already_delivered(&self, tile: &Tile) -> bool {
        if tile.is_empty() {
            return true;
        }
        let (_, entries) = completion_view(tile);
        let delivered = self
            .delivered
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        entries.into_iter().all(|(path, entry)| {
            DeliveredIdentity::from_entry(entry.value)
                .is_some_and(|identity| delivered.get(&path) == Some(&identity))
        })
    }
}

#[cfg(test)]
impl<T: DataSink + 'static> From<Arc<T>> for SinkOutput {
    fn from(target: Arc<T>) -> Self {
        Self::new(target)
    }
}

/// The pipeline breaker of a sink or a `main` output: it consumes a package by pulling the
/// producer at the package's guard, sending the answer to the sink ([`Sending`]), and releasing
/// what the answer states once the answer is durable ([`Durable`]). No pipeline reads it, so it
/// is no producer: it offers nothing and pushes nothing.
///
/// A package's answer states only its own region complete, so it is terminal only where the package
/// is the producer's whole input. The sink is done once it has released its producer's whole input
/// ([`input_released`]), however many packages that took.
///
/// [`input_released`]: Breaker::input_released
pub(crate) struct SinkBreaker {
    producer: ProducerSlot,
    sink: SinkOutput,
    // shared-state-ok: the sink breaker's own state at the I/O boundary, which each consume changes
    // through `&self`; nothing reads it back into the graph.
    sends: Mutex<Sending>,
    // shared-state-ok: as `sends`; the sink's first failure, which ends the breaker's sends.
    failed: Mutex<Option<SinkError>>,
    // shared-state-ok: as `sends`. Locked inside `sends` where both are held, so the breaker
    // numbers its sends in the order it calls `process`.
    pending_sends: Mutex<PendingSends>,
}

/// Where an answer sent to the sink is durable, which is where the [`SinkBreaker`] releases the
/// producer at what the answer states. The sink's record holds the release, so a release before
/// the answer is durable would let a recovered run skip rows the sink never wrote
/// (`docs/durability.md`, "Sinks persist their release").
enum Durable {
    /// When the sink's `process` returns: the sink does not batch
    /// ([`DataSink::durable_through`] answers `None`).
    Sent,
    /// Where the sink's [`DataSink::durable_through`] reaches the send. The guard is what the
    /// sends it has reached state, less those the breaker has already released. It is `None`
    /// where the count reached no new send.
    Through(Option<TileGuard>),
    /// At the breaker's finish, which sends the merged answer: the breaker keeps the guard until
    /// then. Until the finish, the producer's holders keep every row of the output while the
    /// merged answer holds a copy.
    AtFinish,
}

/// The sends of a sink that batches its writes ([`DataSink::durable_through`]) that are not yet
/// durable.
struct PendingSends {
    /// Whether the sink batches its writes: its `durable_through` answers `Some`, at every call.
    batches: bool,
    /// The number of the breaker's last send. A sink outlives the breaker of one run, and its
    /// count of durable tiles goes on across runs, so a breaker numbers its sends on from the
    /// count at its first send ([`PendingSends::number`]). The numbers match the sink's count only
    /// while one breaker at a time sends to the sink: a second breaker's sends would raise the
    /// count past this breaker's sends, which [`durable`](Self::durable) and the finish check in a
    /// debug build.
    sent: u64,
    /// Whether the breaker has taken the sink's count, which its first send or its finish does.
    numbered: bool,
    /// The highest count `durable_through` has answered, which never decreases.
    through: u64,
    /// Each send's number and what its answer states, in send order, for every send past the
    /// sink's `durable_through`. A send at the finish has no entry: the finish releases what its
    /// answer states itself.
    guards: VecDeque<(u64, TileGuard)>,
}

impl PendingSends {
    /// The sends of a breaker over `sink`, numbered from the sink's count at the first send
    /// ([`number`](Self::number)). Building the breaker does no I/O.
    fn new(sink: &dyn DataSink) -> Self {
        Self {
            batches: sink.durable_through().is_some(),
            sent: 0,
            numbered: false,
            through: 0,
            guards: VecDeque::new(),
        }
    }

    /// Take the sink's count before the breaker's first send to a sink that batches. Every tile an
    /// earlier breaker sent `sink` is made durable first ([`DataSink::flush`]), so the count of
    /// durable tiles is the count of tiles sent, and the first send is numbered one past it.
    /// Answers whether it flushed the sink, or why the sink failed.
    fn number(&mut self, sink: &dyn DataSink) -> Result<bool, SinkError> {
        if !self.batches || self.numbered {
            return Ok(false);
        }
        sink.flush()?;
        let through = sink
            .durable_through()
            .expect("a sink either batches its writes at every call or at none");
        self.sent = through;
        self.through = through;
        self.numbered = true;
        Ok(true)
    }

    /// Remove the sends numbered `through` or below, and answer the union of what they state.
    fn durable(&mut self, through: u64) -> Option<TileGuard> {
        debug_assert!(
            self.through <= through && through <= self.sent,
            "a sink's count of durable tiles never decreases and never passes the tiles this \
             breaker sent it, the only breaker sending to it: {through} after {}, of {}",
            self.through,
            self.sent
        );
        self.through = through;
        let mut durable: Option<TileGuard> = None;
        while let Some((_, stated)) = self.guards.pop_front_if(|(send, _)| *send <= through) {
            durable = Some(match durable {
                Some(before) => before.union(&stated),
                None => stated,
            });
        }
        durable
    }

    /// Have `sink` make every send durable ([`DataSink::flush`]), remove every send, and answer
    /// the union of what they state, or why the sink failed.
    fn flush(&mut self, sink: &dyn DataSink) -> Result<Option<TileGuard>, SinkError> {
        if !self.number(sink)? {
            sink.flush()?;
        }
        Ok(self.durable(self.sent))
    }

    /// The union of what every send not yet durable states.
    fn undurable(&self) -> Option<TileGuard> {
        self.guards
            .iter()
            .map(|(_, stated)| stated)
            .fold(None, |union, stated| {
                Some(match union {
                    Some(union) => union.union(stated),
                    None => stated.clone(),
                })
            })
    }
}

/// Merge `tile` into `answer`.
fn merge_into(answer: &mut Option<Box<Tile>>, tile: Tile) {
    match answer {
        None => *answer = Some(Box::new(tile)),
        Some(answer) => answer.merge(tile),
    }
}

/// When a [`SinkBreaker`] sends its sink what it pulled.
enum Sending {
    /// Each package's answer, as the package is consumed: a sink output's breaker.
    EachPackage,
    /// A `main` output's breaker, whose driver prints each answer. At its finish it sends the
    /// driver the terminal answer.
    Main {
        /// Whether it sends each package's answer as it consumes it, and at its finish the answer
        /// that states it complete where no answer before was terminal
        /// ([`SinkBreaker::send_each_package`]); otherwise it merges the answers and sends them
        /// once, at its finish.
        each_package: bool,
        /// The answers of the packages consumed, merged. Outside a durable run it holds all of
        /// them, and in a durable run none until the finish pulls them again (`held`). Where it
        /// sends each package's answer, it holds them in a debug build only, for the check that
        /// they add up to a terminal one.
        answer: Option<Box<Tile>>,
        /// In a durable run, the region of the answers its consumes pulled, which the finish pulls
        /// again and releases once the answer it sends is durable ([`Durable::AtFinish`]). Empty
        /// outside a durable run, which releases each answer as it merges it, and where it sends
        /// each package's answer.
        held: Option<TileGuard>,
        /// Whether an answer sent so far was terminal, in this run or, in a durable run, the run
        /// its root's record is of ([`SinkBreaker::terminal_sent`]).
        sent_terminal: bool,
        /// Whether `sent_terminal` was set as the run began: an earlier run sent the terminal
        /// answer, so this one sends nothing.
        sent_before: bool,
    },
}

impl SinkBreaker {
    /// Send `tile`, whose statement is `stated`, to the sink, or merge it into the `main` output's
    /// answer, without the rows it marks deleted ([`live_rows`]). Answers where the answer is
    /// durable, or why the sink failed. `capture` is the root's, in a durable run.
    fn deliver(
        &self,
        tile: Tile,
        stated: &TileGuard,
        capture: Option<&Capture>,
    ) -> Result<Durable, SinkError> {
        let tile = live_rows(tile);
        #[cfg(debug_assertions)]
        self.sink.record(&tile, stated);
        match &mut *self.sends.lock().unwrap_or_else(PoisonError::into_inner) {
            Sending::EachPackage => Self::send(
                &*self.sink.target,
                &mut self.pending_sends(),
                &tile,
                Some(stated),
            ),
            Sending::Main {
                each_package,
                answer,
                held,
                sent_terminal,
                ..
            } => {
                if *each_package {
                    let mut durable = Self::send(
                        &*self.sink.target,
                        &mut self.pending_sends(),
                        &tile,
                        Some(stated),
                    )?;
                    if tile.is_terminal() {
                        Self::terminal_sent(&*self.sink.target, sent_terminal, capture)?;
                        // The flush made every send durable, the terminal one included. The
                        // consume releases them with the record that holds `sent_terminal`, so a
                        // recovered run that sends nothing more holds none of their rows.
                        if let Durable::Through(through) = &mut durable {
                            let flushed = self.sink.target.durable_through().expect(
                                "a sink either batches its writes at every call or at none",
                            );
                            if let Some(flushed) = self.pending_sends().durable(flushed) {
                                *through = Some(match through.take() {
                                    Some(before) => before.union(&flushed),
                                    None => flushed,
                                });
                            }
                        }
                    }
                    if cfg!(debug_assertions) {
                        merge_into(answer, tile);
                    }
                    return Ok(durable);
                }
                if capture.is_none() {
                    // Outside a durable run no record keeps the release, so the consume releases
                    // what it merged.
                    merge_into(answer, tile);
                    return Ok(Durable::Sent);
                }
                // A durable run keeps the region unreleased until its finish sends the answer, and
                // keeps no copy of it: the finish pulls the region again (`finish_sending`).
                *held = Some(match held.take() {
                    Some(before) => before.union(stated),
                    None => stated.clone(),
                });
                Ok(Durable::AtFinish)
            }
        }
    }

    /// `guard` without what the breaker holds and has not released: the merged answers it holds
    /// until its finish ([`Durable::AtFinish`]), and the sends not yet durable
    /// ([`Durable::Through`]).
    fn unheld(&self, guard: TileGuard) -> TileGuard {
        let guard = match &*self.sends.lock().unwrap_or_else(PoisonError::into_inner) {
            Sending::Main {
                held: Some(held), ..
            } => guard_minus(&guard, held),
            _ => guard,
        };
        match self.pending_sends().undurable() {
            Some(held) => guard_minus(&guard, &held),
            None => guard,
        }
    }

    /// Send `tile` to `sink`, and answer where it is durable, or why the sink failed. `stated`,
    /// what the tile states, is the guard to release once it is. A send at the finish passes none:
    /// the finish releases what its answer states itself.
    ///
    /// Every caller holds the breaker's `sends`, or owns the breaker, so concurrent consumes
    /// number their sends in the order they call `process`, which is the order
    /// [`DataSink::durable_through`] counts.
    fn send(
        sink: &dyn DataSink,
        pending_sends: &mut PendingSends,
        tile: &Tile,
        stated: Option<&TileGuard>,
    ) -> Result<Durable, SinkError> {
        pending_sends.number(sink)?;
        sink.process(tile)?;
        let durable = sink.durable_through();
        debug_assert_eq!(
            durable.is_some(),
            pending_sends.batches,
            "a sink either batches its writes at every send or at none"
        );
        let Some(through) = durable else {
            return Ok(Durable::Sent);
        };
        pending_sends.sent += 1;
        if let Some(stated) = stated {
            let send = pending_sends.sent;
            pending_sends.guards.push_back((send, stated.clone()));
        }
        Ok(Durable::Through(pending_sends.durable(through)))
    }

    fn pending_sends(&self) -> std::sync::MutexGuard<'_, PendingSends> {
        self.pending_sends
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    }

    /// Record that the `main` output has its terminal answer, which the breaker has just sent, in
    /// `sent_terminal` and, in a durable run, in `capture`, the root's. The sink makes the answer
    /// durable first ([`DataSink::flush`]): the sink's record, written at the end of the
    /// operation, holds the flag, and a recovered run whose record holds it sends nothing. A
    /// consume flushes while it holds `sends`, so every other consume waits for the flush.
    fn terminal_sent(
        sink: &dyn DataSink,
        sent_terminal: &mut bool,
        capture: Option<&Capture>,
    ) -> Result<(), SinkError> {
        sink.flush()?;
        *sent_terminal = true;
        if let Some(capture) = capture {
            capture.send_terminal();
        }
        Ok(())
    }

    /// [`Breaker::finish_impl`]'s sends: a batching sink makes every send durable
    /// ([`DataSink::flush`]), and a `main` output sends its answer. Answers why the sink failed,
    /// where it did. A failure ends the finish's operation unrecorded: its token stays unresolved,
    /// so a durable run's gates pass on nothing that rests on it.
    fn finish_sending(&self) -> Result<(), SinkError> {
        let sink = &self.sink.target;
        // Locked in the order a consume takes them ([`deliver`](Self::deliver)).
        let mut sends = self.sends.lock().unwrap_or_else(PoisonError::into_inner);
        let mut pending_sends = self.pending_sends();
        if !pending_sends.batches && matches!(*sends, Sending::EachPackage) {
            // Every send was durable as it returned, and released at its consume.
            return Ok(());
        }
        let slot = Self::reading(&self.producer);
        let producer = slot.as_ref().expect("a sink has subscribed its producer");
        let operation = crate::interpreter::durability::begin(&**producer);
        // Every send of the consumes is durable after the flush, so their guards are released
        // before a `main` output's pull below, which then reads none of their keys again.
        if let Some(durable) = pending_sends.flush(&**sink)? {
            producer.release(durable);
        }
        if let Sending::Main {
            each_package,
            answer,
            held,
            sent_terminal,
            sent_before,
        } = &mut *sends
        {
            // The merged answers are durable after the send below, or were after an earlier
            // run's. Released inside the finish's operation, they reach the sink's record only
            // with that send, which the record writes after it. A durable run kept no copy of
            // them, so the finish pulls their region again before it releases it.
            if let Some(merged) = held.take() {
                if !*sent_before {
                    merge_into(answer, live_rows(producer.get(merged.clone())));
                }
                producer.release(merged);
            }
            'sent: {
                if *sent_before {
                    break 'sent;
                }
                let rest = crate::interpreter::sinks::terminal_at_finish(&**producer, &self.sink);
                producer.release(rest.to_guard());
                let rest = live_rows(rest);
                let merged = answer.take().map(|mut answer| {
                    answer.merge(rest.clone());
                    *answer
                });
                let sent = if *each_package {
                    debug_assert!(
                        merged.as_ref().is_none_or(Tile::is_terminal) || rest.is_terminal(),
                        "the answers sent to a `main` output add up to a terminal one: {merged:?}"
                    );
                    // Sent even with no row where no answer sent before was terminal: it
                    // states the output complete, as after a delivery of no key or a key a filter
                    // drops.
                    if *sent_terminal {
                        break 'sent;
                    }
                    rest
                } else {
                    // Packages merge in the order they finish, so the answer is put in key order
                    // once, here.
                    let answer = merged.unwrap_or(rest).in_key_order();
                    debug_assert!(
                        answer.is_terminal(),
                        "a `main` output is sent a terminal answer at its finish"
                    );
                    answer
                };
                let durable = Self::send(&**sink, &mut pending_sends, &sent, None)?;
                debug_assert!(
                    matches!(durable, Durable::Sent | Durable::Through(None)),
                    "the flush above left no send to release"
                );
                Self::terminal_sent(
                    &**sink,
                    sent_terminal,
                    producer.base().capture.get().map(Arc::as_ref),
                )?;
            }
        }
        debug_assert!(
            sink.durable_through()
                .is_none_or(|through| through == pending_sends.sent),
            "a flush makes every tile sent durable, and only this breaker sends to the sink"
        );
        // The sink's record holds the release and that the output was sent its terminal answer.
        if let Some(operation) = operation {
            operation.end_root(&**producer);
        }
        Ok(())
    }

    /// At a run's pause, have a batching sink make every send durable ([`DataSink::flush`]) and
    /// release what the sends state. Answers why the sink failed, where it did.
    ///
    /// The next run builds a new breaker, which holds none of this breaker's [`PendingSends`]. A
    /// send left undurable at the pause would then stay unreleased after the next run's flush made
    /// it durable, and the producer would offer its rows again.
    pub(crate) fn settle_at_pause(&self) -> Result<(), SinkError> {
        // Locked in the order a consume takes them ([`deliver`](Self::deliver)).
        let _sends = self.sends.lock().unwrap_or_else(PoisonError::into_inner);
        let mut pending_sends = self.pending_sends();
        if pending_sends.guards.is_empty() {
            return Ok(());
        }
        let slot = Self::reading(&self.producer);
        let producer = slot.as_ref().expect("a sink has subscribed its producer");
        // An operation on the root, so the sink's record covers the release. A failure ends it
        // unrecorded, as a consume's does.
        let operation = crate::interpreter::durability::begin(&**producer);
        if let Some(durable) = pending_sends.flush(&*self.sink.target)? {
            producer.release(durable);
        }
        debug_assert!(
            pending_sends.guards.is_empty(),
            "a flush makes every send durable"
        );
        if let Some(operation) = operation {
            operation.end_root(&**producer);
        }
        Ok(())
    }

    /// Keep the sink's first failure ([`failure`](Self::failure)).
    fn fail(&self, failed: SinkError) {
        self.failed
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .get_or_insert(failed);
    }

    /// Why the sink failed, where it did. A breaker whose sink failed sends nothing more and
    /// releases nothing more, and its run fails with the error ([`Pushes::fail_run`]).
    fn failure(&self) -> Option<SinkError> {
        self.failed
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
    }

    /// The breaker of the sink that sends what it pulls of `producer`, which `subscribe` has
    /// filled, to `sink`, one answer per package.
    pub(crate) fn new(producer: ProducerSlot, sink: impl Into<SinkOutput>) -> Self {
        let sink = sink.into();
        Self {
            producer,
            pending_sends: Mutex::new(PendingSends::new(&*sink.target)),
            sink,
            sends: Mutex::new(Sending::EachPackage),
            failed: Mutex::new(None),
        }
    }

    /// The breaker of a `main` output, which sends what it pulls of `producer` to `sink` once, at
    /// its finish ([`Sending::Main`]). In a durable run, the root's record says whether an earlier
    /// run sent the terminal answer.
    pub(crate) fn main(producer: ProducerSlot, sink: impl Into<SinkOutput>) -> Self {
        let sink = sink.into();
        let sent_before = Self::reading(&producer)
            .as_ref()
            .expect("a sink has subscribed its producer")
            .base()
            .capture
            .get()
            .is_some_and(|capture| capture.sent_terminal());
        Self {
            producer,
            pending_sends: Mutex::new(PendingSends::new(&*sink.target)),
            sink,
            failed: Mutex::new(None),
            sends: Mutex::new(Sending::Main {
                each_package: false,
                answer: None,
                held: None,
                sent_terminal: sent_before,
                sent_before,
            }),
        }
    }

    /// Have a `main` output send each package's answer as it consumes it, and at its finish the
    /// answer that states it complete: a run over a live source finishes it only once every
    /// source yields everything.
    pub(crate) fn send_each_package(&self) {
        if let Sending::Main { each_package, .. } =
            &mut *self.sends.lock().unwrap_or_else(PoisonError::into_inner)
        {
            *each_package = true;
        }
    }

    fn reading(
        producer: &ProducerSlot,
    ) -> std::sync::RwLockReadGuard<'_, Option<Box<dyn TileProducer>>> {
        producer.read().unwrap_or_else(PoisonError::into_inner)
    }
}

impl Breaker for SinkBreaker {
    /// A consume sends the sink what the answer holds and releases what is durable of it
    /// ([`Durable`]). A `main` output that merges its answers and sends them once, at its
    /// finish, releases nothing here, and publishes nothing a read before its finish could bring
    /// forward.
    ///
    /// A sink's breaker keeps no mode: it pulls its producer at each consume, in a dispatched run
    /// only.
    fn consume_impl(&self, _: InputId, guard: TileGuard) {
        if self.failure().is_some() {
            return;
        }
        // `get` and `release` take the producer shared, so workers consume several packages at
        // once.
        let slot = Self::reading(&self.producer);
        let producer = slot.as_ref().expect("a sink has subscribed its producer");
        // An operation on the root, so the sink's record covers the release
        // (`crate::interpreter::durability`).
        let operation = crate::interpreter::durability::begin(&**producer);
        // A region the breaker holds and has not released is not pulled again: a pull answers
        // nothing of it, as it answers nothing of a released region.
        let ask = self.unheld(guard);
        let tile = producer.get(ask);
        let capture = producer.base().capture.get().cloned();
        drop(slot);
        // A sink that consumes whole rows takes only the rows the tile completes
        // (`sinks::sink_release`); the rest is pulled again with the rows that complete it.
        let stated = crate::interpreter::sinks::sink_release(self.sink.target.as_ref(), &tile);
        let durable = match self.deliver(tile, &stated, capture.as_deref()) {
            Ok(durable) => durable,
            // The operation ends unrecorded: its token stays unresolved, so a durable run's gates
            // pass on nothing that rests on it, and the answer's rows stay unreleased.
            Err(failed) => return self.fail(failed),
        };
        let slot = Self::reading(&self.producer);
        let producer = slot.as_ref().expect("a sink has subscribed its producer");
        match durable {
            Durable::Sent => producer.release(stated),
            Durable::Through(Some(durable)) => producer.release(durable),
            Durable::Through(None) | Durable::AtFinish => {}
        }
        // After the answer is sent or merged: the sink's record holds the release, which covers
        // only durable answers, and whether the output has its terminal answer.
        if let Some(operation) = operation {
            operation.end_root(&**producer);
        }
    }

    /// A finish has a batching sink make every send durable ([`DataSink::flush`]) and releases what
    /// the sends not yet released state. A `main` output's finish then sends its answer
    /// ([`Sending::Main`]), which it makes durable before it records the terminal answer sent.
    fn consume_for_dispatch(&self, input: InputId, guard: TileGuard, pushes: &mut Pushes<'_>) {
        self.consume_impl(input, guard);
        if let Some(failed) = self.failure() {
            pushes.fail_run(failed.to_string());
        }
    }

    fn finish_impl(&self, _input: InputId, pushes: &mut Pushes<'_>) {
        if let Err(failed) = self.finish_sending() {
            self.fail(failed.clone());
            pushes.fail_run(failed.to_string());
        }
    }

    fn input_tiling(&self, _: InputId) -> Tiling {
        Self::reading(&self.producer)
            .as_ref()
            .expect("a sink has subscribed its producer")
            .tiling()
            .clone()
    }

    /// What the producer has released, with what an answer merged and not yet sent states and what
    /// every send not yet durable states, which the sink holds until they are durably sent.
    fn input_released(&self, _: InputId) -> TileGuard {
        let released = Self::reading(&self.producer)
            .as_ref()
            .expect("a sink has subscribed its producer")
            .obsolete_guard()
            .clone();
        let released = match &*self.sends.lock().unwrap_or_else(PoisonError::into_inner) {
            Sending::Main {
                held: Some(held), ..
            } => released.union(held),
            _ => released,
        };
        // A consume releases a send's guard after it leaves the queue, so between the two a
        // concurrent read reports less than the breaker has released. Only the finish check reads
        // this as exact, after every consume has returned.
        match self.pending_sends().undurable() {
            Some(held) => released.union(&held),
            None => released,
        }
    }

    fn as_producer(&self) -> Option<&dyn BreakingProducer> {
        None
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::RwLock;
    use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{ProjectionSpy, TestTileProducer};
    use crate::interpreter::{BaseType, ColumnValue, Extent};

    /// A sink that counts the tiles it is sent.
    #[derive(Default)]
    struct Counting(AtomicUsize);

    impl DataSink for Counting {
        fn process(&self, _tile: &Tile) -> Result<(), SinkError> {
            self.0.fetch_add(1, Ordering::SeqCst);
            Ok(())
        }
    }

    /// A sink breaker over a producer answering `tile`, and its sink.
    fn sink_over(tile: Tile) -> (SinkBreaker, Arc<Counting>) {
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let (spy, _, _) = ProjectionSpy::new(tile, tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Counting::default());
        (SinkBreaker::new(producer, sink.clone()), sink)
    }

    /// A package reaches the sink as the producer's answer at its guard, and the producer is
    /// released at what the answer states.
    #[test]
    fn a_package_reaches_the_sink_and_releases_what_it_answered() {
        let (breaker, sink) = sink_over(Tile::Scalar(ColumnValue::Ints(vec![3])));
        breaker.consume_in_pipeline(
            InputId::ONLY,
            breaker.input_tiling(InputId::ONLY).universal_guard(),
        );
        assert_eq!(sink.0.load(Ordering::SeqCst), 1);
        assert!(breaker.input_released(InputId::ONLY).is_universal());
    }

    /// A collection consumed in two packages is released whole only once both are consumed.
    #[test]
    fn a_collection_is_released_whole_once_every_package_is_consumed() {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::Ints(vec![1, 2])),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![10, 20]))),
            Predicate::True,
            bit_set::BitSet::new(),
        );
        let (spy, _, _) = ProjectionSpy::new(tile, tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Counting::default());
        let breaker = SinkBreaker::new(producer, sink.clone());
        let one = Predicate::from_column_value(&Tile::Scalar(ColumnValue::Ints(vec![1])));
        let domain = |keys: Predicate| TileGuard::Function(FunctionGuard::Domain(keys));
        breaker.consume_in_pipeline(InputId::ONLY, domain(one.clone()));
        assert!(
            !breaker.input_released(InputId::ONLY).is_universal(),
            "one package of two"
        );
        breaker.consume_in_pipeline(InputId::ONLY, domain(Predicate::True.minus(&one)));
        assert!(
            breaker.input_released(InputId::ONLY).is_universal(),
            "both packages"
        );
        assert_eq!(sink.0.load(Ordering::SeqCst), 2);
    }

    /// An answer that states nothing complete releases nothing, so the sink is not done.
    #[test]
    fn an_answer_stating_nothing_releases_nothing() {
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let (breaker, sink) = sink_over(tiling.empty_tile());
        breaker.consume_in_pipeline(
            InputId::ONLY,
            breaker.input_tiling(InputId::ONLY).universal_guard(),
        );
        assert_eq!(sink.0.load(Ordering::SeqCst), 1);
        assert!(!breaker.input_released(InputId::ONLY).is_universal());
    }

    /// A sink is sent only the rows its producer's answer holds live, and the producer is
    /// released at the answer's marked keys too.
    #[test]
    fn a_sink_is_sent_no_marked_row_and_its_producer_is_released_at_it() {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let mut deleted = bit_set::BitSet::new();
        deleted.insert(1);
        let answer = Tile::data_function(
            Tile::Scalar(ColumnValue::Ints(vec![1, 2, 3])),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![10, 20, 30]))),
            Predicate::False,
            deleted,
        );
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(TestTileProducer::new(
            answer,
            tiling.clone(),
        )))));
        let sink = Arc::new(Recording::default());
        let breaker = SinkBreaker::new(producer, sink.clone());
        breaker.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        let sent = sink.0.lock().expect("no send panics");
        let [
            Tile::DataFunction {
                domain, deleted, ..
            },
        ] = sent.as_slice()
        else {
            panic!("one collection sent: {sent:?}")
        };
        assert_eq!(
            *domain,
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![1, 3]))),
            "{sent:?}"
        );
        assert!(deleted.is_empty(), "{sent:?}");
        let TileGuard::Function(FunctionGuard::Domain(released)) =
            breaker.input_released(InputId::ONLY)
        else {
            panic!("a collection's release names its keys")
        };
        assert!(released.contains(&Value::Int(2)), "{released:?}");
    }

    /// A sink that keeps each tile it is sent.
    #[derive(Default)]
    struct Recording(Mutex<Vec<Tile>>);

    impl DataSink for Recording {
        fn process(&self, tile: &Tile) -> Result<(), SinkError> {
            self.0.lock().expect("no send panics").push(tile.clone());
            Ok(())
        }
    }

    /// A `main` output over the scripted producer, its sink, and the producer's script: key 0
    /// complete through 0, then keys 0, 2 and 3 complete.
    fn main_over() -> (SinkBreaker, Arc<Recording>, Arc<RwLock<Tile>>) {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (spy, script) = ProjectionSpy::scripted(input(vec![0], through(0)), tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Recording::default());
        (SinkBreaker::main(producer, sink.clone()), sink, script)
    }

    fn input(keys: Vec<i64>, complete: Predicate) -> Tile {
        let values = keys.iter().map(|key| key * 10).collect();
        Tile::data_function(
            Tile::Scalar(ColumnValue::Ints(keys)),
            Box::new(Tile::Scalar(ColumnValue::Ints(values))),
            complete,
            bit_set::BitSet::new(),
        )
    }

    fn keys(keys: Vec<i64>) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::from_column_value(
            &Tile::Scalar(ColumnValue::Ints(keys)),
        )))
    }

    fn through(key: i64) -> Predicate {
        Predicate::at_or_below(Value::Int(key))
    }

    /// Consume key 0, then keys 2 and 3 once the producer states everything complete, and
    /// finish: what the sink was sent, as each answer's keys and whether it is terminal.
    fn sent(
        breaker: SinkBreaker,
        sink: &Recording,
        script: &RwLock<Tile>,
    ) -> Vec<(Vec<i64>, bool)> {
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![0]));
        *script.write().unwrap_or_else(PoisonError::into_inner) =
            input(vec![0, 2, 3], Predicate::True);
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![2]));
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![3]));
        let dispatcher = crate::interpreter::dispatcher::Dispatcher::new(vec![vec![]], 1);
        breaker.finish(
            InputId::ONLY,
            &mut dispatcher.pushes(crate::interpreter::dispatcher::PipelineId(0)),
        );
        assert!(breaker.input_released(InputId::ONLY).is_universal());
        let sent = sink.0.lock().expect("no send panics");
        sent.iter()
            .map(|tile| match tile {
                Tile::DataFunction { domain, .. } => (
                    match domain.as_ref() {
                        Tile::Scalar(ColumnValue::Ints(keys)) => keys.clone(),
                        _ => panic!("expected integer keys"),
                    },
                    tile.is_terminal(),
                ),
                other => panic!("an answer of keys: {other:?}"),
            })
            .collect()
    }

    /// A `main` output's breaker merges its packages' answers and sends them once, at its finish,
    /// with what the producer states complete: a terminal answer.
    #[test]
    fn a_main_output_is_sent_its_merged_answers_at_its_finish() {
        let (breaker, sink, script) = main_over();
        assert_eq!(sent(breaker, &sink, &script), [(vec![0, 2, 3], true)]);
    }

    /// In a durable run, a `main` output that sends its answer at its finish releases nothing
    /// before its finish, so the sink's record holds no release of rows the sink was not sent. A
    /// process that stops after the consumes leaves the producer whole, and a breaker over it in
    /// the next process sends the whole answer.
    #[test]
    fn a_main_output_releases_its_merged_answers_only_once_it_sends_them() {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::Scalar(Extent::Base(BaseType::Int)),
        );
        let (spy, _) = ProjectionSpy::scripted(input(vec![0, 2, 3], Predicate::True), tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let _durable_run = crate::interpreter::durability::DurableRun::start(
            Arc::new(crate::interpreter::durability::CheckpointCommitter::in_memory()),
            0,
            std::slice::from_ref(&producer),
        )
        .expect("a committer over empty storage opens");
        let released = || {
            producer
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .as_ref()
                .expect("a subscribed producer")
                .obsolete_guard()
                .clone()
        };
        let finish = |breaker: SinkBreaker| {
            let dispatcher = crate::interpreter::dispatcher::Dispatcher::new(vec![vec![]], 1);
            breaker.finish(
                InputId::ONLY,
                &mut dispatcher.pushes(crate::interpreter::dispatcher::PipelineId(0)),
            );
        };

        let crashed = Arc::new(Recording::default());
        let breaker = SinkBreaker::main(producer.clone(), crashed.clone());
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![0, 2]));
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![3]));
        assert!(released().is_empty(), "no release before the send");
        assert!(
            breaker
                .input_released(InputId::ONLY)
                .subsumes(&keys(vec![0, 2, 3])),
            "the breaker has released what it merged"
        );
        assert!(crashed.0.lock().unwrap().is_empty());
        drop(breaker);

        let recovered = Arc::new(Recording::default());
        let breaker = SinkBreaker::main(producer.clone(), recovered.clone());
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![0, 2, 3]));
        finish(breaker);
        assert!(released().is_universal(), "released once sent");
        let sent = recovered.0.lock().unwrap();
        let [answer] = sent.as_slice() else {
            panic!("one answer sent: {sent:?}")
        };
        assert!(answer.is_terminal());
        let Tile::DataFunction { domain, .. } = answer else {
            panic!("an answer of keys: {answer:?}")
        };
        let Tile::Scalar(ColumnValue::Ints(keys)) = &**domain else {
            panic!("an answer of keys: {answer:?}")
        };
        assert_eq!(*keys, [0, 2, 3]);
    }

    /// A `main` output that sends its answer at its finish takes a region it consumes again only
    /// once. Outside a durable run the first consume releases the region; in a durable run it
    /// holds the region. Either way the second pull answers nothing of it, and a durable run's
    /// finish pulls the held region again.
    #[test]
    fn a_main_output_consuming_a_region_twice_sends_each_row_once() {
        for durable in [false, true] {
            let tiling = Tiling::data_function(
                Extent::Base(BaseType::Int),
                Tiling::cells(Extent::Base(BaseType::Int)),
            );
            let (spy, _) = ProjectionSpy::scripted(input(vec![0, 2, 3], Predicate::True), tiling);
            let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
            let _durable_run = durable.then(|| {
                crate::interpreter::durability::DurableRun::start(
                    Arc::new(crate::interpreter::durability::CheckpointCommitter::in_memory()),
                    0,
                    std::slice::from_ref(&producer),
                )
                .expect("a committer over empty storage opens")
            });
            let sink = Arc::new(Recording::default());
            let breaker = SinkBreaker::main(producer, sink.clone());
            breaker.consume_in_pipeline(InputId::ONLY, keys(vec![0, 2]));
            breaker.consume_in_pipeline(InputId::ONLY, keys(vec![0, 2]));
            breaker.consume_in_pipeline(InputId::ONLY, keys(vec![2, 3]));
            let dispatcher = crate::interpreter::dispatcher::Dispatcher::new(vec![vec![]], 1);
            breaker.finish(
                InputId::ONLY,
                &mut dispatcher.pushes(crate::interpreter::dispatcher::PipelineId(0)),
            );
            let sent = sink.0.lock().unwrap();
            let [Tile::DataFunction { domain, .. }] = sent.as_slice() else {
                panic!("durable {durable}: one answer of keys: {sent:?}")
            };
            let Tile::Scalar(ColumnValue::Ints(sent_keys)) = &**domain else {
                panic!("durable {durable}: one answer of keys: {sent:?}")
            };
            assert_eq!(*sent_keys, [0, 2, 3], "durable {durable}");
        }
    }

    /// A `main` output's breaker that sends each package's answer sends each as it consumes it,
    /// then at its finish the answer that states it complete, since none before was terminal.
    #[test]
    fn a_main_output_sending_each_package_sends_its_answers_as_it_consumes_them() {
        let (breaker, sink, script) = main_over();
        breaker.send_each_package();
        assert_eq!(
            sent(breaker, &sink, &script),
            [
                (vec![0], false),
                (vec![2], false),
                (vec![3], false),
                (vec![], true)
            ]
        );
    }

    /// Whether `breaker`, a `main` output's, has recorded its terminal answer.
    fn sent_terminal(breaker: &SinkBreaker) -> bool {
        match &*breaker.sends.lock().unwrap_or_else(PoisonError::into_inner) {
            Sending::Main { sent_terminal, .. } => *sent_terminal,
            Sending::EachPackage => unreachable!("a `main` output's breaker"),
        }
    }

    /// A sink that batches its writes: the tiles it is sent are durable up to the count the
    /// test sets, and all of them after a flush.
    #[derive(Default)]
    struct Batching {
        sent: AtomicU64,
        durable: AtomicU64,
        /// Whether a terminal tile was sent.
        terminal: std::sync::atomic::AtomicBool,
        /// Whether a flush made a terminal tile durable.
        flushed_terminal: std::sync::atomic::AtomicBool,
        /// The keys of every collection sent, in send order.
        keys: Mutex<Vec<i64>>,
    }

    impl DataSink for Batching {
        fn process(&self, tile: &Tile) -> Result<(), SinkError> {
            self.sent.fetch_add(1, Ordering::SeqCst);
            if tile.is_terminal() {
                self.terminal.store(true, Ordering::SeqCst);
            }
            if let Tile::DataFunction { domain, .. } = tile
                && let Tile::Scalar(ColumnValue::Ints(keys)) = &**domain
            {
                self.keys.lock().expect("no send panics").extend(keys);
            }
            Ok(())
        }

        fn durable_through(&self) -> Option<u64> {
            Some(self.durable.load(Ordering::SeqCst))
        }

        fn flush(&self) -> Result<(), SinkError> {
            let sent = self.sent.load(Ordering::SeqCst);
            if sent > self.durable.load(Ordering::SeqCst) && self.terminal.load(Ordering::SeqCst) {
                self.flushed_terminal.store(true, Ordering::SeqCst);
            }
            self.durable.store(sent, Ordering::SeqCst);
            Ok(())
        }
    }

    /// A sink that batches its writes has its producer released only at the sends it states
    /// durable, and at every send once the finish flushes it. The sends not yet durable count as
    /// released of the input.
    #[test]
    fn a_batching_sink_releases_only_what_is_durable_and_everything_at_its_finish() {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::Scalar(Extent::Base(BaseType::Int)),
        );
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::Ints(vec![1, 2, 3])),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![10, 20, 30]))),
            Predicate::True,
            bit_set::BitSet::new(),
        );
        let (spy, _, _) = ProjectionSpy::new(tile, tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Batching::default());
        let breaker = SinkBreaker::new(producer.clone(), sink.clone());
        let released = || {
            let guard = producer
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .as_ref()
                .expect("the producer stays subscribed")
                .obsolete_guard()
                .clone();
            if guard.is_universal() {
                return vec![1, 2, 3];
            }
            let TileGuard::Function(FunctionGuard::Domain(keys)) = guard else {
                panic!("a collection's release names its keys: {guard:?}")
            };
            [1, 2, 3]
                .into_iter()
                .filter(|key| keys.contains(&Value::Int(*key)))
                .collect::<Vec<i64>>()
        };
        let domain = |keys: Vec<i64>| {
            TileGuard::Function(FunctionGuard::Domain(Predicate::from_column_value(
                &Tile::Scalar(ColumnValue::Ints(keys)),
            )))
        };
        breaker.consume_in_pipeline(InputId::ONLY, domain(vec![1]));
        assert_eq!(released(), Vec::<i64>::new(), "no send is durable");
        sink.durable.store(1, Ordering::SeqCst);
        breaker.consume_in_pipeline(InputId::ONLY, domain(vec![2]));
        assert_eq!(released(), vec![1], "the first send is durable");
        let rest = Predicate::True.minus(&Predicate::from_column_value(&Tile::Scalar(
            ColumnValue::Ints(vec![1, 2]),
        )));
        breaker.consume_in_pipeline(
            InputId::ONLY,
            TileGuard::Function(FunctionGuard::Domain(rest)),
        );
        assert_eq!(released(), vec![1], "the later sends are not durable");
        assert!(
            breaker.input_released(InputId::ONLY).is_universal(),
            "every package is released, so the sink is done"
        );
        let dispatcher = crate::interpreter::dispatcher::Dispatcher::new(vec![vec![]], 1);
        breaker.finish(
            InputId::ONLY,
            &mut dispatcher.pushes(crate::interpreter::dispatcher::PipelineId(0)),
        );
        assert_eq!(sink.sent.load(Ordering::SeqCst), 3);
        assert!(
            producer
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .as_ref()
                .expect("the producer stays subscribed")
                .obsolete_guard()
                .is_universal(),
            "the finish flushes the sink and releases every send"
        );
    }

    fn obsolete(producer: &ProducerSlot) -> TileGuard {
        producer
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
            .expect("the producer stays subscribed")
            .obsolete_guard()
            .clone()
    }

    fn finish(breaker: &SinkBreaker) {
        let dispatcher = crate::interpreter::dispatcher::Dispatcher::new(vec![vec![]], 1);
        breaker.finish(
            InputId::ONLY,
            &mut dispatcher.pushes(crate::interpreter::dispatcher::PipelineId(0)),
        );
    }

    /// A breaker built for a later run over the same batching sink numbers its sends on from the
    /// sink's count, so the tiles an earlier breaker made durable do not release its own sends.
    #[test]
    fn a_later_run_over_a_batching_sink_releases_none_of_its_sends_before_they_are_durable() {
        let sink = Arc::new(Batching::default());
        let scalar = || {
            let tiling = Tiling::Scalar(Extent::Base(BaseType::Int));
            let (spy, _, _) = ProjectionSpy::new(Tile::Scalar(ColumnValue::Ints(vec![3])), tiling);
            let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
            producer
        };
        let earlier = scalar();
        let breaker = SinkBreaker::new(earlier.clone(), sink.clone());
        breaker.consume_in_pipeline(
            InputId::ONLY,
            breaker.input_tiling(InputId::ONLY).universal_guard(),
        );
        finish(&breaker);
        assert!(
            obsolete(&earlier).is_universal(),
            "the earlier run finished"
        );
        drop(breaker);
        let later = scalar();
        let breaker = SinkBreaker::new(later.clone(), sink.clone());
        breaker.consume_in_pipeline(
            InputId::ONLY,
            breaker.input_tiling(InputId::ONLY).universal_guard(),
        );
        assert_eq!(sink.sent.load(Ordering::SeqCst), 2);
        assert!(
            obsolete(&later).is_empty(),
            "the later run's send is not durable: {:?}",
            obsolete(&later)
        );
    }

    /// Two breakers sending to one batching sink interleave their send numbering, so the sink's
    /// count passes the sends of either, and a debug build panics at the finish that sees it.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "only this breaker sends to the sink")]
    fn a_batching_sink_sent_to_by_two_breakers_panics_at_a_finish() {
        let scalar = || {
            let tiling = Tiling::Scalar(Extent::Base(BaseType::Int));
            let (spy, _, _) = ProjectionSpy::new(Tile::Scalar(ColumnValue::Ints(vec![3])), tiling);
            let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
            producer
        };
        let sink = Arc::new(Batching::default());
        let first = SinkBreaker::new(scalar(), sink.clone());
        let second = SinkBreaker::new(scalar(), sink);
        for breaker in [&first, &second] {
            breaker.consume_in_pipeline(
                InputId::ONLY,
                breaker.input_tiling(InputId::ONLY).universal_guard(),
            );
        }
        finish(&first);
    }

    /// A `main` output over a batching sink records its terminal answer sent only after the
    /// sink has flushed it, and its finish releases everything, whether it sends each package's
    /// answer or the merged answer at its finish.
    #[test]
    fn a_main_output_over_a_batching_sink_records_its_terminal_answer_once_it_is_durable() {
        for each_package in [false, true] {
            let tiling = Tiling::data_function(
                Extent::Base(BaseType::Int),
                Tiling::Scalar(Extent::Base(BaseType::Int)),
            );
            let (spy, script) = ProjectionSpy::scripted(input(vec![0], through(0)), tiling);
            let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
            let sink = Arc::new(Batching::default());
            let breaker = SinkBreaker::main(producer.clone(), sink.clone());
            if each_package {
                breaker.send_each_package();
            }
            breaker.consume_in_pipeline(InputId::ONLY, keys(vec![0]));
            *script.write().unwrap_or_else(PoisonError::into_inner) =
                input(vec![0, 2, 3], Predicate::True);
            breaker.consume_in_pipeline(InputId::ONLY, keys(vec![2]));
            breaker.consume_in_pipeline(InputId::ONLY, keys(vec![3]));
            if each_package && sent_terminal(&breaker) {
                assert!(
                    breaker.pending_sends().guards.is_empty(),
                    "the consume that records the terminal answer releases every send its flush \
                     made durable"
                );
            }
            finish(&breaker);
            let sent = sink.sent.load(Ordering::SeqCst);
            assert!(sent > 0, "each_package {each_package}");
            assert!(sent_terminal(&breaker), "each_package {each_package}");
            assert!(
                sink.flushed_terminal.load(Ordering::SeqCst),
                "each_package {each_package}: a flush makes the terminal answer durable"
            );
            assert_eq!(
                sink.durable.load(Ordering::SeqCst),
                sent,
                "each_package {each_package}"
            );
            assert!(
                obsolete(&producer).is_universal(),
                "each_package {each_package}: the finish releases everything"
            );
        }
    }

    /// A sink output over a batching sink pulls a region it consumes again only once while the
    /// region's send is not durable: the send holds the region, so the second pull answers
    /// nothing of it.
    #[test]
    fn a_batching_sink_consuming_a_region_twice_is_sent_each_row_once() {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::Scalar(Extent::Base(BaseType::Int)),
        );
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::Ints(vec![1, 2, 3])),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![10, 20, 30]))),
            Predicate::True,
            bit_set::BitSet::new(),
        );
        let (spy, _, _) = ProjectionSpy::new(tile, tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Batching::default());
        let breaker = SinkBreaker::new(producer.clone(), sink.clone());
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![1, 2]));
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![1, 2]));
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![2, 3]));
        finish(&breaker);
        assert_eq!(*sink.keys.lock().expect("no send panics"), [1, 2, 3]);
        let TileGuard::Function(FunctionGuard::Domain(released)) = obsolete(&producer) else {
            panic!("a collection's release names its keys")
        };
        assert!(
            [1, 2, 3]
                .into_iter()
                .all(|key| released.contains(&Value::Int(key))),
            "the finish releases every send: {released:?}"
        );
    }

    /// Consuming the whole collection releases it even when the sink still owes a final
    /// send. Finishing must preserve that send without evaluating the producer again.
    #[test]
    fn finishing_a_fully_released_collection_does_not_pull_it_again() {
        for stream in [false, true] {
            let tile = input(vec![1, 2], Predicate::True);
            let tiling = Tiling::data_function(
                Extent::Base(BaseType::Int),
                Tiling::cells(Extent::Base(BaseType::Int)),
            );
            let (spy, pulls, _) = ProjectionSpy::new(tile.clone(), tiling.clone());
            let slot: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
            let sink = Arc::new(Recording::default());
            let breaker = SinkBreaker::main(slot.clone(), sink.clone());
            if stream {
                breaker.send_each_package();
            }
            breaker.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
            assert!(obsolete(&slot).is_universal());
            finish(&breaker);
            assert_eq!(sink.0.lock().unwrap().as_slice(), &[tile]);
            assert_eq!(
                pulls.read().unwrap().as_slice(),
                &[tiling.universal_guard()]
            );
        }
    }

    #[test]
    fn finishing_a_scalar_main_sends_the_value_from_its_package() {
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let value = Tile::Scalar(ColumnValue::Ints(vec![42]));
        let (spy, pulls, _) = ProjectionSpy::new(value.clone(), tiling.clone());
        let slot: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(Recording::default());
        let breaker = SinkBreaker::main(slot, sink.clone());

        breaker.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        finish(&breaker);
        assert_eq!(*sink.0.lock().unwrap(), [value]);
        assert_eq!(*pulls.read().unwrap(), [tiling.universal_guard()]);
    }

    #[test]
    fn finishing_one_of_two_readers_does_not_repeat_a_lookup() {
        use crate::interpreter::sinks::{DoneNotifier, SinkConsumer};
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpyOp;

        let int = Extent::Base(BaseType::Int);
        let tiling = Tiling::data_function(int.clone(), Tiling::cells(int));
        let arguments = Constant::collection(input(vec![1, 2], Predicate::True), tiling.clone());
        // Keys 1 and 2 call the function at 10 and 20. Its log sees the actual arguments,
        // before the fan-out can hide a repeated lookup from the sink.
        let (function, lookups, _) =
            ProjectionSpyOp::new(input(vec![10, 20], Predicate::True), tiling.clone());
        let mapped = MapResult::new_at(Arc::new(arguments), Arc::new(function), CurryLevel::new(1));
        let fan = FanOut::new(Arc::new(mapped));
        let mut cx = SubscribeContext::new();
        let mut reader = || {
            fan.slot()
                .subscribe(tiling.empty_guard(), Box::new(|| {}), &mut cx)
        };
        let sink = Arc::new(Recording::default());
        let (mut done, _) = DoneNotifier::create(1);
        let (consumer, slot) = SinkConsumer::new(sink.clone(), done.pop().unwrap());
        *slot.write().unwrap() = Some(reader());
        let other = reader();

        let breaker = SinkBreaker::new(slot.clone(), consumer.sink());
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![1]));
        assert_eq!(obsolete(&slot), keys(vec![1]));
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![2]));
        assert_eq!(*lookups.read().unwrap(), [keys(vec![10]), keys(vec![20])]);
        consumer
            .complete()
            .expect("the sink takes the terminal tile");

        // The debug check can ask the map about the remaining (absent) keys. A release
        // build performs no lookup at all, even an empty one.
        let pulls = lookups.read().unwrap();
        if cfg!(debug_assertions) {
            assert!(pulls[2..].iter().all(TileGuard::is_empty));
        } else {
            assert_eq!(pulls.len(), 2);
        }
        drop(pulls);
        let sent = sink.0.lock().unwrap();
        let [first, second, last] = sent.as_slice() else {
            panic!("expected two packages and a terminal send: {sent:?}")
        };
        for (package, key) in [(first, 1), (second, 2)] {
            assert!(!package.is_terminal());
            let Tile::DataFunction {
                domain, codomain, ..
            } = package
            else {
                panic!("expected a collection: {package:?}")
            };
            assert_eq!(**domain, Tile::Scalar(ColumnValue::Ints(vec![key])));
            assert_eq!(**codomain, Tile::Scalar(ColumnValue::Ints(vec![100 * key])));
        }
        assert!(last.is_terminal() && last.is_empty());
        assert!(
            !other.get(keys(vec![1])).is_empty(),
            "the other reader still holds key 1"
        );
    }

    #[cfg(debug_assertions)]
    fn tagged_group(parent: i64, tag: usize, members: &[i64]) -> Tile {
        Tile::data_function(
            Tile::from_ints(vec![parent]),
            Box::new(Tile::tagged_union(
                vec![crate::ccl::FieldKey::Index(tag)],
                &[0],
                vec![Tile::data_function(
                    Tile::from_ints(members.to_vec()),
                    Box::new(Tile::from_ints(vec![42; members.len()])),
                    Predicate::False,
                    Default::default(),
                )],
            )),
            Predicate::False,
            Default::default(),
        )
    }

    #[cfg(debug_assertions)]
    #[test]
    fn sink_history_recognizes_only_the_delivered_tag_at_its_path() {
        let output = SinkOutput::new(Arc::new(Recording::default()));
        let mut group = tagged_group(10, 0, &[1]);
        let release = group.to_guard();
        assert!(!release.whole_keys().contains(&Value::Int(10)));
        output.record(&group, &release);
        assert!(
            !output.already_delivered(&group),
            "a remaining payload is undelivered"
        );
        group.remove_guarded(release);
        group.compact();
        group.map_level_predicates(&mut |_, _| Predicate::True);
        assert!(!group.is_empty());
        assert!(output.already_delivered(&group));
        assert!(!output.already_delivered(&tagged_group(10, 1, &[])));
        assert!(!output.already_delivered(&tagged_group(11, 0, &[])));
    }

    #[cfg(debug_assertions)]
    #[test]
    fn sink_history_retires_groups_as_their_outer_keys_are_released() {
        let output = SinkOutput::new(Arc::new(Recording::default()));
        let open = tagged_group(0, 0, &[1]);
        output.record(&open, &open.to_guard());
        for key in 1..=64 {
            let group = tagged_group(key, 0, &[1]);
            output.record(&group, &group.to_guard());
            output.record(&group, &keys(vec![key]));
            assert!(!output.already_delivered(&tagged_group(key, 0, &[])));
            assert_eq!(
                output.delivered.lock().unwrap().len(),
                1,
                "only the open group's tag remains"
            );
        }
        assert!(output.already_delivered(&tagged_group(0, 0, &[])));
        output.record(
            &open,
            &TileGuard::Function(FunctionGuard::Domain(Predicate::True)),
        );
        assert!(output.delivered.lock().unwrap().is_empty());
    }

    #[cfg(debug_assertions)]
    fn finish_after_delivering_one_group(unseen: bool) {
        use crate::interpreter::sinks::{DoneNotifier, SinkConsumer};
        let int = Extent::Base(BaseType::Int);
        let tiling = Tiling::data_function(
            int.clone(),
            Tiling::data_function(int.clone(), Tiling::cells(int)),
        );
        let group = |parents: Vec<i64>, closed| {
            let starts = (0..parents.len()).collect();
            Tile::data_function(
                Tile::from_ints(parents),
                Box::new(Tile::grouped(
                    starts,
                    Tile::from_ints(vec![1]),
                    Box::new(Tile::from_ints(vec![42])),
                    Predicate::False,
                    Default::default(),
                )),
                closed,
                Default::default(),
            )
        };
        let (spy, script) =
            ProjectionSpy::scripted(group(vec![10], Predicate::False), tiling.clone());
        let sink = Arc::new(Recording::default());
        let (mut done, _) = DoneNotifier::create(1);
        let (consumer, slot) = SinkConsumer::new(sink.clone(), done.pop().unwrap());
        *slot.write().unwrap() = Some(Box::new(spy));
        let member = Projection::keys_at(
            CurryLevel::new(1),
            Predicate::exactly(&[Value::Int(10), Value::Int(1)]),
        )
        .guard(&tiling);
        let breaker = SinkBreaker::new(slot.clone(), consumer.sink());
        breaker.consume_in_pipeline(InputId::ONLY, member.clone());
        assert!(obsolete(&slot).subsumes(&member));
        assert!(!obsolete(&slot).covers_path(&[Value::Int(10)]));
        assert_eq!(
            sink.0.lock().unwrap()[0].paths_at(CurryLevel::new(1)),
            [vec![Value::Int(10), Value::Int(1)]]
        );
        *script.write().unwrap() = group(
            if unseen { vec![10, 11] } else { vec![10] },
            Predicate::True,
        );
        consumer
            .complete()
            .expect("the sink takes the terminal tile");
        let deliveries = sink.0.lock().unwrap();
        assert_eq!(deliveries.len(), 2);
        assert!(deliveries[1].is_empty() && deliveries[1].is_terminal());
    }

    #[cfg(debug_assertions)]
    #[test]
    fn finishing_accepts_a_delivered_group_after_its_member_is_released() {
        finish_after_delivering_one_group(false);
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "undelivered collection rows at finish")]
    fn finishing_rejects_an_unseen_empty_group_beside_a_delivered_group() {
        finish_after_delivering_one_group(true);
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "undelivered collection rows at finish")]
    fn finishing_a_sink_detects_a_missing_package() {
        let int = Extent::Base(BaseType::Int);
        let tiling = Tiling::data_function(int.clone(), Tiling::cells(int));
        let (producer, _, _) = ProjectionSpy::new(input(vec![1, 2], Predicate::True), tiling);
        producer.release(keys(vec![1]));
        crate::interpreter::sinks::terminal_at_finish(
            &producer,
            &SinkOutput::new(Arc::new(Counting::default())),
        );
    }
}
