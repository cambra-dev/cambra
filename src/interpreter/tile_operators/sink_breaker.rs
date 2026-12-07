//! A sink as a pipeline breaker, for `crate::interpreter::dispatcher::run_program`.
//! See `src/interpreter/design-dispatcher.md`, "Running a compiled program".

use crate::interpreter::Tile;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ConsumeInPipeline as _;
use std::collections::{BTreeSet, VecDeque};
use std::sync::Arc;
use std::sync::PoisonError;
use std::sync::atomic::{AtomicBool, Ordering};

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
    /// A live branch reads this after the run to decide whether to retry its main output.
    pub(crate) sent_terminal: Arc<AtomicBool>,
    #[cfg(debug_assertions)]
    // shared-state-ok: this sink subscription remembers delivered paths for its debug finish check.
    delivered: Arc<Mutex<HashMap<EntryKey, DeliveredIdentity>>>,
}

impl SinkOutput {
    pub(crate) fn new(target: Arc<dyn DataSink>) -> Self {
        Self {
            target,
            sent_terminal: Default::default(),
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
/// what the answer states. No pipeline reads it, so it is no producer: it offers nothing and
/// pushes nothing.
///
/// Over a sink that batches its writes, outside a durable run the breaker holds the release until
/// the sink makes the answer durable. In a durable run the consume that sends an answer releases
/// what it states, and the root's record withholds the release until the sink acknowledges the
/// answer, so no holder reclaims the answer's rows before a durable record holds the release
/// ([`PendingSends`], `docs/durability.md`, "Sinks persist their release"). A `main` output that
/// merges its answers and sends them once, at its finish, releases only there, once the sink holds
/// the answer.
///
/// A package's answer states only its own region complete, so it is terminal only where the package
/// is the producer's whole input. The sink is done once it has released its producer's whole input
/// ([`input_released`]), however many packages that took.
///
/// [`input_released`]: Breaker::input_released
pub(crate) struct SinkBreaker {
    producer: ProducerSlot,
    // shared-state-ok: the sink breaker's own state at the I/O boundary, which each consume changes
    // through `&self`; nothing reads it back into the graph.
    sends: Mutex<Sending>,
    // shared-state-ok: as `sends`; the sink's first failure, which ends the breaker's sends.
    failed: Mutex<Option<SinkError>>,
    // shared-state-ok: as `sends`. Locked inside `sends` where both are held, so the breaker
    // numbers its sends in the order it calls `process`.
    pending_sends: Mutex<PendingSends>,
    // Drop the sender claim before dropping the sink that owns the counter.
    sink: SinkOutput,
}

/// Flush after this many outer rows, at the end of the package crossing the budget.
const FLUSH_ROWS: usize = 4096;

/// The counter a live breaker numbers its sends against. The sink outlives the claim.
struct BatchSender(usize);

// shared-state-ok: independently planned runs can share a sink. The registry holds
// only the identities of the counters in use and never calls a sink under its lock.
static SENDERS: Mutex<BTreeSet<usize>> = Mutex::new(BTreeSet::new());

impl BatchSender {
    fn claim(sink: &dyn DataSink) -> Result<Self, SinkError> {
        let id = sink.batch_identity();
        if !SENDERS
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .insert(id)
        {
            return Err(SinkError(
                "a batching sink already has a live sender".into(),
            ));
        }
        Ok(Self(id))
    }
}

impl Drop for BatchSender {
    fn drop(&mut self) {
        let removed = SENDERS
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .remove(&self.0);
        debug_assert!(removed, "a live sender owns its batching sink's counter");
    }
}

/// The sends of a breaker over a sink that batches its writes ([`DataSink::durable_through`])
/// that the sink has not made durable.
///
/// Outside a durable run, the breaker holds each send's guard and releases it once the sink's
/// count reaches the send ([`Unacknowledged::Guard`]). A failed run that is run again pulls and
/// sends those rows again.
///
/// In a durable run, the consume releases at once. Each send carries a token from the root's
/// capture ([`Capture::withhold`]), and the release rests on it as well as on the consume's own
/// token ([`Unacknowledged::Token`]). The root's record holds the release once the sink's count
/// reaches the send ([`Capture::acknowledge`]), and the commit of the next record covers the token.
/// So the holders beneath reclaim the answer's rows only once a durable record holds the release,
/// and a crash before the acknowledgement leaves the rows unreleased in the record: the recovered
/// run sends them again.
///
/// The breaker reads the count after each send. A flush at the row budget, at a
/// terminal answer, at a pause or at the finish makes all pending sends durable.
struct PendingSends {
    /// A batching sink has one counter across all branches and runs.
    sender: Option<BatchSender>,
    /// Rows sent since the queue last emptied. Each empty tile costs one row.
    rows: usize,
    /// The number of the latest send, starting from the sink's count at the first send.
    sent: u64,
    /// Whether the breaker has taken the sink's count, which its first send or its finish does.
    numbered: bool,
    /// The highest count `durable_through` has answered, which never decreases.
    through: u64,
    /// Each unacknowledged send's number and what the acknowledgement settles, in send order, for
    /// every send past the sink's `durable_through`. A send at the finish has no entry: the finish
    /// flushes before it releases.
    unacknowledged: VecDeque<(u64, Unacknowledged)>,
    /// The union of the guards in `unacknowledged`: what the breaker holds outside a durable run.
    held: Option<TileGuard>,
}

/// What a send's acknowledgement settles ([`PendingSends`]).
enum Unacknowledged {
    /// Outside a durable run: the guard the breaker releases at the acknowledgement.
    Guard(TileGuard),
    /// In a durable run: the send's token, which the root's record acknowledges.
    Token(u64),
}

/// The sends a sink's count has reached ([`PendingSends::durable`]).
#[derive(Default)]
struct Reached {
    /// The union of the guards to release, outside a durable run.
    released: Option<TileGuard>,
    /// The tokens to acknowledge, in a durable run.
    tokens: Vec<u64>,
}

impl Reached {
    /// Release what the sends reached outside a durable run, or acknowledge their tokens in the
    /// root's record, `capture`.
    fn settle(self, issued: &Issued, producer: &dyn TileProducer, capture: Option<&Capture>) {
        debug_assert!(
            if capture.is_some() {
                self.released.is_none()
            } else {
                self.tokens.is_empty()
            },
            "a durable run settles only tokens, and a run outside one only guards"
        );
        if let Some(capture) = capture {
            capture.acknowledge(&self.tokens);
        }
        if let Some(released) = self.released {
            producer.release(issued, released);
        }
    }
}

impl PendingSends {
    /// The sends of a breaker over `sink`, numbered from the sink's count at the first send
    /// ([`number`](Self::number)). Building the breaker does no I/O.
    fn new(sink: &dyn DataSink) -> Result<Self, SinkError> {
        Ok(Self {
            sender: sink
                .durable_through()
                .map(|_| BatchSender::claim(sink))
                .transpose()?,
            rows: 0,
            sent: 0,
            numbered: false,
            through: 0,
            unacknowledged: VecDeque::new(),
            held: None,
        })
    }

    /// A collection tile can carry many entries in a single outer group.
    fn flush_if_due(&mut self, sink: &dyn DataSink, tile: &Tile) -> Result<(), SinkError> {
        if self.sender.is_some() {
            let rows = match tile {
                Tile::DataFunction { domain, .. } => domain.len(),
                _ => tile.rows(),
            };
            self.rows = self.rows.saturating_add(rows.max(1));
            if self.rows >= FLUSH_ROWS {
                crate::interpreter::sinks::flush_through(sink, Some(self.sent))?;
            }
        }
        Ok(())
    }

    /// Queue the send numbered `send`, the breaker's latest, with what its acknowledgement
    /// settles.
    fn push(&mut self, send: u64, unacknowledged: Unacknowledged) {
        debug_assert!(
            self.unacknowledged.front().is_none_or(|(_, front)| {
                matches!(front, Unacknowledged::Token(_))
                    == matches!(unacknowledged, Unacknowledged::Token(_))
            }),
            "a breaker's unacknowledged sends are all tokens, in a durable run, or all guards"
        );
        if let Unacknowledged::Guard(stated) = &unacknowledged {
            self.held = Some(match self.held.take() {
                Some(held) => held.union(stated),
                None => stated.clone(),
            });
        }
        self.unacknowledged.push_back((send, unacknowledged));
    }

    /// Take the sink's count before the breaker's first send to a sink that batches. Every tile an
    /// earlier breaker sent `sink` is made durable first ([`DataSink::flush`]), so the count of
    /// durable tiles is the count of tiles sent, and the first send is numbered one past it.
    /// Answers whether it flushed the sink, or why the sink failed.
    fn number(&mut self, sink: &dyn DataSink) -> Result<bool, SinkError> {
        if self.sender.is_none() || self.numbered {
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

    /// Remove the sends numbered `through` or below, and answer what they settle.
    fn durable(&mut self, through: u64) -> Reached {
        debug_assert!(
            self.through <= through && through <= self.sent,
            "a sink's count of durable tiles never decreases and never passes the tiles this \
             breaker sent it, the only breaker sending to it: {through} after {}, of {}",
            self.through,
            self.sent
        );
        self.through = through;
        if through == self.sent {
            self.rows = 0;
        }
        let mut reached = Reached::default();
        while let Some((_, send)) = self
            .unacknowledged
            .pop_front_if(|(send, _)| *send <= through)
        {
            match send {
                Unacknowledged::Guard(stated) => {
                    reached.released = Some(match reached.released.take() {
                        Some(before) => before.union(&stated),
                        None => stated,
                    });
                }
                Unacknowledged::Token(token) => reached.tokens.push(token),
            }
        }
        if reached.released.is_some() {
            self.held = self
                .unacknowledged
                .iter()
                .filter_map(|(_, send)| match send {
                    Unacknowledged::Guard(stated) => Some(stated),
                    Unacknowledged::Token(_) => None,
                })
                .fold(None, |held, stated| {
                    Some(match held {
                        Some(held) => held.union(stated),
                        None => stated.clone(),
                    })
                });
        }
        reached
    }

    /// Read the sink's count and answer what the sends it has reached settle.
    fn acknowledged(&mut self, sink: &dyn DataSink) -> Reached {
        let through = sink
            .durable_through()
            .expect("a sink either batches its writes at every call or at none");
        self.durable(through)
    }

    /// Have `sink` make every send durable ([`DataSink::flush`]), and answer what every
    /// unacknowledged send settles, or why the sink failed.
    fn flush(&mut self, sink: &dyn DataSink) -> Result<Reached, SinkError> {
        if !self.number(sink)? {
            crate::interpreter::sinks::flush_through(sink, Some(self.sent))?;
        }
        Ok(self.durable(self.sent))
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
        /// The region of the answers its consumes pulled, which the finish pulls again and
        /// releases once the sink holds the answer it sends. Empty where it sends each package's
        /// answer.
        held: Option<TileGuard>,
        /// Whether `sent_terminal` was set as the run began: an earlier run sent the terminal
        /// answer, so this one sends nothing.
        sent_before: bool,
    },
}

/// How a consume releases what the answer it sent states ([`SinkBreaker::deliver`]).
enum Release {
    /// At once: the sink holds the answer as `process` returns. In a durable run the root's record
    /// holds the release at the consume's end.
    Now,
    /// At once, resting on the send's token as well as the consume's: a durable run over a sink
    /// that batches its writes. The root's record holds it once the sink acknowledges the send
    /// ([`PendingSends`]).
    Withheld(u64),
    /// Outside a durable run, over a sink that batches its writes. The breaker holds the send's
    /// guard and releases the guards of the sends the sink's count has reached, this send's or
    /// earlier ones' ([`PendingSends`]).
    Held(Option<TileGuard>),
    /// At the finish of a `main` output that sends its merged answer there.
    AtFinish,
}

impl SinkBreaker {
    /// Send `tile`, whose statement is `stated`, to the sink, or merge it into the `main` output's
    /// answer, without the rows it marks deleted ([`live_rows`]). Answers how the consume releases
    /// `stated`, or why the sink failed.
    fn deliver(
        &self,
        sends: &mut Sending,
        tile: Tile,
        stated: &TileGuard,
    ) -> Result<Release, SinkError> {
        let tile = live_rows(tile);
        #[cfg(debug_assertions)]
        self.sink.record(&tile, stated);
        let sink = &*self.sink.target;
        let slot = Self::reading(&self.producer);
        let producer = slot.as_ref().expect("a sink has subscribed its producer");
        let capture = producer.base().capture.get().cloned();
        let capture = capture.as_deref();
        let mut pending_sends = self.pending_sends();
        let release = match sends {
            Sending::EachPackage => {
                Self::send(sink, &mut pending_sends, &tile)?;
                pending_sends.flush_if_due(sink, &tile)?;
                Self::hold(sink, &mut pending_sends, capture, stated)
            }
            Sending::Main {
                each_package: true,
                answer,
                ..
            } => {
                Self::send(sink, &mut pending_sends, &tile)?;
                // A terminal answer's flush makes every send durable, this one included, before
                // `hold` reads the count, so the consume settles every send. The consume's record
                // holds their releases with `sent_terminal`, so a recovered run that sends
                // nothing more has no rows to replay. A failed flush records no
                // acknowledgement of the terminal send.
                if tile.is_terminal() {
                    self.terminal_sent(&pending_sends, capture)?;
                } else {
                    pending_sends.flush_if_due(sink, &tile)?;
                }
                let release = Self::hold(sink, &mut pending_sends, capture, stated);
                if cfg!(debug_assertions) {
                    merge_into(answer, tile);
                }
                release
            }
            Sending::Main {
                each_package: false,
                answer,
                held,
                ..
            } => {
                // The breaker keeps the region unreleased until its finish sends the answer and
                // the sink holds it. Outside a durable run it keeps the answer too. A durable run
                // keeps no copy, since a recovered breaker has none: its finish pulls the region
                // again (`finish_sending`).
                if capture.is_none() {
                    merge_into(answer, tile);
                }
                *held = Some(match held.take() {
                    Some(before) => before.union(stated),
                    None => stated.clone(),
                });
                return Ok(Release::AtFinish);
            }
        };
        Ok(release)
    }

    /// How the consume releases `stated`, the statement of the send just made, over a sink that
    /// batches its writes ([`PendingSends`]): in a durable run at once, withheld from the root's
    /// record until the sink acknowledges the send; outside one, once the sink's count reaches the
    /// send. Settles every send the count has reached.
    fn hold(
        sink: &dyn DataSink,
        pending_sends: &mut PendingSends,
        capture: Option<&Capture>,
        stated: &TileGuard,
    ) -> Release {
        if pending_sends.sender.is_none() {
            return Release::Now;
        }
        debug_assert!(
            pending_sends
                .unacknowledged
                .front()
                .is_none_or(|(_, queued)| {
                    matches!(queued, Unacknowledged::Token(_)) == capture.is_some()
                }),
            "a durable run queues only tokens, and a run outside one only guards"
        );
        let send = pending_sends.sent;
        match capture {
            Some(capture) => {
                let token = capture.withhold(stated);
                pending_sends.push(send, Unacknowledged::Token(token));
                capture.acknowledge(&pending_sends.acknowledged(sink).tokens);
                Release::Withheld(token)
            }
            None => {
                pending_sends.push(send, Unacknowledged::Guard(stated.clone()));
                Release::Held(pending_sends.acknowledged(sink).released)
            }
        }
    }

    /// `guard` without what the breaker holds and has not released: the merged answers a `main`
    /// output holds until its finish, and outside a durable run the sends not yet durable.
    fn unheld(&self, guard: TileGuard) -> TileGuard {
        let guard = match &*self.sends.lock().unwrap_or_else(PoisonError::into_inner) {
            Sending::Main {
                held: Some(held), ..
            } => guard_minus(&guard, held),
            _ => guard,
        };
        match self.pending_sends().held.clone() {
            Some(held) => guard_minus(&guard, &held),
            None => guard,
        }
    }

    /// Send `tile` to `sink`, numbering it where the sink batches its writes ([`PendingSends`]),
    /// or answer why the sink failed.
    ///
    /// Every caller holds the breaker's `sends`, or owns the breaker, so concurrent consumes
    /// number their sends in the order they call `process`, which is the order
    /// [`DataSink::durable_through`] counts.
    fn send(
        sink: &dyn DataSink,
        pending_sends: &mut PendingSends,
        tile: &Tile,
    ) -> Result<(), SinkError> {
        pending_sends.number(sink)?;
        sink.process(tile)?;
        debug_assert_eq!(
            sink.durable_through().is_some(),
            pending_sends.sender.is_some(),
            "a sink either batches its writes at every send or at none"
        );
        if pending_sends.sender.is_some() {
            pending_sends.sent += 1;
        }
        Ok(())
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
        &self,
        pending: &PendingSends,
        capture: Option<&Capture>,
    ) -> Result<(), SinkError> {
        crate::interpreter::sinks::flush_through(
            &*self.sink.target,
            pending.sender.as_ref().map(|_| pending.sent),
        )?;
        self.sink.sent_terminal.store(true, Ordering::Relaxed);
        if let Some(capture) = capture {
            capture.send_terminal();
        }
        Ok(())
    }

    /// [`Breaker::finish_impl`]'s sends: a batching sink makes every send durable
    /// ([`DataSink::flush`]), and a `main` output sends its answer. Answers why the sink failed,
    /// where it did. A failure ends the finish's operation unrecorded: its token stays uncovered,
    /// so a durable run's gates pass on nothing that rests on it.
    fn finish_sending(&self) -> Result<(), SinkError> {
        let sink = &self.sink.target;
        // Locked in the order a consume takes them ([`deliver`](Self::deliver)).
        let mut sends = self.sends.lock().unwrap_or_else(PoisonError::into_inner);
        let slot = Self::reading(&self.producer);
        let mut pending_sends = self.pending_sends();
        if pending_sends.sender.is_none() && matches!(*sends, Sending::EachPackage) {
            // Every send was durable as it returned, and released at its consume.
            return Ok(());
        }
        let producer = slot.as_ref().expect("a sink has subscribed its producer");
        let capture = producer.base().capture.get().cloned();
        let operation = crate::interpreter::durability::begin(&**producer);
        let issued = &Issued::for_operation(operation.as_ref());
        // Every send of the consumes is durable after the flush. Outside a durable run the finish
        // releases the sends' guards here. In a durable run the consumes released them already,
        // and the root's record holds them from the operation's end.
        if pending_sends.sender.is_some() {
            pending_sends
                .flush(&**sink)?
                .settle(issued, &**producer, capture.as_deref());
        }
        // The finish's own releases, issued once the sink holds the answer it sends: a failed send
        // or flush leaves them unreleased, so a run run again pulls and sends them again.
        let mut released = Vec::new();
        if let Sending::Main {
            each_package,
            answer,
            held,
            sent_before,
        } = &mut *sends
        {
            // The merged answers are sent below, or were by an earlier run. A durable run kept no
            // copy of them, so its finish pulls their region again.
            let merged = held.take();
            if let Some(merged) = &merged
                && !*sent_before
                && capture.is_some()
            {
                merge_into(answer, live_rows(producer.get(merged.clone())));
            }
            released.extend(merged.clone());
            'sent: {
                if *sent_before {
                    break 'sent;
                }
                let rest = crate::interpreter::sinks::terminal_at_finish(
                    &**producer,
                    &self.sink,
                    merged.as_ref(),
                );
                released.push(rest.to_guard());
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
                    if self.sink.sent_terminal.load(Ordering::Relaxed) {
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
                Self::send(&**sink, &mut pending_sends, &sent)?;
                self.terminal_sent(&pending_sends, capture.as_deref())?;
            }
        }
        // Acknowledged before it is issued, as every release of the root is. The root's record
        // holds it at the operation's end.
        for guard in released {
            if let Some(capture) = &capture {
                capture.acknowledge_release(&guard);
            }
            producer.release(issued, guard);
        }
        // The sink's record holds the release and that the output was sent its terminal answer.
        if let Some(operation) = operation {
            operation.end_root(&**producer);
        }
        Ok(())
    }

    /// At a run's pause, have a batching sink make every send durable ([`DataSink::flush`]), and
    /// settle every send: outside a durable run release what it states, and in a durable run write
    /// the root's record of it. Answers why the sink failed, where it did.
    ///
    /// The next run builds a new breaker, which holds none of this breaker's [`PendingSends`]. A
    /// send left unsettled at the pause would stay unreleased, or keep its token uncovered, for
    /// good.
    pub(crate) fn settle_at_pause(&self) -> Result<(), SinkError> {
        // Locked in the order a consume takes them ([`deliver`](Self::deliver)).
        let _sends = self.sends.lock().unwrap_or_else(PoisonError::into_inner);
        let slot = Self::reading(&self.producer);
        let mut pending_sends = self.pending_sends();
        if pending_sends.sender.is_none() {
            return Ok(());
        }
        if pending_sends.unacknowledged.is_empty() {
            // Nothing to settle, so no root record to write.
            let reached = pending_sends.flush(&*self.sink.target)?;
            debug_assert!(
                reached.released.is_none() && reached.tokens.is_empty(),
                "a flush with no send queued settles nothing"
            );
            return Ok(());
        }
        let producer = slot.as_ref().expect("a sink has subscribed its producer");
        let capture = producer.base().capture.get().cloned();
        // An operation on the root, so the sink's record covers the acknowledged tokens. A failure
        // ends it unrecorded, as a consume's does.
        let operation = crate::interpreter::durability::begin(&**producer);
        let issued = &Issued::for_operation(operation.as_ref());
        pending_sends
            .flush(&*self.sink.target)?
            .settle(issued, &**producer, capture.as_deref());
        debug_assert!(
            pending_sends.unacknowledged.is_empty(),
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
    pub(crate) fn new(
        producer: ProducerSlot,
        sink: impl Into<SinkOutput>,
    ) -> Result<Self, SinkError> {
        let sink = sink.into();
        Ok(Self {
            producer,
            pending_sends: Mutex::new(PendingSends::new(&*sink.target)?),
            sink,
            sends: Mutex::new(Sending::EachPackage),
            failed: Mutex::new(None),
        })
    }

    /// The breaker of a `main` output, which sends what it pulls of `producer` to `sink` once, at
    /// its finish ([`Sending::Main`]). In a durable run, the root's record says whether an earlier
    /// run sent the terminal answer.
    pub(crate) fn main(
        producer: ProducerSlot,
        sink: impl Into<SinkOutput>,
    ) -> Result<Self, SinkError> {
        let sink = sink.into();
        let sent_before = Self::reading(&producer)
            .as_ref()
            .expect("a sink has subscribed its producer")
            .base()
            .capture
            .get()
            .is_some_and(|capture| capture.sent_terminal());
        sink.sent_terminal.store(sent_before, Ordering::Relaxed);
        Ok(Self {
            producer,
            pending_sends: Mutex::new(PendingSends::new(&*sink.target)?),
            sink,
            failed: Mutex::new(None),
            sends: Mutex::new(Sending::Main {
                each_package: false,
                answer: None,
                held: None,
                sent_before,
            }),
        })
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
    /// A consume sends the sink what the answer holds. Outside a durable run it releases what the
    /// answer states once the sink makes the answer durable. In a durable run it releases it at
    /// once, and the root's record holds the release once the sink acknowledges the answer
    /// ([`PendingSends`]). A `main` output that merges its answers and sends them once, at its
    /// finish, releases nothing here, and publishes nothing a read before its finish could bring
    /// forward.
    ///
    /// A sink's breaker keeps no mode: it pulls its producer at each consume, in a dispatched run
    /// only.
    fn consume_impl(&self, _: &Issued, _: InputId, guard: TileGuard) {
        if self.failure().is_some() {
            return;
        }
        // `get` and `release` take the producer shared, so workers consume several packages at
        // once.
        // A region the breaker holds and has not released is not pulled again: a pull answers
        // nothing of it, as it answers nothing of a released region. Taken before the slot, since
        // a delivery takes `sends` before the slot.
        let ask = self.unheld(guard);
        let slot = Self::reading(&self.producer);
        let producer = slot.as_ref().expect("a sink has subscribed its producer");
        // An operation on the root, so the sink's record covers the release
        // (`crate::interpreter::durability`).
        let operation = crate::interpreter::durability::begin(&**producer);
        let issued = &Issued::for_operation(operation.as_ref());
        let tile = producer.get(ask);
        drop(slot);
        // A sink that consumes whole rows takes only the rows the tile completes
        // (`sinks::sink_release`); the rest is pulled again with the rows that complete it.
        let stated = crate::interpreter::sinks::sink_release(self.sink.target.as_ref(), &tile);
        // A fan-out slot keeps the dependencies of its latest release. For a batching
        // sink that release must belong to the latest send, since acknowledging it
        // also acknowledges all earlier sends. Keep the lock through release.
        let mut sends = self.sends.lock().unwrap_or_else(PoisonError::into_inner);
        if self.failure().is_some() {
            return;
        }
        let release = match self.deliver(&mut sends, tile, &stated) {
            Ok(release) => release,
            // The operation ends unrecorded: its token stays uncovered, so a durable run's gates
            // pass on nothing that rests on it.
            Err(error) => return self.fail(error),
        };
        if !matches!(release, Release::Withheld(_)) {
            drop(sends);
        }
        let slot = Self::reading(&self.producer);
        let producer = slot.as_ref().expect("a sink has subscribed its producer");
        match release {
            Release::Now => {
                if let Some(capture) = producer.base().capture.get() {
                    capture.acknowledge_release(&stated);
                }
                producer.release(issued, stated);
            }
            Release::Withheld(token) => {
                producer.release(&issued.with(token), stated);
            }
            Release::Held(Some(reached)) => producer.release(issued, reached),
            Release::Held(None) | Release::AtFinish => {}
        }
        // After the answer is sent or merged: the sink's record holds the release the sink has
        // acknowledged, and whether the output has its terminal answer.
        if let Some(operation) = operation {
            operation.end_root(&**producer);
        }
    }

    fn consume_for_dispatch(
        &self,
        issued: &Issued,
        input: InputId,
        guard: TileGuard,
        pushes: &mut Pushes<'_>,
    ) {
        self.consume_impl(issued, input, guard);
        if let Some(failed) = self.failure() {
            pushes.fail_run(failed.to_string());
        }
    }

    /// A finish has a batching sink make every send durable ([`DataSink::flush`]). Outside a
    /// durable run it then releases every send. In a durable run the root's record then holds
    /// every send's release. A `main` output's finish then sends its answer ([`Sending::Main`]),
    /// which it makes durable before it records the terminal answer sent and releases it.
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

    /// What the producer has released, with what the breaker holds until it is durably sent: an
    /// answer a `main` output merged and has not yet sent, and outside a durable run every send
    /// not yet durable.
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
        // concurrent read reports less than the breaker has released. The readers that take this
        // as exact read it while no consume runs: the finish check after every consume has
        // returned, and `notify_unreleased` and `start_whole` between passes.
        match self.pending_sends().held.clone() {
            Some(held) => released.union(&held),
            None => released,
        }
    }

    fn as_producer(&self) -> Option<&dyn BreakingProducer> {
        None
    }
}

/// Sinks and calls the sink breaker's tests and the durability tests share.
#[cfg(test)]
pub(crate) mod test_sinks {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

    use super::SinkBreaker;
    use crate::interpreter::tile_operators::{Breaker as _, InputId};
    use crate::interpreter::{DataSink, SinkError, Tile, Value};

    /// A sink that batches its writes: the tiles it is sent are durable up to the count the test
    /// sets ([`acknowledge_through`](Self::acknowledge_through)), and all of them after a flush.
    #[derive(Default)]
    pub(crate) struct Batching {
        pub(crate) sent: AtomicU64,
        pub(crate) durable: AtomicU64,
        /// Whether a terminal tile was sent.
        terminal: AtomicBool,
        /// Whether a flush made a terminal tile durable.
        pub(crate) flushed_terminal: AtomicBool,
        /// The keys of every collection sent, in send order.
        keys: Mutex<Vec<Value>>,
    }

    impl Batching {
        /// Make the first `through` tiles sent durable.
        pub(crate) fn acknowledge_through(&self, through: u64) {
            self.durable.store(through, Ordering::SeqCst);
        }

        /// The keys of every collection sent, in send order.
        pub(crate) fn keys(&self) -> Vec<Value> {
            self.keys.lock().expect("no send panics").clone()
        }
    }

    impl DataSink for Batching {
        fn process(&self, tile: &Tile) -> Result<(), SinkError> {
            self.sent.fetch_add(1, Ordering::SeqCst);
            if tile.is_terminal() {
                self.terminal.store(true, Ordering::SeqCst);
            }
            if let Tile::DataFunction { domain, .. } = tile {
                self.keys
                    .lock()
                    .expect("no send panics")
                    .extend((0..domain.len()).map(|at| domain.index_at(at)));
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
            self.acknowledge_through(sent);
            Ok(())
        }
    }

    /// Finish `breaker` outside a dispatched run.
    pub(crate) fn finish(breaker: &SinkBreaker) {
        let dispatcher = crate::interpreter::dispatcher::Dispatcher::new(vec![vec![]], 1);
        breaker.finish(
            InputId::ONLY,
            &mut dispatcher.pushes(crate::interpreter::dispatcher::PipelineId(0)),
        );
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::RwLock;
    use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

    use super::test_sinks::{Batching, finish};
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{ProjectionSpy, TestTileProducer};
    use crate::interpreter::{BaseType, ColumnValue, Extent};

    #[test]
    fn a_batching_sink_releases_in_send_order_before_the_other_reader_catches_up() {
        use crate::interpreter::durability::{CheckpointCommitter, DurableRun};
        use std::sync::{OnceLock, Weak};

        // A later send must not pass a release. Otherwise the fan-out can keep
        // the earlier send's token for both rows when its other reader catches up.
        struct CheckedRelease {
            base: ProducerBase,
            input: Box<dyn TileProducer>,
            owner: Arc<OnceLock<Weak<SinkBreaker>>>,
        }
        impl TileProducer for CheckedRelease {
            impl_producer_base!();

            fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
                visit("input", &*self.input);
            }

            fn get_impl(&self, guard: TileGuard) -> Tile {
                self.input.get(guard)
            }

            fn release_impl(&self, issued: &Issued, guard: TileGuard) {
                let breaker = self.owner.get().unwrap().upgrade().unwrap();
                assert!(
                    matches!(
                        breaker.sends.try_lock(),
                        Err(std::sync::TryLockError::WouldBlock)
                    ),
                    "the send and its release take the same turn"
                );
                self.input.release(issued, guard);
            }
        }

        let int = Extent::Base(BaseType::Int);
        let tiling = Tiling::data_function(int.clone(), Tiling::cells(int));
        let source = Constant::collection(input(vec![1, 2], Predicate::True), tiling.clone());
        let fan = FanOut::new(Arc::new(Memo::new(Arc::new(source))));
        let mut cx = SubscribeContext::new();
        let mut reader = || {
            fan.slot()
                .subscribe(tiling.empty_guard(), Box::new(|| {}), &mut cx)
        };
        let owner = Arc::new(OnceLock::new());
        let first: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(CheckedRelease {
            base: ProducerBase::unowned(CheckedRelease::alloc_id(), &tiling),
            input: reader(),
            owner: owner.clone(),
        }))));
        let other = reader();
        other.visit_input_producers(&mut |_, reader| {
            reader
                .shared_breaker()
                .unwrap()
                .consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        });
        let second = Arc::new(RwLock::new(Some(other)));
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let _run =
            DurableRun::start(committer.clone(), 0, &[first.clone(), second.clone()]).unwrap();
        let sink = Arc::new(Batching::default());
        let breaker = Arc::new(SinkBreaker::new(first, sink.clone()).unwrap());
        owner.set(Arc::downgrade(&breaker)).unwrap();
        let slow = SinkBreaker::new(second.clone(), Arc::new(Counting::default())).unwrap();
        let reclaimed = || {
            let mut result = None;
            second
                .read()
                .unwrap()
                .as_ref()
                .unwrap()
                .visit_input_producers(&mut |_, reader| {
                    reader.visit_input_producers(&mut |_, memo| {
                        result = Some(memo.reclaimed_guard())
                    });
                });
            result.unwrap()
        };

        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![1]));
        sink.acknowledge_through(1);
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![2]));
        slow.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        committer.flush();
        assert!(
            !reclaimed().subsumes(&keys(vec![2])),
            "the memo retains the unacknowledged second send"
        );
        breaker.settle_at_pause().unwrap();
        committer.flush();
        assert!(
            reclaimed().subsumes(&keys(vec![2])),
            "the committed acknowledgement releases the second send"
        );
    }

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
        (SinkBreaker::new(producer, sink.clone()).unwrap(), sink)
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
        let breaker = SinkBreaker::new(producer, sink.clone()).unwrap();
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
        let breaker = SinkBreaker::new(producer, sink.clone()).unwrap();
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
        (
            SinkBreaker::main(producer, sink.clone()).unwrap(),
            sink,
            script,
        )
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
        let breaker = SinkBreaker::main(producer.clone(), crashed.clone()).unwrap();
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
        let breaker = SinkBreaker::main(producer.clone(), recovered.clone()).unwrap();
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
    /// once. The first consume holds the region until finish, so the second pull answers
    /// nothing of it. A durable run pulls the held region again at finish.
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
            let breaker = SinkBreaker::main(producer, sink.clone()).unwrap();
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
        breaker.sink.sent_terminal.load(Ordering::Relaxed)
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
        let breaker = SinkBreaker::new(producer.clone(), sink.clone()).unwrap();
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

    /// A breaker built for a later run over the same batching sink numbers its sends on from the
    /// sink's count, so the tiles an earlier breaker made durable do not release its own sends.
    #[test]
    fn a_later_run_over_a_batching_sink_releases_none_of_its_sends_before_they_are_durable() {
        let sink = Arc::new(Batching::default());
        let earlier = scalar();
        let breaker = SinkBreaker::new(earlier.clone(), sink.clone()).unwrap();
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
        let breaker = SinkBreaker::new(later.clone(), sink.clone()).unwrap();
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

    /// A sink that batches its writes and loses its batch at its first flush of a batch, which
    /// fails.
    #[derive(Default)]
    struct LosesFirstFlush {
        sent: AtomicU64,
        durable: AtomicU64,
        failed: AtomicBool,
        /// The keys sent and not yet durable.
        buffered: Mutex<Vec<i64>>,
        /// The keys made durable, in the order they were sent.
        written: Mutex<Vec<i64>>,
    }

    impl DataSink for LosesFirstFlush {
        fn process(&self, tile: &Tile) -> Result<(), SinkError> {
            self.sent.fetch_add(1, Ordering::SeqCst);
            if let Tile::DataFunction { domain, .. } = tile
                && let Tile::Scalar(ColumnValue::Ints(keys)) = &**domain
            {
                self.buffered.lock().expect("no send panics").extend(keys);
            }
            Ok(())
        }

        fn durable_through(&self) -> Option<u64> {
            Some(self.durable.load(Ordering::SeqCst))
        }

        fn flush(&self) -> Result<(), SinkError> {
            let buffered = std::mem::take(&mut *self.buffered.lock().expect("no send panics"));
            if !buffered.is_empty() && !self.failed.swap(true, Ordering::SeqCst) {
                // The next run numbers replacement sends from the last durable send.
                self.sent
                    .store(self.durable.load(Ordering::SeqCst), Ordering::SeqCst);
                return Err(SinkError("the first flush loses the batch".to_owned()));
            }
            self.written
                .lock()
                .expect("no send panics")
                .extend(buffered);
            self.durable
                .store(self.sent.load(Ordering::SeqCst), Ordering::SeqCst);
            Ok(())
        }
    }

    /// Outside a durable run, a run whose finish flush fails leaves the rows it sent unreleased,
    /// so the same producers run again pull and send every row, and the sink makes each durable.
    #[test]
    fn outside_a_durable_run_a_failed_flush_leaves_every_row_to_send_again() {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::Scalar(Extent::Base(BaseType::Int)),
        );
        let (spy, _, _) = ProjectionSpy::new(input(vec![1, 2, 3], Predicate::True), tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(LosesFirstFlush::default());
        let failed = SinkBreaker::new(producer.clone(), sink.clone()).unwrap();
        failed.consume_in_pipeline(InputId::ONLY, keys(vec![1, 2]));
        failed.consume_in_pipeline(InputId::ONLY, keys(vec![3]));
        assert_eq!(sink.sent.load(Ordering::SeqCst), 2);
        finish(&failed);
        assert!(failed.failure().is_some(), "the finish's flush fails");
        assert!(
            obsolete(&producer).is_empty(),
            "nothing is released before it is durable: {:?}",
            obsolete(&producer)
        );
        drop(failed);

        let again = SinkBreaker::new(producer.clone(), sink.clone()).unwrap();
        again.consume_in_pipeline(
            InputId::ONLY,
            again.input_tiling(InputId::ONLY).universal_guard(),
        );
        finish(&again);
        assert!(again.failure().is_none());
        assert_eq!(
            sink.durable_through(),
            Some(1),
            "only the replacement send is durable"
        );
        let mut written = sink.written.lock().expect("no send panics").clone();
        written.sort_unstable();
        assert_eq!(
            written,
            [1, 2, 3],
            "every row is sent again and made durable"
        );
        assert!(obsolete(&producer).is_universal());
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

    /// A scalar producer answering 3, in a slot.
    fn scalar() -> ProducerSlot {
        let tiling = Tiling::Scalar(Extent::Base(BaseType::Int));
        let (spy, _, _) = ProjectionSpy::new(Tile::Scalar(ColumnValue::Ints(vec![3])), tiling);
        Arc::new(RwLock::new(Some(Box::new(spy))))
    }

    /// A durable run over `roots`, over storage in memory.
    fn durable_over(roots: &[ProducerSlot]) -> crate::interpreter::durability::DurableRun {
        crate::interpreter::durability::DurableRun::start(
            Arc::new(crate::interpreter::durability::CheckpointCommitter::in_memory()),
            0,
            roots,
        )
        .expect("a committer over empty storage opens")
    }

    /// The release the latest record of `root` holds.
    fn recorded(root: &ProducerSlot) -> TileGuard {
        root.read()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
            .and_then(|producer| producer.base().capture.get().cloned())
            .expect("a durable run captures its root")
            .recorded_release()
    }

    /// A breaker built for a later run over the same batching sink numbers its sends on from the
    /// sink's count, so the tiles an earlier breaker made durable do not put its own sends in the
    /// root's record. The later send is released at once, and its record holds none of it.
    #[test]
    fn a_later_run_over_a_batching_sink_records_none_of_its_sends_before_they_are_durable() {
        let sink = Arc::new(Batching::default());
        let earlier = scalar();
        let later = scalar();
        let _durable_run = durable_over(&[earlier.clone(), later.clone()]);
        let breaker = SinkBreaker::new(earlier.clone(), sink.clone()).unwrap();
        breaker.consume_in_pipeline(
            InputId::ONLY,
            breaker.input_tiling(InputId::ONLY).universal_guard(),
        );
        finish(&breaker);
        assert!(
            recorded(&earlier).is_universal(),
            "the earlier run's finish records every send"
        );
        drop(breaker);
        let breaker = SinkBreaker::new(later.clone(), sink.clone()).unwrap();
        breaker.consume_in_pipeline(
            InputId::ONLY,
            breaker.input_tiling(InputId::ONLY).universal_guard(),
        );
        assert_eq!(sink.sent.load(Ordering::SeqCst), 2);
        assert!(obsolete(&later).is_universal(), "released at once");
        assert!(
            recorded(&later).is_empty(),
            "the later run's send is not durable: {:?}",
            recorded(&later)
        );
    }

    /// One package just short of the budget and a second that reaches it.
    fn rows_for_flush() -> ProducerSlot {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::Scalar(Extent::Base(BaseType::Int)),
        );
        let (spy, _, _) = ProjectionSpy::new(
            input((0..=FLUSH_ROWS as i64).collect(), Predicate::True),
            tiling,
        );
        Arc::new(RwLock::new(Some(Box::new(spy))))
    }

    #[rstest::rstest]
    fn a_batching_sink_flushes_at_the_row_budget_before_finish(
        #[values(false, true)] durable: bool,
    ) {
        let producer = rows_for_flush();
        let _run = durable.then(|| durable_over(std::slice::from_ref(&producer)));
        let sink = Arc::new(Batching::default());
        let breaker = SinkBreaker::new(producer.clone(), sink.clone()).unwrap();
        let before = TileGuard::Function(FunctionGuard::Domain(through(FLUSH_ROWS as i64 - 2)));
        let last = keys(vec![FLUSH_ROWS as i64 - 1]);
        breaker.consume_in_pipeline(InputId::ONLY, before.clone());
        assert_eq!(
            sink.durable_through(),
            Some(0),
            "the first package leaves one row of budget"
        );
        assert_eq!(obsolete(&producer).subsumes(&before), durable);
        if durable {
            assert!(
                recorded(&producer).is_empty(),
                "the record omits the unflushed send"
            );
        }
        breaker.consume_in_pipeline(InputId::ONLY, last.clone());
        assert_eq!(
            sink.durable_through(),
            Some(2),
            "the second package flushes both sends"
        );
        let through_budget = before.union(&last);
        assert!(obsolete(&producer).subsumes(&through_budget));
        if durable {
            assert!(recorded(&producer).subsumes(&through_budget));
        }
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![FLUSH_ROWS as i64]));
        assert_eq!(
            sink.durable_through(),
            Some(2),
            "a flush restores the budget"
        );
    }

    #[rstest::rstest]
    fn a_failed_budget_flush_releases_no_unacknowledged_send(#[values(false, true)] durable: bool) {
        let producer = rows_for_flush();
        let _run = durable.then(|| durable_over(std::slice::from_ref(&producer)));
        let sink = Arc::new(LosesFirstFlush::default());
        let breaker = SinkBreaker::new(producer.clone(), sink.clone()).unwrap();
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![0]));
        breaker.consume_in_pipeline(
            InputId::ONLY,
            breaker.input_tiling(InputId::ONLY).universal_guard(),
        );
        assert!(
            breaker.failure().is_some(),
            "the budget flush fails before finish"
        );
        if durable {
            assert!(
                recorded(&producer).is_empty(),
                "no failed batch reaches a checkpoint"
            );
        } else {
            assert!(
                obsolete(&producer).is_empty(),
                "a retry can pull both packages"
            );
        }
    }

    #[test]
    fn a_batching_sink_must_confirm_the_flush_before_release() {
        struct Silent;
        impl DataSink for Silent {
            fn process(&self, _: &Tile) -> Result<(), SinkError> {
                Ok(())
            }
            fn durable_through(&self) -> Option<u64> {
                Some(0)
            }
        }
        let producer = scalar();
        let breaker = SinkBreaker::new(producer.clone(), Arc::new(Silent)).unwrap();
        breaker.consume_in_pipeline(
            InputId::ONLY,
            breaker.input_tiling(InputId::ONLY).universal_guard(),
        );
        finish(&breaker);
        assert!(breaker.failure().unwrap().0.contains("durable count"));
        assert!(
            obsolete(&producer).is_empty(),
            "a no-op flush proves no send durable"
        );
    }

    #[test]
    fn a_batching_sink_refuses_a_second_sender_before_either_sends() {
        let sink = Arc::new(Batching::default());
        let first = SinkBreaker::new(scalar(), sink.clone()).unwrap();
        let Err(error) = SinkBreaker::main(scalar(), sink.clone()) else {
            panic!("a second sender must not share the sink's count")
        };
        assert!(error.0.contains("already has a live sender"));
        assert_eq!(sink.sent.load(Ordering::SeqCst), 0);
        drop(first);
        let _next = SinkBreaker::main(scalar(), sink).unwrap();
    }

    /// Outside a durable run, a `main` output that merges its answers holds their region until
    /// the sink holds the answer its finish sends, so a failed flush releases nothing.
    #[test]
    fn outside_a_durable_run_a_merging_main_output_releases_nothing_when_its_flush_fails() {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::Scalar(Extent::Base(BaseType::Int)),
        );
        let (spy, _, _) = ProjectionSpy::new(input(vec![1, 2, 3], Predicate::True), tiling);
        let producer: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(spy))));
        let sink = Arc::new(LosesFirstFlush::default());
        let breaker = SinkBreaker::main(producer.clone(), sink.clone()).unwrap();
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![1, 2]));
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![3]));
        assert!(
            breaker
                .input_released(InputId::ONLY)
                .subsumes(&keys(vec![1, 2, 3])),
            "the held region counts as released of the input"
        );
        finish(&breaker);
        assert!(breaker.failure().is_some(), "the finish's flush fails");
        assert!(
            obsolete(&producer).is_empty(),
            "nothing is released before the sink holds it: {:?}",
            obsolete(&producer)
        );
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
            let breaker = SinkBreaker::main(producer.clone(), sink.clone()).unwrap();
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
                    breaker.pending_sends().unacknowledged.is_empty(),
                    "the consume that records the terminal answer acknowledges every send its \
                     flush made durable"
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
        let breaker = SinkBreaker::new(producer.clone(), sink.clone()).unwrap();
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![1, 2]));
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![1, 2]));
        breaker.consume_in_pipeline(InputId::ONLY, keys(vec![2, 3]));
        finish(&breaker);
        assert_eq!(sink.keys(), [Value::Int(1), Value::Int(2), Value::Int(3)]);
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

    /// Consuming the whole collection releases it of the breaker's input even when the sink still
    /// owes a final send: a merging output holds the region until its finish sends it, and a
    /// streaming one releases it at once. Finishing must preserve that send without evaluating
    /// the producer again.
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
            let breaker = SinkBreaker::main(slot.clone(), sink.clone()).unwrap();
            if stream {
                breaker.send_each_package();
            }
            breaker.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
            assert!(breaker.input_released(InputId::ONLY).is_universal());
            assert_eq!(obsolete(&slot).is_universal(), stream);
            finish(&breaker);
            assert!(obsolete(&slot).is_universal());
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
        let breaker = SinkBreaker::main(slot, sink.clone()).unwrap();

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

        let breaker = SinkBreaker::new(slot.clone(), consumer.sink()).unwrap();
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
        let breaker = SinkBreaker::new(slot.clone(), consumer.sink()).unwrap();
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
        producer.release(&Issued::test(), keys(vec![1]));
        crate::interpreter::sinks::terminal_at_finish(
            &producer,
            &SinkOutput::new(Arc::new(Counting::default())),
            None,
        );
    }
}
