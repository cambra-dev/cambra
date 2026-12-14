//! Transaction checkpoint publication. Only the store changes the visible snapshot.
//! The committer delivers coverage through the store's ordinary pipeline entry.
use super::*;
use crate::interpreter::{
    dispatcher::BreakerHandle,
    durability::{
        committer::CheckpointCommitter,
        records::{Batch, CheckpointFile, CheckpointKey},
    },
    tile_operators::StoreCell,
};
use std::sync::{
    Arc, Mutex, Weak,
    atomic::{AtomicBool, Ordering},
};

pub(super) struct Prefix {
    #[cfg(test)]
    validated: std::time::Instant,
    // An unopened store can checkpoint filtered input without publishing a clock.
    tile: Option<Tile>,
    terminal: Vec<bool>,
    replies: Vec<Predicate>,
}

type Notify = Box<dyn Fn(Result<Option<Projection>, String>) + Send + Sync>;

#[derive(Default)]
struct Delivery {
    listener: Option<Notify>,
    covered: usize,
    source_changed: bool,
    queued: bool,
    retry: bool,
}

struct Inbox {
    // shared-state-ok: the callback counts covered batches. All values stay inside the store.
    delivery: Mutex<Delivery>,
    pending: Arc<AtomicBool>,
    position: Projection,
}

pub(crate) struct Input {
    pub(crate) tiling: Tiling,
    pub(crate) pending: Arc<AtomicBool>,
    inbox: Arc<Inbox>,
}
impl Input {
    pub(crate) fn subscribe(self, listener: Notify) {
        let mut d = self.inbox.delivery.lock().unwrap();
        assert!(!d.queued, "a paused run has consumed every delivery");
        d.listener = Some(listener);
    }
}
impl Inbox {
    fn notify(&self, d: &mut Delivery) {
        if !std::mem::replace(&mut d.queued, true) {
            d.listener.as_ref().expect("delivery follows placement")(Ok(Some(
                self.position.clone(),
            )));
        }
    }
    fn retry(&self) {
        let mut d = self.delivery.lock().unwrap();
        if std::mem::take(&mut d.retry) {
            self.notify(&mut d);
        }
    }
    fn fail(&self, error: impl ToString) {
        let d = self.delivery.lock().unwrap();
        d.listener.as_ref().unwrap()(Err(error.to_string()));
    }
    fn deliver(&self) {
        let mut d = self.delivery.lock().unwrap();
        d.covered += 1;
        self.notify(&mut d);
    }
}

pub(super) struct Group {
    committer: Arc<CheckpointCommitter>,
    start: usize,
    members: Vec<Weak<dyn BreakingProducer>>,
    gates: crate::interpreter::durability::session::Gates,
    inbox: Arc<Inbox>,
    #[cfg(test)]
    serial: AtomicBool,
    #[cfg(test)]
    peak: std::sync::atomic::AtomicUsize,
    #[cfg(test)]
    max_lag: std::sync::atomic::AtomicUsize,
    #[cfg(test)]
    waited: std::sync::atomic::AtomicUsize,
}

impl CommitProducer {
    pub(crate) fn checkpoint_failure(&self) -> Option<String> {
        self.checkpoint
            .get()?
            .committer
            .failure()
            .map(|reason| reason.to_string())
    }
    pub(crate) fn checkpoint_input(&self) -> Option<Input> {
        let group = self.checkpoint.get()?;
        if self.state.lock().unwrap().breaker.terminal() {
            return None;
        }
        Some(Input {
            tiling: self.input_tiling(InputId::ONLY),
            pending: group.inbox.pending.clone(),
            inbox: group.inbox.clone(),
        })
    }
}
/// The checkpoint planner supplies disjoint groups in entity order.
/// Keep weak references so the store cannot own its own feedback graph.
pub(crate) fn install(
    committer: Arc<CheckpointCommitter>,
    groups: &[(StoreCell, Vec<BreakerHandle>)],
) {
    let mut start = 0;
    for (store, members) in groups {
        let reader = store.read();
        let tx = reader
            .as_transaction_store()
            .expect("a transaction group has one commit store");
        let inbox = Arc::new(Inbox {
            delivery: Mutex::default(),
            pending: Default::default(),
            position: Projection::admitting(Predicate::point(Value::UInt(uint_of_row(
                tx.writer_placements.len(),
            )))),
        });

        let gates = members
            .iter()
            .map(|m| &**m)
            .chain(std::iter::once(tx as &dyn BreakingProducer))
            .map(|p| {
                let mut inputs = Vec::new();
                p.visit_input_producers(&mut |role, input| {
                    let gate = input.base().release_gate.get();
                    if role == "source"
                        && let Some(gate) = gate
                    {
                        let weak = Arc::downgrade(&inbox);
                        assert!(
                            gate.notify
                                .set(Box::new(move || {
                                    if let Some(inbox) = weak.upgrade() {
                                        let mut d = inbox.delivery.lock().unwrap();
                                        d.source_changed = true;
                                        inbox.notify(&mut d);
                                    }
                                }))
                                .is_ok(),
                            "one store receives each driver's source progress"
                        );
                    }
                    inputs.push(gate.cloned())
                });
                inputs
            })
            .collect();
        let group = Group {
            gates,
            committer: committer.clone(),
            start,
            members: members.iter().map(Arc::downgrade).collect(),
            inbox,
            #[cfg(test)]
            serial: AtomicBool::new(false),
            #[cfg(test)]
            peak: Default::default(),
            #[cfg(test)]
            max_lag: Default::default(),
            #[cfg(test)]
            waited: Default::default(),
        };
        assert!(
            tx.checkpoint.set(group).is_ok(),
            "one checkpoint subscription per store"
        );
        start += members.len() + 1;
    }
}

impl Group {
    pub(super) fn consume(&self, tx: &CommitProducer, guard: &TileGuard) {
        let index = Value::UInt(uint_of_row(tx.writer_placements.len()));
        let progress = matches!(
            guard,
            TileGuard::Function(FunctionGuard::Domain(keys)) if *keys == Predicate::point(index)
        );
        if progress {
            let (n, source_changed) = {
                let mut d = self.inbox.delivery.lock().unwrap();
                d.queued = false;
                (
                    std::mem::take(&mut d.covered),
                    std::mem::take(&mut d.source_changed),
                )
            };
            if source_changed {
                let mut state = tx.state.lock().unwrap();
                // A terminal checkpoint already covers source progress.
                if !state.writer_terminal.iter().all(|done| *done) {
                    state.dirty = true;
                    #[cfg(test)]
                    state
                        .dirty_since
                        .get_or_insert_with(std::time::Instant::now);
                }
            }
            if n > 0 {
                // Both readers of the driver's attempt must retire the old row
                // before publication can send the next item through the driver.
                let apply = |producer: &dyn BreakingProducer| {
                    producer.visit_input_producers(&mut |_, input| {
                        crate::interpreter::durability::session::advance(input)
                    });
                };
                if self.gates.iter().flatten().any(Option::is_some) {
                    apply(tx);
                    for member in self.members.iter().rev() {
                        apply(
                            &*member
                                .upgrade()
                                .expect("a bound transaction owns its planned readers"),
                        );
                    }
                }
                let mut state = tx.state.lock().unwrap();
                // Every subscription names one checkpoint. A stale decision takes
                // no clock tick but still occupies its own slot in this FIFO.
                #[cfg(test)]
                let oldest = state
                    .unpublished
                    .front()
                    .expect("a delivery has a pending prefix")
                    .validated;
                let prefix = state
                    .unpublished
                    .drain(..n)
                    .next_back()
                    .expect("a delivery covers a submitted checkpoint");
                if let Some(tile) = prefix.tile {
                    let Tile::Store { attempts, .. } = &tile else {
                        unreachable!()
                    };
                    for attempt in attempts.iter().flatten() {
                        assert!(
                            attempt.committed
                                || store_frontier(&tile).is_some_and(|t| t > attempt.snapshot),
                            "a durable rejection names a newer visible snapshot for retry"
                        );
                    }
                    state.published_terminal = prefix.terminal;
                    state.breaker.publish(tile);
                    for (tap, complete) in tx.taps.iter().zip(prefix.replies) {
                        tap.progress.expose(complete);
                    }
                }
                #[cfg(test)]
                self.max_lag
                    .fetch_max(oldest.elapsed().as_micros() as usize, Ordering::Relaxed);
                if state.breaker.terminal() {
                    assert!(
                        state.unpublished.is_empty() && !state.dirty,
                        "terminal coverage closes the last outstanding checkpoint"
                    );
                    self.inbox
                        .delivery
                        .lock()
                        .unwrap()
                        .listener
                        .as_ref()
                        .unwrap()(Ok(None));
                }
            }
        } else if tx.validate_ready(guard) {
            let mut state = tx.state.lock().unwrap();
            state.dirty = true;
            #[cfg(test)]
            state
                .dirty_since
                .get_or_insert_with(std::time::Instant::now);
        }
        let state = tx.state.lock().unwrap();
        // One outstanding attempt per writer. Additional absence-only progress
        // folds into the next capture when all these slots are occupied.
        let dirty = state.dirty;
        let pending = state.unpublished.len();
        drop(state);
        if pending >= tx.writer_placements.len().max(1) {
            return;
        }
        if dirty {
            self.inbox.pending.store(true, Ordering::Release);
            self.capture(tx);
        } else if pending == 0 {
            self.inbox.pending.store(false, Ordering::Release);
        }
    }

    fn capture(&self, tx: &CommitProducer) {
        let handles: Vec<_> = self
            .members
            .iter()
            .map(|h| {
                h.upgrade()
                    .expect("a planned member lives through checkpoint capture")
            })
            .collect();
        let members = handles
            .iter()
            .map(|h| &**h)
            .chain(std::iter::once(tx as &dyn BreakingProducer));
        let Some(reservations) = members
            .map(|b| b.reserve_checkpoint(checkpoint::Reservation::Group))
            .collect::<Option<Vec<_>>>()
        else {
            // Reserve all or copy nothing. A delayed pass retries only busy groups.
            let inbox = self.inbox.clone();
            let mut d = inbox.delivery.lock().unwrap();
            if !d.retry {
                d.retry = true;
                drop(d);
                self.committer.retry_input(
                    CheckpointFile::Group(self.start),
                    Box::new(move |result| match result {
                        Ok(()) => inbox.retry(),
                        Err(error) => inbox.fail(error),
                    }),
                );
            }
            return;
        };
        let copies: Vec<_> = reservations.iter().map(|detach| detach()).collect();
        drop(reservations);
        {
            let mut state = tx.state.lock().unwrap();
            let (tile, replies) = if state.engine.is_some() {
                let tile = tx.render_store(&mut state);
                let Tile::Store { closures, .. } = &tile else {
                    unreachable!()
                };
                let end = closures.at(0);
                let replies = tx
                    .taps
                    .iter()
                    .map(|tap| {
                        if end.terminal || end.closed_keys.contains(&tap.key) {
                            Predicate::True
                        } else {
                            tap.progress.staged()
                        }
                    })
                    .collect();
                (Some(tile), replies)
            } else {
                assert!(
                    state.attempts.iter().all(Option::is_none),
                    "an unopened store cannot checkpoint a transaction outcome"
                );
                (None, Vec::new())
            };
            state.dirty = false;

            #[cfg(test)]
            self.peak
                .fetch_max(state.unpublished.len() + 1, Ordering::Relaxed);
            let terminal = state.writer_terminal.clone();
            #[cfg(test)]
            let validated = state
                .dirty_since
                .take()
                .expect("the first pending validation starts the lag measurement");
            state.unpublished.push_back(Prefix {
                #[cfg(test)]
                validated,
                terminal,
                tile,
                replies,
            });
        }
        self.inbox.delivery.lock().unwrap().retry = false;
        let mut batch = Batch::default();
        let mut edges = Vec::new();
        for (i, copy) in copies.into_iter().enumerate() {
            let (state, releases) = copy();
            if self.gates[i].iter().any(Option::is_some) {
                edges.extend(crate::interpreter::durability::session::edges(
                    &self.gates[i],
                    &releases,
                ));
            }
            batch
                .writes
                .push((CheckpointKey::State(self.start + i), Some(state)));
            batch
                .writes
                .push((CheckpointKey::Released(self.start + i), Some(releases)));
        }
        let written = match self.committer.write_for(
            CheckpointFile::Group(self.start),
            batch,
            Some(self.start),
            edges,
        ) {
            Ok(w) => w,
            Err(error) => return self.inbox.fail(error),
        };
        #[cfg(test)]
        if self.serial.load(Ordering::Relaxed) {
            let start = std::time::Instant::now();
            let result = self.committer.wait_durable(&written);
            self.waited
                .fetch_add(start.elapsed().as_micros() as usize, Ordering::Relaxed);
            if let Err(error) = result {
                return self.inbox.fail(error);
            }
        }
        let inbox = self.inbox.clone();
        self.committer.subscribe(
            written,
            Box::new(move |result| match result {
                Ok(()) => inbox.deliver(),
                Err(error) => inbox.fail(error),
            }),
        );
    }
}
#[cfg(test)]
impl CommitProducer {
    pub(crate) fn measure_ahead(&self, writers: usize, serial: bool) {
        assert_eq!(self.writer_reads.len(), writers);
        self.checkpoint
            .get()
            .unwrap()
            .serial
            .store(serial, Ordering::Relaxed);
    }
    pub(crate) fn ahead_stats(&self) -> (usize, u64, usize, usize, usize) {
        let s = self.state.lock().unwrap();
        assert_eq!(
            s.unpublished.len(),
            0,
            "terminal publication covers every outstanding decision"
        );
        (
            self.checkpoint.get().unwrap().peak.load(Ordering::Relaxed),
            s.consumed.iter().sum(),
            s.engine.as_ref().unwrap().held_values(),
            self.checkpoint
                .get()
                .unwrap()
                .max_lag
                .load(Ordering::Relaxed),
            self.checkpoint
                .get()
                .unwrap()
                .waited
                .load(Ordering::Relaxed),
        )
    }
}
#[cfg(test)]
impl CommitProducer {
    pub(crate) fn attempt_counts(&self) -> (usize, usize) {
        let s = self.state.lock().unwrap();
        let n = if let Some(Tile::Store { attempts, .. }) = &s.breaker.snapshot {
            attempts.iter().flatten().count()
        } else {
            0
        };
        (s.attempts.iter().flatten().count(), n)
    }
}
