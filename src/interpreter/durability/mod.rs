//! Checkpoints written to a [`CheckpointStore`], and the release gate that holds a data holder's
//! release until a checkpoint covering it is durable (`docs/durability.md`, "Checkpoints").
//!
//! A run is durable when it starts through [`Durability::start`] and its observer calls
//! [`Durability::step`] after each top-level step and at each drained boundary
//! (`RunObserver::stepped`). The start restores the graph from the store's records and installs a
//! [`ReleaseGate`] on each data holder ([`visit_holders`]). A data holder is a breaker, a producer
//! with no inputs, or a producer that releases a data source itself. A release passes every other
//! producer at once. A held region reads as released, so only a holder's reclaim, and the release
//! upstream it makes then, wait for a gate. No consume waits on those: the one producer whose
//! progress waits on a reclaim, a transaction drive, has no gate. The drive waits on its readers'
//! releases, which reach it through the writer and the body; a gate passes a release on only at a
//! step, outside any consume, so none of those releases may pass a gated holder. The writer
//! acknowledges, so the holders only it reaches have no gate. Nothing checks that the body holds
//! no gated holder on a reader's path to the drive: a commit store has the drive beneath it
//! through the writer, so a check of what lies beneath a gated holder does not tell that path
//! apart.
//!
//! A step advances the step epoch and writes, as one batch, a checkpoint of each breaker whose
//! issued releases or state changed and of each root whose release changed. The store makes the
//! batch durable whole. Then the step passes on to each holder what it was issued in the epochs a
//! durable batch covers. So no holder reclaims a region that a breaker's or a root's release
//! reached before a durable batch holds that breaker's or root's record.
//!
//! A step compares each breaker's encoded state with its latest record, so it encodes every
//! breaker at every step. A breaker's state can change with no release: a transaction writer
//! numbers its proposals as it decides them, and a stale proposal releases nothing. The commit
//! store's state counts the proposals of each writer it has attempted. A writer record older than
//! the store's would number a recovered proposal below that count, and the store would skip the
//! proposal as attempted.
//!
//! A gate tags each release with the epoch it was issued in. A release issued during the walk
//! belongs to the next epoch: it comes from a breaker the walk may already have copied, and the
//! breaker's record of it is in the next batch.
//!
//! A held region reads as released to the holder's consumer and to the dispatcher: the holder's
//! `obsolete_guard` answers the gate's issued guard, and a pull of the holder answers nothing in
//! it. The holder reclaims the region, and passes its own release upstream, only once the gate
//! passes it on ([`TileProducer::release_past_gate`](crate::interpreter::tile_operators::TileProducer::release_past_gate)).
//!
//! Recovery releases a holder only through the replayed releases of breakers and roots, which reach
//! it through non-breakers that have read nothing. A non-breaker can also release a region from
//! state it built on a pull, which recovery does not rebuild: the rows its input deleted
//! (`DroppedRows`), a field of a pair a `Zip` emitted, or a `Converse` group by value. No record
//! holds such a release. In every case of the recovery test, a breaker's or a root's release covers
//! it, and the test checks that each recovered holder has released what its gate had passed on.
//! Conjecture: a consumer releases ranges of keys, which cover the rows a non-breaker released on
//! its own. A holder a run creates after its start, as a nested loop at several workers subscribes
//! readers, is gated when a step first reaches it.
//!
//! A holder that only the releases of acknowledging breakers reach has no gate
//! ([`BreakingProducer::releases_acknowledge`]). Such a breaker's inputs need the release within
//! the step that issues it, and a gate passes a release on at a later step. A durable run gates
//! each transaction store's publication instead ([`PublicationGate`]). The store publishes a
//! commit, and acknowledges it to its writer, only once a durable batch covers the step that made
//! it. `docs/durability.md` has the commit operator acknowledge a commit once the decision's entry
//! in the observation log is durable. No observation log exists yet, and the batch that holds the
//! store's record of the commit takes the entry's place. The store's record holds each commit it
//! has not acknowledged, so a recovered store acknowledges a commit whose acknowledgement a crash
//! cut off. The drive's finish does not wait for the body's release of the attempt's row. The run
//! learns of a publication by polling the stores between claims, as it polls live sources
//! (`Execution::publish_durable_commits`).
//!
//! A transaction drive is a holder with no gate
//! ([`TileProducer::releases_wait_for_checkpoints`]). Reclaiming a row releases nothing upstream:
//! the drive releases its source at an item's acknowledgement, which a step's batch records. A
//! durable prefix can hold a reader's record that needs a row the drive has reclaimed, where the
//! reader's release landed after the walk copied the reader. A recovered drive emits an attempt
//! again for every item it has not finished, so the reader reads the row again. A gate there would
//! delay the drive's next item by a step; with several workers the coordinator steps rarely, and
//! the drive stalls.
//!
//! A checkpoint record holds, per breaker, the state [`BreakingProducer::checkpoint`] encodes and
//! the guard the breaker issued to each input it visits, and, per root, the guard its sink released
//! and whether the run handed the output its terminal answer. Nothing else crosses. The first run's
//! plan rebuilds the dispatcher and every queue. The releases the start issues rebuild every other
//! producer's `obsolete_guard`, every fan-out's slot guards and the releases each source records
//! per reader.
//!
//! A breaker recovered from an older checkpoint may have emitted output after it that its readers
//! took and released. Recovery replays those releases. A breaker whose output is a function of its
//! state and its replayed input renders that output again unchanged. A transaction drive's is not:
//! the row it emits for an attempt carries the store's frontier at the emit. The drive does not get
//! back the rows or the `latest_emit` it had after its checkpoint. It learns from the replayed
//! releases which attempts its readers released
//! ([`TileProducer::reader_released`](crate::interpreter::tile_operators::TileProducer::reader_released))
//! and emits its next attempt past them.
//!
//! A loop's or a transaction's open request is run state and is not written. A recovered run
//! rebuilds it from the breakers. The store's pipeline queues the positions of its input the store
//! has not released, as after a pause (`src/interpreter/design-dispatcher.md`, "Pause and
//! reload"), and a loop's round first runs the position its drive emitted past the store's decided
//! path ([`TileProducer::emitted_undecided`](crate::interpreter::tile_operators::TileProducer::emitted_undecided)).
//!
//! A loop's store is gated like any breaker whose releases do not acknowledge. Its release of its
//! body stops at the first gated holder beneath it, the drive's where the body holds none, so the
//! drive reclaims an emitted row, and releases its source, only once a durable checkpoint of the
//! store holds the decision that row fed. The recovery test crashes loops, nested loops and
//! transactions over a lagging store, and with each prefix of the batches not yet durable kept
//! (`program_run_tests::a_run_recovered_from_a_checkpoint_answers_as_one_run`).
//!
//! With several workers a step copies the breakers one after another while workers consume, so
//! the copies in a batch are taken at different times. The walk copies a breaker's gates and
//! state under the breaker's lock, so no consume of that breaker runs between them. It copies the
//! breakers a store reads under the store's lock ([`walk`]), so no commit runs between the copies
//! of a transaction's store, writer and drive. That holds where the walk first reaches the writer
//! and the drive through the store, which nothing checks. The recovery test runs at one and at
//! four workers.
//!
//! Gaps:
//!
//! - A breaker's key is its position in [`walk`], checked by its kind, tiling and input roles.
//!   That holds only between two compilations of one text in one version.
//! - `FanOutShared::released_position`, which a reload's handover reads, is not rebuilt.
//! - A holder created after the run starts has no gate until a step reaches it, so a release in
//!   between reclaims before a durable batch covers the breaker that issued it. A transaction store
//!   created after the start publishes ungated until a step gates it the same way.
//! - A source's credit does not count the releases its gate holds, so a store that makes batches
//!   durable slowly grows what each holder keeps instead of slowing the source.
//! - No record holds a release that a non-breaker decides from state it built on a pull. Where no
//!   breaker's or root's release covers it, a recovered holder keeps the region until a later
//!   release does.
//! - A run with no live source takes no step: `drive` calls no `RunObserver::stepped`, so it writes
//!   no batch and its gates pass nothing on until the run ends. A transaction store in such a run
//!   publishes none of its commits, and the run panics once its writers wait for that.
//! - An output can depend on a reading the run cannot repeat: a clock's, or the reply to a call
//!   outside the program. No observation log records such a reading, and nothing holds the output
//!   until one does.
//! - A constructor's tag encodes its declaration as this process's `DeclId`, so a record decodes
//!   only in the process that wrote it.

// Only tests start a durable run: the one store is `MemoryStore`, and no store on disk exists yet.
#![cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "only tests start a durable run until a store on disk exists"
    )
)]

mod gate;
mod publication;
mod store;

use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, PoisonError};

use serde::{Deserialize, Serialize};

pub(crate) use gate::ReleaseGate;
pub(crate) use publication::PublicationGate;
#[cfg(test)]
pub(crate) use store::MemoryStore;
pub(crate) use store::{CheckpointKey, CheckpointStore, Fence, StoreError, Ticket};

use crate::interpreter::TileGuard;
use crate::interpreter::sinks::ProducerSlot;
use crate::interpreter::tile_operators::checkpoint::{decode, encode};
use crate::interpreter::tile_operators::{BreakingProducer, TileProducer};

/// What tells a breaker from another at the same position of [`walk`]: its name without the
/// runtime counter that two compilations of one text number differently (`Memo#12` is `Memo`),
/// its tiling, and the role of each input it visits.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
struct Identity {
    kind: String,
    tiling: String,
    roles: Vec<String>,
}

fn identity_of(producer: &dyn BreakingProducer) -> Identity {
    let name = producer.name();
    let mut roles = Vec::new();
    producer.visit_input_producers(&mut |role, _| roles.push(role.to_owned()));
    Identity {
        kind: name.split('#').next().unwrap_or(&name).to_owned(),
        tiling: producer.tiling().to_string(),
        roles,
    }
}

/// A breaker's checkpoint record.
#[derive(Serialize, Deserialize)]
struct BreakerRecord {
    identity: Identity,
    /// What [`BreakingProducer::checkpoint`] encoded.
    state: Vec<u8>,
    /// The guard the breaker issued to each input it visits, in visit order: a store's seeds as
    /// well as its body.
    taken: Vec<TileGuard>,
}

/// What a breaker's latest record holds, which a step compares the breaker with.
struct Written {
    /// [`BreakerRecord::taken`].
    taken: Vec<TileGuard>,
    /// [`BreakerRecord::state`].
    state: Vec<u8>,
}

/// A root's checkpoint record.
#[derive(Serialize, Deserialize, PartialEq)]
struct RootRecord {
    /// The guard the root's sink released.
    released: TileGuard,
    /// Whether a run handed the root's `main` output its terminal answer.
    handed_terminal: bool,
}

/// A durable run's link to its [`CheckpointStore`]: the fence its writes carry, and what each
/// breaker's and each root's latest written record holds.
pub(crate) struct Durability {
    store: Arc<dyn CheckpointStore>,
    fence: Fence,
    identities: Vec<Identity>,
    /// Per breaker, what its latest record holds: the record the run started from, or, for a
    /// breaker with no record, what it had issued and its state at the start.
    written: Vec<Written>,
    /// Per root, its latest written record.
    roots_written: Vec<Option<RootRecord>>,
    /// Per root, whether the run handed its output the terminal answer, where the root is a
    /// `main` output's (`Targets::main_handed_terminal`).
    handed: Vec<Option<Arc<AtomicBool>>>,
    /// The publication gate of each transaction store beneath the roots
    /// ([`BreakingProducer::gate_publication`]), which each step advances to what the durable
    /// batches cover.
    publications: Vec<Arc<PublicationGate>>,
    /// The step a release issued now belongs to. Every gate tags each release it holds with it
    /// ([`ReleaseGate`]), and [`step`](Self::step) advances it before copying the breakers.
    epoch: Arc<AtomicU64>,
    /// Per complete step, in step order, the ticket of the batch that covers its releases and the
    /// step. A step that writes no batch is covered by the latest batch, so a ticket can repeat.
    covers: VecDeque<(Ticket, u64)>,
    /// The ticket of the latest written batch, `None` before one.
    latest: Option<Ticket>,
    /// The last step whose releases a durable batch covers, `None` before one.
    durable_epoch: Option<u64>,
    /// Every gate the run installed, in the order it installed them.
    #[cfg(test)]
    installed: Vec<std::sync::Weak<ReleaseGate>>,
}

impl Durability {
    /// Open `store` for `program`, a digest of the program's text, and install its records into
    /// the graph beneath `roots`, compiled from that text and not yet run. Then gate every data
    /// holder a release can reach ([`visit_holders`]).
    ///
    /// The first pass installs every recorded breaker's state. The second releases each input of
    /// a recorded breaker at the guard the breaker had issued to it, and the third releases each
    /// root at the guard its sink had released. A release reaches each breaker after its state
    /// does and reclaims from it as during the run. The one release in the first pass is a
    /// store's: its restore publishes through its cyclic fan-out, which releases into the store
    /// once the store is no longer borrowed, after the store and the breakers in its cycle hold
    /// their state. A breaker with no record keeps the state it was compiled with and releases
    /// nothing.
    ///
    /// # Panics
    ///
    /// Where the graph's breakers, in walk order, are not the records'.
    pub(crate) fn start(
        store: Arc<dyn CheckpointStore>,
        program: u64,
        roots: &[ProducerSlot],
        handed: Vec<Option<Arc<AtomicBool>>>,
    ) -> Result<Self, StoreError> {
        assert_eq!(roots.len(), handed.len(), "one handed flag slot per root");
        let (fence, mut records) = store.open(program)?;
        let mut identities = Vec::new();
        assert!(
            walk_roots(roots, &mut |breaker| identities.push(identity_of(breaker))),
            "a graph that has not run borrows no store"
        );
        let breakers: Vec<Option<BreakerRecord>> = identities
            .iter()
            .enumerate()
            .map(|(at, identity)| {
                let record: BreakerRecord = decode(
                    "a breaker record",
                    &records.remove(&CheckpointKey::Breaker(at))?,
                );
                assert_eq!(
                    record.identity, *identity,
                    "a graph compiled again from one text has the record's breaker at {at}"
                );
                Some(record)
            })
            .collect();
        let roots_written: Vec<Option<RootRecord>> = (0..roots.len())
            .map(|at| {
                records
                    .remove(&CheckpointKey::Root(at))
                    .map(|bytes| decode("a root record", &bytes))
            })
            .collect();
        assert!(
            records.is_empty(),
            "every record is of a breaker or a root of the graph: {:?}",
            records.keys().collect::<Vec<_>>()
        );
        let mut at = 0;
        walk_roots(roots, &mut |breaker| {
            if let Some(record) = &breakers[at] {
                breaker.restore(&record.state);
            }
            at += 1;
        });
        let mut at = 0;
        walk_roots(roots, &mut |breaker| {
            if let Some(record) = &breakers[at] {
                let name = breaker.name();
                let mut taken = record.taken.iter();
                breaker.visit_input_producers_mut(&mut |role, input| {
                    let guard = taken
                        .next()
                        .unwrap_or_else(|| panic!("{name} visits its input `{role}` as recorded"));
                    if !guard.is_empty() {
                        input.release(guard.clone());
                    }
                });
                assert!(
                    taken.next().is_none(),
                    "{name} visits as many inputs as recorded"
                );
            }
            at += 1;
        });
        walk_roots(roots, &mut |breaker| breaker.recovered());
        for ((root, record), handed) in roots.iter().zip(&roots_written).zip(&handed) {
            let Some(record) = record else {
                continue;
            };
            if let Some(handed) = handed {
                handed.store(record.handed_terminal, Ordering::SeqCst);
            }
            if !record.released.is_empty() {
                root_producer(root, &mut |producer| {
                    producer.release(record.released.clone())
                });
            }
        }
        let mut written = Vec::new();
        walk_roots(roots, &mut |breaker| {
            written.push(match breakers[written.len()].as_ref() {
                Some(record) => Written {
                    taken: record.taken.clone(),
                    state: record.state.clone(),
                },
                None => Written {
                    taken: inputs_of(breaker),
                    state: breaker.checkpoint(),
                },
            });
        });
        let epoch = Arc::new(AtomicU64::new(0));
        let mut publications = Vec::new();
        walk_roots(roots, &mut |breaker| {
            publications.extend(breaker.gate_publication(&epoch));
        });
        let mut installed = Vec::new();
        assert!(
            visit_holders(roots, &mut |holder| installed.push(gate(holder, &epoch))),
            "a graph that has not run borrows no store"
        );
        Ok(Self {
            store,
            fence,
            identities,
            written,
            roots_written,
            handed,
            publications,
            epoch,
            covers: VecDeque::new(),
            latest: None,
            durable_epoch: None,
            #[cfg(test)]
            installed: installed.iter().map(Arc::downgrade).collect(),
        })
    }

    /// How many gates the run installed hold a release they have not passed on, counting the
    /// gates of holders no visit reaches any more.
    #[cfg(test)]
    pub(crate) fn holding(&self) -> usize {
        self.installed
            .iter()
            .filter_map(std::sync::Weak::upgrade)
            .filter(|gate| gate.holds())
            .count()
    }

    /// The gates the run has installed, in the order it installed them. At its start that is the
    /// order [`visit_holders`] visits the holders, which two compilations of one text share.
    #[cfg(test)]
    pub(crate) fn gates(&self) -> Vec<Arc<ReleaseGate>> {
        self.installed
            .iter()
            .map(|gate| gate.upgrade().expect("a holder outlives the start"))
            .collect()
    }

    /// Write a checkpoint of each breaker whose issued releases or state differ from its latest
    /// record, and of each root whose record would, all of them as one batch. Then gate each data
    /// holder the run created since its start, and pass on to each data holder what the durable
    /// batches cover ([`ReleaseGate::durable`]).
    ///
    /// A release issued before the step advances the epoch is covered by the step's batch: a
    /// breaker or a root that issued it changed its issued releases, so the step copies it after
    /// the release. A release issued after the epoch advances belongs to the next step.
    ///
    /// Writes nothing where a store is borrowed and the walk reached only part of the graph, since
    /// a breaker's key is its position in the walk. With one worker no step ends
    /// with a store borrowed; with several, a worker can be inside one.
    ///
    /// # Panics
    ///
    /// Where the store refuses the batch: a later open has fenced this run out.
    pub(crate) fn step(&mut self, roots: &[ProducerSlot]) {
        let sealed = self.epoch.fetch_add(1, Ordering::SeqCst);
        let mut copies = Vec::new();
        let mut at = 0;
        let mut gated = Vec::new();
        let complete = walk_roots(roots, &mut |breaker| {
            // A transaction store the run created after its start is gated here, as a data holder
            // is in `forward`.
            gated.extend(breaker.gate_publication(&self.epoch));
            // The releases before the state: a breaker releases a region only once its state
            // holds what it needs of it, so a state copied after the releases covers them.
            let taken = inputs_of(breaker);
            let state = breaker.checkpoint();
            let written = &self.written[at];
            if written.taken != taken || written.state != state {
                copies.push((at, taken, state));
            }
            at += 1;
        });
        debug_assert!(
            !complete || at == self.identities.len(),
            "a complete walk reaches every breaker"
        );
        self.publications.extend(gated);
        if complete {
            // One batch holds the step's records, so a crash keeps all of them or none. A
            // transaction's commit and its acknowledgement fall in different batches: the store
            // acknowledges a commit once it publishes it, and its record holds the commits it has
            // not acknowledged (`PublicationGate`).
            let mut batch = Vec::new();
            for (at, taken, state) in copies {
                let record = BreakerRecord {
                    identity: self.identities[at].clone(),
                    state,
                    taken,
                };
                batch.push((
                    CheckpointKey::Breaker(at),
                    encode("a breaker record", &record),
                ));
                self.written[at] = Written {
                    taken: record.taken,
                    state: record.state,
                };
            }
            for (at, root) in roots.iter().enumerate() {
                let mut released = None;
                root_producer(root, &mut |producer| {
                    released = Some(producer.obsolete_guard())
                });
                let record = RootRecord {
                    released: released.expect("a root holds the producer its run pulls"),
                    handed_terminal: self.handed[at]
                        .as_ref()
                        .is_some_and(|handed| handed.load(Ordering::SeqCst)),
                };
                if self.roots_written[at].as_ref() == Some(&record)
                    || (self.roots_written[at].is_none()
                        && record.released.is_empty()
                        && !record.handed_terminal)
                {
                    continue;
                }
                batch.push((CheckpointKey::Root(at), encode("a root record", &record)));
                self.roots_written[at] = Some(record);
            }
            if batch.is_empty() {
                // No breaker or root issued a release since the latest batch, so the latest
                // batch covers this step's releases too.
                match self.latest {
                    Some(latest) => self.covers.push_back((latest, sealed)),
                    None => self.durable_epoch = Some(sealed),
                }
            } else {
                let ticket = self
                    .store
                    .write(self.fence, batch)
                    .unwrap_or_else(|refused| {
                        panic!("the store refuses the step's batch: {refused:?}")
                    });
                self.latest = Some(ticket);
                self.covers.push_back((ticket, sealed));
            }
        }
        self.forward(roots);
    }

    /// Gate each data holder the run created since its start, as a nested loop at several workers
    /// subscribes readers. Pass on to each other data holder what the steps a durable batch
    /// covers have issued to it.
    fn forward(&mut self, roots: &[ProducerSlot]) {
        if let Some(durable) = self.store.durable_through() {
            while let Some(&(ticket, sealed)) = self.covers.front()
                && ticket <= durable
            {
                self.durable_epoch = Some(sealed);
                self.covers.pop_front();
            }
        }
        let durable = self.durable_epoch;
        if let Some(durable) = durable {
            for publication in &self.publications {
                publication.durable(durable);
            }
        }
        let epoch = &self.epoch;
        #[cfg(test)]
        let installed = &mut self.installed;
        visit_holders(roots, &mut |holder| {
            if holder.base().release_gate.is_none() {
                let _gate = gate(holder, epoch);
                #[cfg(test)]
                installed.push(Arc::downgrade(&_gate));
            } else if let Some(durable) = durable {
                forward(holder, durable);
            }
        });
    }
}

/// Install a gate on `holder` that has released what it has, whose releases belong to the step
/// `epoch` holds, and answer it.
///
/// # Panics
///
/// Where `holder` has a gate already: [`visit_holders`] visits a holder once.
fn gate(holder: &mut dyn TileProducer, epoch: &Arc<AtomicU64>) -> Arc<ReleaseGate> {
    assert!(
        holder.base().release_gate.is_none(),
        "{} is gated once",
        holder.name()
    );
    let taken = holder.obsolete_guard();
    let tiling = holder.tiling().clone();
    let gate = Arc::new(ReleaseGate::new(tiling, taken, epoch.clone()));
    holder.base_mut().release_gate = Some(gate.clone());
    gate
}

/// The guard each input `breaker` visits has released, in visit order.
fn inputs_of(breaker: &dyn BreakingProducer) -> Vec<TileGuard> {
    let mut released = Vec::new();
    breaker.visit_input_producers(&mut |_, input| released.push(input.obsolete_guard()));
    released
}

/// Pass on to `producer` what its gate holds of the steps through `durable`.
fn forward(producer: &dyn TileProducer, durable: u64) {
    let released = producer
        .base()
        .release_gate
        .as_ref()
        .and_then(|gate| gate.durable(durable));
    if let Some(released) = released {
        producer.release_past_gate(released);
    }
}

/// Call `visit` with the producer `root` holds.
fn root_producer(root: &ProducerSlot, visit: &mut dyn FnMut(&mut dyn TileProducer)) {
    let mut slot = root.write().unwrap_or_else(PoisonError::into_inner);
    visit(
        &mut **slot
            .as_mut()
            .expect("a root holds the producer its run pulls"),
    );
}

/// Call `visit` on every breaker beneath `producer` once, depth first, a producer before its
/// inputs and inputs in visit order. Two compilations of one text give the same order, which is
/// the only identity a breaker has here. Answers `false` where a store it reaches is borrowed,
/// having visited only part of the graph.
///
/// A shared breaker is visited through its first reader, and a store through its first store
/// read. A recurrence slot ends the walk, since it reads the store the walk came from.
fn walk(
    producer: &mut dyn TileProducer,
    seen: &mut Vec<usize>,
    visit: &mut dyn FnMut(&mut dyn BreakingProducer),
) -> bool {
    if producer.recurrence_of().is_some() {
        return true;
    }
    if let Some(read) = producer.store_read() {
        let address = Arc::as_ptr(&read.store).cast::<()>() as usize;
        if seen.contains(&address) {
            return true;
        }
        seen.push(address);
        let Ok(mut store) = read.store.try_write() else {
            return false;
        };
        return walk(&mut *store, seen, visit);
    }
    let address = address_of(producer);
    if seen.contains(&address) {
        return true;
    }
    seen.push(address);
    if let Some(breaker) = producer.as_breaking_mut() {
        visit(breaker);
    }
    let mut complete = true;
    producer.visit_input_producers_mut(&mut |_, input| {
        complete = complete && walk(input, seen, visit);
    });
    complete
}

/// Call `visit` once on the first data holder on each path that a release from a root, or from a
/// breaker whose releases do not acknowledge ([`BreakingProducer::releases_acknowledge`]), takes,
/// where the holder's readers' releases wait for checkpoints
/// ([`TileProducer::releases_wait_for_checkpoints`]). A holder further along a path is reached
/// only by what the first one releases once its gate passes a release on, so it needs no gate of
/// its own for that path. Answers `false` where a store it reaches is borrowed, having visited
/// only part of them.
///
/// A data holder is a breaker, a producer with no inputs (a source, a constant or a range), or a
/// producer that releases a data source itself ([`TileProducer::releases_a_source`]). A release
/// passes every other producer at once ([`holders_beneath`]). A holder that only the releases of
/// acknowledging breakers reach is not visited, since those breakers' inputs need the release
/// within the step that issues it.
fn visit_holders(roots: &[ProducerSlot], visit: &mut dyn FnMut(&mut dyn TileProducer)) -> bool {
    let mut seen = Vec::new();
    let mut complete = true;
    for root in roots {
        root_producer(root, &mut |producer| {
            complete &= holders_beneath(producer, &mut seen, visit);
        });
    }
    complete
        && walk_roots(roots, &mut |breaker| {
            if !breaker.releases_acknowledge() {
                breaker.visit_input_producers_mut(&mut |_, input| {
                    complete &= holders_beneath(input, &mut seen, visit);
                });
            }
        })
        && complete
}

/// Call `visit` on each data holder at or beneath `producer` that no earlier call reached
/// (`seen`), through producers that hold nothing. A recurrence slot ends the search, since it
/// reads the store the walk came from; a store read reaches its store. Answers `false` where the
/// store is borrowed.
fn holders_beneath(
    producer: &mut dyn TileProducer,
    seen: &mut Vec<usize>,
    visit: &mut dyn FnMut(&mut dyn TileProducer),
) -> bool {
    if producer.recurrence_of().is_some() {
        return true;
    }
    if let Some(read) = producer.store_read() {
        let address = Arc::as_ptr(&read.store).cast::<()>() as usize;
        if seen.contains(&address) {
            return true;
        }
        let Ok(mut store) = read.store.try_write() else {
            return false;
        };
        seen.push(address);
        if store.releases_wait_for_checkpoints() {
            visit(&mut *store);
        }
        return true;
    }
    // The blocking visitor, which the recursion below uses too: a fan-out slot's immutable one
    // visits nothing while another slot's pull holds the fan-out, and counting with it would take
    // the slot for a producer with no inputs.
    let mut inputs = 0;
    producer.visit_input_producers_mut(&mut |_, _| inputs += 1);
    if inputs == 0 || producer.releases_a_source() || producer.as_breaking_mut().is_some() {
        let address = address_of(producer);
        if !seen.contains(&address) {
            seen.push(address);
            if producer.releases_wait_for_checkpoints() {
                visit(producer);
            }
        }
        return true;
    }
    let mut complete = true;
    producer.visit_input_producers_mut(&mut |_, input| {
        complete = complete && holders_beneath(input, seen, visit);
    });
    complete
}

/// The address that tells `producer` from every other producer while it lives.
fn address_of(producer: &dyn TileProducer) -> usize {
    std::ptr::from_ref::<dyn TileProducer>(producer).cast::<()>() as usize
}

/// [`walk`] beneath every root, in order.
fn walk_roots(roots: &[ProducerSlot], visit: &mut dyn FnMut(&mut dyn BreakingProducer)) -> bool {
    let mut seen = Vec::new();
    roots.iter().all(|root| {
        let mut slot = root.write().unwrap_or_else(PoisonError::into_inner);
        let producer = slot
            .as_mut()
            .expect("a root holds the producer its run pulls");
        walk(&mut **producer, &mut seen, visit)
    })
}

#[cfg(test)]
mod tests {
    use std::sync::{Arc, RwLock};

    use super::{Durability, MemoryStore};
    use crate::interpreter::sinks::ProducerSlot;
    use crate::interpreter::tile_operators::test_helpers::{
        ConsumeInPipeline, TestTileProducer, two_levels_of_ints,
    };
    use crate::interpreter::tile_operators::{InputId, MemoProducer, share_breaker};
    use crate::interpreter::{FunctionGuard, Predicate, TileGuard, Value};

    /// A root reading a memo that has consumed two rows of three ints.
    fn memo_root() -> ProducerSlot {
        let (tile, tiling) = two_levels_of_ints();
        let memo = MemoProducer::over(
            Box::new(TestTileProducer::new(tile, tiling.clone())),
            &tiling,
        );
        let reader = share_breaker(memo);
        let mut handle = None;
        reader.visit_input_producers(&mut |_, breaker| {
            handle = breaker.base().breaker_handle.clone();
        });
        handle
            .and_then(|handle| handle.upgrade())
            .expect("the reader owns its breaker")
            .write()
            .expect("no test panics")
            .consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        Arc::new(RwLock::new(Some(reader)))
    }

    /// What the memo beneath `root`, the data holder its reader reaches, has reclaimed.
    fn memo_reclaimed(root: &ProducerSlot) -> TileGuard {
        let slot = root.read().expect("no test panics");
        let reader = slot.as_ref().expect("the root holds its producer");
        let mut reclaimed = None;
        reader.visit_input_producers(&mut |_, memo| reclaimed = Some(memo.reclaimed_guard()));
        reclaimed.expect("the reader reads the memo")
    }

    fn first_row() -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(0))))
    }

    #[test]
    fn a_pull_answers_nothing_its_gate_holds() {
        let root = memo_root();
        let store = Arc::new(MemoryStore::default());
        let _durability = Durability::start(store, 0, std::slice::from_ref(&root), vec![None])
            .expect("an empty store opens");
        let slot = root.read().expect("no test panics");
        let producer = slot.as_ref().expect("the root holds its producer");
        producer.release(first_row());
        assert_eq!(
            producer.obsolete_guard(),
            first_row(),
            "the consumer reads the row released"
        );
        assert!(
            memo_reclaimed(&root).is_empty(),
            "the memo reclaims nothing before a durable checkpoint"
        );
        let answer = producer.get(producer.tiling().universal_guard());
        let crate::interpreter::Tile::DataFunction { domain, .. } = &answer else {
            panic!("a collection answers a collection: {answer:?}")
        };
        assert_eq!(
            (0..domain.len())
                .map(|at| domain.index_at(at))
                .collect::<Vec<_>>(),
            vec![Value::UInt(1)],
            "the answer holds the second row alone"
        );
    }

    #[test]
    fn a_release_passes_on_once_its_checkpoint_is_durable() {
        let root = memo_root();
        let store = Arc::new(MemoryStore::default());
        let mut durability =
            Durability::start(store.clone(), 0, std::slice::from_ref(&root), vec![None])
                .expect("an empty store opens");
        let release = || {
            root.read()
                .expect("no test panics")
                .as_ref()
                .expect("the root holds its producer")
                .release(first_row());
        };
        release();
        durability.step(std::slice::from_ref(&root));
        assert!(
            memo_reclaimed(&root).is_empty(),
            "the root's record is written and not durable"
        );
        store.flush();
        durability.step(std::slice::from_ref(&root));
        assert_eq!(
            memo_reclaimed(&root),
            first_row(),
            "a durable record passes the release on to the memo"
        );
    }

    #[test]
    #[should_panic(expected = "the store refuses")]
    fn a_run_a_later_open_fenced_out_writes_nothing() {
        let root = memo_root();
        let store = Arc::new(MemoryStore::default());
        let mut durability =
            Durability::start(store.clone(), 0, std::slice::from_ref(&root), vec![None])
                .expect("an empty store opens");
        super::CheckpointStore::open(&*store, 0).expect("the same program opens again");
        root.read()
            .expect("no test panics")
            .as_ref()
            .expect("the root holds its producer")
            .release(first_row());
        durability.step(std::slice::from_ref(&root));
    }
}
