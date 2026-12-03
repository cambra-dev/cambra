//! Checkpoints written to a [`CheckpointStore`], and the release gate that holds a data holder's
//! release until a checkpoint covering it is durable (`docs/durability.md`, "Checkpoints").
//!
//! A store that writes through a thread of its own is a [`WriterThread`] over a [`writer::Log`]:
//! a write queues its batch and returns, and the thread commits the batches queued since its last
//! commit, one commit per fence they were written under. The log on disk is a
//! [`redb_log::RedbLog`], which keeps the latest record of each key in a redb file and makes each
//! commit one durable write transaction.
//!
//! A run is durable when it starts through [`DurableRun::start`] and its observer calls
//! [`DurableRun::step`] after each top-level step and at each drained boundary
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
//! Each breaker and each root writes its own record as an operation on it ends ([`capture`]). The
//! end resolves the operation's token to the LSN of the batch that holds the record. A gate
//! tags each release with the tokens of the operations it rests on, and the step passes on to each
//! holder the releases whose tokens resolve to durable LSNs. So no holder reclaims a region
//! that a breaker's or a root's release reached before a durable batch holds that breaker's or
//! root's record. An end that cannot take its breaker exclusively defers the copy, and the step
//! retries it. A breaker the run drops with a copy deferred is copied as it drops, and a store
//! with tokens waiting on its group ends one last borrow as it drops
//! ([`Capture::end_dropped`]). Recovery restores a dropped breaker from its latest record like any
//! other, so a release it issued passes only once a durable record holds that breaker's copy.
//!
//! A store and the breakers beneath it, down to the next store, are one group, written as one
//! batch. A breaker's state can change with no release: a transaction writer numbers its proposals
//! as it decides them, and a stale proposal releases nothing. The commit store's state counts the
//! proposals of each writer it has attempted. A writer record older than the store's would number a
//! recovered proposal below that count, and the store would skip the proposal as attempted.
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
//! holds such a release, so a recovered holder can keep a region its gate passed on before the
//! crash. `sum([1 for g in groupby(source1(), \x -> x // 2)])`, crashed after its second step
//! over a store that makes each step's batch durable, is such a run: the holder beneath the
//! `Converse` passed on source positions 0 through 2, and the recovered holder has released none
//! of them. Each release of a `Converse` releases every held input row under a group its consumer
//! has released, so the recovered `Converse` releases the region again at its first release after
//! a pull that reads it. Conjecture, from one run outside the test suite: that run answers as one
//! run and releases every source position. For `DroppedRows` and `Zip`, no argument shows that a
//! breaker's or a root's release covers the region. In each of their cases in the recovery test one
//! does, and the test checks that each recovered holder has released what its gate had passed on.
//!
//! The start gates every data holder [`visit_holders`] reaches and every transaction store, and
//! nothing gates one later. A run subscribes each producer while its program compiles, and a
//! durable run refuses a reload, so a durable run creates no producer after its start. The step
//! asserts that every holder and store it reaches has a gate (`assert_gated_at_start`).
//!
//! A holder that only the releases of acknowledging breakers reach has no gate
//! ([`BreakingProducer::releases_acknowledge`]). Such a breaker's inputs need the release within
//! the step that issues it, and a gate passes a release on at a later step. A durable run gates
//! each transaction store's publication instead ([`PublicationGate`]). The store publishes a
//! commit, and acknowledges it to its writer, only once the store's record of the commit is
//! durable. `docs/durability.md` has the commit operator acknowledge a commit once the decision's
//! entry in the observation log is durable. No observation log exists yet, and the batch that holds
//! the store's record of the commit takes the entry's place. The store's record holds each commit
//! it has not acknowledged, so a recovered store acknowledges a commit whose acknowledgement a
//! crash cut off. The drive's finish does not wait for the body's release of the attempt's row. The
//! run learns of a publication by polling the stores between claims, as it polls live sources
//! (`Execution::publish_durable_commits`).
//!
//! A transaction drive is a holder with no gate ([`TileProducer::releases_wait_for_checkpoints`]).
//! Reclaiming a row releases nothing upstream: the drive releases its source at an item's
//! acknowledgement, which the store's group batch records. A durable prefix can hold a reader's
//! record that needs a row the drive has reclaimed, where the reader's release landed after the
//! reader's latest durable copy. A recovered drive emits an attempt again for every item it has not
//! finished, so the reader reads the row again. A gate there would delay the drive's next item by a
//! step; with several workers the coordinator steps rarely, and the drive stalls.
//!
//! A checkpoint record holds, per breaker, the state [`Checkpointed::checkpoint`] encodes and
//! the guard it released to each input it visits, and, per root, the guard its sink released
//! and whether the run handed the output its terminal answer. A sink's breaker releases only the
//! tiles the sink has made durable (`SinkBreaker`, `docs/durability.md`, "Sinks persist their
//! release"), so a sink's record covers no row that is not durable. Nothing else crosses. A breaker
//! whose changes are keyed ([`Checkpointed::take_changes`]) writes a base record and then a
//! chain of delta records (`CheckpointKey::Delta`), each holding the changes since the record
//! before it. Recovery applies the chain to the base ([`Checkpointed::apply_deltas`]). The
//! batch that writes a breaker's base removes the breaker's earlier delta records in the store
//! ([`CheckpointStore`]), so the store holds at most one chain per breaker. Each delta names the
//! generation of its base, and recovery checks that every delta it reads follows the base
//! ([`following`]). The first run's plan rebuilds the dispatcher and every queue. The releases the
//! start issues rebuild every other producer's `obsolete_guard`, every fan-out's slot guards and
//! the releases each source records per reader.
//!
//! The replay rebuilds a reader's position on a fan-out from the slot's whole release, which can
//! name a lower position than the run reached (`FanOutShared::recovered`). Only a reload's handover
//! reads that position, and a durable run never reloads: `dispatcher::run_program_durably` runs one
//! compiled program with no control port, and `cambra --durable` refuses `--control`. A build with
//! debug assertions checks that nothing reads a position the replay rebuilt.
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
//! A reader whose record took less than its holder pushed it takes the rest again, from the
//! holder: the reader's gate kept the holder from reclaiming it. A loop's round or a transaction
//! writer's attempt queues it while the body's drive has not stepped since the restore
//! ([`TileProducer::emitted_before_restore`](crate::interpreter::tile_operators::TileProducer::emitted_before_restore)).
//! For each body pipeline whose input has not released what the pipeline it reads states, the
//! round or attempt queues that region, where that pipeline's breaker holds it
//! (`Body::deliver_again`). A reader whose input has released part of the region reads nothing of
//! that part again. A reader's region waits until every pipeline it reads is quiescent, no other
//! waiting region is for a pipeline upstream of it, and no nested loop upstream of it has work
//! (`Body::ready_redelivered`). A reader that also reads a pipeline the same redelivery feeds would
//! otherwise consume before that pipeline has consumed its region, read part of the region, and
//! leave the position undecided. While a region waits, the body's step and a peer writer's
//! decision wait too, and so does the release of the body's followers unless the region's reader
//! reads one of them.
//!
//! A nested loop's scope queues a row once the drive's source has delivered it, and a push from
//! before the restore reached a process that is gone. When a body is planned, each nested loop is
//! offered the rows that the holders it reads state (`Body::offer_stated_rows`). A nested loop that
//! has decided the round's whole row runs no request for it, and its store's push of the row also
//! reached that process. The redelivery treats such a loop as a holder, and the readers behind it
//! take the row again (`Body::deliver_again`). Only a round meets this case: a transaction
//! writer's body holds no nested loop (`docs/durability.md`, "The implementation").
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
//! (`program_run_tests::a_run_recovered_from_a_checkpoint_answers_as_one_run`). That test runs
//! only programs over a live source, and crashes only where the coordinator steps the run. The
//! command-line test (`tests/it/durable_cli.rs`) aborts a `cambra --durable` process at any abort
//! point ([`abort_point`]), including inside a loop over a literal list, and recovers it in a new
//! process.
//!
//! A copy takes the breaker exclusively, so no operation on it runs between the copy of its
//! releases and of its state. A group's copy runs under the store's borrow and takes each member
//! exclusively, so no commit runs between the copies of a transaction's store, writers and drive.
//! A breaker joins the group of the innermost store that encloses every path [`walk`] reaches it
//! by. A loop's position, which the loop's body and a nested loop's body both read, joins the
//! loop's group. The recovery test runs at one and at four workers.
//!
//! Gaps:
//!
//! - A breaker's key is its position in [`walk`], checked by its kind, tiling and input roles.
//!   That holds only between two compilations of one text in one version.
//! - A source's credit does not count the releases its gate holds, so a store that makes batches
//!   durable slowly grows what each holder keeps instead of slowing the source.
//! - No record holds a release that a non-breaker decides from state it built on a pull. Where no
//!   breaker's or root's release covers it, a recovered holder keeps the region until a later
//!   release does: for a `Converse`, its first release after a pull that reads the region.
//! - A store's drop copies its group without waiting for a member's lock. Where a member's lock
//!   is held at that moment, the tokens waiting on the group stay unresolved, and a gate holding a
//!   release that rests on one holds it for good.
//! - A copy encodes the whole state of each breaker that answers `Changes::Whole` and that
//!   something touched since its last copy, to compare it with its latest record
//!   ([`Capture::touch`]). A group member that another producer owns and that answers
//!   `Changes::Whole` is encoded whole at every copy of its group. A touch does not mean a change:
//!   taking a breaker handle's lock touches the breaker, and any use of the store's borrow touches
//!   the store.
//! - A store finds whether its whole parts changed by copying them at each copy and comparing
//!   the copy with the one taken at its latest copy.
//! - Some cuts of a keyed breaker's state to its changed region read more than the region
//!   (`docs/durability.md`, "Checkpoints"). A map aggregate's cut tests every group where the
//!   groups lie more than one level deep, or where the region names more keys than the state holds
//!   groups or names keys it cannot enumerate. A memo's cut tests every outermost key where its
//!   collection's keys do not ascend, and every key in each field of a record and each arm of a
//!   variant. A rekey's cut tests every key of its output. A store's cut visits each key of its
//!   changelog and each row of its engine tree.
//! - A memo over an aggregation answers `Changes::Whole`, so each copy after a touch encodes its
//!   whole accumulator. A `Sole` accumulator holds an element of any shape, a collection included,
//!   and that copy grows with the collection.
//! - A memo over a collection changes and removes each key whole where a release names some
//!   fields' cells beneath it, so the delta carries the cells the release left under each such key.
//!   The guard algebra has no difference of a key with cells beneath it
//!   (`tile_operators::guard_covers`), and `Tile::replace_part` has no cut beneath a key.
//! - An output can depend on a reading the run cannot repeat: a clock's, or the reply to a call
//!   outside the program. No observation log records such a reading, and nothing holds the output
//!   until one does.

pub(crate) mod abort_point;
mod capture;
mod gate;
mod publication;
mod redb_log;
mod store;
mod writer;

use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, PoisonError};

use serde::{Deserialize, Serialize};

pub(crate) use capture::{Capture, Operation, Recovery, as_issued, begin, current, recovering};
pub(crate) use gate::ReleaseGate;
pub(crate) use publication::PublicationGate;
pub(crate) use redb_log::RedbLog;
#[cfg(test)]
pub(crate) use store::MemoryStore;
pub(crate) use store::{CheckpointKey, CheckpointStore, StoreError};
pub(crate) use writer::WriterThread;
#[cfg(test)]
pub(crate) use {
    redb_log::TempFile,
    store::Fence,
    writer::{Log, MemoryLog},
};

use crate::interpreter::TileGuard;
use crate::interpreter::sinks::ProducerSlot;
#[cfg(doc)]
use crate::interpreter::tile_operators::Checkpointed;
use crate::interpreter::tile_operators::checkpoint::decode;
use crate::interpreter::tile_operators::{
    BreakingProducer, Delta, ProducerBase, StoreCell, TileProducer,
};

/// What tells a breaker from another at the same position of [`walk`]: its name without the
/// runtime counter that two compilations of one text number differently (`Memo#12` is `Memo`),
/// its tiling, and the role of each input it visits.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub(crate) struct Identity {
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

/// A breaker's base record.
#[derive(Serialize, Deserialize)]
struct BreakerRecord {
    identity: Identity,
    /// One more than the generation of the breaker's base before it: the deltas that follow
    /// this base carry it ([`DeltaRecord`]).
    generation: u64,
    /// What [`Checkpointed::checkpoint`] encoded.
    state: Vec<u8>,
    /// The guard the breaker released to each input it visits, in visit order: a store's seeds as
    /// well as its body.
    released: Vec<TileGuard>,
}

/// A delta record: the changes of a breaker since the record before it in its chain, which
/// begins at the breaker's base (`CheckpointKey::Delta`).
#[derive(Serialize, Deserialize)]
struct DeltaRecord {
    /// The generation of the base the delta follows.
    generation: u64,
    /// The guard the breaker released to each input it visits, as [`BreakerRecord::released`].
    released: Vec<TileGuard>,
    delta: Delta,
}

/// A breaker's recovered record: its base, with every delta of the base's chain applied.
struct Recovered {
    generation: u64,
    state: Vec<u8>,
    released: Vec<TileGuard>,
}

/// A sink's checkpoint record: what it released of the root it pulls.
#[derive(Serialize, Deserialize, PartialEq)]
struct SinkRecord {
    /// The guard the root's sink released.
    released: TileGuard,
    /// Whether a run handed the root's output, a `main` output or a sink, its terminal answer.
    handed_terminal: bool,
}

/// A durable run's link to its [`CheckpointStore`]: what its operations write through, and the
/// gates its step advances.
pub(crate) struct DurableRun {
    shared: Arc<capture::Shared>,
    /// Every breaker's capture, whose deferred copies the step retries.
    captures: Vec<Arc<Capture>>,
    /// The publication gate of each transaction store beneath the roots
    /// ([`BreakingProducer::gate_publication`]), which each step advances to what the durable
    /// records cover.
    publications: Vec<Arc<PublicationGate>>,
    /// Every gate the start installed, in the order it installed them.
    #[cfg(test)]
    installed: Vec<std::sync::Weak<ReleaseGate>>,
}

impl DurableRun {
    /// Open `store` for `program`, a digest of the program's text, and install its records into
    /// the graph beneath `roots`, compiled from that text and not yet run. Then gate every data
    /// holder a release can reach ([`visit_holders`]). `handed` holds, per root, the flag of
    /// whether a run handed the root's output its terminal answer: a `main` output's
    /// (`SinkBreaker::main`) or a sink's (`SinkConsumer::handed_terminal`). The start sets each
    /// from the sink's record.
    ///
    /// The first pass installs every recorded breaker's state. The second releases each input of
    /// a recorded breaker at the guard the breaker had released to it, and the third releases each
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
        let mut chains = deltas_by_breaker(&mut records);
        let breakers: Vec<Option<(BreakerRecord, Vec<DeltaRecord>)>> = identities
            .iter()
            .enumerate()
            .map(|(at, identity)| {
                let chain = chains.remove(&at).unwrap_or_default();
                let Some(bytes) = records.remove(&CheckpointKey::Breaker(at)) else {
                    assert!(
                        chain.is_empty(),
                        "a delta follows its breaker's base, at {at}"
                    );
                    return None;
                };
                let record: BreakerRecord = decode("a breaker record", &bytes);
                assert_eq!(
                    record.identity, *identity,
                    "a graph compiled again from one text has the record's breaker at {at}"
                );
                let deltas = following(chain, record.generation);
                Some((record, deltas))
            })
            .collect();
        assert!(
            chains.is_empty(),
            "every delta is of a breaker of the graph: {:?}",
            chains.keys().collect::<Vec<_>>()
        );
        let mut roots_written: Vec<Option<SinkRecord>> = (0..roots.len())
            .map(|at| {
                records
                    .remove(&CheckpointKey::Sink(at))
                    .map(|bytes| decode("a sink record", &bytes))
            })
            .collect();
        log::info!(
            "durable run starts from {} of {} breaker records and {} of {} sink records",
            breakers.iter().flatten().count(),
            breakers.len(),
            roots_written.iter().flatten().count(),
            roots_written.len()
        );
        assert!(
            records.is_empty(),
            "every record is of a breaker or a root of the graph: {:?}",
            records.keys().collect::<Vec<_>>()
        );
        let mut breakers = breakers;
        // A fan-out a replayed release reaches marks itself recovered (`FanOutShared::recovered`).
        let recovery = Recovery::enter();
        let mut recovered: Vec<Option<Recovered>> = Vec::new();
        walk_roots(roots, &mut |breaker| {
            let record = breakers[recovered.len()].take().map(|(base, deltas)| {
                let released = match deltas.last() {
                    Some(last) => last.released.clone(),
                    None => base.released,
                };
                let state = if deltas.is_empty() {
                    base.state
                } else {
                    let deltas: Vec<Delta> =
                        deltas.into_iter().map(|record| record.delta).collect();
                    breaker.apply_deltas(&base.state, &deltas)
                };
                Recovered {
                    generation: base.generation,
                    state,
                    released,
                }
            });
            if let Some(record) = &record {
                breaker.restore(&record.state);
            }
            recovered.push(record);
        });
        let mut at = 0;
        walk_roots(roots, &mut |breaker| {
            if let Some(record) = &recovered[at] {
                let name = breaker.name();
                let mut released = record.released.iter();
                breaker.visit_input_producers_mut(&mut |role, input| {
                    let guard = released
                        .next()
                        .unwrap_or_else(|| panic!("{name} visits its input `{role}` as recorded"));
                    if !guard.is_empty() {
                        input.release(guard.clone());
                    }
                });
                assert!(
                    released.next().is_none(),
                    "{name} visits as many inputs as recorded"
                );
            }
            at += 1;
        });
        walk_roots(roots, &mut |breaker| breaker.recovered());
        for (root_at, ((root, record), handed)) in
            roots.iter().zip(&roots_written).zip(&handed).enumerate()
        {
            let Some(record) = record else {
                continue;
            };
            if let Some(handed) = handed {
                // `tests/it/durable_cli.rs` matches "an earlier run already handed its answer" in
                // this line to tell a recovered run that prints nothing from one that drops the
                // answer.
                log::info!(
                    "durable run recovers root {root_at}, whose output {}",
                    if record.handed_terminal {
                        "an earlier run already handed its answer"
                    } else {
                        "no earlier run handed its answer"
                    }
                );
                handed.store(record.handed_terminal, Ordering::SeqCst);
            }
            if !record.released.is_empty() {
                root_producer(root, &mut |producer| {
                    producer.release(record.released.clone())
                });
            }
        }
        drop(recovery);
        // Each breaker's and root's capture starts from its record, or, with none, from what it
        // had issued and its state at the start, which recovery needs no record of.
        let shared = Arc::new(capture::Shared::new(store, fence));
        let mut captures = Vec::new();
        // Each store's capture, by the store's address, which its members join.
        let mut heads: Vec<(usize, Arc<Capture>)> = Vec::new();
        walk_roots_grouped(roots, &mut |breaker, group| {
            let at = captures.len();
            let (record, generation) = match recovered[at].take() {
                Some(record) => ((record.released, record.state), record.generation),
                None => ((inputs_of(breaker), breaker.checkpoint()), 0),
            };
            let capture = Capture::breaker(
                &shared,
                at,
                identities[at].clone(),
                breaker,
                record,
                generation,
            );
            match group {
                Group::None => {}
                Group::Head(store) => {
                    capture.join(store, None);
                    heads.push((store_address(store), capture.clone()));
                }
                Group::Member(store) => {
                    let head = heads
                        .iter()
                        .find(|(at, _)| *at == store_address(store))
                        .map(|(_, head)| head.clone())
                        .expect("a walk reaches a store before the breakers beneath it");
                    capture.join(store, Some(head));
                }
            }
            breaker.base_mut().capture = Some(capture.clone());
            captures.push(capture);
        });
        for (at, (root, handed)) in roots.iter().zip(handed).enumerate() {
            let mut recorded = roots_written[at].take();
            root_producer(root, &mut |producer| {
                let record = recorded.take().unwrap_or_else(|| SinkRecord {
                    released: producer.obsolete_guard(),
                    handed_terminal: false,
                });
                producer.base_mut().capture =
                    Some(Capture::sink(&shared, at, record, handed.clone()));
            });
        }
        let mut publications = Vec::new();
        walk_roots(roots, &mut |breaker| {
            publications.extend(gate_publication(breaker));
        });
        let mut installed = Vec::new();
        assert!(
            visit_holders(roots, &mut |holder| { installed.push(gate(holder)) }),
            "a graph that has not run borrows no store"
        );
        Ok(Self {
            shared,
            captures,
            publications,
            #[cfg(test)]
            installed: installed.iter().map(Arc::downgrade).collect(),
        })
    }

    /// How many gates the start installed hold a release they have not passed on, counting the
    /// gates of holders no visit reaches any more.
    #[cfg(test)]
    pub(crate) fn holding(&self) -> usize {
        self.installed
            .iter()
            .filter_map(std::sync::Weak::upgrade)
            .filter(|gate| gate.holds())
            .count()
    }

    /// The gates the start installed, in the order [`visit_holders`] visits the holders, which two
    /// compilations of one text share.
    #[cfg(test)]
    pub(crate) fn gates(&self) -> Vec<Arc<ReleaseGate>> {
        self.installed
            .iter()
            .map(|gate| gate.upgrade().expect("a holder outlives the start"))
            .collect()
    }

    /// Retry each breaker copy an operation deferred, then pass on to each data holder what
    /// durable records cover ([`ReleaseGate::durable`]) and let each transaction store publish what
    /// they cover ([`PublicationGate::durable`]). The operations write the records themselves
    /// ([`capture`](self::capture)); the step only reads what the store has made durable.
    ///
    /// Answers the store's refusal where it has refused a write. The run's records stopped there
    /// and its gates hold every release since, so the caller ends the run and reports it.
    ///
    /// # Panics
    ///
    /// Where the step reaches a data holder or a transaction store that the start did not gate
    /// (`assert_gated_at_start`).
    pub(crate) fn step(&mut self, roots: &[ProducerSlot]) -> Result<(), StoreError> {
        if let Some(failed) = self.shared.failure() {
            return Err(failed);
        }
        for capture in &self.captures {
            if capture.deferred() {
                capture.retry();
            }
        }
        walk_roots(roots, &mut |breaker| {
            assert_gated_at_start(!breaker.publishes_ungated(), || breaker.name());
        });
        let shared = self.shared.clone();
        let covered = move |token: u64| shared.covered(token);
        for publication in &self.publications {
            publication.durable(&covered);
        }
        visit_holders(roots, &mut |holder| {
            assert_gated_at_start(holder.base().release_gate.is_some(), || holder.name());
            forward(holder, &self.shared, &covered);
        });
        self.shared.failure().map_or(Ok(()), Err)
    }
}

/// Take every delta record out of `records`, by breaker and position in its chain.
fn deltas_by_breaker(
    records: &mut HashMap<CheckpointKey, Vec<u8>>,
) -> HashMap<usize, BTreeMap<u64, DeltaRecord>> {
    let keys: Vec<(usize, u64)> = records
        .keys()
        .filter_map(|key| match key {
            CheckpointKey::Delta { breaker, at } => Some((*breaker, *at)),
            CheckpointKey::Breaker(_) | CheckpointKey::Sink(_) => None,
        })
        .collect();
    let mut chains: HashMap<usize, BTreeMap<u64, DeltaRecord>> = HashMap::new();
    for (breaker, at) in keys {
        let bytes = records
            .remove(&CheckpointKey::Delta { breaker, at })
            .expect("a key just listed");
        chains
            .entry(breaker)
            .or_default()
            .insert(at, decode("a delta record", &bytes));
    }
    chains
}

/// The deltas of `chain`, the delta records of the breaker whose base is of `generation`, in
/// order. The batch that wrote the base removed every delta record written before it
/// ([`CheckpointKey::superseded_chain`]), and a batch is durable only after every earlier batch,
/// so the chain holds positions `0..n` and each follows the base.
///
/// # Panics
///
/// Where a record names another base or a position is missing: a store kept a superseded delta,
/// or lost one of the chain.
fn following(chain: BTreeMap<u64, DeltaRecord>, generation: u64) -> Vec<DeltaRecord> {
    chain
        .into_iter()
        .zip(0u64..)
        .map(|((at, record), expected)| {
            assert!(
                at == expected && record.generation == generation,
                "the delta at {at} is position {expected} of the chain on the base of generation \
                 {generation}, and follows the base of generation {}",
                record.generation
            );
            record
        })
        .collect()
}

/// Mark that the record of the producer whose base is `base` may have changed, where a durable
/// run captures it ([`Capture::touch`]). A breaker handle's lock and a use of a store's borrow
/// touch what they hold. The walks take both without touching ([`walk`]), so a visit that changes
/// a breaker or a store touches it.
pub(crate) fn touch(base: &ProducerBase) {
    if let Some(capture) = &base.capture {
        capture.touch();
    }
}

/// Gate `breaker`'s publication where it is a transaction store with no gate yet
/// ([`BreakingProducer::gate_publication`]), and touch it where this installs a gate.
fn gate_publication(breaker: &mut dyn BreakingProducer) -> Option<Arc<PublicationGate>> {
    let ungated = breaker.publishes_ungated();
    let publication = breaker.gate_publication();
    // The step's check of a store reads `publishes_ungated`, so it agrees with what
    // `gate_publication` installs.
    debug_assert_eq!(
        ungated,
        publication.is_some(),
        "a breaker publishes ungated exactly where it installs a publication gate: {}",
        breaker.name()
    );
    debug_assert!(
        !breaker.publishes_ungated(),
        "a gated breaker publishes through its gate: {}",
        breaker.name()
    );
    if publication.is_some() {
        touch(breaker.base());
    }
    publication
}

/// Check that a data holder or a transaction store a step reaches has a gate (`gated`). Only
/// [`DurableRun::start`] installs one, so a holder or store with no gate is one the run created
/// after its start. `name` names it in the panic.
///
/// A durable run creates every producer before its start: each `TileOperator::subscribe` runs
/// while the program compiles, and a durable run refuses a reload. A release to a holder with no
/// gate reclaims before a durable batch covers the breaker that issued it. A store with no gate
/// publishes a commit before a durable batch covers the commit.
///
/// # Panics
///
/// Where `gated` is false.
fn assert_gated_at_start(gated: bool, name: impl FnOnce() -> String) {
    if !gated {
        panic!(
            "a durable run gates every data holder and transaction store at its start, and creates \
             none after it: {} has no gate",
            name()
        );
    }
}

/// Install a gate on `holder` that has released what it has, and answer it.
///
/// # Panics
///
/// Where `holder` has a gate already: [`visit_holders`] visits a holder once.
fn gate(holder: &mut dyn TileProducer) -> Arc<ReleaseGate> {
    assert!(
        holder.base().release_gate.is_none(),
        "{} is gated once",
        holder.name()
    );
    touch(holder.base());
    let released = holder.obsolete_guard();
    let tiling = holder.tiling().clone();
    let gate = Arc::new(ReleaseGate::new(tiling, released));
    holder.base_mut().release_gate = Some(gate.clone());
    gate
}

/// The guard each input `breaker` visits has released, in visit order.
pub(super) fn inputs_of(breaker: &dyn BreakingProducer) -> Vec<TileGuard> {
    let mut released = Vec::new();
    breaker.visit_input_producers(&mut |_, input| released.push(input.obsolete_guard()));
    released
}

/// Pass on to `producer` what its gate holds of the operations `covered` answers durable. What
/// `producer` releases in turn follows from a release a durable record covers, which recovery
/// replays through it, so it is covered too. A breaker's record is written all the same, as an
/// operation on it.
fn forward(
    producer: &mut dyn TileProducer,
    shared: &capture::Shared,
    covered: &impl Fn(u64) -> Option<bool>,
) {
    let released = producer
        .base()
        .release_gate
        .as_ref()
        .and_then(|gate| gate.durable(covered));
    let Some(released) = released else {
        return;
    };
    let operation = begin(producer);
    as_issued(vec![shared.covered_token()], || {
        producer.release_past_gate(released);
    });
    // The walk took the holder without touching it, and the release changed it.
    touch(producer.base());
    if let Some(operation) = operation {
        let breaker = producer
            .as_breaking_mut()
            .expect("a captured holder is a breaker");
        operation.end(breaker);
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
/// read. A recurrence slot ends the walk, since it reads the store the walk came from. The walk
/// takes each breaker handle and store without touching it ([`Capture::touch`]): a visit that
/// changes a record touches it, as an operation's end does. `stores` holds the stores the walk
/// passed to reach `producer`, outermost first, and `head` says whether `producer` is the last of
/// them.
///
/// [`Pass::Enclosing`] gathers which stores enclose every path to each producer, and
/// [`Pass::Visit`] calls `visit` with each breaker's place in a store's group ([`Group`]).
fn walk(
    producer: &mut dyn TileProducer,
    stores: &[&StoreCell],
    head: bool,
    pass: &mut Pass<'_>,
) -> bool {
    if producer.recurrence_of().is_some() {
        return true;
    }
    if let Some(read) = producer.store_read() {
        if !pass.reach(store_address(&read.store), stores) {
            return true;
        }
        let Ok(mut store) = read.store.try_write() else {
            return false;
        };
        let mut within: Vec<&StoreCell> = stores.to_vec();
        within.push(&read.store);
        return walk(store.untouched(), &within, true, pass);
    }
    if let Some(handle) = producer.shared_breaker() {
        let mut breaker = handle
            .write_untouched()
            .unwrap_or_else(PoisonError::into_inner);
        return walk(&mut *breaker, stores, head, pass);
    }
    let address = address_of(producer);
    if !pass.reach(address, stores) {
        return true;
    }
    if let Pass::Visit {
        enclosing, visit, ..
    } = pass
        && let Some(breaker) = producer.as_breaking_mut()
    {
        let group = match (head, enclosing) {
            (true, _) => Group::Head(stores.last().expect("a store's head is beneath it")),
            (false, None) => Group::None,
            (false, Some(enclosing)) => match enclosing[&address].last() {
                None => Group::None,
                Some(&innermost) => Group::Member(
                    stores
                        .iter()
                        .find(|store| store_address(store) == innermost)
                        .expect("a store that encloses every path to a breaker encloses the first"),
                ),
            },
        };
        visit(breaker, group);
    }
    let mut complete = true;
    producer.visit_input_producers_mut(&mut |_, input| {
        complete = complete && walk(input, stores, false, pass);
    });
    complete
}

/// What a [`walk`] does at each producer and store it reaches.
enum Pass<'p> {
    /// Gather, per producer and store address, the stores that enclose every path the walk
    /// reaches it by, outermost first. A breaker joins the group of the innermost of them. A
    /// breaker of a loop's body that a nested loop's body also reads, such as the loop's position,
    /// is beneath the nested loop's store on one path and not on another, so it joins the loop's
    /// group. A producer reached again with fewer enclosing stores is walked again, so the
    /// producers beneath it lose those stores too.
    Enclosing(&'p mut HashMap<usize, Vec<usize>>),
    /// Call `visit` on each breaker once, in the group of the innermost store that `enclosing`
    /// names for it. Without `enclosing`, every breaker but a store is in [`Group::None`].
    Visit {
        enclosing: Option<&'p HashMap<usize, Vec<usize>>>,
        seen: &'p mut HashSet<usize>,
        visit: &'p mut dyn FnMut(&mut dyn BreakingProducer, Group<'_>),
    },
}

impl Pass<'_> {
    /// Record a reach of the producer or store at `address` beneath `stores`. Answers whether the
    /// walk goes on beneath it.
    fn reach(&mut self, address: usize, stores: &[&StoreCell]) -> bool {
        match self {
            Pass::Enclosing(enclosing) => {
                let path: Vec<usize> = stores.iter().map(|store| store_address(store)).collect();
                match enclosing.get_mut(&address) {
                    None => {
                        enclosing.insert(address, path);
                        true
                    }
                    Some(common) => {
                        let before = common.len();
                        common.retain(|store| path.contains(store));
                        common.len() < before
                    }
                }
            }
            Pass::Visit { seen, .. } => seen.insert(address),
        }
    }
}

/// A breaker's place in a store's group, as [`walk`] reaches it (`capture::Group`).
#[derive(Clone, Copy)]
enum Group<'a> {
    /// Beneath no store.
    None,
    /// The store itself.
    Head(&'a StoreCell),
    /// Beneath the store, above the next one.
    Member(&'a StoreCell),
}

/// The address that tells `store` from every other store while it lives.
fn store_address(store: &StoreCell) -> usize {
    Arc::as_ptr(store).cast::<()>() as usize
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
        let address = store_address(&read.store);
        if seen.contains(&address) {
            return true;
        }
        let Ok(mut store) = read.store.try_write() else {
            return false;
        };
        seen.push(address);
        let store = store.untouched();
        if store.releases_wait_for_checkpoints() {
            visit(store);
        }
        return true;
    }
    if let Some(handle) = producer.shared_breaker() {
        let mut breaker = handle
            .write_untouched()
            .unwrap_or_else(PoisonError::into_inner);
        return holders_beneath(&mut *breaker, seen, visit);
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
    let mut seen = HashSet::new();
    let mut visit = |breaker: &mut dyn BreakingProducer, _: Group<'_>| visit(breaker);
    walk_all(
        roots,
        &mut Pass::Visit {
            enclosing: None,
            seen: &mut seen,
            visit: &mut visit,
        },
    )
}

/// [`walk_roots`], telling `visit` each breaker's place in a store's group: a first walk gathers
/// the stores that enclose each breaker's paths ([`Pass::Enclosing`]), and a second visits.
fn walk_roots_grouped(
    roots: &[ProducerSlot],
    visit: &mut dyn FnMut(&mut dyn BreakingProducer, Group<'_>),
) -> bool {
    let mut enclosing = HashMap::new();
    if !walk_all(roots, &mut Pass::Enclosing(&mut enclosing)) {
        return false;
    }
    let mut seen = HashSet::new();
    walk_all(
        roots,
        &mut Pass::Visit {
            enclosing: Some(&enclosing),
            seen: &mut seen,
            visit,
        },
    )
}

/// [`walk`] `pass` beneath every root, in order.
fn walk_all(roots: &[ProducerSlot], pass: &mut Pass<'_>) -> bool {
    roots.iter().all(|root| {
        let mut slot = root.write().unwrap_or_else(PoisonError::into_inner);
        let producer = slot
            .as_mut()
            .expect("a root holds the producer its run pulls");
        walk(&mut **producer, &[], false, pass)
    })
}

#[cfg(test)]
mod tests {
    use std::sync::{Arc, RwLock};

    use super::{DurableRun, MemoryStore};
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

    /// Release `guard` of `root`'s producer as a sink's consume does: as an operation on the root,
    /// which writes the sink's record.
    fn release_root(root: &ProducerSlot, guard: TileGuard) {
        let slot = root.read().expect("no test panics");
        let producer = slot.as_ref().expect("the root holds its producer");
        let operation = super::begin(&**producer).expect("a durable run captures its root");
        producer.release(guard);
        operation.end_root(&**producer);
    }

    fn first_row() -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(0))))
    }

    #[test]
    fn a_pull_answers_nothing_its_gate_holds() {
        let root = memo_root();
        let store = Arc::new(MemoryStore::default());
        let _durable_run = DurableRun::start(store, 0, std::slice::from_ref(&root), vec![None])
            .expect("an empty store opens");
        release_root(&root, first_row());
        let slot = root.read().expect("no test panics");
        let producer = slot.as_ref().expect("the root holds its producer");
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
        let mut durable_run =
            DurableRun::start(store.clone(), 0, std::slice::from_ref(&root), vec![None])
                .expect("an empty store opens");
        release_root(&root, first_row());
        durable_run
            .step(std::slice::from_ref(&root))
            .expect("the store takes every write");
        assert!(
            memo_reclaimed(&root).is_empty(),
            "the sink's record is written and not durable"
        );
        store.flush();
        durable_run
            .step(std::slice::from_ref(&root))
            .expect("the store takes every write");
        assert_eq!(
            memo_reclaimed(&root),
            first_row(),
            "a durable record passes the release on to the memo"
        );
    }

    /// A sink that counts the answers it is handed.
    #[derive(Default)]
    struct Counting(std::sync::atomic::AtomicUsize);

    impl crate::interpreter::DataSink for Counting {
        fn process(&self, _: &crate::interpreter::Tile) {
            self.0.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        }
    }

    /// A `main` output that hands its answer at its finish records no release before the hand,
    /// so its consumes make nothing durable that would let the memo reclaim a row. The finish's
    /// record holds the whole release with the hand, and a run started from it hands nothing.
    #[test]
    fn a_main_output_records_its_release_with_its_hand() {
        use crate::interpreter::tile_operators::{Breaker as _, SinkBreaker};
        let finish = |mut breaker: SinkBreaker| {
            let dispatcher = crate::interpreter::dispatcher::Dispatcher::new(vec![vec![]], 1);
            breaker.finish(
                InputId::ONLY,
                &mut dispatcher.pushes(crate::interpreter::dispatcher::PipelineId(0)),
            );
        };
        let root = memo_root();
        let store = Arc::new(MemoryStore::default());
        let handed = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let mut durable_run = DurableRun::start(
            store.clone(),
            0,
            std::slice::from_ref(&root),
            vec![Some(handed.clone())],
        )
        .expect("an empty store opens");
        let sink = Arc::new(Counting::default());
        let mut breaker = SinkBreaker::main(root.clone(), sink.clone(), handed.clone());
        breaker.consume_in_pipeline(InputId::ONLY, first_row());
        let step = |durable_run: &mut DurableRun| {
            store.flush();
            durable_run
                .step(std::slice::from_ref(&root))
                .expect("the store takes every write");
        };
        step(&mut durable_run);
        assert!(
            memo_reclaimed(&root).is_empty(),
            "a consume records no release of a row it has not handed"
        );
        let rest = {
            let slot = root.read().expect("no test panics");
            let tiling = slot
                .as_ref()
                .expect("the root holds its producer")
                .tiling()
                .clone();
            crate::interpreter::tile_operators::guard_minus(&tiling.universal_guard(), &first_row())
        };
        breaker.consume_in_pipeline(InputId::ONLY, rest);
        finish(breaker);
        assert_eq!(sink.0.load(std::sync::atomic::Ordering::SeqCst), 1);
        step(&mut durable_run);
        assert!(
            memo_reclaimed(&root).subsumes(&first_row()),
            "the finish's record holds the release"
        );
        drop(durable_run);

        let recovered = memo_root();
        let handed_again = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let _durable_run = DurableRun::start(
            Arc::new(store.crashed()),
            0,
            std::slice::from_ref(&recovered),
            vec![Some(handed_again.clone())],
        )
        .expect("the store opens again");
        assert!(handed_again.load(std::sync::atomic::Ordering::SeqCst));
        let sink = Arc::new(Counting::default());
        finish(SinkBreaker::main(recovered, sink.clone(), handed_again));
        assert_eq!(
            sink.0.load(std::sync::atomic::Ordering::SeqCst),
            0,
            "a run after the recorded hand hands nothing"
        );
    }

    /// A holder the start did not gate reclaims a release at once, before any record covers it.
    /// A step that reaches one panics.
    #[test]
    #[should_panic(
        expected = "a durable run gates every data holder and transaction store at its \
                               start, and creates none after it: Memo"
    )]
    fn a_step_refuses_a_holder_the_start_did_not_gate() {
        let root = memo_root();
        let store = Arc::new(MemoryStore::default());
        let mut durable_run = DurableRun::start(store, 0, std::slice::from_ref(&root), vec![None])
            .expect("an empty store opens");
        let late = memo_root();
        {
            let slot = late.read().expect("no test panics");
            slot.as_ref()
                .expect("the root holds its producer")
                .release(first_row());
        }
        assert_eq!(
            memo_reclaimed(&late),
            first_row(),
            "a holder with no gate reclaims a release before any record covers it"
        );
        let _ = durable_run.step(&[root, late]);
    }

    /// A sink's completion hands its terminal tile as an operation on the root, so the root's
    /// record holds the hand with the release, and a run started from it hands the sink nothing.
    #[test]
    fn a_sink_records_its_terminal_tile_with_its_release() {
        use crate::interpreter::sinks::{DoneNotifier, SinkConsumer};
        let consumer = |sink: Arc<Counting>| {
            let (mut done, _signalled) = DoneNotifier::create(1);
            let (consumer, slot) = SinkConsumer::new(sink, done.remove(0));
            let producer = memo_root()
                .write()
                .expect("no test panics")
                .take()
                .expect("the root holds its producer");
            *slot.write().expect("no test panics") = Some(producer);
            (consumer, slot)
        };
        let store = Arc::new(MemoryStore::default());
        let sink = Arc::new(Counting::default());
        let (first, root) = consumer(sink.clone());
        let mut durable_run = DurableRun::start(
            store.clone(),
            0,
            std::slice::from_ref(&root),
            vec![Some(first.handed_terminal())],
        )
        .expect("an empty store opens");
        first.complete();
        assert_eq!(sink.0.load(std::sync::atomic::Ordering::SeqCst), 1);
        store.flush();
        durable_run
            .step(std::slice::from_ref(&root))
            .expect("the store takes every write");
        drop(durable_run);

        let sink = Arc::new(Counting::default());
        let (recovered, root) = consumer(sink.clone());
        let _durable_run = DurableRun::start(
            Arc::new(store.crashed()),
            0,
            std::slice::from_ref(&root),
            vec![Some(recovered.handed_terminal())],
        )
        .expect("the store opens again");
        assert!(
            recovered
                .handed_terminal()
                .load(std::sync::atomic::Ordering::SeqCst),
            "the sink's record holds the hand"
        );
        recovered.complete();
        assert_eq!(
            sink.0.load(std::sync::atomic::Ordering::SeqCst),
            0,
            "a run after the recorded hand hands the sink nothing"
        );
    }

    #[test]
    fn a_run_a_later_open_fenced_out_writes_nothing_and_its_step_reports_it() {
        let root = memo_root();
        let store = Arc::new(MemoryStore::default());
        let mut durable_run =
            DurableRun::start(store.clone(), 0, std::slice::from_ref(&root), vec![None])
                .expect("an empty store opens");
        super::CheckpointStore::open(&store.another_process(), 0)
            .expect("the same program opens again");
        release_root(&root, first_row());
        assert_eq!(store.pending(), 0, "the fenced run writes nothing");
        assert!(matches!(
            durable_run.step(std::slice::from_ref(&root)),
            Err(super::StoreError::Fenced)
        ));
        assert!(
            memo_reclaimed(&root).is_empty(),
            "the gate holds the release the refused record would have covered"
        );
    }
}
