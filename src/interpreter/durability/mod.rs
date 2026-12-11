//! Checkpoints written to a [`CheckpointCommitter`], and the release gate that holds a data
//! holder's release until a checkpoint covering it is durable (`docs/durability.md`,
//! "Checkpoints").
//!
//! A [`CheckpointCommitter`] writes to a [`committer::CheckpointStorage`] through threads of its
//! own: a write queues its batch in its file's lane and returns, and a thread commits the batches
//! queued in a lane since its last commit in one commit. Each store's group, each breaker in no
//! group, and each root writes to a file of its own ([`records::CheckpointFile`]), and threads
//! commit different files at the same time. The storage on disk is a [`redb_storage::RedbStorage`],
//! a directory of redb files that each keep the latest record of each of their keys and make each
//! commit one durable write transaction.
//!
//! A run is durable when it starts through [`DurableRun::start`]. The start restores the graph from
//! the storage's records and installs a [`ReleaseGate`] on each data holder ([`visit_holders`]).
//! After each commit, the thread that committed runs a pass over the run's gates
//! ([`Forwarder::pass`]). A pass cannot read a store a reader borrows, so it runs again after an
//! interval where it left work. The run's observer reads the committer's refusal
//! ([`DurableRun::failure`]) and, quiescent, waits while a commit or a pass is pending
//! ([`DurableRun::settling`]). A data holder is a breaker, a producer with no inputs, or a
//! producer that releases a data source itself. A release passes every other producer at once. A
//! held region reads as released, so only a holder's reclaim, and the release upstream it makes
//! then, wait for a gate. A transaction driver waits for the writer and body to release its
//! attempt row. A gated holder in the body can delay the release until the next pass. When the
//! last reader releases the row, the driver wakes the coordinator if another attempt is pending.
//!
//! Each breaker and each root writes its own record as an operation on it ends ([`capture`]). The
//! batch that holds the record carries the operation's token, and the commit that makes the batch
//! durable covers the token. A gate tags each release with the tokens of the operations it rests
//! on, and the pass after each commit passes on to each holder the releases whose tokens are all
//! covered. So no holder reclaims a region that a breaker's or a root's release reached before a
//! durable batch holds that breaker's or root's record. Operations on one breaker run beside each
//! other; the last of them to end copies the breaker, and an earlier end leaves its token for that
//! copy. A store with tokens waiting on its group ends one last borrow as it drops. Recovery
//! restores a dropped breaker from its latest record like any other, so a release it issued passes
//! only once a durable record holds that breaker's copy.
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
//! passes it on
//! ([`TileProducer::release_past_gate`](crate::interpreter::tile_operators::TileProducer::release_past_gate)).
//!
//! Recovery releases a holder only through the replayed releases of breakers and roots, which reach
//! it through non-breakers that have read nothing. A non-breaker can also release a region from
//! state it built on a pull, which recovery does not rebuild: a `Converse` group by value. No
//! record holds such a release, so a recovered holder can keep a region its gate passed on before
//! the crash. A row its input deleted is no such state: the answer states it complete or its input
//! withholds it, so a consumer's release names it
//! (`crate::interpreter::tile_operators::compact_answer`).
//! `sum([1 for g in groupby(source1(), \x -> x // 2)])`, crashed after its second step over a
//! committer that makes each step's batch durable, is such a run: the holder beneath the
//! `Converse` passed on source positions 0 through 2, and the recovered holder has released none
//! of them. Each release of a `Converse` releases every held input row under a group its consumer
//! has released, so the recovered `Converse` releases the region again at its first release after
//! a pull that reads it. Conjecture, from one run outside the test suite: that run answers as one
//! run and releases every source position.
//!
//! A holder that only the releases of acknowledging breakers reach has no gate
//! ([`BreakingProducer::releases_acknowledge`]). Such a breaker's inputs need the release within
//! the step that issues it. The store releases a validated proposal and the writer releases
//! its attempt row. The store, writer and driver belong to the same checkpoint group.
//!
//! The driver retains the pending item separately from its attempt row. A matching store
//! outcome lets the driver release the item on commit or retry it on rejection. Recovery can
//! therefore retry while the source is offline.
//!
//! A checkpoint record holds, per breaker, its identity, the guard it released to each input it
//! visits, or a part of its state ([`Checkpointed::encode_unkeyed`],
//! [`Checkpointed::keyed_parts`]), each under its own key. Per root it holds the guard its sink
//! released and whether the run sent the output its terminal answer. A batching sink releases
//! each package as it sends it. The root record includes the release once the sink acknowledges
//! the send. The commit of that record covers the send's token, so the holder keeps the rows
//! through both the acknowledgement and the commit. A merged `main` releases at its finish.
//! A copy writes the parts a breaker changed and deletes the parts it dropped
//! ([`Checkpointed::take_changes`]), so the storage holds one record per part the breaker holds
//! (`docs/durability.md`, "Parts"). Recovery decodes every breaker's parts, then installs them
//! ([`Checkpointed::decode_parts`], [`Checkpointed::install_parts`]). The first run's plan rebuilds the dispatcher and every queue.
//! The releases the start issues rebuild every other producer's `obsolete_guard`, every fan-out's
//! slot guards and the releases each source records per reader.
//!
//! A breaker recovered from an older checkpoint may have emitted output after it that its readers
//! took and released. Recovery replays those releases. A breaker whose output is a function of its
//! state and its replayed input renders that output again unchanged. A transaction drive's is not:
//! the row it emits for an attempt carries the store's frontier at the emit. The drive does not get
//! back the rows it emitted after its checkpoint. It learns from the replayed
//! releases which attempts its readers released
//! ([`ReaderEvent::Released`])
//! and emits its next attempt past them.
//!
//! Recovery rebuilds the dispatcher after it restores the breakers. The store, body and driver
//! can each have an outstanding package at the point where a run crashes.
//!
//! A loop's store is gated like any breaker whose releases do not acknowledge. Its release of its
//! body stops at the first gated holder beneath it, the drive's where the body holds none, so the
//! drive reclaims an emitted row, and releases its source, only once a durable checkpoint of the
//! store holds the decision that row fed. The recovery test crashes loops, nested loops and
//! transactions over a held committer ([`CheckpointCommitter::held`]), which commits only at the
//! crash points the test names and while a writer waits, and with each prefix of the batches not
//! yet durable kept
//! (`program_run_tests::a_run_recovered_from_a_checkpoint_answers_as_one_run`). That test runs
//! only programs over a live source, and crashes only where the coordinator steps the run. The
//! command-line test (`tests/it/durable_cli.rs`) aborts a `cambra --durable` process at any abort
//! point (`abort_point`, in a build with debug assertions), including inside a loop over a literal
//! list, and recovers it in a new process.
//!
//! A copy runs while no operation on the breaker is in flight and holds the count of them, so no
//! operation runs between the copy of its releases and of its state ([`Capture`]). A group's copy
//! runs under the store's borrow and finds no operation in flight on any member, so no commit runs
//! between the copies of a transaction's store, writers and drive.
//! A breaker joins the group of the innermost store that encloses every path [`walk`] reaches it
//! by. A loop's position, which the loop's body and a nested loop's body both read, joins the
//! loop's group. The recovery test runs at one and at four workers.
//!
//! Gaps:
//!
//! - A breaker's key is its position in [`walk`], checked by its kind, tiling and input roles.
//!   That holds only between two compilations of one text in one version.
//! - A universal release over an unbounded stream omits the last position. A diff that
//!   needs it fails. Reload and branch creation require a checkpoint of the version change.
//! - A source's credit does not count the releases its gate holds, so a committer that makes
//!   batches durable slowly grows what each holder keeps instead of slowing the source.
//! - No record holds a release that a non-breaker decides from state it built on a pull. Where no
//!   breaker's or root's release covers it, a recovered holder keeps the region until a later
//!   release does: for a `Converse`, its first release after a pull that reads the region.
//! - A store's drop copies its group without waiting for a member's operations. Where one is in
//!   flight at that moment, the tokens waiting on the group stay uncovered, and a gate holding a
//!   release that rests on one holds it for good.
//! - A whole-state breaker rewrites its one part at every copy after something touched it, and a
//!   group member that another producer owns is copied at every copy of its group. A touch does not
//!   mean a change: every operation's begin touches its breaker, and any use of the store's borrow
//!   touches the store. A memo over a record, a variant, a store, a scalar or an aggregation holds
//!   its state as one part, so such a copy grows with its state. A store's unkeyed part, which
//!   every copy of it rewrites, holds per writer its progress, or for an induction store what the
//!   body stated complete.
//! - A memo's release that reaches beneath its outermost keys reads the cache's keys to find the
//!   ones it reaches, and an append whose answer restates rows under deleted keys reads them to
//!   keep the ones the cache holds. A rekey's release beneath its keys marks every key it holds changed.
//! - A removal by a filter reads every keyed record of its breaker on the commit thread. The keys
//!   are postcard, whose byte order is not the order of the values they encode, so a filter's
//!   region is not a range of the storage.
//! - A keyed breaker writes every part at its first copy: one without a record, and one recovery
//!   restored, which has gathered no changes yet.
//! - A writer's step that commits waits until the commit thread commits the store's record, so
//!   the worker runs nothing else meanwhile, and with one worker the run pauses at each such step.
//!   Several writers' records still share one commit of the storage where their steps overlap.
//! - An output can depend on a reading the run cannot repeat: a clock's, or the reply to a call
//!   outside the program. No observation log records such a reading, and nothing holds the output
//!   until one does.

// The abort hook ships only in builds with debug assertions: a release binary carries none.
#[cfg(debug_assertions)]
pub(crate) mod abort_point;
mod capture;
mod committer;
mod gate;
mod records;
mod redb_storage;

#[cfg(doc)]
use crate::interpreter::tile_operators::ReaderEvent;
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex, PoisonError};

use serde::{Deserialize, Serialize};

pub(crate) use capture::{Capture, Operation, as_issued, begin, current, end};
pub(crate) use committer::CheckpointCommitter;
#[cfg(test)]
pub(crate) use committer::tests::blocked_storage;
pub(crate) use gate::ReleaseGate;
pub(crate) use records::{CheckpointError, CheckpointKey};
pub(crate) use redb_storage::RedbStorage;
#[cfg(test)]
pub(crate) use redb_storage::TempDirectory;

use crate::interpreter::TileGuard;
use crate::interpreter::sinks::ProducerSlot;
#[cfg(doc)]
use crate::interpreter::tile_operators::Checkpointed;
use crate::interpreter::tile_operators::checkpoint::try_decode;
use crate::interpreter::tile_operators::{
    BreakingProducer, DecodedParts, Holding, KeyedParts, Part, ProducerBase, StoreCell,
    TileProducer,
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

/// What recovery reads of a breaker that has a record.
struct Restored {
    unkeyed: Vec<u8>,
    keyed: KeyedParts,
    /// The guard the breaker released to each input it visits, in visit order: a store's seeds as
    /// well as its body.
    released: Vec<TileGuard>,
}

/// What recovery read of a breaker's record: the guards it released.
pub(super) type Recovered = Vec<TileGuard>;

/// A sink's checkpoint record: what it released of the root it pulls.
#[derive(Serialize, Deserialize, PartialEq)]
struct SinkRecord {
    /// The guard the root's sink released.
    released: TileGuard,
    /// Whether a run sent the root's output, a `main` output or a sink, its terminal answer.
    sent_terminal: bool,
}

/// A durable run's link to its [`CheckpointCommitter`]: what its operations write through, and the
/// gates its passes advance.
pub(crate) struct DurableRun {
    recorder: Arc<capture::Recorder>,
    /// The pass the commit thread runs after each commit ([`Forwarder::pass`]).
    forwarder: Arc<Forwarder>,
    /// Every gate the start installed, in the order it installed them.
    #[cfg(test)]
    installed: Vec<std::sync::Weak<ReleaseGate>>,
}

/// What passes durable releases on to the data holders. The commit thread runs
/// [`pass`](Self::pass) after each commit ([`CheckpointCommitter::after_commit`]), and again after
/// an interval where a pass left work.
struct Forwarder {
    recorder: Arc<capture::Recorder>,
    /// The graph a pass reaches, `None` once the run stops ([`stop`](Self::stop)).
    // shared-state-ok: the run's own handles on its graph; no operator reads them. A pass runs
    // under the lock, and `stop` takes them out under it, so neither a pass nor a handle on the
    // forwarder that a pass keeps past the run reaches a graph the run has handed back.
    graph: Mutex<Option<Passed>>,
}

/// What a [`Forwarder`]'s pass reaches.
struct Passed {
    /// The run's roots. A root's slot outlives the run, so the commit thread reaches the graph
    /// through it.
    roots: Vec<ProducerSlot>,
    /// Every breaker's capture, whose deferred copies a pass retries.
    captures: Vec<Arc<Capture>>,
}

impl Forwarder {
    /// Retry each store group's copy an operation deferred, then pass on to each data holder what
    /// durable records cover ([`ReleaseGate::durable`]). Answers whether it left work: a store a
    /// reader held, a fan-out's input held elsewhere, or a copy still deferred.
    ///
    /// # Panics
    ///
    /// Where the pass reaches a data holder or a transaction store that the start did not gate
    /// (`assert_gated_at_start`).
    fn pass(&self) -> bool {
        self.pass_beneath(None)
    }

    /// [`pass`](Self::pass) over the graph beneath `roots`.
    #[cfg(test)]
    fn pass_over(&self, roots: &[ProducerSlot]) -> bool {
        self.pass_beneath(Some(roots))
    }

    /// [`pass`](Self::pass) over the graph beneath `roots`, or beneath the run's roots.
    fn pass_beneath(&self, roots: Option<&[ProducerSlot]>) -> bool {
        let graph = self.graph.lock().unwrap_or_else(PoisonError::into_inner);
        let Some(Passed {
            roots: run_roots,
            captures,
        }) = &*graph
        else {
            return false;
        };
        if self.recorder.failure().is_some() {
            return false;
        }
        let roots = roots.unwrap_or(run_roots);
        for capture in captures {
            if capture.deferred() {
                // A store with deferred tokens copies its group at a borrow's end or at a retry.
                // A dropped store does neither, so every pass would report its copy as left work.
                // No such store reaches a pass: the roots own every store a pass retries, and
                // `run_outputs` drops the run, and with it the forwarder's hold on the roots,
                // before it takes a root's producer back.
                debug_assert!(
                    !capture.store_dropped(),
                    "a store whose deferred group copy a pass retries outlives the forwarder's \
                     hold on the roots that own it"
                );
                capture.retry();
            }
        }
        let mut complete = walk_roots(roots, &mut |breaker| {
            assert_gated_at_start(!breaker.publishes_ungated(), || breaker.name());
        });
        let recorder = self.recorder.clone();
        let covered = move |token: u64| recorder.covered(token);
        complete &= visit_holders(roots, &mut |holder| {
            assert_gated_at_start(holder.base().release_gate.get().is_some(), || holder.name());
            forward(holder, &self.recorder, &covered);
        });
        !complete || captures.iter().any(|capture| capture.deferred())
    }

    /// Run no pass after this returns, and drop the handles on the graph. A pass in flight
    /// finishes first. The commit thread can hold the forwarder past the run, from its upgrade of
    /// the weak handle to the end of a pass, so the handles leave the forwarder here rather than
    /// with it.
    fn stop(&self) {
        let passed = self
            .graph
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take();
        drop(passed);
    }
}

impl Drop for DurableRun {
    /// Stop the commit thread's passes before the caller hands the graph back.
    fn drop(&mut self) {
        self.forwarder.stop();
    }
}

impl DurableRun {
    /// Open `committer` for `program`, a digest of the program's text, and install its records into
    /// the graph beneath `roots`, compiled from that text and not yet run. Then gate every data
    /// holder a release can reach ([`visit_holders`]). Each root's capture starts with whether
    /// the sink's record says a run sent the root's output its terminal answer
    /// ([`Capture::sent_terminal`]).
    ///
    /// A record names a constructor's declaration by its fingerprint, and decoding it finds the
    /// declaration among those this process has compiled (`crate::ccl::nominal::by_fingerprint`).
    /// Compiling the program that built `roots` registers every declaration its records name, so
    /// the compile comes before the start.
    ///
    /// Every recorded breaker's parts decode before any is installed
    /// ([`Checkpointed::decode_parts`]), so a start that refuses a part leaves every breaker as it
    /// was compiled. The first pass then installs every recorded breaker's state. The second releases each input of
    /// a recorded breaker at the guard the breaker had released to it, and the third releases each
    /// root at the guard its sink had released. A release reaches each breaker after its state
    /// does and reclaims from it as during the run. The one release in the first pass is a
    /// store's: its restore publishes through its cyclic fan-out, which releases into the store
    /// once the store is no longer borrowed, after the store and the breakers in its cycle hold
    /// their state. That publication names a complete row's history below its restored frontier
    /// too (`Cycle::publish_restored`). No record holds a slot's release, and the publications
    /// while the row ran released the history below their own frontiers, each at most the restored
    /// one. The restore's release covers theirs, and the history it names besides is below the
    /// frontier, which no current-value reader reads. A breaker with no record keeps the state it was
    /// compiled with and releases nothing.
    ///
    /// # Errors
    ///
    /// The committer's refusal of the open, and [`CheckpointError::Mismatch`] where the records do not
    /// fit the graph: a record of another breaker than the graph holds at that position in walk
    /// order, a record no breaker or root claims, or a record or part that does not decode.
    pub(crate) fn start(
        committer: Arc<CheckpointCommitter>,
        program: u64,
        roots: &[ProducerSlot],
    ) -> Result<Self, CheckpointError> {
        assert!(
            current().is_empty(),
            "a durable run inherits no operation tokens"
        );
        let mut records = committer.open(program)?;
        let restoring = !records.is_empty();
        let mut identities = Vec::new();
        assert!(
            walk_roots(roots, &mut |breaker| identities.push(identity_of(breaker))),
            "a graph that has not run borrows no store"
        );
        let mismatch = |why: String| CheckpointError::Mismatch(why.into());
        let mut parts = parts_by_breaker(&mut records);
        let mut breakers: Vec<Option<Restored>> = Vec::new();
        for (at, identity) in identities.iter().enumerate() {
            let keyed = parts.remove(&at).unwrap_or_default();
            let Some(bytes) = records.remove(&CheckpointKey::Identity(at)) else {
                if !keyed.is_empty()
                    || records.contains_key(&CheckpointKey::unkeyed(at))
                    || records.contains_key(&CheckpointKey::Released(at))
                {
                    return Err(mismatch(format!(
                        "the breaker at {at} has a record of its state and none of its identity"
                    )));
                }
                breakers.push(None);
                continue;
            };
            let recorded: Identity = try_decode("a breaker identity", &bytes).map_err(mismatch)?;
            if recorded != *identity {
                return Err(mismatch(format!(
                    "the record at {at} is of {recorded:?}, and the graph holds {identity:?} there"
                )));
            }
            let mut take = |key: CheckpointKey, what: &str| {
                records.remove(&key).ok_or_else(|| {
                    mismatch(format!(
                        "the breaker at {at} has a record of its identity and none of {what}"
                    ))
                })
            };
            let unkeyed = take(CheckpointKey::unkeyed(at), "its unkeyed part")?;
            let released = try_decode(
                "a breaker's released guards",
                &take(CheckpointKey::Released(at), "its released guards")?,
            )
            .map_err(mismatch)?;
            breakers.push(Some(Restored {
                unkeyed,
                keyed,
                released,
            }));
        }
        if !parts.is_empty() {
            return Err(mismatch(format!(
                "no breaker of the graph claims the parts of the breakers at {:?}",
                parts.keys().collect::<Vec<_>>()
            )));
        }
        let mut roots_written: Vec<Option<SinkRecord>> = Vec::new();
        for at in 0..roots.len() {
            roots_written.push(match records.remove(&CheckpointKey::Sink(at)) {
                Some(bytes) => Some(try_decode("a sink record", &bytes).map_err(mismatch)?),
                None => None,
            });
        }
        if !records.is_empty() {
            return Err(mismatch(format!(
                "no breaker or root of the graph claims the records {:?}",
                records.keys().collect::<Vec<_>>()
            )));
        }
        log::info!(
            "durable run starts from {} of {} breaker records and {} of {} sink records",
            breakers.iter().flatten().count(),
            breakers.len(),
            roots_written.iter().flatten().count(),
            roots_written.len()
        );
        // Every walk below visits the breakers in the order of the identity walk above, so a
        // record's index names one breaker throughout. A graph that has not run borrows no store,
        // so each walk reaches every breaker.
        let complete = "a graph that has not run borrows no store";
        // Every breaker's parts decode, and its released guards fit its inputs, before any is
        // installed, so a record that does neither refuses the start and leaves every breaker as
        // it was compiled.
        let mut decoded: Vec<Option<Result<(DecodedParts, Recovered), String>>> = Vec::new();
        assert!(
            walk_roots(roots, &mut |breaker| {
                let record = breakers[decoded.len()].take().map(|restored| {
                    released_fit(breaker, &restored.released)?;
                    let parts = breaker.decode_parts(&restored.unkeyed, restored.keyed)?;
                    Ok((parts, restored.released))
                });
                decoded.push(record);
            }),
            "{complete}"
        );
        let decoded = decoded
            .into_iter()
            .map(Option::transpose)
            .collect::<Result<Vec<_>, String>>()
            .map_err(mismatch)?;
        // A refused start leaves the graph available for handover. Once the records fit,
        // mark the graph before installing any state that belongs to this run.
        assert!(
            walk_all(roots, &mut Pass::Mark(&mut HashSet::new())),
            "{complete}"
        );
        let mut recovered: Vec<Option<Recovered>> = Vec::new();
        let mut decoded = decoded.into_iter();
        assert!(
            walk_roots(roots, &mut |breaker| {
                let record = decoded
                    .next()
                    .expect("the install visits the breakers the decode visited")
                    .map(|(parts, released)| {
                        breaker.install_parts(parts);
                        released
                    });
                recovered.push(record);
            }),
            "{complete}"
        );
        assert_eq!(
            recovered.len(),
            identities.len(),
            "the restore visits every breaker the start counted"
        );
        let mut at = 0;
        let replayed = walk_roots(roots, &mut |breaker| {
            if let Some(released) = &recovered[at] {
                let name = breaker.name();
                let mut released = released.iter();
                breaker.visit_input_producers(&mut |role, input| {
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
        assert!(replayed, "{complete}");
        assert_eq!(
            at,
            identities.len(),
            "the replay visits every breaker the start counted"
        );
        assert!(
            walk_roots(roots, &mut |breaker| breaker.recovered()),
            "{complete}"
        );
        for (root_at, (root, record)) in roots.iter().zip(&roots_written).enumerate() {
            let Some(record) = record else {
                continue;
            };
            // `tests/it/durable_cli.rs` matches "an earlier run already sent its answer" in this
            // line to tell a recovered run that prints nothing from one that drops the answer.
            log::info!(
                "durable run recovers root {root_at}, whose output {}",
                if record.sent_terminal {
                    "an earlier run already sent its answer"
                } else {
                    "no earlier run sent its answer"
                }
            );
            if !record.released.is_empty() {
                root_producer(root, &mut |producer| {
                    producer.release(record.released.clone())
                });
            }
        }
        let mut enclosing = StoreGroups::gather(roots).expect(complete);
        if restoring {
            enclosing.settle_released_rows(roots);
        }
        // Each breaker's and root's capture starts from its record, or, with none, from what it
        // had issued and its state at the start, which recovery needs no record of.
        let recorder = Arc::new(capture::Recorder::new(committer.clone()));
        let mut captures = Vec::new();
        // Each store's capture, by the store's address, which its members join.
        let mut heads = HashMap::new();
        let mut members = Vec::new();
        let grouped = enclosing.visit(roots, &mut |breaker, group| {
            let at = captures.len();
            let capture = Capture::breaker(
                &recorder,
                at,
                identities[at].clone(),
                breaker,
                recovered[at].take(),
            );
            // Reading a store during this walk can end a borrow on it. Install the head
            // after its members have joined, so that borrow can copy the entire group.
            if let Group::Head(store) = group {
                heads.insert(store_address(store), (store.clone(), capture.clone()));
            } else {
                if let Group::Member(store, handle) = group {
                    members.push((store.clone(), capture.clone(), handle.map(Arc::downgrade)));
                }
                assert!(
                    breaker.base().capture.set(capture.clone()).is_ok(),
                    "a walk visits {} once",
                    breaker.name()
                );
            }
            captures.push(capture);
        });
        assert!(grouped, "{complete}");
        let mut handles = HashMap::<_, Vec<_>>::new();
        for (store, member, handle) in members {
            let at = store_address(&store);
            let (_, head) = heads.get(&at).expect("each group's store has a capture");
            member.join(&store, Some(head.clone()), Vec::new());
            if let Some(handle) = handle {
                handles.entry(at).or_default().push(handle);
            }
        }
        for (at, (store, head)) in heads {
            head.join(&store, None, handles.remove(&at).unwrap_or_default());
            store.join_durable_run();
            let producer = store.read();
            assert!(
                producer.untouched().base().capture.set(head).is_ok(),
                "each store owns one group capture"
            );
        }
        assert_eq!(
            captures.len(),
            identities.len(),
            "the captures cover every breaker the start counted"
        );
        for (at, root) in roots.iter().enumerate() {
            let mut recorded = roots_written[at].take();
            root_producer(root, &mut |producer| {
                let record = recorded.take().unwrap_or_else(|| SinkRecord {
                    released: producer.obsolete_guard(),
                    sent_terminal: false,
                });
                // A root reads its producer through a reader, never a breaker directly, so the
                // producer holds no breaker capture to overwrite.
                assert!(
                    producer
                        .base()
                        .capture
                        .set(Capture::sink(&recorder, at, record))
                        .is_ok(),
                    "a root's producer {} is no captured breaker",
                    producer.name()
                );
            });
        }
        walk_roots(roots, &mut |breaker| gate_publication(breaker));
        let mut installed = Vec::new();
        assert!(
            visit_holders(roots, &mut |holder| { installed.push(gate(holder)) }),
            "a graph that has not run borrows no store"
        );
        let forwarder = Arc::new(Forwarder {
            recorder: recorder.clone(),
            graph: Mutex::new(Some(Passed {
                roots: roots.to_vec(),
                captures,
            })),
        });
        // The committer holds the pass weakly: a strong handle would keep the committer alive
        // through the recorder, which holds it.
        let pass = Arc::downgrade(&forwarder);
        committer.after_commit(Box::new(move || {
            pass.upgrade().is_some_and(|forwarder| forwarder.pass())
        }));
        Ok(Self {
            recorder,
            forwarder,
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

    /// The committer's refusal of a write, where it refused one. The run's records stopped there
    /// and its gates hold every release since, so the caller ends the run and reports it.
    pub(crate) fn failure(&self) -> Option<CheckpointError> {
        self.recorder.failure()
    }

    /// Whether a commit or an after-commit pass can still pass a release on, so a run that is
    /// otherwise quiescent waits rather than ends ([`CheckpointCommitter::settling`]).
    pub(crate) fn settling(&self) -> bool {
        self.recorder.settling()
    }

    /// Stop the commit thread's passes, as a crash does, so a test reads the gates and the
    /// committer at one instant.
    #[cfg(test)]
    pub(crate) fn stop_passes(&self) {
        self.forwarder.stop();
    }

    /// Run the commit thread's pass now, on this thread, over the graph beneath `roots`.
    #[cfg(test)]
    pub(crate) fn pass_over(&self, roots: &[ProducerSlot]) {
        self.forwarder.pass_over(roots);
    }
}

/// Take every keyed part out of `records`, by breaker.
fn parts_by_breaker(records: &mut HashMap<CheckpointKey, Vec<u8>>) -> HashMap<usize, KeyedParts> {
    let keys: Vec<CheckpointKey> = records
        .keys()
        .filter(|key| {
            matches!(
                key,
                CheckpointKey::Part {
                    part: Part::Key(_),
                    ..
                }
            )
        })
        .cloned()
        .collect();
    let mut parts: HashMap<usize, KeyedParts> = HashMap::new();
    for key in keys {
        let bytes = records.remove(&key).expect("a key just listed");
        let CheckpointKey::Part {
            breaker,
            part: Part::Key(part),
        } = key
        else {
            unreachable!("the keys listed are keyed parts")
        };
        parts.entry(breaker).or_default().push((part, bytes));
    }
    parts
}

/// Whether a durable run has served `producer` as a root or a breaker: [`DurableRun::start`]
/// gave it a capture, which it keeps for its life. A version holding such a root refuses a reload,
/// as one holding a marked fan-out does (`OperatorMap::refuse_durable_run`), so a version whose
/// operator map holds no fan-out is refused too.
pub(crate) fn served_by_a_durable_run(producer: &dyn TileProducer) -> bool {
    producer.base().capture.get().is_some()
}

/// Mark that the record of the producer whose base is `base` may have changed, where a durable
/// run captures it ([`Capture::touch`]). An operation's begin touches its breaker, and a use of a
/// store's borrow touches the store. The walks take the store without touching it ([`walk`]), so a
/// visit that changes a store touches it.
pub(crate) fn touch(base: &ProducerBase) {
    if let Some(capture) = base.capture.get() {
        capture.touch();
    }
}

/// Gate `breaker`'s publication where it is a transaction store with no gate yet
/// ([`BreakingProducer::gate_publication`]), and touch it where this installs a gate.
fn gate_publication(breaker: &dyn BreakingProducer) {
    let ungated = breaker.publishes_ungated();
    let gated = breaker.gate_publication();
    // The step's check of a store reads `publishes_ungated`, so it agrees with what
    // `gate_publication` installs.
    debug_assert_eq!(
        ungated,
        gated,
        "a breaker publishes ungated exactly where it installs a publication gate: {}",
        breaker.name()
    );
    debug_assert!(
        !breaker.publishes_ungated(),
        "a gated breaker publishes through its gate: {}",
        breaker.name()
    );
    if gated {
        touch(breaker.base());
    }
}

/// Check that a data holder or a transaction store a step reaches has a gate (`gated`). Only
/// [`DurableRun::start`] installs one, so a holder or store with no gate is one the run created
/// after its start. `name` names it in the panic.
///
/// A durable run creates every producer before its start: each `TileOperator::subscribe` runs
/// while the program compiles, and a reload of a version the run has served is refused
/// (`OperatorMap::refuse_durable_run`). A release to a holder with no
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
fn gate(holder: &dyn TileProducer) -> Arc<ReleaseGate> {
    touch(holder.base());
    let gate = Arc::new(ReleaseGate::new(holder.obsolete_guard()));
    assert!(
        holder.base().release_gate.set(gate.clone()).is_ok(),
        "{} is gated once",
        holder.name()
    );
    gate
}

/// Check that `released`, a record of the guard `breaker` released to each input, fits its inputs:
/// one guard per input it visits, each over that input's tiling. The replay of a record that does
/// not fit would release some inputs before it failed.
fn released_fit(breaker: &dyn BreakingProducer, released: &[TileGuard]) -> Result<(), String> {
    let mut inputs = 0;
    let mut misfit = None;
    breaker.visit_input_producers(&mut |role, input| {
        if misfit.is_none()
            && let Some(guard) = released.get(inputs)
            && !guard.check_from(input.tiling())
        {
            misfit = Some(format!(
                "{}'s released guard for its input `{role}` does not fit the input's tiling {}",
                breaker.name(),
                input.tiling()
            ));
        }
        inputs += 1;
    });
    if inputs != released.len() {
        return Err(format!(
            "{} visits {inputs} inputs, and its record holds {} released guards",
            breaker.name(),
            released.len()
        ));
    }
    misfit.map_or(Ok(()), Err)
}

/// The guard each input `breaker` visits has released, in visit order.
pub(super) fn inputs_of(breaker: &dyn BreakingProducer) -> Vec<TileGuard> {
    let mut released = Vec::new();
    breaker.visit_input_producers(&mut |_, input| released.push(input.obsolete_guard()));
    released
}

/// Pass on to `producer` what its gate holds of the operations `covered` answers durable, as an
/// operation on `producer` where the run captures it. A captured holder's release onward rests on
/// that operation, and gates beneath it hold the release until the holder's record is durable.
/// An uncaptured holder keeps no record, and what it releases onward follows from a release a
/// durable record covers, which recovery replays through it, so that release rests on a covered
/// token.
fn forward(
    producer: &dyn TileProducer,
    recorder: &capture::Recorder,
    covered: &impl Fn(u64) -> bool,
) {
    let Some(gate) = producer.base().release_gate.get() else {
        return;
    };
    // A covered release that passes nothing on, as a repeated release does, leaves the gate
    // without an operation on the holder.
    if !gate.advances(covered) {
        gate.drain_unchanged(covered);
        return;
    }
    // The gate's passed-on release is what the holder has reclaimed (`ProducerBase`,
    // `applied_release`). The operation on a breaker begins before the gate advances, and no copy
    // of a breaker runs while an operation on it is in flight, so no copy of the breaker runs
    // between the advance and the reclaim.
    let operation = begin(producer);
    if let Some(released) = gate.durable(covered) {
        if operation.is_some() {
            // Recovery restores a captured holder from its latest durable record and replays the
            // guards that record says it released. What it releases onward here follows from its
            // state now, so the release rests on this operation, whose record holds both.
            producer.release_past_gate(released);
        } else {
            as_issued(vec![recorder.covered_token()], || {
                producer.release_past_gate(released);
            });
        }
        // The walk took the holder without touching it, and the release changed it.
        touch(producer.base());
    }
    // A captured holder is a breaker, or a root's producer that holds data itself, as a source
    // read with no reader in front of it does.
    if let Some(operation) = operation {
        match producer.as_breaking() {
            Some(breaker) => operation.end(breaker),
            None => operation.end_root(producer),
        }
    }
}

/// Call `visit` with the producer `root` holds.
fn root_producer(root: &ProducerSlot, visit: &mut dyn FnMut(&dyn TileProducer)) {
    let slot = root.read().unwrap_or_else(PoisonError::into_inner);
    visit(
        &**slot
            .as_ref()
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
/// takes each store without touching it ([`Capture::touch`]): a visit that changes a record
/// touches it, as an operation's begin does. `stores` holds the stores the walk
/// passed to reach `producer`, outermost first, and `head` says whether `producer` is the last of
/// them.
///
/// [`Pass::Enclosing`] gathers which stores enclose every path to each producer,
/// [`Pass::Visit`] calls `visit` with each breaker's place in a store's group ([`Group`]), and
/// [`Pass::Mark`] marks every producer.
fn walk(
    producer: &dyn TileProducer,
    stores: &[&StoreCell],
    head: bool,
    pass: &mut Pass<'_>,
) -> bool {
    // The mark comes before the cases below because a recurrence slot and a store read are fan-out
    // slots, and the walk goes beneath neither by its own address.
    if let Pass::Mark(_) = pass {
        producer.join_durable_run();
    }
    if producer.recurrence_of().is_some() {
        return true;
    }
    if let Some(read) = producer.store_read() {
        if let Pass::Enclosing(groups) = pass {
            groups.record_reader_release(read.fan, producer.obsolete_guard());
            groups
                .fans
                .entry(read.fan)
                .or_insert_with(|| read.store.clone());
        }
        if !pass.reach(store_address(&read.store), stores) {
            return true;
        }
        // A walk takes the store's read lock, so it reads beside the store's readers. The read's
        // end settles the store's pending releases as a borrow does (`StoreRef`'s drop), which
        // is an operation on the store.
        let Ok(store) = read.store.try_read() else {
            return false;
        };
        let mut within: Vec<&StoreCell> = stores.to_vec();
        within.push(&read.store);
        return walk(store.untouched(), &within, true, pass);
    }
    if let Some(handle) = producer.shared_breaker() {
        if let Pass::Enclosing(groups) = pass {
            let address = address_of(&**handle);
            groups
                .handles
                .entry(address)
                .or_insert_with(|| handle.clone());
            if let Some(fan) = handle.induction_recurrence() {
                groups.drivers.insert(address, fan);
            }
        }
        return walk(&**handle, stores, head, pass);
    }
    let address = address_of(producer);
    if !pass.reach(address, stores) {
        return true;
    }
    if let Pass::Visit {
        enclosing, visit, ..
    } = pass
        && let Some(breaker) = producer.as_breaking()
    {
        let group = match (head, enclosing) {
            (true, _) => Group::Head(stores.last().expect("a store's head is beneath it")),
            (false, None) => Group::None,
            (false, Some(groups)) if groups.drivers.contains_key(&address) => {
                let fan = &groups.drivers[&address];
                Group::Member(&groups.fans[fan], groups.handles.get(&address))
            }
            (false, Some(groups)) => match groups.paths[&address].last() {
                None => Group::None,
                Some(&innermost) => Group::Member(
                    stores
                        .iter()
                        .find(|store| store_address(store) == innermost)
                        .expect("a store that encloses every path to a breaker encloses the first"),
                    groups.handles.get(&address),
                ),
            },
        };
        visit(breaker, group);
    }
    let mut complete = true;
    complete &= producer.try_visit_input_producers(&mut |_, input| {
        complete = complete && walk(input, stores, false, pass);
    });
    complete
}

#[derive(Default)]
struct StoreGroups {
    paths: HashMap<usize, Vec<usize>>,
    fans: HashMap<usize, StoreCell>,
    external_releases: HashMap<usize, TileGuard>,
    drivers: HashMap<usize, usize>,
    handles: HashMap<usize, crate::interpreter::dispatcher::BreakerHandle>,
}

/// What a [`walk`] does at each producer and store it reaches.
enum Pass<'p> {
    /// Mark every producer the walk reaches as one the durable run has served
    /// ([`TileProducer::join_durable_run`]). The set holds the addresses of the producers and
    /// stores the walk has gone beneath.
    Mark(&'p mut HashSet<usize>),
    /// Gather, per producer and store address, the stores that enclose every path the walk
    /// reaches it by, outermost first. A breaker joins the group of the innermost of them. A
    /// breaker of a loop's body that a nested loop's body also reads, such as the loop's position,
    /// is beneath the nested loop's store on one path and not on another, so it joins the loop's
    /// group. A producer reached again with fewer enclosing stores is walked again, so the
    /// producers beneath it lose those stores too.
    Enclosing(&'p mut StoreGroups),
    /// Call `visit` on each breaker once, in the group of the innermost store that `enclosing`
    /// names for it. Without `enclosing`, every breaker but a store is in [`Group::None`].
    Visit {
        enclosing: Option<&'p StoreGroups>,
        seen: &'p mut HashSet<usize>,
        visit: &'p mut dyn FnMut(&dyn BreakingProducer, Group<'_>),
    },
}

impl Pass<'_> {
    /// Record a reach of the producer or store at `address` beneath `stores`. Answers whether the
    /// walk goes on beneath it.
    fn reach(&mut self, address: usize, stores: &[&StoreCell]) -> bool {
        match self {
            Pass::Enclosing(enclosing) => {
                let path: Vec<usize> = stores.iter().map(|store| store_address(store)).collect();
                match enclosing.paths.get_mut(&address) {
                    None => {
                        enclosing.paths.insert(address, path);
                        true
                    }
                    Some(common) => {
                        let before = common.len();
                        common.retain(|store| path.contains(store));
                        common.len() < before
                    }
                }
            }
            Pass::Visit { seen, .. } | Pass::Mark(seen) => seen.insert(address),
        }
    }
}

/// A breaker's place in a store's group, as [`walk`] reaches it (`capture::Group`).
enum Group<'a> {
    /// Beneath no store.
    None,
    /// The store itself.
    Head(&'a StoreCell),
    /// Beneath the store, above the next one.
    Member(
        &'a StoreCell,
        Option<&'a crate::interpreter::dispatcher::BreakerHandle>,
    ),
}

/// The address that tells `store` from every other store while it lives.
fn store_address(store: &StoreCell) -> usize {
    Arc::as_ptr(store).cast::<()>() as usize
}

/// Call `visit` once on the first data holder on each path that a release from a root, or from a
/// breaker whose releases do not acknowledge ([`BreakingProducer::releases_acknowledge`]), takes,
/// where the holder is gated: its `holding` is not [`Holding::Ungated`]. A holder further along a
/// path is reached
/// only by what the first one releases once its gate passes a release on, so it needs no gate of
/// its own for that path. Answers `false` where a store it reaches is borrowed, having visited
/// only part of them.
///
/// A data holder is a breaker, a producer with no inputs (a source, a constant or a range), or a
/// producer that releases a data source itself ([`Holding::ReleasesASource`]). A release
/// passes every other producer at once ([`holders_beneath`]). A holder that only the releases of
/// acknowledging breakers reach is not visited, since those breakers' inputs need the release
/// within the step that issues it.
fn visit_holders(roots: &[ProducerSlot], visit: &mut dyn FnMut(&dyn TileProducer)) -> bool {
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
                complete &= breaker.try_visit_input_producers(&mut |_, input| {
                    complete &= holders_beneath(input, &mut seen, visit);
                });
            }
        })
        && complete
}

/// Call `visit` on each data holder at or beneath `producer` that no earlier call reached
/// (`seen`), through producers that hold nothing. A recurrence slot ends the search, since it
/// reads the store the walk came from; a store read reaches its store. Answers `false` where the
/// store is borrowed or a fan-out's input is held elsewhere.
fn holders_beneath(
    producer: &dyn TileProducer,
    seen: &mut Vec<usize>,
    visit: &mut dyn FnMut(&dyn TileProducer),
) -> bool {
    if producer.recurrence_of().is_some() {
        return true;
    }
    if let Some(read) = producer.store_read() {
        let address = store_address(&read.store);
        if seen.contains(&address) {
            return true;
        }
        let Ok(store) = read.store.try_read() else {
            return false;
        };
        seen.push(address);
        let store = store.untouched();
        if store.holding() != Holding::Ungated {
            visit(store);
        }
        return true;
    }
    if let Some(handle) = producer.shared_breaker() {
        return holders_beneath(&**handle, seen, visit);
    }
    // The visitor that answers whether it reached every input, which the recursion below uses
    // too: a fan-out slot's plain one visits nothing while another slot's pull holds the fan-out,
    // and counting with it would take the slot for a producer with no inputs.
    let mut inputs = 0;
    if !producer.try_visit_input_producers(&mut |_, _| inputs += 1) {
        return false;
    }
    let holding = producer.holding();
    let holds = match holding {
        Holding::ByShape => inputs == 0 || producer.as_breaking().is_some(),
        Holding::ReleasesASource | Holding::Ungated => true,
    };
    if holds {
        let address = address_of(producer);
        if !seen.contains(&address) {
            seen.push(address);
            if holding != Holding::Ungated {
                visit(producer);
            }
        }
        return true;
    }
    let mut complete = true;
    complete &= producer.try_visit_input_producers(&mut |_, input| {
        complete = complete && holders_beneath(input, seen, visit);
    });
    complete
}

/// The address that tells `producer` from every other producer while it lives.
fn address_of(producer: &dyn TileProducer) -> usize {
    std::ptr::from_ref::<dyn TileProducer>(producer).cast::<()>() as usize
}

/// [`walk`] beneath every root, in order.
pub(super) fn walk_roots(
    roots: &[ProducerSlot],
    visit: &mut dyn FnMut(&dyn BreakingProducer),
) -> bool {
    let mut seen = HashSet::new();
    let mut visit = |breaker: &dyn BreakingProducer, _: Group<'_>| visit(breaker);
    walk_all(
        roots,
        &mut Pass::Visit {
            enclosing: None,
            seen: &mut seen,
            visit: &mut visit,
        },
    )
}

impl StoreGroups {
    fn record_reader_release(&mut self, fan: usize, guard: TileGuard) {
        self.external_releases
            .entry(fan)
            .and_modify(|release| *release = release.intersect(&guard))
            .or_insert(guard);
    }

    /// A row is settled when every reader released every history position beneath it. Overlapping
    /// releases of parts of the history can together cover the row.
    fn released_rows(
        &self,
        fan: usize,
        level: crate::interpreter::CurryLevel,
    ) -> crate::interpreter::Predicate {
        crate::interpreter::Projection::of(&self.external_releases[&fan])
            .expect("an induction store reader releases enclosing rows or history positions")
            .whole_keys_at(level)
    }

    fn gather(roots: &[ProducerSlot]) -> Option<Self> {
        let mut groups = Self::default();
        walk_all(roots, &mut Pass::Enclosing(&mut groups)).then_some(groups)
    }

    /// The recurrence slot is an internal reader. Each path from the nested driver to an
    /// output must pass through its store before the external slots alone can settle a row.
    /// A release to the body can settle further nested rows, so collect the slots again after
    /// each advance. No dispatch or source delivery occurs during this pass.
    fn settle_released_rows(&mut self, roots: &[ProducerSlot]) {
        use crate::interpreter::{CurryLevel, Projection};
        let bypassed: HashSet<_> = self
            .drivers
            .iter()
            .filter_map(|(driver, fan)| {
                (!self.paths[driver].contains(&store_address(&self.fans[fan]))).then_some(*fan)
            })
            .collect();
        let mut applied: HashMap<usize, crate::interpreter::Predicate> = HashMap::new();
        loop {
            let mut advanced = false;
            for (&driver, &fan) in &self.drivers {
                let cell = &self.fans[&fan];
                if bypassed.contains(&fan) {
                    continue;
                }
                let store = cell.read();
                let tiling = store.tiling();
                let Some(level) = tiling.levels().checked_sub(1) else {
                    continue;
                };
                let level = CurryLevel::new(level);
                let keys = self.released_rows(fan, level);
                if keys.is_false()
                    || applied
                        .get(&driver)
                        .is_some_and(|previous| previous.subsumes(&keys))
                {
                    continue;
                }
                let rows = Projection::keys_at(level, keys.clone());
                let induction = store
                    .as_induction_store()
                    .expect("an induction driver's recurrence reads its induction store");
                induction.settle_recovered_rows(&rows);
                drop(store);
                self.handles[&driver].settle_recovered_rows(&rows);
                applied.insert(driver, keys);
                advanced = true;
            }
            if !advanced {
                break;
            }
            *self = Self::gather(roots).expect("recovery runs before any worker borrows a store");
        }
    }

    fn visit(
        &self,
        roots: &[ProducerSlot],
        visit: &mut dyn FnMut(&dyn BreakingProducer, Group<'_>),
    ) -> bool {
        let mut seen = HashSet::new();
        walk_all(
            roots,
            &mut Pass::Visit {
                enclosing: Some(self),
                seen: &mut seen,
                visit,
            },
        )
    }
}

/// [`walk`] `pass` beneath every root, in order.
fn walk_all(roots: &[ProducerSlot], pass: &mut Pass<'_>) -> bool {
    roots.iter().all(|root| {
        let slot = root.read().unwrap_or_else(PoisonError::into_inner);
        let producer = slot
            .as_ref()
            .expect("a root holds the producer its run pulls");
        walk(&**producer, &[], false, pass)
    })
}

#[cfg(test)]
mod tests {
    use std::sync::{Arc, RwLock};

    use super::{CheckpointCommitter, DurableRun};
    use crate::interpreter::sinks::ProducerSlot;
    use crate::interpreter::tile_operators::test_helpers::{
        ConsumeInPipeline, TestTileProducer, two_levels_of_ints,
    };
    use crate::interpreter::tile_operators::test_sinks::{Batching, finish};
    use crate::interpreter::tile_operators::{InputId, MemoProducer, share_breaker};
    use crate::interpreter::{FunctionGuard, Predicate, TileGuard, Value};

    #[test]
    fn settling_a_store_row_requires_every_position_from_every_reader() {
        use crate::interpreter::CurryLevel;
        let row = |r| Predicate::point(Value::UInt(r));
        let position = row(0);
        let history = Predicate::qualified(row(0).union(&row(1)), position.clone()).union(
            &Predicate::qualified(row(1).union(&row(2)), Predicate::True.minus(&position)),
        );
        let released =
            CurryLevel::new(1).wrap_guard(TileGuard::Function(FunctionGuard::Domain(history)));
        let mut groups = super::StoreGroups::default();
        groups.record_reader_release(0, released);
        assert_eq!(
            groups.released_rows(0, CurryLevel::OUTERMOST),
            row(1),
            "overlapping releases cover the whole history of row 1 alone"
        );
        groups.record_reader_release(0, TileGuard::Function(FunctionGuard::Domain(row(2))));
        assert!(
            groups.released_rows(0, CurryLevel::OUTERMOST).is_false(),
            "a second reader that still needs row 1 keeps the row live"
        );
    }

    /// A gated lookup holds the first attempt past its commit. Its later release admits the
    /// second item while the source stays open and makes no further delivery.
    #[rstest::rstest]
    #[case(1)]
    #[case(4)]
    fn releasing_the_last_attempt_wakes_the_driver_for_an_already_delivered_item(
        #[case] workers: usize,
    ) {
        use crate::ccl::{
            Type,
            context::{GlobalContext, compile_program},
            load::LoadedProgram,
        };
        use crate::interpreter::dispatcher::{Ended, RunObserver, Targets};
        use crate::interpreter::{BaseType, Extent, TestDataSource, TestSink};
        use std::ops::ControlFlow;

        struct OnDrain<F>(F);
        impl<F: FnMut() -> ControlFlow<()>> RunObserver for OnDrain<F> {
            fn drained(&mut self, _: bool) -> ControlFlow<()> {
                (self.0)()
            }
        }

        let mut ctx = GlobalContext::default();
        let lookup = TestDataSource::new(
            "lookup",
            Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        );
        let feed = TestDataSource::new(
            "source1",
            Type::DataSource("lookup".into()),
            Extent::DataSourceDomain(lookup.runtime()),
        );
        lookup.write().unwrap().add_data(&[
            (Value::UInt(0), Value::Int(7)),
            (Value::UInt(1), Value::Int(8)),
        ]);
        lookup.write().unwrap().set_yield_predicate(Predicate::True);
        feed.write().unwrap().add_data(&[
            (Value::UInt(0), Value::UInt(0)),
            (Value::UInt(1), Value::UInt(1)),
        ]);
        feed.write()
            .unwrap()
            .set_yield_predicate(Predicate::at_or_below(Value::UInt(1)));
        ctx.register_source(lookup);
        ctx.register_source(feed);
        let source = indoc::indoc! {"
            pool: Cell(Int) := 0
            for x in source1():
                with begin():
                    y = lookup()(x)
                    pool := y + y
            await_final(pool)
        "};
        let mut program =
            compile_program(&mut ctx, &LoadedProgram::test(source), Box::new(|| {})).unwrap();
        let root = Arc::new(RwLock::new(program.main_mut().unwrap().producer.take()));
        let mut targets = Targets::default();
        targets.add_main(&program, root.clone(), Arc::new(TestSink::default()));
        let roots = [root];
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let run = DurableRun::start(committer.clone(), 1, &roots).unwrap();
        let mut paused = run.forwarder.graph.lock().unwrap().take();
        let driver = || {
            let mut observed = None;
            assert!(
                super::walk_roots(&roots, &mut |breaker| {
                    if breaker.name().starts_with("TransactDriver") {
                        observed = Some((
                            breaker.state_info().values,
                            breaker.input_released(InputId::ONLY).whole_keys(),
                        ));
                    }
                }),
                "the drained graph is available"
            );
            observed.expect("the transaction has a driver")
        };
        let mut resumed = false;
        let mut observer = OnDrain(|| {
            let (held, released) = driver();
            if let Some(graph) = paused.take() {
                assert!(
                    held > 0
                        && released.contains(&Value::UInt(0))
                        && !released.contains(&Value::UInt(1)),
                    "the first item committed while its attempt row was still held"
                );
                committer.flush();
                std::thread::scope(|scope| {
                    scope.spawn(|| {
                        *run.forwarder.graph.lock().unwrap() = Some(graph);
                        for _ in 0..=run.gates().len() {
                            run.pass_over(&roots);
                            committer.flush();
                        }
                        run.stop_passes();
                    });
                });
                let (held, released) = driver();
                assert!(
                    held == 0 && !released.contains(&Value::UInt(1)),
                    "the release empties the window while the drained observer still holds the graph"
                );
                return ControlFlow::Continue(());
            }
            assert!(
                released.contains(&Value::UInt(1)),
                "the release alone wakes the pending second item"
            );
            resumed = true;
            ControlFlow::Break(())
        });
        assert!(matches!(
            targets.run_with_workers(1, workers, &mut observer).unwrap(),
            Ended::Paused(_)
        ));
        assert!(resumed, "the same dispatcher processes both items");
    }

    /// A root reading a memo that has consumed two rows of three ints.
    fn memo_root() -> ProducerSlot {
        let (tile, tiling) = two_levels_of_ints();
        let memo = MemoProducer::over(
            Box::new(TestTileProducer::new(tile, tiling.clone())),
            &tiling,
        );
        let reader = share_breaker(memo);
        reader
            .shared_breaker()
            .expect("the reader shares its breaker")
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
        root_capture_of(&**producer).acknowledge_release(&guard);
        producer.release(guard);
        operation.end_root(&**producer);
    }

    fn root_capture_of(
        producer: &dyn crate::interpreter::tile_operators::TileProducer,
    ) -> Arc<super::Capture> {
        producer
            .base()
            .capture
            .get()
            .cloned()
            .expect("a durable run captures its root")
    }

    /// The universal guard of the producer `root` holds.
    fn universal(root: &ProducerSlot) -> TileGuard {
        let slot = root.read().expect("no test panics");
        let producer = slot.as_ref().expect("the root holds its producer");
        producer.tiling().universal_guard()
    }

    /// Release the producer `root` holds whole, as a sink's packages do once each is consumed: a
    /// sink's completion sends only the tile that closes the collection levels
    /// (`crate::interpreter::sinks::terminal_at_finish`).
    fn release_whole(root: &ProducerSlot) {
        let guard = universal(root);
        let slot = root.read().expect("no test panics");
        slot.as_ref()
            .expect("the root holds its producer")
            .release(guard);
    }

    fn first_row() -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(0))))
    }

    /// Rebuild the slot from a single sink record. Only the accumulated release
    /// crosses the crash, even if the run issued it in several calls.
    #[test]
    fn a_durable_diff_reads_the_whole_rows_of_the_recovered_slot() {
        use super::{CheckpointKey, SinkRecord};
        use crate::ccl::provenance::NodeId;
        use crate::interpreter::operator_conversion::MissingRegion;
        use crate::interpreter::tile_operators::checkpoint::encode;
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpyOp;
        use crate::interpreter::tile_operators::{FanOut, SlotReader, Version};
        use crate::interpreter::{
            BaseType, CurryLevel, Extent, Position, SubscribeContext, Tiling,
        };
        let replay = |extent, released| {
            let tiling = Tiling::data_function(
                extent,
                Tiling::data_function(
                    Extent::Base(BaseType::UInt),
                    Tiling::cells(Extent::Base(BaseType::Int)),
                ),
            );
            let (input, _, _) = ProjectionSpyOp::new(tiling.empty_tile(), tiling.clone());
            let fan = FanOut::new(Arc::new(input));
            let version = Version::default();
            let reader = SlotReader::new(NodeId::fresh());
            let slot = fan.slot_read_by(reader, None, &version).subscribe(
                tiling.empty_guard(),
                Box::new(|| {}),
                &mut SubscribeContext::new(),
            );
            let root: ProducerSlot = Arc::new(RwLock::new(Some(slot)));
            let record = SinkRecord {
                released,
                sent_terminal: false,
            };
            let committer =
                holding_records(vec![(CheckpointKey::Sink(0), encode("a sink", &record))]);
            let _run = DurableRun::start(committer, 0, std::slice::from_ref(&root))
                .expect("the sink record fits");
            assert!(
                fan.in_durable_run(),
                "the recovered slot belongs to a durable graph"
            );
            (
                fan.released_position_of(reader),
                MissingRegion::of_reader(&fan, reader),
            )
        };
        let open = || Extent::Base(BaseType::UInt);
        let rows = |keys| TileGuard::Function(FunctionGuard::Domain(keys));
        let through = |n| Predicate::at_or_below(Value::UInt(n));
        let partial = CurryLevel::new(1).wrap_guard(rows(Predicate::qualified(
            Predicate::point(Value::UInt(4)),
            through(2),
        )));
        let (position, report) = replay(open(), rows(through(3)).union(&partial));
        assert_eq!(
            position,
            Some(Position::new(Value::UInt(3))),
            "part of row 4 leaves the prefix through 3"
        );
        assert_eq!(report.unwrap(), Some(MissingRegion::Elements(4)));
        let row = |r| Predicate::point(Value::UInt(r));
        let paths = Predicate::qualified(row(0).union(&row(1)), row(0)).union(
            &Predicate::qualified(row(0).union(&row(2)), Predicate::True.minus(&row(0))),
        );
        let field = TileGuard::Record(std::collections::HashMap::from([(
            "xs".into(),
            rows(paths.clone()),
        )]));
        assert!(
            crate::interpreter::tile_operators::released_rows(
                &CurryLevel::new(1).wrap_guard(field)
            )
            .is_none(),
            "a field release alone gives no proof about the other fields"
        );
        let (position, report) = replay(open(), CurryLevel::new(1).wrap_guard(rows(paths)));
        assert_eq!(
            position,
            Some(Position::new(Value::UInt(0))),
            "only row 0 has every path released"
        );
        assert_eq!(report.unwrap(), Some(MissingRegion::Elements(1)));
        let gap = through(3).union(&Predicate::point(Value::UInt(5)));
        let (position, report) = replay(open(), rows(gap.clone()));
        assert_eq!(position, None, "the release skips row 4");
        assert_eq!(report.unwrap(), Some(MissingRegion::Region(gap)));
        let (position, report) = replay(Extent::uint_range(6), rows(Predicate::True));
        assert_eq!(position, Some(Position::new(Value::UInt(5))));
        assert_eq!(report.unwrap(), Some(MissingRegion::Elements(6)));
        let (position, report) = replay(Extent::uint_range(0), rows(Predicate::True));
        assert_eq!(position, None);
        assert_eq!(
            report.unwrap(),
            None,
            "an empty range has no missing positions"
        );
        let (position, report) = replay(open(), rows(Predicate::True));
        assert_eq!(position, None);
        assert!(
            report.is_err(),
            "an unbounded terminal release loses its last position"
        );
    }

    /// An undecodable record leaves the fan-out unmarked. Starting the same graph
    /// with empty storage marks it.
    #[test]
    fn a_refused_start_marks_no_fan_out() {
        use crate::interpreter::tile_operators::FanOut;
        use crate::interpreter::tile_operators::checkpoint::encode;
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpyOp;
        let (tile, tiling) = two_levels_of_ints();
        let (input, _, _) = ProjectionSpyOp::new(tile, tiling.clone());
        let fan = Arc::new(FanOut::new(Arc::new(input)));
        let slot = fan.slot().subscribe(
            tiling.empty_guard(),
            Box::new(|| {}),
            &mut crate::interpreter::SubscribeContext::new(),
        );
        let root: ProducerSlot = Arc::new(RwLock::new(Some(share_breaker(MemoProducer::over(
            slot, &tiling,
        )))));
        let mut identity = None;
        assert!(super::walk_roots(
            std::slice::from_ref(&root),
            &mut |breaker| identity = Some(super::identity_of(breaker))
        ));
        let identity = identity.expect("the graph holds a breaker");
        let records = vec![
            (
                super::CheckpointKey::Identity(0),
                encode("a test", &identity),
            ),
            (
                super::CheckpointKey::Released(0),
                encode("a test", &vec![first_row(); identity.roles.len()]),
            ),
            (super::CheckpointKey::unkeyed(0), vec![0xff, 0xff, 0xff]),
        ];
        let refused =
            DurableRun::start(holding_records(records), 0, std::slice::from_ref(&root)).err();
        assert!(
            matches!(refused, Some(super::CheckpointError::Mismatch(_))),
            "{refused:?}"
        );
        assert!(!fan.in_durable_run(), "a refused start marks nothing");
        let _durable_run = DurableRun::start(
            Arc::new(CheckpointCommitter::in_memory()),
            0,
            std::slice::from_ref(&root),
        )
        .expect("empty storage starts a run");
        assert!(fan.in_durable_run());
    }

    /// A replay must inherit no tokens from the caller.
    #[test]
    #[should_panic(expected = "a durable run inherits no operation tokens")]
    fn a_start_that_inherits_operation_tokens_panics() {
        let root = memo_root();
        super::as_issued(vec![3], || {
            let _ = DurableRun::start(
                Arc::new(CheckpointCommitter::in_memory()),
                0,
                std::slice::from_ref(&root),
            );
        });
    }

    /// Storage whose records do not fit the compiled graph refuses the start: a record of another
    /// breaker at a position, or a record no breaker or root claims.
    #[test]
    fn a_start_over_records_of_another_graph_is_refused() {
        let written = |key: super::CheckpointKey, bytes: Vec<u8>| {
            let committer = Arc::new(CheckpointCommitter::in_memory());
            committer
                .open(0)
                .expect("a committer over empty storage opens");
            committer
                .write(
                    file_of(&key),
                    super::records::Batch::of(vec![(key, Some(bytes))]),
                    vec![],
                )
                .expect("the committer takes the write");
            committer.flush();
            Arc::new(committer.crashed())
        };
        let root = memo_root();
        let mut identity = None;
        assert!(super::walk_roots(
            std::slice::from_ref(&root),
            &mut |breaker| {
                identity = Some(super::identity_of(breaker));
            }
        ));
        let other = super::Identity {
            kind: "Other".to_owned(),
            ..identity.expect("the graph holds a breaker")
        };
        let another = written(
            super::CheckpointKey::Identity(0),
            crate::interpreter::tile_operators::checkpoint::encode("a test", &other),
        );
        assert!(matches!(
            DurableRun::start(another, 0, std::slice::from_ref(&root)),
            Err(super::CheckpointError::Mismatch(_))
        ));
        let unclaimed = written(super::CheckpointKey::Sink(7), vec![1]);
        assert!(matches!(
            DurableRun::start(unclaimed, 0, std::slice::from_ref(&root)),
            Err(super::CheckpointError::Mismatch(_))
        ));
    }

    #[test]
    fn a_pull_answers_nothing_its_gate_holds() {
        let root = memo_root();
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let _durable_run = DurableRun::start(committer, 0, std::slice::from_ref(&root))
            .expect("a committer over empty storage opens");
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

    /// A committer over storage whose durable records are `records`, as a crash leaves it.
    fn holding_records(records: Vec<(super::CheckpointKey, Vec<u8>)>) -> Arc<CheckpointCommitter> {
        let committer = Arc::new(CheckpointCommitter::in_memory());
        committer
            .open(0)
            .expect("a committer over empty storage opens");
        let mut files: std::collections::BTreeMap<_, Vec<_>> = std::collections::BTreeMap::new();
        for (key, bytes) in records {
            files
                .entry(file_of(&key))
                .or_default()
                .push((key, Some(bytes)));
        }
        for (file, writes) in files {
            committer
                .write(file, super::records::Batch::of(writes), vec![])
                .expect("the committer takes the write");
        }
        committer.flush();
        Arc::new(committer.crashed())
    }

    /// The file a test writes `key`'s record to: the root's own for a root's record, and for a
    /// breaker's, the file of a group the breaker heads.
    fn file_of(key: &super::CheckpointKey) -> super::records::CheckpointFile {
        match key {
            super::CheckpointKey::Identity(breaker)
            | super::CheckpointKey::Released(breaker)
            | super::CheckpointKey::Part { breaker, .. } => {
                super::records::CheckpointFile::Group(*breaker)
            }
            super::CheckpointKey::Sink(root) => super::records::CheckpointFile::Sink(*root),
        }
    }

    /// A record that does not decode refuses the start: a breaker's identity, or a sink's record.
    #[test]
    fn a_start_over_a_record_that_does_not_decode_is_refused() {
        let root = memo_root();
        for key in [
            super::CheckpointKey::Identity(0),
            super::CheckpointKey::Sink(0),
        ] {
            let damaged = holding_records(vec![(key.clone(), vec![0xff, 0xff, 0xff])]);
            assert!(
                matches!(
                    DurableRun::start(damaged, 0, std::slice::from_ref(&root)),
                    Err(super::CheckpointError::Mismatch(_))
                ),
                "{key:?}"
            );
        }
    }

    /// A breaker's record that lacks one of its parts or its identity refuses the start, as do
    /// parts no breaker claims and released guards that do not decode. Each names what is wrong.
    #[test]
    fn a_start_over_a_breakers_record_in_part_is_refused() {
        use crate::interpreter::tile_operators::checkpoint::{FORMAT, encode};
        let root = memo_root();
        let mut identity = None;
        assert!(super::walk_roots(
            std::slice::from_ref(&root),
            &mut |breaker| {
                identity = Some(super::identity_of(breaker));
            }
        ));
        let identity = identity.expect("the graph holds a breaker");
        let identity_record = (
            super::CheckpointKey::Identity(0),
            encode("a test", &identity),
        );
        let released = (
            super::CheckpointKey::Released(0),
            encode("a test", &vec![first_row(); identity.roles.len()]),
        );
        let unkeyed = (super::CheckpointKey::unkeyed(0), vec![FORMAT]);
        let part = |breaker| {
            (
                super::CheckpointKey::Part {
                    breaker,
                    part: super::Part::Key(vec![1]),
                },
                vec![FORMAT],
            )
        };
        let cases = [
            (vec![unkeyed.clone()], "none of its identity"),
            (vec![released.clone()], "none of its identity"),
            (vec![part(0)], "none of its identity"),
            (
                vec![identity_record.clone(), released.clone()],
                "none of its unkeyed part",
            ),
            (
                vec![identity_record.clone(), unkeyed.clone()],
                "none of its released guards",
            ),
            (
                vec![
                    identity_record.clone(),
                    released.clone(),
                    unkeyed.clone(),
                    part(7),
                ],
                "claims the parts",
            ),
            (
                vec![
                    identity_record.clone(),
                    (super::CheckpointKey::Released(0), vec![0xff, 0xff, 0xff]),
                    unkeyed.clone(),
                ],
                "released guards",
            ),
        ];
        for (records, why) in cases {
            let keys: Vec<super::CheckpointKey> =
                records.iter().map(|(key, _)| key.clone()).collect();
            let refused =
                DurableRun::start(holding_records(records), 0, std::slice::from_ref(&root)).err();
            assert!(
                matches!(
                    &refused,
                    Some(super::CheckpointError::Mismatch(refusal)) if refusal.contains(why)
                ),
                "{keys:?}: {refused:?}"
            );
        }
    }

    /// A root reading a memo over a memo of two rows of three ints, neither of which has
    /// consumed anything.
    fn two_memos_root() -> ProducerSlot {
        let (tile, tiling) = two_levels_of_ints();
        let memo = |input| share_breaker(MemoProducer::over(input, &tiling));
        let inner = memo(Box::new(TestTileProducer::new(tile, tiling.clone())));
        Arc::new(RwLock::new(Some(memo(inner))))
    }

    /// Each breaker's parts beneath `root`, in walk order: its unkeyed part and its keyed parts.
    fn parts_of(
        root: &ProducerSlot,
    ) -> Vec<(Vec<u8>, crate::interpreter::tile_operators::KeyedParts)> {
        let mut parts = Vec::new();
        assert!(super::walk_roots(
            std::slice::from_ref(root),
            &mut |breaker| {
                parts.push((breaker.encode_unkeyed(), breaker.keyed_parts()));
            }
        ));
        parts
    }

    /// A record that does not decode or does not fit refuses the start with
    /// [`super::CheckpointError::Mismatch`] before any breaker's parts are installed: a truncated
    /// part, a key naming a constructor whose declaration fingerprint this process has not
    /// compiled, two parts swapped between their keys, and released guards one more or one fewer
    /// than the breaker's inputs. The damaged
    /// breaker is the second in walk order, so the first one's record fits.
    #[test]
    fn a_start_over_a_part_that_does_not_decode_installs_no_breaker() {
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let written = two_memos_root();
        let durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&written))
            .expect("a committer over empty storage opens");
        // The inner memo, second in walk order, consumes first, so the outer one reads its rows.
        // Each consume is an operation on its breaker, whose end writes the breaker's record.
        for at in [1, 0] {
            let mut seen = 0;
            assert!(super::walk_roots(
                std::slice::from_ref(&written),
                &mut |breaker| {
                    if seen == at {
                        let guard = breaker.tiling().universal_guard();
                        crate::interpreter::dispatcher::in_pipeline_for_test(|| {
                            breaker.consume_held(InputId::ONLY, guard, None)
                        });
                    }
                    seen += 1;
                }
            ));
        }
        committer.flush();
        drop(durable_run);
        let records = committer
            .crashed()
            .open(0)
            .expect("the storage opens again");
        let first_key = records
            .keys()
            .find_map(|key| match key {
                super::CheckpointKey::Part {
                    breaker: 1,
                    part: super::Part::Key(key),
                } => Some(key.clone()),
                _ => None,
            })
            .expect("the second memo records a part per key");
        assert!(
            records.contains_key(&super::CheckpointKey::Part {
                breaker: 0,
                part: super::Part::Key(first_key.clone()),
            }),
            "the first memo records the same keys"
        );

        let truncated = |mut records: std::collections::HashMap<super::CheckpointKey, Vec<u8>>| {
            let part = records
                .get_mut(&super::CheckpointKey::Part {
                    breaker: 1,
                    part: super::Part::Key(first_key.clone()),
                })
                .expect("the part");
            part.truncate(part.len() / 2);
            records
        };
        // A constructor's label encodes its spelling and then its declaration's fingerprint,
        // `None` for a label of no declaration. The fingerprint 0 names no declaration.
        let unknown_constructor =
            |mut records: std::collections::HashMap<super::CheckpointKey, Vec<u8>>| {
                let part = records
                    .remove(&super::CheckpointKey::Part {
                        breaker: 1,
                        part: super::Part::Key(first_key.clone()),
                    })
                    .expect("the part");
                let key =
                    crate::interpreter::tile_operators::checkpoint::encode_key(&Value::Union {
                        tag: crate::ccl::FieldKey::Name(crate::ccl::Label::new("red")),
                        inner: Box::new(Value::Int(3)),
                    });
                let at = key
                    .windows(5)
                    .position(|window| window == b"\x03red\x00")
                    .expect("the label's spelling and no fingerprint");
                let key = [&key[..at + 4], &[1, 0], &key[at + 5..]].concat();
                records.insert(
                    super::CheckpointKey::Part {
                        breaker: 1,
                        part: super::Part::Key(key),
                    },
                    part,
                );
                records
            };
        // One more released guard than the second memo has inputs.
        let extra_guard =
            |mut records: std::collections::HashMap<super::CheckpointKey, Vec<u8>>| {
                let (_, tiling) = two_levels_of_ints();
                records.insert(
                    super::CheckpointKey::Released(1),
                    crate::interpreter::tile_operators::checkpoint::encode(
                        "a test",
                        &vec![tiling.empty_guard(), tiling.empty_guard()],
                    ),
                );
                records
            };
        // No released guard for the second memo's one input.
        let no_guard = |mut records: std::collections::HashMap<super::CheckpointKey, Vec<u8>>| {
            records.insert(
                super::CheckpointKey::Released(1),
                crate::interpreter::tile_operators::checkpoint::encode(
                    "a test",
                    &Vec::<TileGuard>::new(),
                ),
            );
            records
        };
        // The second memo's two parts swapped, so each holds another key than its record names.
        let swapped = |mut records: std::collections::HashMap<super::CheckpointKey, Vec<u8>>| {
            let keys: Vec<super::CheckpointKey> = records
                .keys()
                .filter(|key| {
                    matches!(
                        key,
                        super::CheckpointKey::Part {
                            breaker: 1,
                            part: super::Part::Key(_),
                        }
                    )
                })
                .cloned()
                .collect();
            assert_eq!(keys.len(), 2, "the second memo holds a part per row");
            let first = records.remove(&keys[0]).expect("the part");
            let second = records.remove(&keys[1]).expect("the part");
            records.insert(keys[0].clone(), second);
            records.insert(keys[1].clone(), first);
            records
        };
        let damages: [(&str, &dyn Fn(_) -> _); 5] = [
            ("a truncated part", &truncated),
            ("an unknown constructor", &unknown_constructor),
            ("swapped parts", &swapped),
            ("an extra released guard", &extra_guard),
            ("a missing released guard", &no_guard),
        ];
        for (damage, damaged) in damages {
            let records: std::collections::HashMap<_, _> = damaged(records.clone());
            let root = two_memos_root();
            let before = parts_of(&root);
            let refused = DurableRun::start(
                holding_records(records.into_iter().collect()),
                0,
                std::slice::from_ref(&root),
            )
            .err();
            assert!(
                matches!(refused, Some(super::CheckpointError::Mismatch(_))),
                "{damage}: {refused:?}"
            );
            assert!(
                parts_of(&root) == before,
                "{damage}: the refused start leaves every breaker as compiled"
            );
        }
    }

    /// The compiled `main` output of `source`, in a root's slot, with the context that compiled
    /// it.
    fn compiled_root(source: &str) -> (crate::ccl::context::GlobalContext, ProducerSlot) {
        let mut ctx = crate::ccl::context::GlobalContext::default();
        let loaded = crate::ccl::load::LoadedProgram::test(source);
        let mut program = crate::ccl::context::compile_program(&mut ctx, &loaded, Box::new(|| {}))
            .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"));
        let producer = program
            .main_mut()
            .and_then(|output| output.producer.take())
            .expect("a `main` output");
        (ctx, Arc::new(RwLock::new(Some(producer))))
    }

    /// Each breaker beneath `root` in walk order, by its name without the runtime counter, with
    /// its place in a store's group: `None`, or the head's index among the stores and whether
    /// the breaker is that store.
    fn groups(root: &ProducerSlot) -> Vec<(String, Option<(usize, bool)>)> {
        let mut stores = Vec::new();
        let mut groups = Vec::new();
        let complete = super::StoreGroups::gather(std::slice::from_ref(root))
            .unwrap()
            .visit(std::slice::from_ref(root), &mut |breaker, group| {
                let mut index = |store: &crate::interpreter::tile_operators::StoreCell| {
                    let address = super::store_address(store);
                    stores
                        .iter()
                        .position(|seen| *seen == address)
                        .unwrap_or_else(|| {
                            stores.push(address);
                            stores.len() - 1
                        })
                };
                let place = match group {
                    super::Group::None => None,
                    super::Group::Head(store) => Some((index(store), true)),
                    super::Group::Member(store, _) => Some((index(store), false)),
                };
                let name = breaker.name();
                groups.push((name.split('#').next().unwrap_or(&name).to_owned(), place));
            });
        assert!(complete, "a graph that has not run borrows no store");
        groups
    }

    /// A loop's store heads a group, which the breakers of its body join. A breaker above the
    /// store is in no group.
    #[test]
    fn a_loops_store_and_its_body_are_one_group() {
        let (_ctx, root) = compiled_root(indoc::indoc! {"
            total := 0
            for x in [1, 2, 3]:
                total += x
            total
        "});
        assert_eq!(
            groups(&root),
            vec![
                ("Memo".to_owned(), None),
                ("InductionStore".to_owned(), Some((0, true))),
                ("InductionDriver".to_owned(), Some((0, false))),
            ]
        );
    }

    /// A nested loop's store heads a group of its own rather than joining the outer loop's: the
    /// breakers beneath it join the inner group, and those of the outer body above it the outer
    /// group.
    #[test]
    fn a_nested_loops_store_heads_a_group_of_its_own() {
        let (_ctx, root) = compiled_root(indoc::indoc! {"
            total := 0
            for x in [1, 2, 3]:
                for y in [10, 20]:
                    total += x * y
            total
        "});
        let groups = groups(&root);
        let heads: Vec<usize> = (0..groups.len())
            .filter(|at| matches!(groups[*at].1, Some((_, true))))
            .collect();
        let [outer, inner] = heads[..] else {
            panic!("a nested loop has two stores: {groups:?}")
        };
        assert_eq!(
            groups[outer],
            ("InductionStore".to_owned(), Some((0, true)))
        );
        assert_eq!(
            groups[inner],
            ("InductionStore".to_owned(), Some((1, true)))
        );
        assert!(
            groups[..outer].iter().all(|(_, place)| place.is_none()),
            "a breaker above the outer store is in no group: {groups:?}"
        );
        assert!(
            inner > outer + 1
                && groups[outer + 1..inner]
                    .iter()
                    .all(|(_, place)| *place == Some((0, false))),
            "the outer body above the inner store joins the outer group: {groups:?}"
        );
        let mut drivers: Vec<_> = groups
            .iter()
            .filter(|(name, _)| name == "InductionDriver")
            .map(|(_, place)| *place)
            .collect();
        drivers.sort();
        assert_eq!(
            drivers,
            [Some((0, false)), Some((1, false))],
            "each driver joins its own recurrence store in a nested loop: {groups:?}"
        );
        assert!(
            groups[inner + 1..]
                .iter()
                .all(|(name, place)| name == "InductionDriver" || *place == Some((1, false))),
            "the other breakers beneath the inner store belong to the inner group: {groups:?}"
        );
    }

    /// The cell of the first store beneath `producer`, in walk order.
    fn first_store(
        producer: &dyn crate::interpreter::tile_operators::TileProducer,
    ) -> Option<crate::interpreter::tile_operators::StoreCell> {
        if let Some(read) = producer.store_read() {
            return Some(read.store);
        }
        if producer.recurrence_of().is_some() {
            return None;
        }
        if let Some(handle) = producer.shared_breaker() {
            return first_store(&**handle);
        }
        let mut found = None;
        producer.visit_input_producers(&mut |_, input| {
            if found.is_none() {
                found = first_store(input);
            }
        });
        found
    }

    /// A pass that finds a store borrowed leaves work, so the commit thread runs it again. A pass
    /// after the committer refused a write leaves none: the gates hold every release from the
    /// refusal on, and no pass passes one on.
    #[test]
    fn a_pass_leaves_work_while_a_store_is_borrowed_and_none_after_a_refusal() {
        let (_ctx, root) = compiled_root(indoc::indoc! {"
            total := 0
            for x in [1, 2, 3]:
                total += x
            total
        "});
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
            .expect("a committer over empty storage opens");
        let store = {
            let slot = root.read().expect("no test panics");
            first_store(&**slot.as_ref().expect("the root holds its producer"))
                .expect("a loop has a store")
        };
        assert!(
            !durable_run.forwarder.pass(),
            "a pass over a free graph leaves no work"
        );
        let borrow = store.write();
        assert!(
            durable_run.forwarder.pass(),
            "a pass that finds the store borrowed leaves work"
        );
        committer.fail_commits();
        let tiling = {
            let slot = root.read().expect("no test panics");
            slot.as_ref()
                .expect("the root holds its producer")
                .tiling()
                .clone()
        };
        release_root(&root, tiling.universal_guard());
        committer.flush();
        assert!(matches!(
            durable_run.failure(),
            Some(super::CheckpointError::Storage(_))
        ));
        assert!(
            !durable_run.forwarder.pass(),
            "a pass after a refusal leaves no work"
        );
        drop(borrow);
    }

    /// Storage whose every commit fails.
    pub(super) struct FailsCommits;

    impl super::committer::CheckpointStorage for FailsCommits {
        fn open(
            &self,
            _: u64,
        ) -> Result<std::collections::HashMap<super::CheckpointKey, Vec<u8>>, super::CheckpointError>
        {
            Ok(std::collections::HashMap::new())
        }

        fn commit(
            &self,
            _: super::records::CheckpointFile,
            _: Vec<super::records::Batch>,
        ) -> Result<(), super::CheckpointError> {
            Err(super::CheckpointError::Storage("the disk is full".into()))
        }
    }

    /// A run whose storage fails a commit reports the failure, and its gates hold the release the
    /// failed batch would have covered.
    #[test]
    fn a_run_whose_storage_fails_reports_the_failure_and_holds_its_releases() {
        let root = memo_root();
        let committer = Arc::new(CheckpointCommitter::held(Arc::new(FailsCommits)));
        let durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
            .expect("the storage opens");
        release_root(&root, first_row());
        committer.flush();
        assert!(matches!(
            durable_run.failure(),
            Some(super::CheckpointError::Storage(_))
        ));
        assert!(
            memo_reclaimed(&root).is_empty(),
            "the gate holds the release the failed batch would have covered"
        );
        assert!(
            !durable_run.forwarder.pass(),
            "a pass after the failure leaves no work"
        );
    }

    /// A copy whose write the committer refuses leaves the breaker's next copy a copy of every
    /// part: the refused copy took the breaker's changes, and the record the capture holds does
    /// not have them. A memo over four keys consumes one key per operation. Its second and third
    /// copies are refused, and the fourth, which a debug build checks against a fresh encoding,
    /// holds every key. Only that check can fail the test, so it runs in a debug build alone.
    #[cfg(debug_assertions)]
    #[test]
    fn a_refused_copy_leaves_the_next_copy_every_part() {
        use crate::interpreter::tile_operators::test_helpers::int_column;
        let tiling = crate::interpreter::Tiling::data_function(
            crate::interpreter::Extent::Base(crate::interpreter::BaseType::UInt),
            crate::interpreter::Tiling::Scalar(crate::interpreter::Extent::Base(
                crate::interpreter::BaseType::Int,
            )),
        );
        let (input, _, _) = crate::interpreter::tile_operators::test_helpers::ProjectionSpy::new(
            int_column(vec![0, 1, 2, 3], Predicate::True),
            tiling.clone(),
        );
        let memo = MemoProducer::over(Box::new(input), &tiling);
        let root: ProducerSlot = Arc::new(RwLock::new(Some(share_breaker(memo))));
        let committer = Arc::new(CheckpointCommitter::held(Arc::new(FailsCommits)));
        let _durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
            .expect("the storage opens");
        for key in 0..4u64 {
            assert!(super::walk_roots(
                std::slice::from_ref(&root),
                &mut |breaker| {
                    let guard = TileGuard::Function(FunctionGuard::Domain(Predicate::point(
                        Value::UInt(key),
                    )));
                    crate::interpreter::dispatcher::in_pipeline_for_test(|| {
                        breaker.consume_held(InputId::ONLY, guard, None)
                    });
                }
            ));
            if key == 0 {
                committer.flush();
                assert!(
                    committer.failure().is_some(),
                    "the storage fails the commit"
                );
            }
        }
    }

    /// A pass after the run stops, or after the run is dropped, passes nothing on.
    #[test]
    fn a_pass_after_the_run_stops_or_is_dropped_passes_nothing_on() {
        for dropped in [false, true] {
            let root = memo_root();
            let committer = Arc::new(CheckpointCommitter::in_memory());
            let durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
                .expect("a committer over empty storage opens");
            release_root(&root, first_row());
            if dropped {
                drop(durable_run);
                committer.flush();
            } else {
                durable_run.stop_passes();
                committer.flush();
                assert!(
                    !durable_run.forwarder.pass(),
                    "a stopped run's pass leaves no work"
                );
                durable_run.pass_over(std::slice::from_ref(&root));
            }
            assert!(
                memo_reclaimed(&root).is_empty(),
                "dropped {dropped}: the memo reclaims nothing once the run stops"
            );
        }
    }

    /// A run that ends while the commit thread holds its forwarder, from the thread's upgrade of
    /// its weak handle to the end of a pass, leaves the forwarder no handle on the graph: the
    /// graph is the caller's again once the run is dropped.
    #[test]
    fn a_forwarder_held_past_the_run_holds_no_handle_on_the_graph() {
        let root = memo_root();
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
            .expect("a committer over empty storage opens");
        let held = durable_run.forwarder.clone();
        let graph = Arc::downgrade(&root);
        drop(durable_run);
        drop(root);
        assert!(
            graph.upgrade().is_none(),
            "the forwarder the commit thread holds keeps the graph alive"
        );
        assert!(!held.pass(), "a pass after the run passes nothing on");
    }

    /// A root whose producer holds data itself, as a source read with no reader in front of it
    /// does, is a data holder with a root's capture. A pass passes a durable release on to it, as
    /// an operation on the root that leaves its record as it was.
    #[test]
    fn a_pass_passes_a_release_on_to_a_root_that_holds_data() {
        let (tile, tiling) = two_levels_of_ints();
        let root: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(TestTileProducer::new(
            tile, tiling,
        )))));
        let reclaimed = || {
            let slot = root.read().expect("no test panics");
            slot.as_ref()
                .expect("the root holds its producer")
                .reclaimed_guard()
        };
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
            .expect("a committer over empty storage opens");
        release_root(&root, first_row());
        assert!(reclaimed().is_empty(), "the root's gate holds the release");
        committer.flush();
        assert!(durable_run.failure().is_none());
        assert_eq!(reclaimed(), first_row(), "the pass passes the release on");
        assert_eq!(
            committer.uncommitted(),
            0,
            "the root's record already holds the release"
        );
        assert_eq!(durable_run.holding(), 0);
    }

    /// End an operation on `root`'s producer that changes nothing, and answer its token.
    fn idle_root_operation(root: &ProducerSlot) -> u64 {
        let slot = root.read().expect("no test panics");
        let producer = slot.as_ref().expect("the root holds its producer");
        let operation = super::begin(&**producer).expect("a durable run captures its root");
        let token = *super::current().last().expect("an operation runs");
        operation.end_root(&**producer);
        token
    }

    /// An operation on a root that changes nothing writes nothing, and its token waits on the
    /// root's latest record: the state the run started from, covered at once, or the latest batch,
    /// covered once that batch is durable.
    #[test]
    fn an_operation_that_changes_no_root_writes_nothing() {
        let root = memo_root();
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
            .expect("a committer over empty storage opens");
        let token = idle_root_operation(&root);
        assert_eq!(committer.uncommitted(), 0);
        assert!(durable_run.recorder.covered(token));
        release_root(&root, first_row());
        assert_eq!(committer.uncommitted(), 1);
        let token = idle_root_operation(&root);
        assert_eq!(
            committer.uncommitted(),
            1,
            "the unchanged root writes nothing"
        );
        assert!(!durable_run.recorder.covered(token));
        committer.flush();
        assert!(durable_run.recorder.covered(token));
    }

    /// The commit that makes a release's record durable passes the release on, in the pass that
    /// runs after it on the committing thread.
    #[test]
    fn a_release_passes_on_once_its_checkpoint_is_durable() {
        let root = memo_root();
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
            .expect("a committer over empty storage opens");
        release_root(&root, first_row());
        assert!(
            durable_run.failure().is_none(),
            "the committer takes every write"
        );
        assert!(
            memo_reclaimed(&root).is_empty(),
            "the sink's record is written and not durable"
        );
        committer.flush();
        assert!(
            durable_run.failure().is_none(),
            "the committer takes every write"
        );
        assert_eq!(
            memo_reclaimed(&root),
            first_row(),
            "a durable record passes the release on to the memo"
        );
    }

    fn second_row() -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(1))))
    }

    /// The keys of `producer`'s answer to a pull of everything.
    fn answered_keys(
        producer: &dyn crate::interpreter::tile_operators::TileProducer,
    ) -> Vec<Value> {
        let answer = producer.get(producer.tiling().universal_guard());
        let crate::interpreter::Tile::DataFunction { domain, .. } = &answer else {
            panic!("a collection answers a collection: {answer:?}")
        };
        (0..domain.len()).map(|at| domain.index_at(at)).collect()
    }

    /// With releases of the first row and the second issued and only the first's record durable,
    /// a pull answers neither row, and the memo has reclaimed the first row alone. The second's
    /// commit passes it on.
    #[test]
    fn a_pull_hides_every_issued_release_and_the_holder_reclaims_only_the_durable_ones() {
        let root = memo_root();
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let _durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
            .expect("a committer over empty storage opens");
        release_root(&root, first_row());
        committer.flush();
        release_root(&root, second_row());
        let slot = root.read().expect("no test panics");
        let producer = slot.as_ref().expect("the root holds its producer");
        assert!(
            producer.obsolete_guard().subsumes(&first_row())
                && producer.obsolete_guard().subsumes(&second_row()),
            "the consumer reads both rows released: {:?}",
            producer.obsolete_guard()
        );
        assert_eq!(
            memo_reclaimed(&root),
            first_row(),
            "the memo reclaims the durable release alone"
        );
        assert_eq!(answered_keys(&**producer), Vec::<Value>::new());
        drop(slot);
        committer.flush();
        let reclaimed = memo_reclaimed(&root);
        assert!(
            reclaimed.subsumes(&first_row()) && reclaimed.subsumes(&second_row()),
            "the second commit passes the second release on: {reclaimed:?}"
        );
    }

    /// A run recovered from a record of a nonempty release starts its gate there: the memo has
    /// reclaimed the recorded release and the gate holds nothing. A later release is held until
    /// its own record is durable, and a pull in between answers neither row.
    #[test]
    fn a_run_recovered_from_a_nonempty_release_gates_only_later_releases() {
        let root = memo_root();
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
            .expect("a committer over empty storage opens");
        release_root(&root, first_row());
        committer.flush();
        assert_eq!(memo_reclaimed(&root), first_row());
        drop(durable_run);

        let recovered = memo_root();
        let committer = Arc::new(committer.crashed());
        let durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&recovered))
            .expect("the storage opens again");
        assert_eq!(
            memo_reclaimed(&recovered),
            first_row(),
            "recovery replays the recorded release"
        );
        assert!(
            durable_run
                .gates()
                .iter()
                .all(|gate| !gate.holds() && gate.forwarded().subsumes(&gate.issued())),
            "a gate starts at the recovered release, holding nothing"
        );
        release_root(&recovered, second_row());
        assert_eq!(
            memo_reclaimed(&recovered),
            first_row(),
            "the later release waits for its record"
        );
        {
            let slot = recovered.read().expect("no test panics");
            let producer = slot.as_ref().expect("the root holds its producer");
            assert_eq!(answered_keys(&**producer), Vec::<Value>::new());
        }
        committer.flush();
        let reclaimed = memo_reclaimed(&recovered);
        assert!(
            reclaimed.subsumes(&first_row()) && reclaimed.subsumes(&second_row()),
            "{reclaimed:?}"
        );
    }

    /// A holder's `release_impl` that reads `reclaimed_guard` sees what the gate passed on, not
    /// what the consumer was issued, and releases its input that far. The memo reads it for a
    /// release beneath the outermost keys, and releases its input at the release passed on.
    ///
    /// The memo's release of its input rests on the pass's operation on the memo, so the input's
    /// gate holds it until the memo's record of it is durable: recovery restores the memo from its
    /// latest durable record and replays the guards that record says it released.
    #[test]
    fn a_release_callback_reads_the_reclaimed_region_and_releases_its_input_that_far() {
        let (tile, tiling) = two_levels_of_ints();
        let (input, released) =
            crate::interpreter::tile_operators::test_helpers::QuietSpy::new(tile, tiling.clone());
        // The memo consumes nothing, so it has released nothing of its input before the test's
        // releases reach it.
        let memo = MemoProducer::over(Box::new(input), &tiling);
        let root: ProducerSlot = Arc::new(RwLock::new(Some(share_breaker(memo))));
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let _durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
            .expect("a committer over empty storage opens");
        let cell = |row: u64| {
            crate::interpreter::tile_operators::test_helpers::paths_guard(Predicate::qualified(
                Predicate::point(Value::UInt(row)),
                Predicate::point(Value::UInt(0)),
            ))
        };
        let input_releases = || {
            released
                .read()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .clone()
        };
        let before = input_releases().len();
        release_root(&root, cell(0));
        committer.flush();
        release_root(&root, cell(1));
        let reclaimed = memo_reclaimed(&root);
        assert!(
            reclaimed.subsumes(&cell(0)) && !reclaimed.subsumes(&cell(1)),
            "the memo reclaims the durable release alone: {reclaimed:?}"
        );
        assert_eq!(
            input_releases()[before..],
            [],
            "the input's gate holds the memo's release until the memo's record is durable"
        );
        committer.flush();
        let passed = input_releases()[before..].to_vec();
        assert!(
            !passed.is_empty()
                && passed.iter().any(|guard| guard.subsumes(&cell(0)))
                && passed.iter().all(|guard| !guard.subsumes(&cell(1))),
            "the memo's record passes its release of the input on, as far as the release the \
             gate passed on to the memo: {passed:?}"
        );
        committer.flush();
        assert!(
            input_releases()
                .iter()
                .any(|guard| guard.subsumes(&cell(0)) && guard.subsumes(&cell(1))),
            "the second commit releases the input at both: {:?}",
            input_releases()
        );
    }

    /// Storage that refuses its commits ends a run with no live source with the refusal: a loop,
    /// whose run goes on with every release held, and a transaction, whose writer waits on a
    /// commit that never becomes durable.
    #[rstest::rstest]
    #[case::a_loop(indoc::indoc! {"
        total := 0
        for x in [1, 2, 3]:
            total += x
        total
    "})]
    #[case::a_transaction(indoc::indoc! {"
        pool: Cell(Int) := 100
        for x in [1, 2, 3]:
            with begin():
                pool := pool - x
        await_final(pool)
    "})]
    fn a_refused_commit_ends_a_run_with_no_live_source(#[case] source: &str) {
        let mut ctx = crate::ccl::context::GlobalContext::default();
        let loaded = crate::ccl::load::LoadedProgram::test(source);
        let mut program = crate::ccl::context::compile_program(&mut ctx, &loaded, Box::new(|| {}))
            .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"));
        let committer = Arc::new(CheckpointCommitter::new(Arc::new(FailsCommits)));
        let ran = crate::interpreter::dispatcher::run_program_durably(
            &mut program,
            64,
            Arc::new(Counting::default()),
            committer,
            0,
            &mut || {},
        );
        let Err(refused) = ran else {
            panic!("a run whose storage refuses its commits ends with an error: {source}");
        };
        assert!(
            refused.to_string().contains("the disk is full"),
            "the error names the refusal: {refused}"
        );
    }

    /// Storage that commits its first `after` commits and fails every later one.
    struct RefusesAfter {
        commits: std::sync::atomic::AtomicUsize,
        after: usize,
    }

    impl super::committer::CheckpointStorage for RefusesAfter {
        fn open(
            &self,
            _: u64,
        ) -> Result<std::collections::HashMap<super::CheckpointKey, Vec<u8>>, super::CheckpointError>
        {
            Ok(std::collections::HashMap::new())
        }

        fn commit(
            &self,
            _: super::records::CheckpointFile,
            _: Vec<super::records::Batch>,
        ) -> Result<(), super::CheckpointError> {
            if self
                .commits
                .fetch_add(1, std::sync::atomic::Ordering::SeqCst)
                < self.after
            {
                return Ok(());
            }
            Err(super::CheckpointError::Storage("the disk is full".into()))
        }
    }

    /// A refusal in the middle of a run ends it, with the refusal or with its answer where the
    /// run needed no later commit, and never leaves it waiting. Probes each commit count through
    /// 24 under the workers `CAMBRA_LOCAL_DOP` names.
    #[rstest::rstest]
    #[case::two_writers_replying(indoc::indoc! {"
        out: Feed(_)
        pool: Cell(Int) := 100
        for x in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]:
            with begin():
                pool := pool - x
                out << pool
        for y in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]:
            with begin():
                pool := pool + 10 * y
                out << pool
        out
    "})]
    #[case::a_loop(indoc::indoc! {"
        total := 0
        for x in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]:
            total += x
        total
    "})]
    fn a_refusal_mid_run_ends_the_run(#[case] source: &'static str) {
        for after in 0..24 {
            let (sent, received) = std::sync::mpsc::channel();
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn(move || {
                    let mut ctx = crate::ccl::context::GlobalContext::default();
                    let loaded = crate::ccl::load::LoadedProgram::test(source);
                    let mut program =
                        crate::ccl::context::compile_program(&mut ctx, &loaded, Box::new(|| {}))
                            .unwrap_or_else(|errors| panic!("{source} compiles: {errors:?}"));
                    let committer = Arc::new(CheckpointCommitter::new(Arc::new(RefusesAfter {
                        commits: Default::default(),
                        after,
                    })));
                    let ran = crate::interpreter::dispatcher::run_program_durably(
                        &mut program,
                        1,
                        Arc::new(Counting::default()),
                        committer,
                        0,
                        &mut || {},
                    );
                    let _ = sent.send(ran.err().map(|refused| refused.to_string()));
                })
                .expect("the run's thread starts");
            match received.recv_timeout(std::time::Duration::from_secs(60)) {
                Ok(Some(refused)) => assert!(
                    refused.contains("the disk is full"),
                    "the error names the refusal: {refused}"
                ),
                Ok(None) => {}
                Err(_) => panic!("a run refused after {after} commits ends: {source}"),
            }
        }
    }

    /// A sink that counts the answers it is sent.
    #[derive(Default)]
    struct Counting(std::sync::atomic::AtomicUsize);

    impl crate::interpreter::DataSink for Counting {
        fn process(
            &self,
            _: &crate::interpreter::Tile,
        ) -> Result<(), crate::interpreter::SinkError> {
            self.0.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            Ok(())
        }
    }

    /// A sink that fails its first write.
    #[derive(Default)]
    struct FailsOnce(std::sync::atomic::AtomicUsize);

    impl crate::interpreter::DataSink for FailsOnce {
        fn process(
            &self,
            _: &crate::interpreter::Tile,
        ) -> Result<(), crate::interpreter::SinkError> {
            match self.0.fetch_add(1, std::sync::atomic::Ordering::SeqCst) {
                0 => Err(crate::interpreter::SinkError(
                    "the first write fails".to_owned(),
                )),
                _ => Ok(()),
            }
        }
    }

    /// A completion whose terminal send fails leaves the consumer to complete again, and the
    /// next completion sends the tile.
    #[test]
    fn a_completion_whose_send_fails_sends_again() {
        use crate::interpreter::sinks::{DoneNotifier, SinkConsumer};
        let sink = Arc::new(FailsOnce::default());
        let (mut done, _signalled) = DoneNotifier::create(1);
        let (consumer, slot) = SinkConsumer::new(sink.clone(), done.remove(0));
        let producer = memo_root()
            .write()
            .expect("no test panics")
            .take()
            .expect("the root holds its producer");
        *slot.write().expect("no test panics") = Some(producer);
        release_whole(&slot);
        assert!(consumer.complete().is_err(), "the first send fails");
        consumer
            .complete()
            .expect("the second completion sends the tile");
        assert_eq!(sink.0.load(std::sync::atomic::Ordering::SeqCst), 2);
    }

    /// A `main` output that sends its answer at its finish records no release before the send,
    /// so its consumes make nothing durable that would let the memo reclaim a row. The finish's
    /// record holds the whole release with the send, and a run started from it sends nothing.
    #[test]
    fn a_main_output_records_its_release_with_its_send() {
        use crate::interpreter::tile_operators::{Breaker as _, SinkBreaker};
        let finish = |breaker: SinkBreaker| {
            let dispatcher = crate::interpreter::dispatcher::Dispatcher::new(vec![vec![]], 1);
            breaker.finish(
                InputId::ONLY,
                &mut dispatcher.pushes(crate::interpreter::dispatcher::PipelineId(0)),
            );
        };
        let root = memo_root();
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
            .expect("a committer over empty storage opens");
        let sink = Arc::new(Counting::default());
        let breaker = SinkBreaker::main(root.clone(), sink.clone()).unwrap();
        breaker.consume_in_pipeline(InputId::ONLY, first_row());
        let step = |durable_run: &DurableRun| {
            committer.flush();
            assert!(
                durable_run.failure().is_none(),
                "the committer takes every write"
            );
        };
        step(&durable_run);
        assert!(
            memo_reclaimed(&root).is_empty(),
            "a consume records no release of a row it has not sent"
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
        step(&durable_run);
        assert!(
            memo_reclaimed(&root).subsumes(&first_row()),
            "the finish's record holds the release"
        );
        drop(durable_run);

        let recovered = memo_root();
        let _durable_run = DurableRun::start(
            Arc::new(committer.crashed()),
            0,
            std::slice::from_ref(&recovered),
        )
        .expect("the storage opens again");
        let sink = Arc::new(Counting::default());
        finish(SinkBreaker::main(recovered, sink.clone()).unwrap());
        assert_eq!(
            sink.0.load(std::sync::atomic::Ordering::SeqCst),
            0,
            "a run after the recorded send sends nothing"
        );
    }

    /// What the producer `root` holds has released: the logical release its consumer and the
    /// dispatcher read.
    fn root_released(root: &ProducerSlot) -> TileGuard {
        let slot = root.read().expect("no test panics");
        slot.as_ref()
            .expect("the root holds its producer")
            .obsolete_guard()
    }

    /// The release the latest record of `root` holds.
    fn root_recorded(root: &ProducerSlot) -> TileGuard {
        let slot = root.read().expect("no test panics");
        slot.as_ref()
            .and_then(|producer| producer.base().capture.get().cloned())
            .expect("a durable run captures its root")
            .recorded_release()
    }

    /// A batching sink's breaker releases each answer at once: the root reads it as released.
    /// The memo beneath reclaims the answer's rows only once the sink acknowledges the send and a
    /// durable record holds the release: neither the commit of the consume's record nor the
    /// acknowledgement alone passes the release on.
    #[test]
    fn a_batching_sink_releases_at_once_and_its_holder_reclaims_after_commit_and_acknowledgement() {
        use crate::interpreter::tile_operators::SinkBreaker;
        let root = memo_root();
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
            .expect("a committer over empty storage opens");
        let sink = Arc::new(Batching::default());
        let breaker = SinkBreaker::new(root.clone(), sink.clone()).unwrap();
        breaker.consume_in_pipeline(InputId::ONLY, first_row());
        assert!(
            root_released(&root).subsumes(&first_row()),
            "the consume releases its answer at once"
        );
        committer.flush();
        assert!(durable_run.failure().is_none());
        assert!(
            !root_recorded(&root).subsumes(&first_row()),
            "the record holds no release the sink has not acknowledged"
        );
        assert!(
            !memo_reclaimed(&root).subsumes(&first_row()),
            "the commit alone passes nothing on"
        );

        // The sink acknowledges the first send. The breaker reads the count at its next send.
        sink.acknowledge_through(1);
        breaker.consume_in_pipeline(InputId::ONLY, second_row());
        assert!(
            root_recorded(&root).subsumes(&first_row()),
            "the record written after the acknowledgement holds the release"
        );
        assert!(
            !memo_reclaimed(&root).subsumes(&first_row()),
            "the acknowledgement alone passes nothing on"
        );
        committer.flush();
        assert!(
            memo_reclaimed(&root).subsumes(&first_row()),
            "a durable record holds the acknowledged release"
        );
        assert!(
            !memo_reclaimed(&root).subsumes(&second_row()),
            "the second send is not acknowledged"
        );

        // The finish flushes the sink, so its record holds every send.
        finish(&breaker);
        committer.flush();
        assert!(
            memo_reclaimed(&root).subsumes(&second_row()),
            "the finish's record holds every send"
        );
    }

    /// A crash after the commit of the root's record and before the sink acknowledges the send
    /// leaves the send's release out of the record. The recovered run sends the answer's rows
    /// again, and the memo still holds them.
    #[test]
    fn a_crash_before_the_acknowledgement_sends_the_answer_again() {
        use crate::interpreter::tile_operators::SinkBreaker;
        let root = memo_root();
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
            .expect("a committer over empty storage opens");
        let lost = Arc::new(Batching::default());
        let breaker = SinkBreaker::new(root.clone(), lost.clone()).unwrap();
        breaker.consume_in_pipeline(InputId::ONLY, first_row());
        assert_eq!(lost.keys(), [Value::UInt(0)]);
        committer.flush();
        assert!(durable_run.failure().is_none());
        // The crash: the sink loses its batch, and the process its graph.
        drop((breaker, durable_run, root));

        let recovered = memo_root();
        let _durable_run = DurableRun::start(
            Arc::new(committer.crashed()),
            0,
            std::slice::from_ref(&recovered),
        )
        .expect("the storage opens again");
        assert!(
            !root_released(&recovered).subsumes(&first_row()),
            "recovery replays no release the sink did not acknowledge"
        );
        let sink = Arc::new(Batching::default());
        let breaker = SinkBreaker::new(recovered.clone(), sink.clone()).unwrap();
        breaker.consume_in_pipeline(InputId::ONLY, universal(&recovered));
        finish(&breaker);
        let sent = sink.keys();
        assert!(
            sent.len() == 2 && sent.contains(&Value::UInt(0)) && sent.contains(&Value::UInt(1)),
            "the recovered run sends the unacknowledged row again, and each row once: {sent:?}"
        );
    }

    /// The capture of `root`'s producer.
    fn root_capture(root: &ProducerSlot) -> Arc<super::Capture> {
        let slot = root.read().expect("no test panics");
        slot.as_ref()
            .and_then(|producer| producer.base().capture.get().cloned())
            .expect("a durable run captures its root")
    }

    /// A `main` output over a batching sink that sends each package's answer releases each answer
    /// at once and records it at the acknowledgement. Its finish releases the region that closes
    /// the output, and the finish's record holds that release with every send.
    #[test]
    fn a_main_output_sending_each_package_over_a_batching_sink_records_everything_at_its_finish() {
        use crate::interpreter::tile_operators::SinkBreaker;
        let root = memo_root();
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let _durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
            .expect("a committer over empty storage opens");
        let sink = Arc::new(Batching::default());
        let breaker = SinkBreaker::main(root.clone(), sink.clone()).unwrap();
        breaker.send_each_package();
        breaker.consume_in_pipeline(InputId::ONLY, first_row());
        breaker.consume_in_pipeline(InputId::ONLY, second_row());
        assert!(
            root_released(&root).subsumes(&second_row()),
            "a consume releases its answer at once"
        );
        assert!(
            !root_recorded(&root).subsumes(&first_row()),
            "the record holds no send the sink has not acknowledged"
        );
        committer.flush();
        assert!(!memo_reclaimed(&root).subsumes(&first_row()));
        finish(&breaker);
        let mut keys = sink.keys();
        keys.dedup();
        assert!(keys.contains(&Value::UInt(0)) && keys.contains(&Value::UInt(1)));
        assert!(
            root_recorded(&root).is_universal(),
            "the finish's record holds every send and the region that closes the output: {:?}",
            root_recorded(&root)
        );
        committer.flush();
        assert!(
            memo_reclaimed(&root).subsumes(&first_row())
                && memo_reclaimed(&root).subsumes(&second_row())
        );
    }

    /// A pause flushes a batching sink and records the sends it leaves unacknowledged, so the
    /// holders reclaim their rows though the next run's breaker holds none of the sends' tokens.
    #[test]
    fn a_pause_records_an_unacknowledged_send() {
        use crate::interpreter::tile_operators::SinkBreaker;
        let root = memo_root();
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let _durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
            .expect("a committer over empty storage opens");
        let sink = Arc::new(Batching::default());
        let breaker = SinkBreaker::new(root.clone(), sink.clone()).unwrap();
        breaker.consume_in_pipeline(InputId::ONLY, first_row());
        assert!(!root_recorded(&root).subsumes(&first_row()));
        breaker.settle_at_pause().expect("the sink takes the flush");
        committer.flush();
        assert!(
            root_recorded(&root).subsumes(&first_row()),
            "the pause's record holds the send"
        );
        assert!(
            memo_reclaimed(&root).subsumes(&first_row()),
            "the pause's record covers the send's token"
        );
    }

    /// A sink's completion after its breaker withheld sends records the terminal tile's release
    /// with the sends', so the root's record holds the whole release.
    #[test]
    fn a_completion_after_withheld_sends_records_the_whole_release() {
        use crate::interpreter::sinks::{DoneNotifier, SinkConsumer};
        use crate::interpreter::tile_operators::SinkBreaker;
        let sink = Arc::new(Batching::default());
        let (mut done, _signalled) = DoneNotifier::create(1);
        let (consumer, root) = SinkConsumer::new(sink.clone(), done.remove(0));
        let producer = memo_root()
            .write()
            .expect("no test panics")
            .take()
            .expect("the root holds its producer");
        *root.write().expect("no test panics") = Some(producer);
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let _durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
            .expect("a committer over empty storage opens");
        let breaker = SinkBreaker::new(root.clone(), consumer.sink()).unwrap();
        breaker.consume_in_pipeline(InputId::ONLY, first_row());
        breaker.consume_in_pipeline(InputId::ONLY, second_row());
        finish(&breaker);
        consumer
            .complete()
            .expect("the sink takes the terminal tile");
        assert!(root_capture(&root).sent_terminal());
        assert!(
            root_recorded(&root).is_universal(),
            "the completion's record holds the terminal tile's release: {:?}",
            root_recorded(&root)
        );
    }

    /// A send acknowledged before its consume issues the release is in every record written from
    /// then on, so the record whose commit covers the send's token holds the release, and so does
    /// every later one, whatever another consume withholds in between.
    #[test]
    fn a_send_acknowledged_before_its_release_is_issued_stays_in_the_record() {
        let root = memo_root();
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let _durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
            .expect("a committer over empty storage opens");
        let capture = root_capture(&root);
        let slot = root.read().expect("no test panics");
        let producer = slot.as_ref().expect("the root holds its producer");
        // Consume A sends key 0, and the sink acknowledges the send at once.
        let a = super::begin(&**producer).expect("a durable run captures its root");
        let token = capture.withhold(&first_row());
        capture.acknowledge(&[token]);
        // Another operation on the root ends before A issues its release.
        let other = super::begin(&**producer).expect("a durable run captures its root");
        other.end_root(&**producer);
        assert!(
            root_recorded(&root).subsumes(&first_row()),
            "the record that covers A's send token holds A's release"
        );
        // Consume B withholds key 1 before A issues its release.
        capture.withhold(&second_row());
        let mut tokens = super::current();
        tokens.push(token);
        super::as_issued(tokens, || producer.release(first_row()));
        a.end_root(&**producer);
        drop(slot);
        assert!(
            root_recorded(&root).subsumes(&first_row()),
            "A's own record holds its release"
        );
        committer.flush();
        assert!(memo_reclaimed(&root).subsumes(&first_row()));
    }

    /// A holder the start did not gate reclaims a release at once, before any record covers it.
    /// A pass that reaches one panics.
    #[test]
    #[should_panic(
        expected = "a durable run gates every data holder and transaction store at its \
                               start, and creates none after it: Memo"
    )]
    fn a_pass_refuses_a_holder_the_start_did_not_gate() {
        let root = memo_root();
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let durable_run = DurableRun::start(committer, 0, std::slice::from_ref(&root))
            .expect("a committer over empty storage opens");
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
        durable_run.pass_over(&[root, late]);
    }

    /// A sink's completion sends its terminal tile as an operation on the root, so the root's
    /// record holds the send with the release, and a run started from it sends the sink nothing.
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
        let committer = Arc::new(CheckpointCommitter::in_memory());
        let sink = Arc::new(Counting::default());
        let (first, root) = consumer(sink.clone());
        let durable_run = DurableRun::start(committer.clone(), 0, std::slice::from_ref(&root))
            .expect("a committer over empty storage opens");
        release_root(&root, universal(&root));
        first.complete().expect("the sink takes the terminal tile");
        assert_eq!(sink.0.load(std::sync::atomic::Ordering::SeqCst), 1);
        committer.flush();
        assert!(
            durable_run.failure().is_none(),
            "the committer takes every write"
        );
        drop(durable_run);

        let sink = Arc::new(Counting::default());
        let (recovered, root) = consumer(sink.clone());
        let _durable_run = DurableRun::start(
            Arc::new(committer.crashed()),
            0,
            std::slice::from_ref(&root),
        )
        .expect("the storage opens again");
        assert!(
            root.read()
                .expect("no test panics")
                .as_ref()
                .and_then(|producer| producer.base().capture.get())
                .is_some_and(|capture| capture.sent_terminal()),
            "the sink's record holds the send"
        );
        recovered
            .complete()
            .expect("the sink takes the terminal tile");
        assert_eq!(
            sink.0.load(std::sync::atomic::Ordering::SeqCst),
            0,
            "a run after the recorded send sends the sink nothing"
        );
    }
}
