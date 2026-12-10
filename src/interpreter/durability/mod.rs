//! Checkpoints written to a [`CheckpointCommitter`], and the release gate that holds a data
//! holder's release until a checkpoint covering it is durable (`docs/durability.md`,
//! "Checkpoints").
//!
//! A [`CheckpointCommitter`] writes to a [`committer::CheckpointStorage`] through threads of its
//! own: a write queues its batch in its file's lane and returns, and a thread commits the batches
//! queued in a lane since its last commit in one commit. A store that no other store encloses, each
//! breaker in no group, and each root write to a file of their own ([`records::CheckpointFile`]).
//! The groups of the stores one store encloses write to that store's file. Threads commit
//! different files at the same time. The storage on disk is a
//! [`redb_storage::RedbStorage`], a directory of redb files that each keep the latest record of
//! each of their keys and make each commit one durable write transaction.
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
//! then, wait for a gate. No consume waits on those: the one producer whose progress waits on a
//! reclaim, a transaction drive, has no gate. The drive waits on its readers' releases, which reach
//! it through the writer and the body; a gate passes a release on only in a pass, after a commit or
//! at the commit thread's retry, so a release on that path that met a gated holder would hold the
//! drive back until the next pass. The writer acknowledges, so the holders only it reaches have no gate.
//! Nothing checks that the body holds no gated holder on a reader's path to the drive: a commit
//! store has the drive beneath it through the writer, so a check of what lies beneath a gated
//! holder does not tell that path apart.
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
//! the step that issues it, and a gate passes a release on only in a later pass. A durable run
//! gates each transaction store's publication instead ([`BreakingProducer::gate_publication`]). The
//! store publishes a commit, and acknowledges it to its writer, only once the store's record of the
//! commit is durable. `docs/durability.md` has the commit operator acknowledge a commit once the
//! decision's entry in the observation log is durable. A run keeps no observation log, so the batch
//! that holds the store's record of the commit takes the entry's place. The store's record holds
//! each commit it has not acknowledged, so a recovered store acknowledges a commit whose
//! acknowledgement a crash cut off. The drive's finish does not wait for the body's release of the
//! attempt's row. A writer's step that leaves a commit unpublished waits until the store's record
//! is durable, then publishes (`WriterPhase::publish_durable`), so the step blocks its worker for
//! the commit of that record.
//!
//! A transaction drive is a holder with no gate ([`Holding::Ungated`]).
//! Reclaiming a row releases nothing upstream: the drive releases its source at an item's
//! acknowledgement, which the store's group batch records. A durable prefix can hold a reader's
//! record that needs a row the drive has reclaimed, where the reader's release landed after the
//! reader's latest durable copy. A recovered drive emits an attempt again for every item it has not
//! finished, so the reader reads the row again. A gate there would delay the drive's next item until
//! the next pass, a commit or a retry later, and the drive would stall in between.
//!
//! A checkpoint record holds, per breaker, its identity, the guard it released to each input it
//! visits, or a part of its state ([`Checkpointed::encode_unkeyed`],
//! [`Checkpointed::keyed_parts`]), each under its own key. Per root it holds the guard its sink
//! released and whether the run sent the output its terminal answer. A sink's breaker releases only
//! the tiles the sink has made durable (`SinkBreaker`, `docs/durability.md`, "Sinks persist their
//! release"), so a sink's record covers no row that is not durable. Nothing else crosses. A copy
//! writes the parts a breaker changed and deletes the parts it dropped
//! ([`Checkpointed::take_changes`]), so the storage holds one record per part the breaker holds
//! (`docs/durability.md`, "Parts"). Recovery decodes every breaker's parts, then installs them
//! ([`Checkpointed::decode_parts`], [`Checkpointed::install_parts`]). The first run's plan rebuilds the dispatcher and every queue.
//! The releases the start issues rebuild every other producer's `obsolete_guard`, every fan-out's
//! slot guards and the releases each source records per reader.
//!
//! The replay rebuilds a reader's position on a fan-out from the slot's whole release, which can
//! name a lower position than the run reached (`FanOutShared::recovered`). Only a reload's handover
//! reads that position, and a durable run never reloads: only tests start one, and none of them
//! reloads. A build with debug assertions checks that nothing reads a position the replay rebuilt.
//!
//! A breaker recovered from an older checkpoint may have emitted output after it that its readers
//! took and released. Recovery replays those releases. A breaker whose output is a function of its
//! state and its replayed input renders that output again unchanged. A transaction drive's is not:
//! the row it emits for an attempt carries the store's frontier at the emit. The drive does not get
//! back the rows or the `latest_emit` it had after its checkpoint. It learns from the replayed
//! releases which attempts its readers released
//! ([`ReaderEvent::Released`])
//! and emits its next attempt past them.
//!
//! A reader whose record took less than its holder pushed it takes the rest again, from the
//! holder: the reader's gate kept the holder from reclaiming it. Once every recorded release is
//! replayed, each breaker restored from its record owes its readers the part of its final guard a
//! push spells, less what they released whole ([`owed_by`]). A loop's round and a transaction writer's attempt deliver what the
//! breakers of their body owe, less what their pipelines have pushed in the plan, and record it as
//! pushed (`Body::deliver_owed`). A reader takes the arrivals whose rows its input has not
//! released. A reader's region waits until every pipeline it reads is quiescent and no other
//! waiting region is for a pipeline upstream of it (`Body::take_ready_redelivered`). A reader that
//! also reads a pipeline the same delivery feeds would otherwise consume before that pipeline has
//! consumed its region, read part of the region, and leave the position undecided. While a region
//! waits, the body's step waits too. A breaker of the root graph pushes what it owes when the
//! recovered run's plan starts, before any package runs (`push_owed` in `dispatcher/plan.rs`).
//!
//! A nested loop's scope queues a row once the drive's source has delivered it, and a push from
//! before the restore reached a process that is gone. Each plan's body starts a new intake, so when
//! a body is planned, each nested loop is offered the rows that the holders it reads state
//! (`Body::offer_stated_rows`). A nested loop's store owes its own readers what its record decided.
//!
//! A loop's or a transaction's open request is run state and is not written. A recovered run
//! rebuilds it from the breakers. The store's pipeline queues the positions of its input the store
//! has not released, as after a pause (`src/interpreter/design-dispatcher.md`, "Pause and
//! reload"), and a loop's round first runs the position its drive emitted past the store's decided
//! path ([`Drive::emitted_undecided`]).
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
//! - A source's credit does not count the releases its gate holds, so a committer that makes
//!   batches durable slowly grows what each holder keeps instead of slowing the source.
//! - No record holds a release that a non-breaker decides from state it built on a pull. Where no
//!   breaker's or root's release covers it, a recovered holder keeps the region until a later
//!   release does: for a `Converse`, its first release after a pull that reads the region.
//! - A store's drop copies its group without waiting for a member's operations or for a nested
//!   group's pending copy. Where either holds the copy back at that moment, the tokens waiting on
//!   the group stay uncovered, and a gate holding a release that rests on one holds it for good. A
//!   nested store drops only with the graph that holds its enclosing store, so no enclosing copy
//!   waits on a dropped nested store while the run lives.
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
use crate::interpreter::tile_operators::{Drive, ReaderEvent};
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex, PoisonError};

use serde::{Deserialize, Serialize};

#[cfg(debug_assertions)]
pub(crate) use capture::recovering;
pub(crate) use capture::{Capture, Operation, Recovery, as_issued, begin, current, end};
pub(crate) use committer::CheckpointCommitter;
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
                // `run_observed` drops the run, and with it the forwarder's hold on the roots,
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
        let mut records = committer.open(program)?;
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
        // A start over storage that holds no record recovers nothing, so no breaker is told it
        // recovered (`Checkpointed::recovered`).
        let recovers =
            breakers.iter().any(Option::is_some) || roots_written.iter().any(Option::is_some);
        log::info!(
            "durable run starts from {} of {} breaker records and {} of {} sink records",
            breakers.iter().flatten().count(),
            breakers.len(),
            roots_written.iter().flatten().count(),
            roots_written.len()
        );
        // A fan-out a replayed release reaches marks itself recovered (`FanOutShared::recovered`).
        let recovery = Recovery::enter();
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
        if recovers {
            assert!(
                walk_roots(roots, &mut |breaker| breaker.recovered()),
                "{complete}"
            );
        }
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
        // Every release is replayed, so what each restored breaker still owes its readers is
        // fixed: a round or an attempt delivers it to the readers that lack it
        // (`docs/durability.md`, "Redelivery after a restore").
        let mut at = 0;
        assert!(
            walk_roots(roots, &mut |breaker| {
                if recovered[at].is_some() {
                    breaker.base().owe(owed_by(breaker));
                }
                at += 1;
            }),
            "{complete}"
        );
        drop(recovery);
        // Each breaker's and root's capture starts from its record, or, with none, from what it
        // had issued and its state at the start, which recovery needs no record of.
        let recorder = Arc::new(capture::Recorder::new(committer.clone()));
        let mut captures = Vec::new();
        // Each store's capture, by the store's address, which its members join, and the addresses
        // of the stores some path reaches beneath it.
        let mut heads: Vec<(usize, Arc<Capture>, HashSet<usize>)> = Vec::new();
        let grouped = walk_roots_grouped(roots, &mut |breaker, group| {
            let at = captures.len();
            let capture = Capture::breaker(
                &recorder,
                at,
                identities[at].clone(),
                breaker,
                recovered[at].take(),
            );
            match group {
                Group::None => {}
                Group::Head {
                    store,
                    enclosing,
                    beneath,
                } => {
                    store.join_durable_run();
                    match enclosing.first() {
                        None => capture.join(store, None),
                        Some(outermost) => capture.join_nested(
                            store,
                            &heads
                                .iter()
                                .find(|(at, _, _)| at == outermost)
                                .expect("a walk reaches a store before the stores it encloses")
                                .1,
                        ),
                    }
                    heads.push((
                        store_address(store),
                        capture.clone(),
                        beneath.cloned().unwrap_or_default(),
                    ));
                }
                Group::Member(store) => {
                    let head = heads
                        .iter()
                        .find(|(at, _, _)| *at == store_address(store))
                        .map(|(_, head, _)| head.clone())
                        .expect("a walk reaches a store before the breakers beneath it");
                    capture.join(store, Some(head));
                }
            }
            assert!(
                breaker.base().capture.set(capture.clone()).is_ok(),
                "a walk visits {} once",
                breaker.name()
            );
            captures.push(capture);
        });
        assert!(grouped, "{complete}");
        // A group's batch follows the batches of the groups its record rests on only where they
        // share a file and its copy waits for theirs (`Operation::end_group`). Its record rests on
        // the answer of every store some path reaches beneath it, whether or not that store's
        // group is enclosed on every path, so the copy waits for each of them that shares its
        // file (`Capture::enclose`).
        let reads = |above: &(usize, Arc<Capture>, HashSet<usize>),
                     below: &(usize, Arc<Capture>, HashSet<usize>)| {
            above.2.contains(&below.0)
        };
        // A store's depth is how many stores read it beneath them. A store that reads another
        // beneath it is shallower than it, so ordering by depth puts the outermost first.
        let depth = |of: &(usize, Arc<Capture>, HashSet<usize>)| {
            heads.iter().filter(|above| reads(above, of)).count()
        };
        for head in &heads {
            let mut nested: Vec<&(usize, Arc<Capture>, HashSet<usize>)> =
                heads.iter().filter(|below| reads(head, below)).collect();
            nested.sort_by_key(|below| depth(below));
            let mut enclosing: Vec<&(usize, Arc<Capture>, HashSet<usize>)> =
                heads.iter().filter(|above| reads(above, head)).collect();
            enclosing.sort_by_key(|above| std::cmp::Reverse(depth(above)));
            if !nested.is_empty() || !enclosing.is_empty() {
                head.1.enclose(
                    nested
                        .into_iter()
                        .map(|(_, nested, _)| nested.clone())
                        .collect(),
                    enclosing
                        .into_iter()
                        .map(|(_, above, _)| Arc::downgrade(above))
                        .collect(),
                );
            }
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
/// [`Pass::Enclosing`] gathers which stores enclose every path to each producer, and
/// [`Pass::Visit`] calls `visit` with each breaker's place in a store's group ([`Group`]).
fn walk(
    producer: &dyn TileProducer,
    stores: &[&StoreCell],
    head: bool,
    pass: &mut Pass<'_>,
) -> bool {
    if producer.recurrence_of().is_some() {
        return true;
    }
    if let Some(read) = producer.store_read() {
        let address = store_address(&read.store);
        pass.edge_to(address, true);
        if !pass.reach(address, stores) {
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
        pass.enter(address);
        let complete = walk(store.untouched(), &within, true, pass);
        pass.leave();
        return complete;
    }
    if let Some(handle) = producer.shared_breaker() {
        return walk(&**handle, stores, head, pass);
    }
    let address = address_of(producer);
    pass.edge_to(address, false);
    if !pass.reach(address, stores) {
        return true;
    }
    if let Pass::Visit {
        enclosing,
        beneath,
        visit,
        ..
    } = pass
        && let Some(breaker) = producer.as_breaking()
    {
        let enclosing: Option<&HashMap<usize, Vec<usize>>> = *enclosing;
        let group = match (head, enclosing) {
            (true, _) => {
                let store = stores.last().expect("a store's head is beneath it");
                Group::Head {
                    store,
                    enclosing: enclosing
                        .map_or(&[][..], |enclosing| &enclosing[&store_address(store)]),
                    beneath: beneath.and_then(|beneath| beneath.get(&store_address(store))),
                }
            }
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
    pass.enter(address);
    let mut complete = true;
    complete &= producer.try_visit_input_producers(&mut |_, input| {
        complete = complete && walk(input, stores, false, pass);
    });
    pass.leave();
    complete
}

/// The edges between the producers and stores a [`walk`] reaches, by address, which
/// [`Pass::Enclosing`] gathers to find every store some path reaches beneath each store.
#[derive(Default)]
struct Reaches {
    /// Each producer's or store's inputs, by address, from every reach of it, including a reach
    /// the walk does not go on beneath.
    edges: HashMap<usize, HashSet<usize>>,
    /// The addresses of the stores.
    stores: HashSet<usize>,
    /// The producers and stores the walk is beneath now, innermost last.
    path: Vec<usize>,
}

impl Reaches {
    /// Per store, every other store that some path reaches beneath it.
    fn beneath_stores(&self) -> HashMap<usize, HashSet<usize>> {
        self.stores
            .iter()
            .map(|&store| {
                let mut seen: HashSet<usize> = HashSet::new();
                let mut next: Vec<usize> = self
                    .edges
                    .get(&store)
                    .into_iter()
                    .flatten()
                    .copied()
                    .collect();
                while let Some(at) = next.pop() {
                    if seen.insert(at) {
                        next.extend(self.edges.get(&at).into_iter().flatten().copied());
                    }
                }
                let beneath: HashSet<usize> = seen.intersection(&self.stores).copied().collect();
                debug_assert!(
                    !beneath.contains(&store),
                    "no store reads beneath itself: a store in its own nested set never writes \
                     its copy"
                );
                (store, beneath)
            })
            .collect()
    }
}

/// What a [`walk`] does at each producer and store it reaches.
enum Pass<'p> {
    /// Gather, per producer and store address, the stores that enclose every path the walk
    /// reaches it by, outermost first. A breaker joins the group of the innermost of them. A
    /// breaker of a loop's body that a nested loop's body also reads, such as the loop's position,
    /// is beneath the nested loop's store on one path and not on another, so it joins the loop's
    /// group. A producer reached again with fewer enclosing stores is walked again, so the
    /// producers beneath it lose those stores too.
    ///
    /// It also gathers the edges between every producer and store it reaches ([`Reaches`]), from
    /// which [`walk_roots_grouped`] finds every store that some path reaches beneath each store.
    /// A producer reached again is not walked again, so the edges beneath it come from its first
    /// reach.
    Enclosing {
        enclosing: &'p mut HashMap<usize, Vec<usize>>,
        reaches: &'p mut Reaches,
    },
    /// Call `visit` on each breaker once, in the group of the innermost store that `enclosing`
    /// names for it. Without `enclosing`, every breaker but a store is in [`Group::None`].
    Visit {
        enclosing: Option<&'p HashMap<usize, Vec<usize>>>,
        beneath: Option<&'p HashMap<usize, HashSet<usize>>>,
        seen: &'p mut HashSet<usize>,
        visit: &'p mut dyn FnMut(&dyn BreakingProducer, Group<'_>),
    },
}

impl Pass<'_> {
    /// Record, in [`Pass::Enclosing`], that the producer or store the walk is beneath reaches the
    /// one at `address`.
    fn edge_to(&mut self, address: usize, store: bool) {
        if let Pass::Enclosing { reaches, .. } = self {
            if store {
                reaches.stores.insert(address);
            }
            if let Some(&from) = reaches.path.last() {
                reaches.edges.entry(from).or_default().insert(address);
            }
        }
    }

    /// Enter the producer or store at `address`, in [`Pass::Enclosing`].
    fn enter(&mut self, address: usize) {
        if let Pass::Enclosing { reaches, .. } = self {
            reaches.path.push(address);
        }
    }

    /// Leave the producer or store [`enter`](Self::enter) entered last.
    fn leave(&mut self) {
        if let Pass::Enclosing { reaches, .. } = self {
            reaches.path.pop();
        }
    }

    /// Record a reach of the producer or store at `address` beneath `stores`. Answers whether the
    /// walk goes on beneath it.
    fn reach(&mut self, address: usize, stores: &[&StoreCell]) -> bool {
        match self {
            Pass::Enclosing { enclosing, .. } => {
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
enum Group<'a> {
    /// Beneath no store.
    None,
    /// The store itself, and the addresses of the stores that enclose every path to it, outermost
    /// first ([`Pass::Enclosing`]). Its group's records are in the file of the outermost of them,
    /// or in the store's own where none does (`capture::Capture::file`).
    ///
    /// `beneath` names every store that some path reaches beneath it, `None` where none does. A
    /// store's copy waits for the pending copies of those of them that share its file.
    Head {
        store: &'a StoreCell,
        enclosing: &'a [usize],
        beneath: Option<&'a HashSet<usize>>,
    },
    /// Beneath the store, above the next one.
    Member(&'a StoreCell),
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

/// What `breaker`, restored from its record, owes its readers once every recorded release is
/// replayed (`docs/durability.md`, "Redelivery after a restore"): the part a push spells
/// ([`spelled_part`]) of its final guard less what its readers released whole, the region a push
/// of its completed output would name. A breaker's own final guard need not leave out what its
/// readers released, so the release is taken out here too. A breaker no pipeline reads owes
/// nothing.
///
/// [`spelled_part`]: crate::interpreter::tile_operators::spelled_part
fn owed_by(breaker: &dyn BreakingProducer) -> TileGuard {
    if breaker.base().downstream.is_none() {
        return breaker.tiling().empty_guard();
    }
    let held = crate::interpreter::tile_operators::held_after_release(
        breaker.final_guard(),
        &breaker.obsolete_guard(),
        breaker.tiling(),
    );
    let owed = crate::interpreter::tile_operators::spelled_part(&held)
        .unwrap_or_else(|| breaker.tiling().empty_guard());
    // The final guard closes what is complete over the breaker's tiling, keeping the ends of the
    // rows it holds, so the owed region lies in that closure rather than in the complete region.
    debug_assert!(
        breaker
            .complete()
            .closed_keeping_row_ends(breaker.tiling())
            .subsumes(&owed),
        "{} owes only what it holds complete: {owed:?}",
        breaker.name()
    );
    owed
}

/// [`owed_by`], for a test that seeds a breaker as recovery does.
#[cfg(test)]
pub(crate) fn owed_by_for_test(breaker: &dyn BreakingProducer) -> TileGuard {
    owed_by(breaker)
}

/// [`walk_roots`], for a test that reads what recovery left in each breaker.
#[cfg(test)]
pub(crate) fn walk_roots_for_test(
    roots: &[ProducerSlot],
    visit: &mut dyn FnMut(&dyn BreakingProducer),
) -> bool {
    walk_roots(roots, visit)
}

/// [`walk`] beneath every root, in order.
fn walk_roots(roots: &[ProducerSlot], visit: &mut dyn FnMut(&dyn BreakingProducer)) -> bool {
    let mut seen = HashSet::new();
    let mut visit = |breaker: &dyn BreakingProducer, _: Group<'_>| visit(breaker);
    walk_all(
        roots,
        &mut Pass::Visit {
            enclosing: None,
            beneath: None,
            seen: &mut seen,
            visit: &mut visit,
        },
    )
}

/// [`walk_roots`], telling `visit` each breaker's place in a store's group: a first walk gathers
/// the stores that enclose each breaker's paths ([`Pass::Enclosing`]), and a second visits.
fn walk_roots_grouped(
    roots: &[ProducerSlot],
    visit: &mut dyn FnMut(&dyn BreakingProducer, Group<'_>),
) -> bool {
    let mut enclosing = HashMap::new();
    let mut reaches = Reaches::default();
    if !walk_all(
        roots,
        &mut Pass::Enclosing {
            enclosing: &mut enclosing,
            reaches: &mut reaches,
        },
    ) {
        return false;
    }
    let beneath = reaches.beneath_stores();
    let mut seen = HashSet::new();
    walk_all(
        roots,
        &mut Pass::Visit {
            enclosing: Some(&enclosing),
            beneath: Some(&beneath),
            seen: &mut seen,
            visit,
        },
    )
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
        producer.release(guard);
        operation.end_root(&**producer);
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
        let complete =
            super::walk_roots_grouped(std::slice::from_ref(root), &mut |breaker, group| {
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
                    super::Group::Head { store, .. } => Some((index(store), true)),
                    super::Group::Member(store) => Some((index(store), false)),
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
        assert!(
            groups.len() > inner + 1
                && groups[inner + 1..]
                    .iter()
                    .all(|(_, place)| *place == Some((1, false))),
            "the breakers beneath the inner store join the inner group: {groups:?}"
        );
    }

    /// The groups of the stores that the outermost store encloses write to that store's file, so
    /// a crash keeps a prefix of their batches, in the order written. That holds for a loop inside
    /// a loop inside a loop, and for two loops side by side inside one loop. A breaker that no
    /// store encloses writes to a file of its own.
    #[rstest_log::rstest]
    #[case::three_levels(indoc::indoc! {"
        total := 0
        for a in [1, 2]:
            for b in [1, 2, 3]:
                for c in [1, 2]:
                    total += a * b * c
        total
    "})]
    #[case::two_loops_in_one_loop(indoc::indoc! {"
        total := 0
        for a in [1, 2]:
            for b in [1, 2, 3]:
                total += a * b
            for c in [1, 2]:
                total += a * c
        total
    "})]
    fn the_groups_a_store_encloses_write_to_its_file(#[case] source: &str) {
        let (_ctx, root) = compiled_root(source);
        let places = groups(&root);
        let _durable_run = DurableRun::start(
            Arc::new(CheckpointCommitter::in_memory()),
            0,
            std::slice::from_ref(&root),
        )
        .expect("a committer over empty storage opens");
        let mut files = Vec::new();
        assert!(super::walk_roots(
            std::slice::from_ref(&root),
            &mut |breaker| {
                files.push(
                    breaker
                        .base()
                        .capture
                        .get()
                        .expect("a durable run captures every breaker")
                        .file_for_test(),
                );
            }
        ));
        assert_eq!(files.len(), places.len(), "{places:?}");
        let outer = places
            .iter()
            .position(|(_, place)| *place == Some((0, true)))
            .expect("the outer loop's store");
        let outer_file = super::records::CheckpointFile::Group(outer);
        assert_eq!(
            places
                .iter()
                .filter(|(_, place)| matches!(place, Some((_, true))))
                .count(),
            3,
            "three loops have three stores: {places:?}"
        );
        for ((name, place), file) in places.iter().zip(&files) {
            if place.is_some() {
                assert_eq!(*file, outer_file, "{name} in a store's group: {places:?}");
            } else {
                assert_ne!(*file, outer_file, "{name} outside every store: {places:?}");
            }
        }
    }

    /// A loop whose body reads a sibling loop's answer does not compile, so no store of a program
    /// that compiles is read beneath a store that does not enclose it on every path
    /// (`docs/durability.md`, "The committer and the storage"). The test fails once such a program
    /// compiles, and the claim in that section needs a crash test then.
    #[test]
    #[should_panic(expected = "letrec recognition: unhandled history read")]
    fn a_loop_reading_a_sibling_loops_answer_does_not_compile() {
        compiled_root(indoc::indoc! {"
            total := 0
            for x in [1, 2, 3]:
                inner := 0
                for y in [1, 2, 3]:
                    inner += x + y
                for z in [1, 2]:
                    total += inner * z
            total
        "});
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
        pool: Mut(Int, Txn) := 100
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
        pool: Mut(Int, Txn) := 100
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
        let breaker = SinkBreaker::main(root.clone(), sink.clone());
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
        finish(SinkBreaker::main(recovered, sink.clone()));
        assert_eq!(
            sink.0.load(std::sync::atomic::Ordering::SeqCst),
            0,
            "a run after the recorded send sends nothing"
        );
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
