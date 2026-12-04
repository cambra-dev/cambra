//! The records a run's checkpoints are written as, and the errors their storage answers; no
//! breaker sees either.

#[cfg(test)]
use std::collections::HashMap;

use crate::interpreter::tile_operators::{KeyFilter, Part};

/// A batch's log sequence number (LSN): its place in the order a store makes batches durable. A
/// batch is durable once the store's
/// [`durable_through`](super::CheckpointCommitter::durable_through) has reached its LSN, and every
/// batch with an earlier LSN is durable with it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Lsn(pub(super) u64);

/// Which open of the storage a store's batches come from. A store refuses its batches once another
/// store's open of the same storage has replaced its fence, so a process that another one has
/// replaced writes nothing.
#[derive(Clone, Copy)]
pub(crate) struct Fence(pub(super) u64);

/// What a checkpoint record is of: a breaker's identity, the guards it released, or a part of its
/// state, by the breaker's position in the durable run's walk of the graph
/// (`crate::interpreter::durability`), or a sink, by its root's index among the run's roots. A
/// breaker's first copy writes its identity, its released guards and its whole part, so a breaker
/// with any record has all three.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum CheckpointKey {
    /// The breaker's identity ([`Identity`](super::Identity)), written at its first copy and at a
    /// copy of every part, and checked against the compiled graph at recovery.
    Identity(usize),
    /// The guard the breaker released to each input it visits, in visit order, written where it
    /// moved.
    Released(usize),
    /// A part of a breaker's state, written where it changed.
    Part { breaker: usize, part: Part },
    /// A sink's record, by the index of the root it pulls among the run's roots.
    Sink(usize),
}

impl CheckpointKey {
    /// The key of `breaker`'s whole part.
    pub(crate) fn whole(breaker: usize) -> Self {
        Self::Part {
            breaker,
            part: Part::Whole,
        }
    }
}

/// Records that become durable together: the removals first, then the writes.
#[derive(Default)]
pub(crate) struct Batch {
    /// Each deletes the breaker's keyed records whose keys its filter names.
    pub(crate) removals: Vec<Removal>,
    /// Each sets its key's latest record, or, as `None`, deletes the key's record.
    pub(crate) writes: Vec<(CheckpointKey, Option<Vec<u8>>)>,
}

impl Batch {
    /// A batch of `writes` alone.
    pub(crate) fn of(writes: Vec<(CheckpointKey, Option<Vec<u8>>)>) -> Self {
        Self {
            removals: Vec::new(),
            writes,
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.removals.is_empty() && self.writes.is_empty()
    }
}

/// The deletion of every keyed record of the breaker at `breaker` whose key `covers` names
/// ([`Part::Key`]). The storage reads the breaker's keyed records to find them.
pub(crate) struct Removal {
    pub(crate) breaker: usize,
    pub(crate) covers: KeyFilter,
}

impl Removal {
    /// Whether the removal deletes the record of `key`.
    pub(super) fn deletes(&self, key: &CheckpointKey) -> bool {
        match key {
            CheckpointKey::Part {
                breaker,
                part: Part::Key(key),
            } => *breaker == self.breaker && (self.covers)(key),
            _ => false,
        }
    }
}

/// Why a store refuses an open or a batch.
#[derive(Clone, Debug)]
pub(crate) enum StoreError {
    /// A later open has fenced the writer out.
    Fenced,
    /// The store holds the checkpoints of another program text.
    OtherProgram,
    /// The store's records do not fit the graph the program compiled to, as the message says: a
    /// record of another breaker than the graph holds at its position, a record no breaker or root
    /// of the graph claims, or a record that does not decode.
    Mismatch(std::sync::Arc<str>),
    /// The store holds records in an encoding this build does not read.
    OtherFormat,
    /// The store's writer has stopped: its storage panicked in a commit
    /// ([`CheckpointCommitter`](super::CheckpointCommitter)).
    Stopped,
    /// The storage failed, as the message says. The writer commits nothing after
    /// it.
    Storage(std::sync::Arc<str>),
}

impl std::fmt::Display for StoreError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Fenced => write!(
                f,
                "a later open of the checkpoint store fenced this run out"
            ),
            Self::OtherProgram => {
                write!(
                    f,
                    "the checkpoint store holds the checkpoints of another program"
                )
            }
            Self::OtherFormat => write!(
                f,
                "the checkpoint store holds records in an encoding this build does not read"
            ),
            Self::Mismatch(message) => write!(
                f,
                "the checkpoint store's records do not fit this program: {message}"
            ),
            Self::Stopped => write!(f, "the checkpoint store's writer stopped"),
            Self::Storage(message) => write!(f, "the checkpoint storage failed: {message}"),
        }
    }
}

/// Check that `batch` holds a removal or a write and names each key once in its writes, as
/// [`CheckpointCommitter::write`](super::CheckpointCommitter::write) requires.
pub(super) fn check_batch(batch: &Batch) {
    assert!(!batch.is_empty(), "a batch holds a removal or a write");
    let mut keys = std::collections::HashSet::new();
    assert!(
        batch.writes.iter().all(|(key, _)| keys.insert(key)),
        "a batch holds one write per key"
    );
}

/// Make `batch` durable in `durable`, as a store does
/// ([`CheckpointCommitter`](super::CheckpointCommitter)): delete the records its removals name,
/// write each record as its key's latest, and delete each record the batch deletes.
#[cfg(test)]
pub(super) fn make_durable(durable: &mut HashMap<CheckpointKey, Vec<u8>>, batch: Batch) {
    for removal in &batch.removals {
        durable.retain(|key, _| !removal.deletes(key));
    }
    for (key, record) in batch.writes {
        match record {
            Some(record) => durable.insert(key, record),
            None => durable.remove(&key),
        };
    }
}
