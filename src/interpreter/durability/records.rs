//! The records a run's checkpoints are written as, and the errors their storage answers; no
//! breaker sees either.

#[cfg(test)]
use std::collections::HashMap;

use crate::interpreter::tile_operators::{KeyFilter, Part};

/// Which open of the storage a committer's batches come from. A committer refuses its batches once
/// another committer's open of the same storage has replaced its fence, so a process that another
/// one has replaced writes nothing.
#[derive(Clone, Copy)]
pub(crate) struct Fence(pub(super) u64);

/// Which file of the storage holds a record. A breaker's records are in the file of its group: the
/// file of the store it sits beneath, named by the store's position in the durable run's walk of
/// the graph, or its own where it is in no group (`crate::interpreter::durability::capture`). Each
/// root's record is in a file of its own. A commit makes batches of one file durable, so a group's
/// batch is durable whole, and no two groups or roots share a file.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum CheckpointFile {
    /// The file of the group of the breaker at this position, which heads the group or is in none.
    Group(usize),
    /// The file of the root at this index among the run's roots.
    Sink(usize),
}

/// What a checkpoint record is of: a breaker's identity, the guards it released, or a part of its
/// state, by the breaker's position in the durable run's walk of the graph
/// (`crate::interpreter::durability`), or a sink, by its root's index among the run's roots. A
/// breaker's first copy writes its identity, its released guards and its unkeyed part, so a breaker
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
    /// The position of the breaker the record is of, `None` for a root's.
    #[cfg(test)]
    pub(crate) fn breaker(&self) -> Option<usize> {
        match self {
            Self::Identity(breaker) | Self::Released(breaker) | Self::Part { breaker, .. } => {
                Some(*breaker)
            }
            Self::Sink(_) => None,
        }
    }

    /// The key of `breaker`'s unkeyed part.
    pub(crate) fn unkeyed(breaker: usize) -> Self {
        Self::Part {
            breaker,
            part: Part::Unkeyed,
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

/// Why a committer or its storage refuses an open or a batch.
#[derive(Clone, Debug)]
pub(crate) enum CheckpointError {
    /// A later open has fenced the committer out.
    Fenced,
    /// The storage holds the checkpoints of another program text.
    OtherProgram,
    /// The storage's records do not fit the graph the program compiled to, as the message says: a
    /// record of another breaker than the graph holds at its position, a record no breaker or root
    /// of the graph claims, or a record that does not decode.
    Mismatch(std::sync::Arc<str>),
    /// The storage holds records in an encoding this build does not read.
    OtherFormat,
    /// The committer has stopped: its storage panicked in a commit
    /// ([`CheckpointCommitter`](super::CheckpointCommitter)).
    Stopped,
    /// The storage failed, as the message says. The committer commits nothing after it.
    Storage(std::sync::Arc<str>),
}

impl std::fmt::Display for CheckpointError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Fenced => write!(
                f,
                "a later open of the checkpoint storage fenced this run out"
            ),
            Self::OtherProgram => {
                write!(
                    f,
                    "the checkpoint storage holds the checkpoints of another program"
                )
            }
            Self::OtherFormat => write!(
                f,
                "the checkpoint storage holds records in an encoding this build does not read"
            ),
            Self::Mismatch(message) => write!(
                f,
                "the checkpoint storage's records do not fit this program: {message}"
            ),
            Self::Stopped => write!(f, "the checkpoint committer stopped"),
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

/// Make `batch` durable in `durable`, as a committer's storage does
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
