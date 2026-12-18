//! The records a run's checkpoints are written as, and the errors their storage answers; no
//! breaker sees either.

#[cfg(test)]
use std::collections::HashMap;

/// A physical commit lane selected by storage. Isolated lanes keep the
/// independent crash cuts used by the in-memory storage tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Partition {
    Dedicated(CheckpointFile),
    Data(usize),
}

/// A logical checkpoint owner. All changes to a group travel in a single
/// batch even when several groups share a physical partition.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum CheckpointFile {
    Source(usize),
    Translation(usize),
    /// The file of the group of the breaker at this position, which heads the group or is in none.
    Group(usize),
    /// The file of the root at this index among the run's roots.
    Sink(usize),
}

/// Each mutable record belongs to one logical checkpoint owner.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum CheckpointKey {
    Source(usize),
    Input(usize, [u8; 8]),
    Translation(usize),
    Identity(usize),
    /// The guard the breaker released to each input it visits, in visit order, written where it
    /// moved.
    Released(usize),
    State(usize),
    /// A keyed part belongs to its breaker's state, including the empty key.
    Part(usize, Vec<u8>),
    /// A sink's record, by the index of the root it pulls among the run's roots.
    Sink(usize),
}

impl CheckpointKey {
    /// The position of the breaker the record is of, `None` for a root's.
    #[cfg(test)]
    pub(crate) fn breaker(&self) -> Option<usize> {
        match self {
            Self::Identity(breaker)
            | Self::Released(breaker)
            | Self::State(breaker)
            | Self::Part(breaker, _) => Some(*breaker),
            Self::Source(_) | Self::Input(..) | Self::Translation(_) | Self::Sink(_) => None,
        }
    }
}

/// Records that become durable together.
#[derive(Default)]
pub(crate) struct Batch {
    /// Apply these before point changes in this batch. The inclusive bounds
    /// are physical bytes. Only order-preserving key encodings admit ranges.
    pub(crate) ranges: Vec<(usize, std::ops::RangeInclusive<Vec<u8>>)>,
    /// Each sets its key's latest record, or, as `None`, deletes the key's record.
    pub(crate) writes: Vec<(CheckpointKey, Option<Vec<u8>>)>,
}

impl Batch {
    pub(crate) fn snapshot(
        &mut self,
        id: usize,
        snapshot: crate::interpreter::tile_operators::Snapshot,
    ) {
        self.ranges
            .extend(snapshot.ranges.into_iter().map(|r| (id, r)));
        self.writes.extend(
            snapshot
                .parts
                .into_iter()
                .map(|(key, value)| (CheckpointKey::Part(id, key), value)),
        );
        self.writes
            .push((CheckpointKey::State(id), Some(snapshot.state)));
        self.writes
            .push((CheckpointKey::Released(id), Some(snapshot.guards)));
    }

    /// A batch of `writes` alone.
    pub(crate) fn of(writes: Vec<(CheckpointKey, Option<Vec<u8>>)>) -> Self {
        Self {
            writes,
            ..Self::default()
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.writes.is_empty() && self.ranges.is_empty()
    }
}

/// Why a committer or its storage refuses an open or a batch.
#[derive(Clone, Debug)]
pub(crate) enum CheckpointError {
    /// The storage holds the checkpoints of another program text.
    OtherProgram,
    /// A record cannot be decoded or has no matching breaker or root in the compiled graph.
    Mismatch(std::sync::Arc<str>),
    /// The storage holds records in an encoding this build does not read.
    OtherFormat,
    /// A commit or its after-commit pass panicked and stopped the committer.
    Stopped,
    /// The storage failed, as the message says. The committer commits nothing after it.
    Storage(std::sync::Arc<str>),
}

impl std::fmt::Display for CheckpointError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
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

/// Check that a batch holds a write and names each written key once.
/// [`CheckpointCommitter::write_for`](super::committer::CheckpointCommitter::write_for) requires both.
pub(super) fn check_batch(batch: &Batch) {
    assert!(!batch.is_empty(), "a batch holds a write");
    let mut keys = std::collections::HashSet::new();
    assert!(
        batch.writes.iter().all(|(key, _)| keys.insert(key)),
        "a batch holds one write per key"
    );
}

/// Make `batch` durable in `durable`, as a committer's storage does
/// ([`CheckpointCommitter`](super::committer::CheckpointCommitter)):
/// write each record as its key's latest, and delete each record the batch deletes.
#[cfg(test)]
pub(super) fn make_durable(durable: &mut HashMap<CheckpointKey, Vec<u8>>, batch: Batch) {
    for (owner, bounds) in batch.ranges {
        durable.retain(
            |key, _| !matches!(key, CheckpointKey::Part(i, k) if *i == owner && bounds.contains(k)),
        );
    }
    for (key, record) in batch.writes {
        match record {
            Some(record) => durable.insert(key, record),
            None => durable.remove(&key),
        };
    }
}

/// One namespace for all entries of the run's immutable graph, including
/// entities with no mutable state yet. The low component is the walk index.
pub(super) type CheckpointId = (u8, u64);
pub(super) const BREAKER: u8 = 0;
pub(super) const SINK: u8 = 1;
pub(super) const TRANSLATION: u8 = 2;
pub(super) const SOURCE: u8 = 3;
pub(crate) type Manifest = std::collections::BTreeMap<CheckpointId, Vec<u8>>;
