//! The records a run's checkpoints are written as, and the errors their storage answers; no
//! breaker sees either.

/// A batch's log sequence number (LSN): its place in the order a committer makes batches durable.
/// A batch is durable once the committer's
/// [`durable_through`](super::CheckpointCommitter::durable_through) has reached its LSN, and every
/// batch with an earlier LSN is durable with it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Lsn(pub(super) u64);

/// Which open of the storage a committer's batches come from. A committer refuses its batches once
/// another committer's open of the same storage has replaced its fence, so a process that another
/// one has replaced writes nothing.
#[derive(Clone, Copy)]
pub(crate) struct Fence(pub(super) u64);

/// What a checkpoint record is of: a breaker, by its position in the durable run's walk of the
/// graph (`crate::interpreter::durability`), or a sink, by its root's index among the run's roots.
#[derive(Debug, PartialEq, Eq, Hash)]
#[cfg_attr(test, derive(Clone))]
pub(crate) enum CheckpointKey {
    Breaker(usize),
    /// A sink's record, by the index of the root it pulls among the run's roots.
    Sink(usize),
}

/// Records that become durable together, each the latest checkpoint of its key.
pub(crate) type Batch = Vec<(CheckpointKey, Vec<u8>)>;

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
    /// The committer has stopped: its storage panicked in a commit
    /// ([`CheckpointCommitter`](super::CheckpointCommitter)).
    Stopped,
    /// The storage failed, as the message says. The writer commits nothing after
    /// it.
    #[expect(dead_code, reason = "no storage fails until a storage on disk exists")]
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
            Self::Mismatch(message) => write!(
                f,
                "the checkpoint storage's records do not fit this program: {message}"
            ),
            Self::Stopped => write!(f, "the checkpoint committer stopped"),
            Self::Storage(message) => write!(f, "the checkpoint storage failed: {message}"),
        }
    }
}

/// Check that `batch` holds a record and names each key once, as
/// [`CheckpointCommitter::write`](super::CheckpointCommitter::write) requires.
pub(super) fn check_batch(batch: &Batch) {
    assert!(!batch.is_empty(), "a batch holds a record");
    assert!(
        batch
            .iter()
            .enumerate()
            .all(|(at, (key, _))| batch[..at].iter().all(|(earlier, _)| earlier != key)),
        "a batch holds one record per key"
    );
}
