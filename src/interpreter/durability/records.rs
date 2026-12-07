//! The records a run's checkpoints are written as, and the errors their storage answers; no
//! breaker sees either.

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
    /// The storage holds the checkpoints of another program text.
    OtherProgram,
    /// A record cannot be decoded or has no matching breaker or root in the compiled graph.
    Mismatch(std::sync::Arc<str>),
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
/// [`CheckpointCommitter::write`](super::committer::CheckpointCommitter::write) requires.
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
