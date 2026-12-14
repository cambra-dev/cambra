//! The checkpoint committer and the release gate a durable run builds on (`docs/durability.md`,
//! "Checkpoints"). A [`CheckpointCommitter`](committer::CheckpointCommitter) takes batches of
//! records and commits them through background threads to a
//! [`CheckpointStorage`](committer::CheckpointStorage), so no writer waits for storage. A
//! [`ReleaseGate`](gate::ReleaseGate) holds a data holder's releases until the records they rest on
//! are durable. No run uses either yet.

#![expect(
    dead_code,
    reason = "no run writes checkpoints or gates a release yet, and the tests leave parts of both \
              unused"
)]

mod committer;
mod gate;
mod records;

use gate::ReleaseGate;

#[cfg(test)]
pub(crate) mod disk_cuts;
