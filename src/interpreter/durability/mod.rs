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
mod redb_storage;

pub(crate) use gate::ReleaseGate;

#[cfg(test)]
pub(crate) mod disk_cuts;

/// Call only after every checkpoint has been validated and restored. A refused
/// start must leave every version available for ordinary handover.
pub(crate) fn protect_versions(roots: &[crate::interpreter::sinks::ProducerSlot]) {
    for root in roots {
        let producer = root
            .read()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(version) = producer.as_ref().and_then(|p| p.base().version.get()) {
            version.serve();
        }
    }
}
