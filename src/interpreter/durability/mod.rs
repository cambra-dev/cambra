//! The checkpoint committer and the release gate a durable run builds on (`docs/durability.md`,
//! "Checkpoints"). A [`CheckpointCommitter`](committer::CheckpointCommitter) takes batches of
//! records and commits them through background threads to a
//! [`CheckpointStorage`](committer::CheckpointStorage), so no writer waits for storage. A
//! [`ReleaseGate`](gate::ReleaseGate) holds a data holder's releases until the records they rest on
//! are durable. Bound transaction groups use the committer for publication.

#![expect(
    dead_code,
    reason = "the public durable run is still being assembled, and tests leave some helpers \
              unused"
)]

#[cfg(debug_assertions)]
pub(crate) mod abort_point;
pub(crate) mod admission;
pub(crate) mod committer;
mod gate;
pub(crate) mod records;
pub(crate) mod redb_storage;
pub(crate) mod session;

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

/// Bind the transaction groups after graph validation, before placing subscriptions.
/// The durable run owns the committer. Each group consumes a consecutive range of
/// breaker IDs and the store follows its members.
pub(crate) fn bind_transactions(
    committer: std::sync::Arc<committer::CheckpointCommitter>,
    groups: &[(
        crate::interpreter::tile_operators::StoreCell,
        Vec<crate::interpreter::dispatcher::BreakerHandle>,
    )],
) {
    crate::interpreter::commit_operator::ahead::install(committer, groups);
}
