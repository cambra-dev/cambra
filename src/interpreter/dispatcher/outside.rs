//! A store package owns its claim until its durable decisions have been published.

use super::workers::ReservedStore;
use super::{Call, Dispatcher, WorkPackage};
use crate::interpreter::tile_operators::{BreakingProducer, StoreBorrow, StoreCell};

/// A package can wait for storage after its breaker operation and store borrow have ended.
/// Waiting inside either would keep the checkpoint needed for publication from completing.
pub(crate) struct OutsideOperations(());

impl OutsideOperations {
    /// Consuming the reservation ends both the breaker operation and the store borrow
    /// before the caller obtains permission to wait.
    fn after(reserved: ReservedStore<'_>, consume: &mut Call<'_>) -> Self {
        reserved.reach(consume);
        Self(())
    }

    /// A new borrow keeps the permission to wait exclusively until the borrow ends.
    fn borrow<'a>(&'a mut self, store: &'a StoreCell) -> StoreBorrow<'a> {
        store.write()
    }
}

pub(super) fn consume(
    store: &StoreCell,
    dispatcher: &Dispatcher,
    reserved: ReservedStore<'_>,
    package: WorkPackage,
) {
    let pipeline = package.pipeline;
    let mut pushes = dispatcher.pushes(pipeline);
    let mut through = None;
    let mut outside = OutsideOperations::after(reserved, &mut |breaker, input| {
        package.consume(breaker, input, &mut pushes);
        through = breaker
            .as_producer()
            .and_then(|producer| producer.as_transaction_store())
            .and_then(|transaction| transaction.unpublished_through());
    });
    if let Some(through) = through {
        if let Err(refused) = store.wait_durable(&outside) {
            dispatcher.fail_with(refused.to_string());
            // A validation can queue a retry before its storage wait. A failed dispatcher
            // discards the package's pending notifications when they land.
            dispatcher.land(pushes);
            return;
        }
        let held = outside.borrow(store);
        let transaction = held
            .as_transaction_store()
            .expect("only a transaction store holds unpublished commits");
        if transaction.publish_through(&held.issued(), through) {
            transaction.push_output(&mut pushes);
            dispatcher.states[pipeline.0].retire_if_complete(transaction);
        }
    }
    pushes.acknowledge(package);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::dispatcher::{InputId, Next, PipelineId, in_a_run};
    use crate::interpreter::{FunctionGuard, Predicate, TileGuard, Value};

    #[test]
    fn a_refused_store_checkpoint_discards_the_pending_retry() {
        use crate::interpreter::durability::CheckpointCommitter;
        use std::sync::Arc;
        let committer = Arc::new(CheckpointCommitter::in_memory());
        crate::interpreter::commit_operator::with_two_ready_proposals(committer.clone(), |store| {
            let id = PipelineId(0);
            let dispatcher = Dispatcher::new(vec![vec![], vec![id.0]], 1);
            let writers = store
                .read()
                .as_breaking()
                .unwrap()
                .input_tiling(InputId::ONLY);
            dispatcher.queue_for(id, &writers.universal_guard());
            let Next::Package(both) = dispatcher.try_claim(None) else {
                panic!("both writers have a proposal ready for validation")
            };
            committer.fail_commits();
            in_a_run(|| {
                consume(
                    &store,
                    &dispatcher,
                    ReservedStore {
                        store: store.write(),
                        input: InputId::ONLY,
                    },
                    both,
                )
            });
            let failure = dispatcher
                .failure()
                .expect("the refused checkpoint fails the run");
            assert!(
                failure.contains("the disk is full"),
                "the caller receives the storage error"
            );
            assert!(
                store
                    .read()
                    .as_transaction_store()
                    .unwrap()
                    .unpublished_through()
                    .is_some(),
                "the refused checkpoint leaves the commit unpublished"
            );
        });
    }

    #[test]
    fn a_store_package_holds_its_claim_until_the_checkpoint_is_durable() {
        let (writer, waiting, release) = crate::interpreter::durability::blocked_storage();
        crate::interpreter::commit_operator::with_two_ready_proposals(writer, |store| {
            let id = PipelineId(0);
            let mut dispatcher = Dispatcher::new(vec![vec![]], 1);
            dispatcher.order(id);
            for k in 0..2 {
                dispatcher.queue_for(
                    id,
                    &TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(k)))),
                );
            }
            let Next::Package(first) = dispatcher.try_claim(None) else {
                panic!("the first validation is ready")
            };
            std::thread::scope(|scope| {
                let worker = scope.spawn(|| {
                    in_a_run(|| {
                        consume(
                            &store,
                            &dispatcher,
                            ReservedStore {
                                store: store.write(),
                                input: InputId::ONLY,
                            },
                            first,
                        )
                    })
                });
                // Open the storage before the scope joins the worker, including on assertion failure.
                let open = release;
                waiting();
                assert!(
                    store.try_read().is_ok(),
                    "the storage wait holds no store borrow"
                );
                assert!(
                    matches!(dispatcher.try_claim(None), Next::Wait(_)),
                    "a second ready validation cannot pass the waiting store package"
                );
                drop(open);
                worker.join().unwrap();
            });
            assert!(
                store
                    .read()
                    .as_transaction_store()
                    .unwrap()
                    .unpublished_through()
                    .is_none(),
                "the first claim publishes and acknowledges its durable commit"
            );
            assert!(
                matches!(dispatcher.try_claim(None), Next::Package(_)),
                "the next validation is claimable after publication"
            );
        });
    }
}
