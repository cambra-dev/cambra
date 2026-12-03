use super::*;
use crate::interpreter::dispatcher::{BreakerCell, BreakerHandle};
use std::sync::PoisonError;

/// Own one breaker subscription in a cell shared by its reader and the execution plan.
/// The breaker retains only a weak reference to its cell.
pub(crate) fn share_breaker(producer: impl BreakingProducer + 'static) -> Box<dyn TileProducer> {
    let tiling = producer.tiling().clone();
    let handle: BreakerHandle = Arc::new(BreakerCell::new(producer));
    handle
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .base_mut()
        .breaker_handle = Some(Arc::downgrade(&handle));
    Box::new(BreakerReader {
        base: ProducerBase::unowned(BreakerReader::alloc_id(), &tiling),
        handle,
    })
}

/// A downstream reader of a shared breaker. Tile validation and probes belong to the breaker.
struct BreakerReader {
    base: ProducerBase,
    // shared-state-ok: the producer subscription itself, with all values read through get.
    handle: BreakerHandle,
}

impl BreakerReader {
    /// Run `f` on the breaker as an operation a durable run captures
    /// ([`durability::begin`](crate::interpreter::durability::begin)): a pull can change what the
    /// breaker holds, as a transaction drive emits a row.
    fn operate<R>(&self, f: impl FnOnce(&dyn BreakingProducer) -> R) -> R {
        let breaker = self.handle.read().unwrap_or_else(PoisonError::into_inner);
        let operation = crate::interpreter::durability::begin(&*breaker);
        let result = f(&*breaker);
        drop(breaker);
        if let Some(operation) = operation {
            operation.end_shared(&self.handle);
        }
        result
    }
}

impl TileProducer for BreakerReader {
    impl_producer_base!();

    fn get(&self, guard: TileGuard) -> Tile {
        #[cfg(debug_assertions)]
        pull_levels::check_input_level(pull_levels::address_of(self), || self.name(), &guard);
        self.operate(|breaker| breaker.get(guard))
    }
    fn get_impl(&self, guard: TileGuard) -> Tile {
        self.operate(|breaker| breaker.get(guard))
    }
    /// A release to a gated breaker is the issuer's, and the gate holds it. A release to a breaker
    /// with no gate reclaims at once, and what the breaker releases in turn is its own.
    fn release_impl(&self, guard: TileGuard) {
        let breaker = self.handle.read().unwrap_or_else(PoisonError::into_inner);
        if breaker.base().release_gate.is_some() {
            breaker.release(guard);
            return;
        }
        drop(breaker);
        self.operate(|breaker| breaker.release(guard));
    }
    fn reader_released(&self, released: &TileGuard) {
        self.operate(|breaker| breaker.reader_released(released));
    }
    fn acknowledge(&self, acknowledged: &TileGuard) {
        self.operate(|breaker| breaker.acknowledge(acknowledged));
    }
    fn commit_pending(&self, item: &crate::interpreter::Position) {
        self.operate(|breaker| breaker.commit_pending(item));
    }
    fn shared_breaker(&self) -> Option<BreakerHandle> {
        Some(self.handle.clone())
    }
    fn restates(&self) -> Restates {
        self.handle
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .restates()
    }
    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit(
            "breaker",
            &*self.handle.read().unwrap_or_else(PoisonError::into_inner),
        );
    }
    fn visit_input_producers_mut(&mut self, visit: &mut dyn FnMut(&str, &mut dyn TileProducer)) {
        visit(
            "breaker",
            &mut *self.handle.write().unwrap_or_else(PoisonError::into_inner),
        );
    }
    fn inspect(&self, opts: &VizOptions) -> InspectNode {
        self.handle
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .inspect(opts)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{
        ConsumeInPipeline, TestTileProducer, two_levels_of_ints,
    };

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "beneath what its `input_level` declares")]
    fn a_shared_reader_preserves_the_consumers_declared_input_level() {
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpy;
        struct IncorrectRead {
            base: ProducerBase,
            input: Box<dyn TileProducer>,
        }
        impl TileProducer for IncorrectRead {
            impl_producer_base!();
            fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
                visit("input", &*self.input);
            }
            fn get_impl(&self, _: TileGuard) -> Tile {
                self.input
                    .get(
                        CurryLevel::new(1).wrap_guard(TileGuard::Function(FunctionGuard::Domain(
                            Predicate::point(Value::UInt(0)),
                        ))),
                    )
            }
            fn release_impl(&self, _: TileGuard) {}
        }
        let (tile, tiling) = two_levels_of_ints();
        let input = ProjectionSpy::new(tile, tiling.clone()).0;
        let reader = share_breaker(MemoProducer::over(Box::new(input), &tiling));
        let consumer = IncorrectRead {
            base: ProducerBase::unowned(IncorrectRead::alloc_id(), &tiling),
            input: reader,
        };
        consumer.get(TileGuard::Function(FunctionGuard::Domain(
            Predicate::point(Value::UInt(0)),
        )));
    }

    #[test]
    fn a_reader_and_the_plan_share_one_breaker_without_retaining_it_after_drop() {
        let (tile, tiling) = two_levels_of_ints();
        let producer = MemoProducer::over(
            Box::new(TestTileProducer::new(tile.clone(), tiling.clone())),
            &tiling,
        );
        let reader = share_breaker(producer);
        let mut weak = None;
        reader.visit_input_producers(&mut |_, producer| {
            weak = producer.base().breaker_handle.clone()
        });
        let weak = weak.expect("the concrete breaker retains its weak handle");
        let handle = weak.upgrade().expect("the reader owns its breaker");
        handle
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        assert_eq!(reader.get(tiling.universal_guard()), tile);
        reader.release(tiling.universal_guard());
        assert!(
            handle
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .final_guard()
                .is_empty()
        );
        drop(reader);
        assert!(
            weak.upgrade().is_some(),
            "the plan's handle keeps the subscription"
        );
        drop(handle);
        assert!(
            weak.upgrade().is_none(),
            "the subscription does not retain itself"
        );
    }
}
