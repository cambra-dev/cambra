use super::*;
use crate::interpreter::dispatcher::BreakerHandle;

/// Share one subscription between its downstream reader and the execution plan.
pub(crate) fn share_breaker(producer: impl BreakingProducer + 'static) -> Box<dyn TileProducer> {
    let tiling = producer.tiling().clone();
    let handle: BreakerHandle = Arc::new(producer);
    forwarding_subscription(BreakerReader {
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

impl TileProducer for BreakerReader {
    impl_producer_base!();

    fn shared_breaker(&self) -> Option<&BreakerHandle> {
        Some(&self.handle)
    }

    fn get(&self, guard: TileGuard) -> Tile {
        #[cfg(debug_assertions)]
        pull_levels::check_input_level(pull_levels::address_of(self), || self.name(), &guard);
        let held = self.base().release_gate.get().map(|g| g.issued());
        let mut tile = self.handle.get(guard);
        self.base().cut_issued(held, &mut tile);
        tile
    }
    fn get_impl(&self, guard: TileGuard) -> Tile {
        self.handle.get(guard)
    }
    fn local_obsolete_guard(&self) -> TileGuard {
        self.handle.obsolete_guard()
    }
    fn forward_release(&self, guard: TileGuard) {
        self.release_impl(guard);
    }
    fn release_impl(&self, guard: TileGuard) {
        self.handle.release(guard);
    }
    fn restates(&self) -> Restates {
        self.handle.restates()
    }
    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("breaker", &*self.handle);
    }
    fn inspect_in(&self, walk: &mut Inspection<'_>) -> InspectNode {
        self.handle.inspect_in(walk)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{
        ConsumeInPipeline, TestTileProducer, indices_between, two_levels_of_ints,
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
                            Predicate::point(Value::index(0)),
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
            Predicate::point(Value::index(0)),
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
        let handle = reader
            .shared_breaker()
            .expect("a shared subscription")
            .clone();
        let weak = Arc::downgrade(&handle);
        handle.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        assert_eq!(reader.get(tiling.universal_guard()), tile);
        // The plan can release the subscription directly. Its reader sees that release too.
        let first = indices_between(0, 0);
        handle.release(first.clone());
        assert_eq!(reader.obsolete_guard(), first);
        reader.release(tiling.universal_guard());
        assert!(handle.obsolete_guard().is_universal());
        assert!(handle.final_guard().is_empty());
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
