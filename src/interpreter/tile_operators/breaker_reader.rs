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

impl BreakerReader {
    /// Run `f` on the breaker as an operation a durable run captures
    /// ([`durability::begin`](crate::interpreter::durability::begin)): a pull can change what the
    /// breaker holds, as a transaction drive emits a row.
    fn operate<R>(&self, f: impl FnOnce(&dyn BreakingProducer, &Issued) -> R) -> R {
        let breaker = &*self.handle;
        let operation = crate::interpreter::durability::begin(breaker);
        let result = f(breaker, &Issued::for_operation(operation.as_ref()));
        crate::interpreter::durability::end(operation, Some(breaker));
        result
    }
}

impl TileProducer for BreakerReader {
    impl_producer_base!();

    fn shared_breaker(&self) -> Option<&BreakerHandle> {
        Some(&self.handle)
    }

    fn get(&self, guard: TileGuard) -> Tile {
        #[cfg(debug_assertions)]
        pull_levels::check_input_level(pull_levels::address_of(self), || self.name(), &guard);
        self.operate(|breaker, _| breaker.get(guard))
    }
    fn get_impl(&self, guard: TileGuard) -> Tile {
        self.operate(|breaker, _| breaker.get(guard))
    }
    fn obsolete_guard(&self) -> TileGuard {
        self.handle.obsolete_guard()
    }
    fn forward_release(&self, issued: &Issued, guard: TileGuard) {
        self.release_impl(issued, guard);
    }
    /// A release to a gated breaker is the issuer's, and the gate holds it. A release to a breaker
    /// with no gate reclaims at once, and what the breaker releases in turn is its own.
    fn release_impl(&self, issued: &Issued, guard: TileGuard) {
        if self.handle.base().release_gate.get().is_some() {
            self.handle.release(issued, guard);
            return;
        }
        self.operate(|breaker, issued| breaker.release(issued, guard));
    }
    fn reader_event(&self, event: ReaderEvent<'_>) {
        self.operate(|breaker, _| breaker.reader_event(event));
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
        ConsumeInPipeline, TestTileProducer, keys_between, two_levels_of_ints,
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
            fn release_impl(&self, _: &Issued, _: TileGuard) {}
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
        let handle = reader
            .shared_breaker()
            .expect("a shared subscription")
            .clone();
        let weak = Arc::downgrade(&handle);
        handle.consume_in_pipeline(InputId::ONLY, tiling.universal_guard());
        assert_eq!(reader.get(tiling.universal_guard()), tile);
        // The plan can release the subscription directly. Its reader sees that release too.
        let first = keys_between(0, 0);
        handle.release(&Issued::test(), first.clone());
        assert_eq!(reader.obsolete_guard(), first);
        reader.release(&Issued::test(), tiling.universal_guard());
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
