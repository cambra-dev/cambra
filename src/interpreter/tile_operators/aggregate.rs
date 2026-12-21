#[cfg(test)]
use crate::interpreter::ColumnValue;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ConsumeInPipeline as _;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ReadInPipeline as _;
use bit_set::BitSet;
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::interpreter::tiling::FollowEvidence;

use super::*;
use crate::interpreter::nest_levels;
use crate::interpreter::operator_graph::value;
use crate::{
    ccl::AggregateKind,
    interpreter::{Consumer, Projection, SubscribeContext, Value},
};

/// Folds a collection's values into one [`Tile::Aggregation`].
///
/// Accumulation, completion, and release follow `src/interpreter/design-operators.md`,
/// "Aggregation and extraction". [`ExtractAggregate`] reads the terminal result.
pub struct Aggregate {
    /// The `DataFunction`-typed input whose codomain elements are aggregated.
    input: Arc<dyn TileOperator>,
    base: OperatorBase,
}

impl Aggregate {
    /// Construct an `Aggregate` operator.
    ///
    /// Panics if `input` does not have a `DataFunction` tiling, or if `kind`
    /// does not support the codomain element type.
    pub fn new(input: Arc<dyn TileOperator>, kind: AggregateKind) -> Self {
        let err = || panic!("Cannot apply {kind:?} to non-function {:?}", input.tiling());
        let values = input.tiling().codomain().unwrap_or_else(err);
        let tiling = Tiling::Aggregation {
            kind,
            accumulator: Box::new(kind.output_tiling(&values).unwrap_or_else(err)),
        };
        Self {
            base: OperatorBase::new(tiling),
            input,
        }
    }
}

impl TileOperator for Aggregate {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("input", &*self.input));
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let input = BreakerInput::new(consumer, self.input.tiling(), false);
        let input_producer =
            self.input
                .clone()
                .subscribe(self.input.tiling().universal_guard(), input.consumer, cx);
        share_breaker(AggregateProducer::new(
            ProducerBase::new(
                AggregateProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            )
            .breaking(input.downstream, input.placement),
            input_producer,
        ))
    }
}

struct AggregateProducer {
    base: ProducerBase,
    /// The subscribed input producer.
    input: Box<dyn TileProducer>,
    /// The aggregation operation.
    kind: AggregateKind,
    /// Running accumulation state; updated in place on each `get`.
    // shared-state-ok: this producer's own state, which `get`, `consume_impl` and `release` change
    // through `&self` on any worker thread; no other operator holds it.
    accumulator: RwLock<Tile>,
}

/// An aggregate over `input` that nothing subscribed, for a test that builds a chain of pipelines
/// by hand.
#[cfg(test)]
pub(crate) fn aggregate_over(
    input: Box<dyn TileProducer>,
    tiling: &Tiling,
    readers: &[usize],
) -> crate::interpreter::dispatcher::BreakerHandle {
    test_helpers::breaker_with_readers(
        AggregateProducer::new(
            ProducerBase::unowned(AggregateProducer::alloc_id(), tiling),
            input,
        ),
        readers,
    )
}

/// An extraction of a `kind` aggregation from `input` that nothing subscribed, answering
/// `tiling`, for a test that builds a chain of pipelines by hand.
#[cfg(test)]
pub(crate) fn extract_aggregate_over(
    input: Box<dyn TileProducer>,
    tiling: &Tiling,
    kind: AggregateKind,
) -> crate::interpreter::dispatcher::BreakerHandle {
    Arc::new(ExtractAggregateProducer::new(
        ProducerBase::unowned(ExtractAggregateProducer::alloc_id(), tiling),
        input,
        kind,
    ))
}

/// The breaker `reader`, a reader [`share_breaker`] made, reads, for a test
/// that consumes it by hand as its pipeline would.
#[cfg(test)]
fn breaker_of(reader: &dyn TileProducer) -> crate::interpreter::dispatcher::BreakerHandle {
    test_helpers::first_breaker(reader).expect("a shared breaker keeps its handle")
}

impl AggregateProducer {
    /// Initialize through [`AggregateKind::initial_accumulator`]. An extremum without an identity
    /// starts without a value and waits for its first element.
    fn new(base: ProducerBase, input: Box<dyn TileProducer>) -> Self {
        let (kind, accumulator) = match &base.tiling {
            Tiling::Aggregation {
                kind,
                accumulator: acc_tiling,
            } => (
                *kind,
                Tile::Aggregation {
                    kind: *kind,
                    accumulator: Box::new(kind.initial_accumulator(acc_tiling)),
                    terminal: vec![false; 1],
                },
            ),
            other => panic!("AggregateProducer created with non-Aggregation tiling: {other:?}"),
        };
        Self {
            base,
            input,
            kind,
            accumulator: RwLock::new(accumulator),
        }
    }

    /// Pull the input at `guard`, fold what it answers into the accumulator, and release the
    /// input at what the answer stated. The accumulator is terminal once the input is released
    /// whole.
    fn fold_input(&self, guard: TileGuard) -> TileGuard {
        let mut input = self.input.get(guard);
        let released = input.to_guard();
        input.compact();
        let Tile::DataFunction { codomain, .. } = input else {
            panic!("Aggregate expected a collection, got {input:?}");
        };
        let mut shared = self
            .accumulator
            .write()
            .unwrap_or_else(PoisonError::into_inner);
        let Tile::Aggregation { accumulator, .. } = &mut *shared else {
            unreachable!()
        };
        self.kind
            .accumulate(accumulator, &codomain, 0, codomain.rows());
        released
    }

    /// The accumulator, or nothing while it holds no value: no terminal flag can be emitted
    /// before then. An extreme with no identity holds none before its first element, and a
    /// partial fold (`sole`) none before its element. Where a partial fold's empty accumulator
    /// is a value, a group, which holds an element, it reaches the map aggregate rather than
    /// this one.
    fn answer(&self) -> Tile {
        let shared = self
            .accumulator
            .read()
            .unwrap_or_else(PoisonError::into_inner);
        let Tile::Aggregation {
            accumulator,
            terminal,
            ..
        } = &*shared
        else {
            unreachable!()
        };
        if accumulator.rows() == 0 {
            if terminal[0] {
                self.kind.no_value_of_nothing();
            }
            return self.tiling().empty_tile();
        }
        shared.clone()
    }
}

impl TileProducer for AggregateProducer {
    fn state_info(&self) -> ProducerStateInfo {
        ProducerStateInfo::holding(
            self.accumulator
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .cell_count(),
        )
    }

    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    fn answers_from_state(&self) -> bool {
        true
    }

    fn as_breaking(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }

    /// An accumulator has no keys to project, so the projection is all of it or none. The
    /// input is read whole whatever the consumer asks.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection =
            projection_of_one_value(&self.name(), "is one accumulator", &projection_guard);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        if self.obsolete_guard().is_universal() {
            return self.tiling().empty_tile();
        }
        self.answer()
    }

    fn release_impl(&self, guard: TileGuard) {
        if guard.expect_universal_or_empty(&self.name()) {
            self.input.release(self.input.tiling().universal_guard());
        }
    }
}

impl AggregateProducer {
    /// Mark the accumulator terminal and report whether this call made a value publishable.
    fn mark_terminal(&self) -> bool {
        let Tile::Aggregation {
            accumulator,
            terminal,
            ..
        } = &mut *self
            .accumulator
            .write()
            .unwrap_or_else(PoisonError::into_inner)
        else {
            unreachable!()
        };
        let newly_terminal = !terminal[0];
        terminal[0] = true;
        newly_terminal && accumulator.rows() != 0
    }

    /// Folds what the input answers at `guard`, a guard of the input's tiling, into the
    /// accumulator, and releases the input at what the answer stated.
    fn consume_input(&self, guard: TileGuard) -> bool {
        assert!(guard.check_from(self.input.tiling()));
        if self.obsolete_guard().is_universal() || guard.is_empty() {
            return false;
        }
        let released = self.fold_input(guard);
        self.input.release(released);
        self.input.obsolete_guard().is_universal() && self.mark_terminal()
    }
}

impl Breaker for AggregateProducer {
    fn consume_impl(&self, _: InputId, guard: TileGuard) {
        self.consume_input(guard);
    }

    fn consume_for_dispatch(&self, _: InputId, guard: TileGuard, pushes: &mut Pushes<'_>) {
        if self.consume_input(guard) {
            pushes.push_final(self);
        }
    }

    fn finish_parallel_input(&self) {
        self.input.release(self.input.tiling().universal_guard());
        self.mark_terminal();
    }

    fn input_tiling(&self, _: InputId) -> Tiling {
        self.input.tiling().clone()
    }

    fn input_released(&self, _: InputId) -> TileGuard {
        self.input.obsolete_guard().clone()
    }

    /// Pushes the accumulator once it is final.
    ///
    /// # Panics
    ///
    /// Where the output is not released and the input has not been released whole. A dispatcher
    /// issues no `consume_impl` after the finish, so the accumulator would stay partial and the
    /// reader would get no value.
    fn finish(&self, _input: InputId, pushes: &mut Pushes<'_>) {
        assert!(
            self.obsolete_guard().is_universal() || self.input.obsolete_guard().is_universal(),
            "{} finishes after its input was released whole",
            self.name()
        );
        if !self.obsolete_guard().is_universal() {
            let Tile::Aggregation { accumulator, .. } = &*self
                .accumulator
                .read()
                .unwrap_or_else(PoisonError::into_inner)
            else {
                unreachable!()
            };
            if accumulator.rows() == 0 {
                self.kind.no_value_of_nothing();
            }
        }
        pushes.push_final(self);
    }

    fn as_producer(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }
}

impl BreakingProducer for AggregateProducer {
    /// The accumulator is one value, held once it is final, when the input has been released
    /// whole, and once it holds a value ([`answer`](Self::answer)). A partial accumulator is held
    /// by no guard, so nothing reads it as final.
    fn complete(&self) -> TileGuard {
        let Tile::Aggregation { accumulator, .. } = &*self
            .accumulator
            .read()
            .unwrap_or_else(PoisonError::into_inner)
        else {
            panic!("Accumulator must be Aggregation tile")
        };
        if !self.input.obsolete_guard().is_universal() {
            return self.tiling().empty_guard();
        }
        match accumulator.rows() == 0 {
            true => self.tiling().empty_guard(),
            false => self.tiling().universal_guard(),
        }
    }
}

/// Extracts a terminal result from an aggregation. Partial-result extraction is unsupported.
pub struct ExtractAggregate {
    input: Arc<dyn TileOperator>,
    base: OperatorBase,
    kind: AggregateKind,
}

impl ExtractAggregate {
    pub fn new(input: Arc<dyn TileOperator>, kind: AggregateKind, only_terminal: bool) -> Self {
        assert!(only_terminal, "partial aggregate extraction is unsupported");
        let tiling = Tiling::cells(input.extent());
        Self {
            base: OperatorBase::new(tiling),
            input,
            kind,
        }
    }
}

impl TileOperator for ExtractAggregate {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("input", &*self.input));
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let input = BreakerInput::new(consumer, self.input.tiling(), false);
        let producer = ExtractAggregateProducer::new(
            ProducerBase::new(
                ExtractAggregateProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            )
            .breaking(input.downstream, input.placement),
            self.input
                .clone()
                .subscribe(self.input.tiling().universal_guard(), input.consumer, cx),
            self.kind,
        );
        share_breaker(producer)
    }
}

struct ExtractAggregateProducer {
    base: ProducerBase,
    input: Box<dyn TileProducer>,
    kind: AggregateKind,
    // shared-state-ok: this producer's own state, which `get`, `consume_impl` and `release` change
    // through `&self` on any worker thread; no other operator holds it.
    state: Mutex<ExtractedAggregate>,
}
struct ExtractedAggregate {
    /// The value a consume extracted from a terminal input, until the consumer releases the
    /// output. Empty before then.
    extracted: Tile,
    /// Completion survives reclamation of the extracted value.
    complete: bool,
}

impl ExtractAggregateProducer {
    fn new(base: ProducerBase, input: Box<dyn TileProducer>, kind: AggregateKind) -> Self {
        let extracted = base.tiling.empty_tile();
        ExtractAggregateProducer {
            base,
            input,
            kind,
            state: Mutex::new(ExtractedAggregate {
                extracted,
                complete: false,
            }),
        }
    }

    /// The value `input_result` extracts to, or nothing while the input is not terminal.
    fn extract(&self, input_result: Tile) -> Tile {
        let Tile::Aggregation {
            kind: _,
            accumulator,
            terminal,
        } = input_result
        else {
            panic!(
                "ExtractAggregate expected Aggregation tiling, got {:?}",
                self.input.tiling()
            );
        };
        // An empty tile has no terminal flag; it is not the completed fold of an empty input.
        if terminal.is_empty() || !terminal[0] {
            return self.tiling().empty_tile();
        }
        self.kind.extract(*accumulator)
    }
}

impl TileProducer for ExtractAggregateProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    fn answers_from_state(&self) -> bool {
        true
    }

    fn as_breaking(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }

    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let mut state_guard = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        let state = &mut *state_guard;

        let projection =
            projection_of_one_value(&self.name(), "extracts one value", &projection_guard);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        // An extracted record of values is pulled at a part of it as any record is.
        projection.apply(&state.extracted, self.tiling())
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        let mut state_guard = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        let state = &mut *state_guard;

        if obsolete_guard.expect_universal_or_empty(&self.name()) {
            state.extracted = self.tiling().empty_tile();
            self.input.release(self.input.tiling().universal_guard());
        }
    }
}

impl Breaker for ExtractAggregateProducer {
    fn input_tiling(&self, _: InputId) -> Tiling {
        self.input.tiling().clone()
    }

    fn input_released(&self, _: InputId) -> TileGuard {
        self.input.obsolete_guard().clone()
    }

    fn as_producer(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }

    /// Pulls the input at `guard`, a guard of the aggregation, and extracts its value once the
    /// input is terminal. A terminal input is released at what it stated, which is all of it. A
    /// partial one states nothing releasable, so it is left for the next consume. Once the value
    /// is extracted, or the output released, the input is not pulled again.
    fn consume_impl(&self, _: InputId, guard: TileGuard) {
        let mut state_guard = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        let state = &mut *state_guard;

        debug_assert!(
            guard.check_from(self.input.tiling()),
            "{} consumes a guard of its input's tiling: {guard:?}",
            self.name()
        );
        if !state.extracted.is_empty()
            || self.obsolete_guard().is_universal()
            || guard.projection(&self.input.name()) == Projection::Nothing
        {
            return;
        }
        let input_result = self.input.get(guard);
        let upstream_guard = input_result.to_guard();
        let value = self.extract(input_result);
        if !value.is_empty() {
            state.extracted = value;
            state.complete = true;
        }
        self.input.release(upstream_guard);
    }
}

impl BreakingProducer for ExtractAggregateProducer {
    /// The extracted value, once there is one.
    fn complete(&self) -> TileGuard {
        let mut state_guard = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        let state = &mut *state_guard;

        match state.complete {
            false => self.tiling().empty_guard(),
            true => self.tiling().universal_guard(),
        }
    }
}

/// Extracts terminal results beneath a chain of collection levels.
///
/// Preserves the enclosing levels and removes innermost keys whose aggregation is not terminal.
/// See `src/interpreter/design-operators.md`, "Aggregation and extraction".
pub struct MapExtractAggregate {
    input: Arc<dyn TileOperator>,
    /// The aggregation operation used to extract final values from accumulators.
    kind: AggregateKind,
    base: OperatorBase,
}

impl MapExtractAggregate {
    /// Create a new `MapExtractAggregate` operator.
    ///
    /// `input` must be a collection chain ending in `Aggregation { accumulator: A }`, at
    /// whatever depth. The output replaces that aggregation with what it extracts to.
    pub fn new(input: Arc<dyn TileOperator>, kind: AggregateKind) -> Self {
        assert!(
            input.tiling().is_data_function(),
            "MapExtractAggregate expected a collection input, got {}",
            input.tiling()
        );
        let tiling = extract_innermost(input.tiling());
        Self {
            base: OperatorBase::new(tiling),
            input,
            kind,
        }
    }
}

/// Replace the aggregation a collection chain ends in with the value it extracts to.
fn extract_innermost(tiling: &Tiling) -> Tiling {
    match tiling {
        Tiling::DataFunction { domain, codomain } => Tiling::DataFunction {
            domain: domain.clone(),
            codomain: Box::new(extract_innermost(codomain)),
        },
        Tiling::Aggregation { accumulator, .. } => (**accumulator).clone(),
        t => panic!("MapExtractAggregate expected an aggregation under the keys, got {t}"),
    }
}

impl TileOperator for MapExtractAggregate {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("input", &*self.input));
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        // The groups keep the input's outermost keys.
        let input_producer =
            self.input
                .clone()
                .subscribe(self.input.tiling().universal_guard(), consumer, cx);
        forwarding_subscription(MapExtractAggregateProducer {
            base: ProducerBase::new(
                MapExtractAggregateProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            input: input_producer,
            kind: self.kind,
        })
    }
}

/// Producer for [`MapExtractAggregate`].
struct MapExtractAggregateProducer {
    base: ProducerBase,
    /// The subscribed input producer.
    input: Box<dyn TileProducer>,
    /// The aggregation operation used to extract final values.
    kind: AggregateKind,
}

impl TileProducer for MapExtractAggregateProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    /// The keys of every level of the input are the output's, and only what sits under the
    /// innermost changes. A `Sole` aggregation's element can be a collection, and that
    /// collection's levels are no levels of the input.
    fn restates(&self) -> Restates {
        Restates::Above(CurryLevel::new(self.input.tiling().levels()))
    }

    /// Every level keeps the input's keys and only the unfinished ones drop, so the input is
    /// pulled at the projection, and the answer keeps its keys.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let mut output = self.input.get(projection.guard(self.input.tiling()));
        // Every level passes through; only what sits under the innermost changes, and the
        // non-terminal keys of that level go. Keeping the levels is what leaves a deeper
        // fold's grouping intact for the fold above it.
        let slot = output.deepest_values_mut();
        let folded = std::mem::replace(slot, Tile::record(HashMap::new()));
        let Tile::Aggregation {
            accumulator,
            terminal,
            ..
        } = folded
        else {
            panic!("MapExtractAggregate expected an aggregation under the keys, got {folded:?}")
        };
        // Emit only the elements whose aggregation is terminal.
        let mask = terminal.as_slice();
        *slot = self.kind.extract(*accumulator);
        // One bool per accumulator, so the mask is over the innermost collection's keys.
        let keys = CurryLevel::new(self.input.tiling().levels() - 1);
        let undecided = Predicate::union_all(
            output
                .paths_at(keys)
                .iter()
                .zip(mask.iter())
                .filter(|(_, terminal)| !**terminal)
                .map(|(path, _)| Predicate::exactly(path))
                .collect(),
        );
        output.values_at_mut(keys).retain_keys(mask);
        // Extracted collections are a column over the groups kept, so their statements name
        // only those paths. The input's enclosing completion statements remain unchanged.
        let values = CurryLevel::new(self.input.tiling().levels());
        let mut extracted = output.values_at_mut(values).take();
        extracted.qualify_under_rows(&std::cell::LazyCell::new(|| output.paths_predicate(keys)));
        *output.values_at_mut(values) = extracted;
        // A key whose aggregation is not terminal is held back, not absent: no statement may
        // call it decided, so the answer is restricted to the other keys, which also cuts a
        // statement above that would state it ([`Tile::restrict_to`]).
        if !undecided.is_false() {
            output.restrict_to(
                &Projection::keys_at(keys, Predicate::True.minus(&undecided)),
                self.tiling(),
            );
        }
        output
    }

    fn obsolete_guard(&self) -> TileGuard {
        released_over_keys(self, &*self.input, self.input.tiling().levels())
    }

    fn forward_release(&self, guard: TileGuard) {
        self.release_impl(guard);
    }

    fn release_impl(&self, guard: TileGuard) {
        // Compiled map() can release a scalar field of the extracted (key, value)
        // pair while its collection value is live. The shared read wrapper omits
        // released scalar fields. It cannot retire items inside that collection.
        fn fields_only(guard: &TileGuard) -> bool {
            match guard {
                TileGuard::Record(fields) => fields.values().all(fields_only),
                TileGuard::Union(arms) => arms.values().all(fields_only),
                TileGuard::Or(arms) => arms.iter().all(fields_only),
                TileGuard::Function(_) => guard.is_empty(),
                TileGuard::Scalar(_) | TileGuard::Aggregation(_) => true,
            }
        }

        assert!(
            guard.check_from(self.tiling()),
            "{guard:?} vs {:?}",
            self.tiling()
        );
        if matches!(guard, TileGuard::Function(FunctionGuard::Domain(_))) {
            self.input.release(guard);
            return;
        }

        let input = self.input.tiling();
        let levels = input.levels();
        let value = input.values_at(CurryLevel::new(levels));
        let mut has_fields = false;
        let positions = crate::interpreter::tiling::through_standing_levels(
            guard.clone(),
            levels,
            input,
            &mut |part| {
                assert!(
                    fields_only(&part),
                    "cannot release items inside an extracted group: {part:?}"
                );
                has_fields |= !part.is_empty();
                value.empty_guard()
            },
        );
        let positions = if has_fields {
            // Complementary field releases can retire a whole group. Send its
            // position to the input before the next read extracts it again.
            let recorded = {
                let mut local = self
                    .base
                    .release_record()
                    .write()
                    .unwrap_or_else(PoisonError::into_inner);
                *local = local.union(&guard).closed_over(self.tiling());
                local.clone()
            };
            crate::interpreter::tiling::through_shared_levels(recorded, levels, input)
        } else {
            positions
        };
        self.input.release(positions);
    }
}

/// Order two element paths lexicographically.
///
/// One level's keys share a type, so comparing two paths compares like with like at every
/// component and the order is total — which is what [`build_levels_from_paths`] needs, a
/// parent's children being contiguous only under one.
///
/// [`Value`] is `PartialOrd` and not `Ord`, so that precondition is checked rather than
/// assumed. Treating an incomparable pair as equal would not restore the order: the
/// comparison would fall through to the next component and sort a parent's children apart,
/// leaving the rebuild to emit one key twice. `MapResult` makes the same demand of a domain
/// it sorts (`Tile::DataFunction`'s keys, `map.rs`).
fn compare_paths(a: &[Value], b: &[Value]) -> Ordering {
    for (x, y) in a.iter().zip(b) {
        match x.partial_cmp(y) {
            Some(Ordering::Equal) => continue,
            Some(other) => return other,
            None => panic!(
                "a level holds keys of two types, so its elements have no order: \
                 {x:?} against {y:?}"
            ),
        }
    }
    a.len().cmp(&b.len())
}

/// Rebuild a function of `extents.len()` domain levels from the sorted paths of its
/// innermost elements, with `codomain` already vectorized over those elements.
///
/// Each level nests inside the one above it, so a new key at a level starts its run of
/// children where the level below has reached. The paths must arrive sorted: a parent's
/// children are contiguous only then.
fn build_levels_from_paths(
    paths: &[&[Value]],
    extents: &[Extent],
    codomain: Tile,
    domain_predicate: Predicate,
) -> Tile {
    let depth = extents.len();
    let mut columns: Vec<Vec<Value>> = vec![Vec::new(); depth];
    let mut starts: Vec<Vec<usize>> = vec![Vec::new(); depth.saturating_sub(1)];
    let mut last: Vec<Option<Vec<Value>>> = vec![None; depth];
    for path in paths {
        // A path may stop short of the innermost level: a key with nothing beneath.
        for level in 0..path.len() {
            let prefix = &path[..=level];
            if last[level].as_deref() == Some(prefix) {
                continue;
            }
            if level + 1 < depth {
                starts[level].push(columns[level + 1].len());
            }
            columns[level].push(path[level].clone());
            last[level] = Some(prefix.to_vec());
            // A new element invalidates every prefix below it, so the next path opens fresh
            // elements there instead of extending the previous parent's last child.
            for deeper in last.iter_mut().skip(level + 1) {
                *deeper = None;
            }
        }
    }
    let mut domains: Vec<Tile> = columns
        .into_iter()
        .zip(extents)
        .map(|(values, extent)| Tile::from_values(values, extent))
        .collect();
    if depth == 1 {
        return Tile::data_function(
            domains.pop().unwrap_or_else(|| unreachable!()),
            Box::new(codomain),
            domain_predicate,
            BitSet::new(),
        );
    }
    nest_levels(domains, starts, codomain, domain_predicate)
}

/// Collapses the innermost collection of a nested tile into an aggregation, leaving the
/// levels above it intact.
///
/// Accumulators use complete key paths to distinguish equal keys under different parents.
/// Completion and release follow `src/interpreter/design-operators.md`,
/// "Aggregation and extraction".
pub struct MapAggregate {
    /// The lookup-function input to aggregate per key.
    input: Arc<dyn TileOperator>,
    /// The aggregation operation (Sum, Max, …).
    kind: AggregateKind,
    base: OperatorBase,
}

impl MapAggregate {
    /// Create a new `MapAggregate` operator.
    ///
    /// `input` must have a `DataFunction` tiling whose codomain is a collection; `kind` must
    /// support that collection's element type. The innermost level becomes an
    /// `Aggregation` and the levels above it are left as they are
    /// ([`fold_innermost`]), so a two-level input yields
    /// `DataFunction { domain, codomain: Aggregation { .. } }`.
    pub fn new(input: Arc<dyn TileOperator>, kind: AggregateKind) -> Self {
        // A collection whose values are not themselves a collection has no level above the
        // one being folded, which is `Aggregate`'s shape rather than this one's.
        let Tiling::DataFunction { codomain, .. } = input.tiling() else {
            panic!(
                "MapAggregate requires a collection input, got {}",
                input.tiling()
            )
        };
        assert!(
            matches!(codomain.as_ref(), Tiling::DataFunction { .. }),
            "MapAggregate folds a collection of collections, got {}",
            input.tiling()
        );
        let tiling = fold_innermost(input.tiling(), kind);
        Self {
            base: OperatorBase::new(tiling),
            input,
            kind,
        }
    }
}

/// Replace `tiling`'s innermost collection with the aggregation that folds it.
fn fold_innermost(tiling: &Tiling, kind: AggregateKind) -> Tiling {
    let Tiling::DataFunction { domain, codomain } = tiling else {
        panic!("fold_innermost walks a chain of collections, got {tiling}")
    };
    match codomain.as_ref() {
        Tiling::DataFunction { .. } => Tiling::DataFunction {
            domain: domain.clone(),
            codomain: Box::new(fold_innermost(codomain, kind)),
        },
        inner => {
            let accumulator = kind
                .output_tiling(inner)
                .unwrap_or_else(|| panic!("Cannot apply {kind:?} to values {inner}"));
            Tiling::Aggregation {
                kind,
                accumulator: Box::new(accumulator),
            }
        }
    }
}

/// A folded tiling's key extent per level, outermost first, and the accumulator tiling the
/// chain ends in.
fn folded_shape(tiling: &Tiling) -> (Vec<Extent>, Tiling) {
    let mut extents = Vec::new();
    let mut node = tiling;
    loop {
        match node {
            Tiling::DataFunction { domain, codomain } => {
                extents.push(domain.clone());
                node = codomain;
            }
            Tiling::Aggregation { accumulator, .. } => return (extents, (**accumulator).clone()),
            other => panic!("MapAggregate leaves collections around an aggregation, got {other}"),
        }
    }
}

impl TileOperator for MapAggregate {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("input", &*self.input));
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        // The groups keep the input's outermost keys.
        let input = BreakerInput::new(consumer, self.input.tiling(), true);
        let input_producer =
            self.input
                .clone()
                .subscribe(self.input.tiling().universal_guard(), input.consumer, cx);
        share_breaker(MapAggregateProducer::new(
            ProducerBase::new(
                MapAggregateProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            )
            .breaking(input.downstream, input.placement),
            input_producer,
            self.kind,
        ))
    }
}

/// Producer for [`MapAggregate`].
struct MapAggregateProducer {
    base: ProducerBase,
    input: Box<dyn TileProducer>,
    // shared-state-ok: this producer's own state, which `get`, `consume_impl` and `release` change
    // through `&self` on any worker thread; no other operator holds it.
    state: RwLock<MapAggregateState>,
}

/// Group accumulators and completeness protected by the map aggregate's state lock.
pub(crate) struct MapAggregateState {
    kind: AggregateKind,
    accumulators: HashMap<Vec<Value>, GroupAccumulator>,
    keys_with_nothing_beneath: HashSet<Vec<Value>>,
    stated: Option<Stated>,
    /// The answers' statement united and settled as `stated` is, without compaction: the
    /// representation `consume_input` checks the compacted `stated` against on every consume
    /// (`Stated::check_against`).
    #[cfg(debug_assertions)]
    uncompacted: Option<Stated>,
}

/// A map-aggregate over `input` that nothing subscribed, folding each group with `kind` into the
/// output `tiling`, for a test that builds a chain of pipelines by hand.
#[cfg(test)]
pub(crate) fn map_aggregate_over(
    input: Box<dyn TileProducer>,
    tiling: &Tiling,
    kind: AggregateKind,
    readers: &[usize],
) -> Box<dyn TileProducer> {
    let mut producer = MapAggregateProducer::new(
        ProducerBase::unowned(MapAggregateProducer::alloc_id(), tiling),
        input,
        kind,
    );
    test_helpers::push_to(&mut producer, readers);
    share_breaker(producer)
}

impl MapAggregateProducer {
    fn new(base: ProducerBase, input: Box<dyn TileProducer>, kind: AggregateKind) -> Self {
        Self {
            base,
            input,
            state: RwLock::new(MapAggregateState::new(kind)),
        }
    }
}

impl MapAggregateState {
    pub(crate) fn new(kind: AggregateKind) -> Self {
        Self {
            kind,
            accumulators: HashMap::new(),
            keys_with_nothing_beneath: HashSet::new(),
            stated: None,
            #[cfg(debug_assertions)]
            uncompacted: None,
        }
    }
    fn fold(&mut self, input_tile: &Tile, tiling: &Tiling, obsolete: &TileGuard) -> Stated {
        let Tile::DataFunction { .. } = input_tile else {
            panic!("MapAggregate requires a collection tile, got {input_tile:?}")
        };
        let domain_predicate = input_tile.level_statement();

        // The output's levels above Aggregation name the groups. Its accumulator may itself
        // contain collections (Sole), whose levels belong to the value rather than this fold.
        let (group_extents, output_tiling) = folded_shape(tiling);
        let depth = group_extents.len();
        assert!(
            depth >= 1,
            "MapAggregate folds a collection of collections, so the fold sits under a \
             level: {input_tile:?}"
        );
        // An empty enclosing group has no accumulator path to preserve its key in `build`.
        for level in 1..depth {
            let children = input_tile.values_at(CurryLevel::new(level));
            for (row, path) in input_tile.row_paths_at(level).into_iter().enumerate() {
                let (from, to) = children.row_run(row);
                if from == to && !obsolete.covers_path(&path) {
                    self.keys_with_nothing_beneath.insert(path);
                }
            }
        }
        let mut levels = Vec::with_capacity(depth);
        for level in 0..depth {
            let Tile::DataFunction {
                domain,
                domain_predicate,
                keys_follow_beneath,
                ..
            } = input_tile.values_at(CurryLevel::new(level))
            else {
                unreachable!("every level above the innermost one is a collection")
            };
            levels.push(StatedLevel {
                predicate: domain_predicate.clone(),
                follows: FollowEvidence::from_level(*keys_follow_beneath, domain.len()),
            });
        }
        levels[0].predicate = domain_predicate;
        let parent_paths = input_tile.row_paths_at(depth);
        let folded = input_tile.values_at(CurryLevel::new(depth));
        let Tile::DataFunction {
            codomain,
            domain_predicate: elements,
            ..
        } = folded
        else {
            unreachable!("the loop breaks on a collection")
        };
        let elements = elements.clone();
        // Which groups are complete, over whole paths: those some level on the path calls
        // complete ([`Tile::completion_at`]). `Stated::settled` adds the held groups whose every
        // element the folded level calls complete.
        let complete = input_tile.completion_at(CurryLevel::new(depth - 1));
        let values = codomain.as_ref();
        // A `Sole` group keeps its one element, and an accumulator states a collection it holds
        // over the paths within it, so the element's statements are restated within the
        // element's own path (`Predicate::within`).
        let element_paths = (matches!(self.kind, AggregateKind::Sole) && values.holds_a_level())
            .then(|| input_tile.paths_at(CurryLevel::new(depth)));

        // Fold each group into its row's accumulator. A group is a contiguous run of the
        // folded collection's values, so the fold stays vectorized.
        let kind = &self.kind;
        let accumulators = &mut self.accumulators;
        for (row, path) in parent_paths.iter().enumerate() {
            if obsolete.covers_path(path) {
                continue;
            }
            let (start, end) = folded.row_run(row);
            let acc = accumulators.entry(path.clone()).or_insert_with(|| {
                GroupAccumulator::new(*kind, &output_tiling, element_paths.is_some())
            });
            match &element_paths {
                // Each member of the group is an element of its own: the run can hold the held
                // member's grown element beside another member's.
                Some(paths) => {
                    for (member, element_path) in paths.iter().enumerate().take(end).skip(start) {
                        let mut element = values.select_rows(&[member]);
                        element.map_level_predicates(&mut |level, stated| {
                            stated.within(element_path, level)
                        });
                        acc.add_element(*kind, element, element_path);
                    }
                }
                None => acc.fold(*kind, values, start, end),
            }
        }

        Stated {
            levels,
            elements,
            complete,
        }
        .settled(self.accumulators.keys())
    }

    pub(crate) fn release(&mut self, obsolete: &TileGuard) {
        let removed: Vec<_> = self
            .accumulators
            .keys()
            .filter(|path| obsolete.covers_path(path))
            .cloned()
            .collect();
        self.accumulators
            .retain(|path, _| !obsolete.covers_path(path));
        for path in removed {
            for len in 1..path.len() {
                if !obsolete.covers_path(&path[..len]) {
                    self.keys_with_nothing_beneath.insert(path[..len].to_vec());
                }
            }
        }
        self.keys_with_nothing_beneath
            .retain(|path| !obsolete.covers_path(path));
    }
}

impl MapAggregateState {
    fn build(&self, stated: &Stated, projection: &Projection, tiling: &Tiling) -> Tile {
        let Stated {
            levels, complete, ..
        } = stated;
        let (extents, output_tiling) = folded_shape(tiling);
        let kind = &self.kind;
        // Completion is per path. An inner group can be complete while its enclosing
        // collections remain open; `complete` combines the statements at every level.
        let mut entries: Vec<(&[Value], &Tile)> = self
            .accumulators
            .iter()
            .map(|(path, acc)| (path.as_slice(), acc.tile()))
            .collect();
        // Sorted so the outermost column stays ordered and a parent's children sit
        // contiguously, which is what rebuilding the offsets assumes.
        entries.sort_by(|a, b| compare_paths(a.0, b.0));
        // A Sole group can be present before its member arrives. An empty accumulator
        // contributes no value row, so it cannot contribute a key or terminal flag either.
        entries.retain(|(path, acc)| {
            if kind.is_partial() && acc.rows() == 0 {
                return false;
            }
            if !kind.awaits_first_element(acc) {
                return true;
            }
            if complete.contains_path(path) {
                kind.no_value_of_nothing();
            }
            false
        });

        let terminal: Vec<bool> = entries
            .iter()
            .map(|(path, _)| complete.contains_path(path))
            .collect();
        // One accumulator per key, run together in path order: a scalar fold's rows are a
        // column, and `Sole`'s are the elements' own levels.
        let mut accumulator = output_tiling.empty_at_no_rows();
        for &(_, acc) in &entries {
            accumulator.merge_rows(acc.clone());
        }
        let aggregation = Tile::Aggregation {
            kind: self.kind,
            accumulator: Box::new(accumulator),
            terminal,
        };
        let mut paths: Vec<&[Value]> = entries.iter().map(|&(path, _)| path).collect();
        paths.extend(
            self.keys_with_nothing_beneath
                .iter()
                .filter(|key| !entries.iter().any(|(path, _)| path.starts_with(key)))
                .map(Vec::as_slice),
        );
        paths.sort_by(|a, b| compare_paths(a, b));
        let mut out =
            build_levels_from_paths(&paths, &extents, aggregation, levels[0].predicate.clone());
        // Each level beneath the outermost holds the input's keys at that level, so it
        // states what the input's does there: a group settles once some level on its path
        // is complete, and a level saying nothing would leave it looking open downstream.
        for (level, stated) in levels.iter().enumerate().skip(1) {
            if let Tile::DataFunction {
                domain_predicate, ..
            } = out.values_at_mut(CurryLevel::new(level))
            {
                *domain_predicate = stated.predicate.clone();
            }
        }
        // States each enclosing key whose value the level beneath states complete
        // (`Tile::state_held_complete`): a group settles at its own level, and no statement names
        // the key above it.
        out.state_held_complete();
        projection.apply(out, tiling)
    }
}

/// What the answers of a map aggregate's input state about completeness: the outermost keys
/// that are complete, each level's, the folded level's, and the groups that are, over whole
/// paths.
#[derive(Clone, Debug)]
struct Stated {
    /// Each enclosing collection level, outermost first.
    levels: Vec<StatedLevel>,
    /// The folded level's statement: the elements no answer will add to, over whole paths. Once
    /// compacted ([`Stated::compacted`]) it is the answers' statement united with every element
    /// of a complete group, held with each complete group's elements as one arm.
    elements: Predicate,
    /// The complete groups, over their whole paths.
    complete: Predicate,
}

/// An enclosing level's explicit completion and the evidence used to merge its follow flag.
#[derive(Clone, Debug)]
struct StatedLevel {
    predicate: Predicate,
    follows: FollowEvidence,
}

impl StatedLevel {
    fn statement(&self, beneath_whole: bool) -> &Predicate {
        if self.follows == FollowEvidence::Follows && beneath_whole {
            &Predicate::True
        } else {
            &self.predicate
        }
    }
}

impl Stated {
    /// Final keys at each enclosing level, including absent keys and completed groups. An
    /// accumulator with more elements to fold has no final key until its group closes.
    fn final_region(&self, tiling: &Tiling) -> TileGuard {
        let levels = self.levels.iter().enumerate().map(|(level, stated)| {
            Projection::keys_at(CurryLevel::new(level), stated.predicate.clone()).collection_guard()
        });
        TileGuard::flatten_or(levels.collect()).closed_keeping_row_ends(tiling)
    }

    /// What two answers state together.
    fn union(&self, other: &Stated) -> Stated {
        debug_assert_eq!(
            self.levels.len(),
            other.levels.len(),
            "two answers of one map aggregate's input have the same enclosing levels"
        );
        count_statement_work(top_arms(&self.elements) + top_arms(&other.elements));
        let mut levels = Vec::with_capacity(self.levels.len());
        let mut left_whole = self.elements.is_true();
        let mut right_whole = other.elements.is_true();
        for (left, right) in self.levels.iter().zip(&other.levels).rev() {
            let left_statement = left.statement(left_whole);
            let right_statement = right.statement(right_whole);
            left_whole = left_statement.is_true();
            right_whole = right_statement.is_true();
            let follows = left.follows.union(right.follows);
            // If the merged level stops following, preserve any completion its inputs
            // inherited from the level beneath.
            let predicate = if follows == FollowEvidence::Follows {
                left.predicate.union(&right.predicate)
            } else {
                left_statement.union(right_statement)
            };
            levels.push(StatedLevel { predicate, follows });
        }
        levels.reverse();
        Stated {
            levels,
            elements: self.elements.union(&other.elements),
            complete: self.complete.union(&other.complete),
        }
    }

    /// This statement with each of `groups`, the paths of the groups held, called complete where
    /// the elements' statement covers every element under it, in `complete` and at the groups'
    /// level: an answer of a pull beneath the groups' keys states only the elements it reads, so
    /// a group's elements can be stated complete in parts across answers, and a group that will
    /// gain no element is complete at its level, as the input would state it of an answer
    /// naming the whole group.
    fn settled<'a>(mut self, groups: impl Iterator<Item = &'a Vec<Value>>) -> Stated {
        let depth = self.levels.len();
        // A level whose keys follow the level beneath is complete once the answers together
        // state the level beneath complete under every path, and every group beneath it is then
        // complete. Answers of pulls beneath its keys each state part of the level beneath.
        let mut beneath_whole = self.elements.is_true();
        for level in self.levels.iter_mut().rev() {
            if level.follows == FollowEvidence::Follows && beneath_whole {
                level.predicate = Predicate::True;
                self.complete = Predicate::True;
            }
            beneath_whole = level.predicate.is_true();
        }
        let whole = Predicate::union_all(
            groups
                .filter(|path| {
                    debug_assert_eq!(
                        path.len(),
                        depth,
                        "a group's path names a key at every level above the folded one"
                    );
                    count_statement_work(top_arms(&self.complete) + top_arms(&self.elements));
                    !self.complete.contains_path(path) && self.elements.within(path, 0).is_true()
                })
                .map(|path| Predicate::exactly(path))
                .collect(),
        )
        // A group holding no element, as a row past the last of a finite range of rows, is
        // complete once the elements' statement covers every element under it too.
        .union(&self.elements.rows_whole_beneath());
        if whole.is_false() {
            return self;
        }
        self.complete = self.complete.union(&whole);
        let at_groups = self
            .levels
            .last_mut()
            .expect("a map aggregate folds beneath at least one level");
        at_groups.predicate = at_groups.predicate.union(&whole);
        self
    }

    /// This statement with every element of a complete group stated complete, held compacted:
    /// no arm qualified by groups names a complete group, and one arm qualified by `complete`
    /// names every element of a complete group. The compacted `elements` names exactly the
    /// region of the answers' statements united with every element of a complete group.
    ///
    /// The added region is true by the completeness contract
    /// (`src/interpreter/design-operators.md`, "The completeness contract"): the descendants of a
    /// complete path are complete at every depth. A group is in `complete` only where an answer
    /// stated a path on it complete ([`Tile::completion_at`]) or [`settled`](Self::settled) found
    /// every element under it stated complete. A debug build checks the contract on each answer
    /// the input gives (`completeness_violation`, which reads a statement through
    /// [`Predicate::descend`]).
    ///
    /// Closing feeds back into `settled`, which reads `elements`, and settles no group the
    /// answers and the contract leave open:
    ///
    /// - A held group outside `complete` reads only the arms whose groups contain it
    ///   ([`Predicate::within`]). The added arm's groups are `complete`, and taking `complete` out
    ///   of an arm's groups keeps every other group it names.
    /// - [`Predicate::rows_whole_beneath`] returns the groups of the added arm, which are
    ///   complete. It unites the keys of two arms only where one arm's groups contain the
    ///   other's, so the added arm adds keys only to groups that are complete. An arm with
    ///   `complete` taken out of its groups still names only groups that an answer stated its keys
    ///   under.
    /// - A level whose keys follow the level beneath closes once `elements` is `True`. Every
    ///   element of every group is then stated complete by an answer or by the contract, so the
    ///   level gains no key.
    ///
    /// The argument holds at every depth: `complete` and the arms' groups are whole paths, so a
    /// group that only an enclosing level states complete is in `complete` like any other.
    ///
    /// The compacted `elements` holds no arm per complete group, so its size follows the open
    /// groups and the size of `complete`, not the number of groups the answers ever stated. An
    /// unqualified arm states its keys under every group and is kept whole.
    fn compacted(mut self) -> Stated {
        if !self.complete.is_false() && !self.elements.is_true() {
            self.elements = without_groups(&self.elements, &self.complete).union(
                &Predicate::qualified(self.complete.clone(), Predicate::True),
            );
        }
        self
    }
}

#[cfg(debug_assertions)]
impl Stated {
    /// Panics unless this statement, compacted, is `uncompacted` as the contract closes it:
    /// `uncompacted` is the answers' statement united and settled as this one is, with no
    /// element of a complete group added. The expected statement adds to `uncompacted`'s
    /// elements every element of the groups `complete_before` names, the groups complete before
    /// this consume, then settles it over `groups`, the held groups' paths, then adds every
    /// element of the groups it calls complete: the steps `consume_input` takes, over the
    /// uncompacted representation, with the contract's region read through
    /// [`Predicate::descend`].
    ///
    /// Every observable the operator derives from the statement is compared as a region: the
    /// complete groups, which decide the held groups that are settled; each level's statement,
    /// which the output states; each level's follow evidence; the region published as final
    /// ([`final_region`](Self::final_region)); and the elements.
    fn check_against(
        &self,
        uncompacted: &Stated,
        complete_before: &Predicate,
        groups: &HashMap<Vec<Value>, GroupAccumulator>,
        tiling: &Tiling,
    ) {
        let same = |a: &Predicate, b: &Predicate| a.subsumes(b) && b.subsumes(a);
        let mut expected = Stated {
            levels: uncompacted.levels.clone(),
            elements: uncompacted.elements.union(&complete_before.descend(1)),
            complete: uncompacted.complete.clone(),
        }
        .settled(groups.keys());
        expected.elements = expected.elements.union(&expected.complete.descend(1));
        let mismatch = |what: &str,
                        compacted: &dyn std::fmt::Debug,
                        closed: &dyn std::fmt::Debug| {
            panic!(
                "a compacted map aggregate statement names the {what} the uncompacted one names \
                 closed over the complete groups: {compacted:?} against {closed:?}, from \
                 {uncompacted:?}"
            )
        };
        if !same(&self.complete, &expected.complete) {
            mismatch("complete groups", &self.complete, &expected.complete);
        }
        assert_eq!(
            self.levels.len(),
            expected.levels.len(),
            "a compacted map aggregate statement has the uncompacted one's levels"
        );
        for (level, (compacted, closed)) in self.levels.iter().zip(&expected.levels).enumerate() {
            if !same(&compacted.predicate, &closed.predicate) {
                mismatch(
                    &format!("statement of level {level}"),
                    &compacted.predicate,
                    &closed.predicate,
                );
            }
            if compacted.follows != closed.follows {
                mismatch(
                    &format!("follow evidence of level {level}"),
                    &compacted.follows,
                    &closed.follows,
                );
            }
        }
        let (published, expected_published) =
            (self.final_region(tiling), expected.final_region(tiling));
        if !(published.subsumes(&expected_published) && expected_published.subsumes(&published)) {
            mismatch("final region", &published, &expected_published);
        }
        if !same(&self.elements, &expected.elements) {
            mismatch("elements", &self.elements, &expected.elements);
        }
    }
}

/// `elements`, a statement of the folded level over whole paths, with the groups `groups` taken
/// out of every arm qualified by group. An unqualified arm is kept as it is.
///
/// Every arm qualified by group is a top-level arm: `elements` is one arm or an `Or` of arms,
/// and an `Or` nests no `Or` ([`Predicate::Or`]). A `Qualified` arm's `enclosing` holds the
/// groups, itself qualified where they sit beneath enclosing levels, and its `here` holds keys of
/// the folded level and is never qualified ([`Predicate::contains_path`] reads `here` with
/// [`Predicate::contains`], which refuses a qualified predicate).
fn without_groups(elements: &Predicate, groups: &Predicate) -> Predicate {
    match elements {
        Predicate::Or(arms) => {
            count_statement_work(arms.len());
            Predicate::union_all(
                arms.iter()
                    .map(|arm| {
                        debug_assert!(
                            !matches!(arm, Predicate::Or(_)),
                            "an `Or` of a folded level's statement nests no `Or`: {elements:?}"
                        );
                        without_groups(arm, groups)
                    })
                    .collect(),
            )
        }
        Predicate::Qualified { enclosing, here } => {
            debug_assert!(
                !here.qualifies(),
                "the keys a folded level's arm admits under its groups name no enclosing path: \
                 {elements:?}"
            );
            Predicate::qualified(enclosing.minus(groups), (**here).clone())
        }
        unqualified => unqualified.clone(),
    }
}

// Test-only count of the arms the statement's work on a consume visits: the elements of each side
// of `Stated::union`, the complete groups and the elements per held group `Stated::settled` reads,
// and the arms `without_groups` visits.
#[cfg(test)]
thread_local! {
    static STATEMENT_WORK: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn count_statement_work(_arms: usize) {
    #[cfg(test)]
    STATEMENT_WORK.with(|work| work.set(work.get() + _arms));
}

/// `work` run without counting toward the statement's work, for the debug build's check.
#[cfg(debug_assertions)]
fn uncounted<T>(work: impl FnOnce() -> T) -> T {
    #[cfg(test)]
    let counted = STATEMENT_WORK.with(std::cell::Cell::get);
    let result = work();
    #[cfg(test)]
    STATEMENT_WORK.with(|work| work.set(counted));
    result
}

/// How many arms `predicate` holds at its top: an `Or`'s arms, or one.
fn top_arms(predicate: &Predicate) -> usize {
    match predicate {
        Predicate::Or(arms) => arms.len(),
        _ => 1,
    }
}

impl TileProducer for MapAggregateProducer {
    /// Cut at the groups the accumulators hold.
    fn morsels(&self, guard: &TileGuard, rows: usize) -> Vec<TileGuard> {
        let state = self.state.read().unwrap_or_else(PoisonError::into_inner);
        if state.accumulators.len() + state.keys_with_nothing_beneath.len() <= rows {
            return vec![guard.clone()];
        }
        // Only outer keys determine the cuts. Several nested groups can share one outer key.
        let outer: HashSet<&Value> = state
            .accumulators
            .iter()
            .filter(|(_, acc)| !state.kind.awaits_first_element(acc.tile()))
            .map(|(path, _)| path)
            .chain(&state.keys_with_nothing_beneath)
            .map(|path| &path[0])
            .collect();
        cut_at_keys(guard, outer.into_iter().cloned(), rows, self.tiling())
    }

    fn state_info(&self) -> ProducerStateInfo {
        let state = self.state.read().unwrap_or_else(PoisonError::into_inner);
        let accumulators: usize = state
            .accumulators
            .iter()
            .map(|(path, acc)| path.len() + acc.tile().cell_count())
            .sum();
        ProducerStateInfo::holding(accumulators + state.keys_with_nothing_beneath.len())
    }

    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    fn as_breaking(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }

    /// Every level of the output is a level of the input, and the aggregation folds only the
    /// innermost beneath them.
    fn restates(&self) -> Restates {
        Restates::Every
    }

    /// The keys at every level are the input's, with each group beneath one whole, so the input
    /// is pulled at the projection and the answer is cut to it: accumulators for keys pulled
    /// earlier stay held, and a pull names the keys it wants. What the answers state is kept
    /// across pulls with the accumulators, since a pull beneath the groups' keys states only the
    /// elements it reads (`Stated::settled`).
    fn answers_from_state(&self) -> bool {
        true
    }
    fn get_impl(&self, guard: TileGuard) -> Tile {
        let projection = guard.projection_for(self);
        let state = self.state.read().unwrap_or_else(PoisonError::into_inner);
        match &state.stated {
            Some(stated) => state.build(stated, &projection, self.tiling()),
            None => self.tiling().empty_tile(),
        }
    }

    fn release_impl(&self, guard: TileGuard) {
        // In canonical form, so a release of every group beneath a key releases the key
        // ([`TileGuard::flatten_or`]).
        let obsolete = TileGuard::flatten_or(vec![self.obsolete_guard()]);
        self.state
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .release(&obsolete);
        {
            let input_guard = crate::interpreter::tiling::through_shared_levels(
                guard,
                self.tiling().levels(),
                self.input.tiling(),
            );
            self.input.release(input_guard);
        }
    }
}

impl MapAggregateProducer {
    /// Folds the groups the input answers at `guard`, a guard of the input's tiling, into the
    /// accumulators, releases the input at what the answer stated, and keeps what the answers
    /// state about completeness, together.
    fn consume_input(&self, guard: TileGuard, pushes: Option<&mut Pushes<'_>>) {
        assert!(guard.check_from(self.input.tiling()));
        if guard.is_empty() {
            return;
        }
        let mut tile = self.input.get(guard);
        let released = tile.to_guard();
        tile.compact();
        let mut state = self.state.write().unwrap_or_else(PoisonError::into_inner);
        let stated = state.fold(&tile, self.tiling(), &self.obsolete_guard());
        let before = state.stated.take();
        #[cfg(debug_assertions)]
        let (uncompacted, complete_before) = uncounted(|| {
            let uncompacted = match state.uncompacted.take() {
                Some(uncompacted) => uncompacted
                    .union(&stated)
                    .settled(state.accumulators.keys()),
                None => stated.clone(),
            };
            let complete_before = before
                .as_ref()
                .map_or(Predicate::False, |before| before.complete.clone());
            (uncompacted, complete_before)
        });
        let after = match &before {
            Some(before) => before.union(&stated).settled(state.accumulators.keys()),
            None => stated,
        }
        .compacted();
        #[cfg(debug_assertions)]
        {
            uncounted(|| {
                after.check_against(
                    &uncompacted,
                    &complete_before,
                    &state.accumulators,
                    self.tiling(),
                )
            });
            state.uncompacted = Some(uncompacted);
        }
        let complete = after.final_region(self.tiling());
        state.stated = Some(after);
        drop(state);
        self.input.release(released);
        if let Some(pushes) = pushes {
            pushes.publish(0, &complete, Some(&self.obsolete_guard()), |new, rows| {
                self.morsels(new, rows)
            });
        }
    }
}

impl Breaker for MapAggregateProducer {
    fn consume_impl(&self, _: InputId, guard: TileGuard) {
        self.consume_input(guard, None);
    }

    fn consume_for_dispatch(&self, _: InputId, guard: TileGuard, pushes: &mut Pushes<'_>) {
        self.consume_input(guard, Some(pushes));
    }

    fn finish_parallel_input(&self) {
        self.input.release(self.input.tiling().universal_guard());
    }

    /// Every input pipeline is closed and every claim is integrated, so no element reaches a
    /// group any more: every group is complete, whatever the answers stated of it. An answer
    /// beneath the groups' keys states only the members it reached, so without this a group
    /// whose last statement was partial would stay open, held back as undecided above.
    fn finish(&self, _: InputId, pushes: &mut Pushes<'_>) {
        debug_assert!(
            self.obsolete_guard().is_universal() || self.input.obsolete_guard().is_universal(),
            "{} states every group complete only after its input was released whole",
            self.name()
        );
        if let Some(stated) = &mut self
            .state
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .stated
        {
            for level in &mut stated.levels {
                level.predicate = Predicate::True;
            }
            stated.elements = Predicate::True;
            stated.complete = Predicate::True;
        }
        pushes.push_final(self);
    }

    fn input_tiling(&self, _: InputId) -> Tiling {
        self.input.tiling().clone()
    }

    fn input_released(&self, _: InputId) -> TileGuard {
        self.input.obsolete_guard().clone()
    }

    fn as_producer(&self) -> Option<&dyn BreakingProducer> {
        Some(self)
    }
}

impl BreakingProducer for MapAggregateProducer {
    /// The guard of the output the accumulators build, less every group whose accumulator is not
    /// terminal; empty before the first consume. A group still folding holds no decided value, so
    /// a push names it once its input is complete, and a reader that read it before reads it again
    /// then (`Pushes::push_final` pushes each region once).
    fn complete(&self) -> TileGuard {
        let state = self.state.read().unwrap_or_else(PoisonError::into_inner);
        let Some(stated) = &state.stated else {
            return self.tiling().empty_guard();
        };
        let built = state
            .build(stated, &Projection::Everything, self.tiling())
            .to_guard();
        let folding: Vec<Predicate> = state
            .accumulators
            .keys()
            .filter(|path| !stated.complete.contains_path(path))
            .map(|path| Predicate::exactly(path))
            .collect();
        let Some(depth) = state.accumulators.keys().next().map(Vec::len) else {
            return built;
        };
        debug_assert!(
            state.accumulators.keys().all(|path| path.len() == depth),
            "every group of a map aggregate is keyed at the same depth"
        );
        match Projection::keys_at(CurryLevel::new(depth - 1), Predicate::union_all(folding)) {
            Projection::Nothing => built,
            folding => guard_minus(&built, &folding.collection_guard()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{QuietSpy, ReleaseSpy};
    use crate::interpreter::tiling::KeysFollow;
    use crate::interpreter::{BaseType, Extent, Predicate, Tile};
    fn int_function(domain: Vec<u64>, values: Vec<i64>) -> Tile {
        Tile::data_function(
            Tile::from_uints(domain),
            Box::new(Tile::Scalar(ColumnValue::ints(values))),
            Predicate::True,
            BitSet::new(),
        )
    }

    /// The list `values`, complete.
    fn int_list(values: Vec<i64>) -> Tile {
        Tile::data_function(
            Tile::from_indices(0..values.len() as u64),
            Box::new(Tile::Scalar(ColumnValue::ints(values))),
            Predicate::True,
            BitSet::new(),
        )
    }

    /// A map aggregate keeps what its input's answers state across consumes, so a group whose
    /// elements two answers state complete in parts is terminal once the parts cover it.
    #[test]
    fn a_pulled_group_stated_complete_in_parts_is_terminal() {
        use crate::interpreter::tile_operators::test_helpers::ScriptedProducer;
        let point = |k: u64| Predicate::point(Value::UInt(k));
        let input_tiling = Tiling::data_function(
            Extent::UInt,
            Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(BaseType::Int))),
        );
        let through_two = Predicate::at_or_below(Value::UInt(2));
        // Group 0's elements, stated complete through `stated` beneath it.
        let group = |keys: Vec<u64>, values: Vec<i64>, stated: Predicate| {
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(vec![0])),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::from_uints(keys),
                    Box::new(Tile::Scalar(ColumnValue::ints(values))),
                    Predicate::qualified(point(0), stated),
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )
        };
        let (input, cell) = ScriptedProducer::new(
            group(vec![0, 1, 2], vec![1, 2, 3], through_two.clone()),
            input_tiling,
        );
        let output = Tiling::data_function(
            Extent::UInt,
            Tiling::Aggregation {
                kind: AggregateKind::Sum,
                accumulator: Box::new(Tiling::cells(Extent::Base(BaseType::Int))),
            },
        );
        let sums = MapAggregateProducer::new(
            ProducerBase::unowned(MapAggregateProducer::alloc_id(), &output),
            Box::new(input),
            AggregateKind::Sum,
        );
        let key = TileGuard::Function(FunctionGuard::Domain(point(0)));
        sums.consume_in_pipeline(InputId::ONLY, key.clone());
        *cell.write().unwrap_or_else(PoisonError::into_inner) =
            group(vec![3, 4], vec![4, 5], Predicate::True.minus(&through_two));
        sums.consume_in_pipeline(InputId::ONLY, key.clone());
        let answer = sums.get(key);
        let Tile::DataFunction { codomain, .. } = &answer else {
            panic!("a collection of sums, got {answer:?}")
        };
        assert!(codomain.is_terminal(), "{answer:?}");
    }

    /// Beneath an enclosing level, a group still folding is left out of what the aggregate holds
    /// decided, and its sibling settled by the same answer is not.
    #[test]
    fn a_folding_group_beneath_a_level_is_not_held_decided() {
        use crate::interpreter::dispatcher::{Dispatcher, Entry, PipelineId};
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpy;
        let uints = || Extent::UInt;
        let input_tiling = Tiling::data_function(
            uints(),
            Tiling::data_function(
                uints(),
                Tiling::data_function(uints(), Tiling::cells(Extent::Base(BaseType::Int))),
            ),
        );
        // Row 0 holds groups 0 and 1, each of elements 0 and 1; group 0 is stated whole and
        // group 1 through element 1.
        let groups = Tile::grouped(
            vec![0],
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::Scalar(ColumnValue::UInts(vec![0, 1, 0, 1])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2, 3, 4]))),
                Predicate::qualified(
                    Predicate::exactly(&[Value::UInt(0), Value::UInt(0)]),
                    Predicate::True,
                )
                .union(&Predicate::qualified(
                    Predicate::exactly(&[Value::UInt(0), Value::UInt(1)]),
                    Predicate::at_or_below(Value::UInt(1)),
                )),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let input = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(groups),
            Predicate::False,
            BitSet::new(),
        );
        let (input, _, _) = ProjectionSpy::new(input, input_tiling.clone());
        let output = Tiling::data_function(
            uints(),
            Tiling::data_function(
                uints(),
                Tiling::Aggregation {
                    kind: AggregateKind::Sum,
                    accumulator: Box::new(Tiling::cells(Extent::Base(BaseType::Int))),
                },
            ),
        );
        let mut sums = MapAggregateProducer::new(
            ProducerBase::unowned(MapAggregateProducer::alloc_id(), &output),
            Box::new(input),
            AggregateKind::Sum,
        );
        let (source, reader) = (PipelineId(0), PipelineId(1));
        sums.base_mut()
            .pushing_to(Arc::new(Entry::new(reader, output.clone())));
        let dispatcher = Dispatcher::new(vec![vec![], vec![0]], 32).with_source(&sums);
        let mut pushes = dispatcher.pushes(source);
        sums.consume_for_dispatch(InputId::ONLY, input_tiling.universal_guard(), &mut pushes);
        dispatcher.land(pushes);
        let morsel = dispatcher
            .claim_morsel(reader)
            .expect("the inner group was published");
        let group = |g: u64| [Value::UInt(0), Value::UInt(g)];
        for held in [&sums.complete(), &morsel.guard] {
            assert!(held.covers_path(&group(0)), "group 0 is settled: {held:?}");
            assert!(
                !held.covers_path(&group(1)),
                "group 1 is still folding: {held:?}"
            );
        }
        dispatcher.acknowledge(morsel);
        assert!(dispatcher.claim_morsel(reader).is_none());
    }

    /// A group whose elements two answers state complete in parts is complete once the parts
    /// cover every element, as answers of pulls beneath the groups' keys state them; until then
    /// its accumulator is not terminal and the aggregate holds nothing decided under its key.
    #[rstest_log::rstest]
    #[case::with_last_elements(5)]
    #[case::closure_without_an_element(3)]
    fn a_group_stated_complete_in_parts_publishes_once_they_cover_it(#[case] count: u64) {
        use crate::interpreter::dispatcher::{BreakerHandle, Dispatcher, Entry, PipelineId};
        use crate::interpreter::tile_operators::test_helpers::{ProjectionSpy, paths_guard};
        let point = |k: u64| Predicate::point(Value::UInt(k));
        let input_tiling = Tiling::data_function(
            Extent::UInt,
            Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(BaseType::Int))),
        );
        // The second claim covers every position past element 2, including an empty tail.
        let whole = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(int_function(
                (0..count).collect(),
                (1..=count as i64).collect(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let (input, _, _) = ProjectionSpy::new(whole, input_tiling);
        let output = Tiling::data_function(
            Extent::UInt,
            Tiling::Aggregation {
                kind: AggregateKind::Sum,
                accumulator: Box::new(Tiling::cells(Extent::Base(BaseType::Int))),
            },
        );
        let mut sums = MapAggregateProducer::new(
            ProducerBase::unowned(MapAggregateProducer::alloc_id(), &output),
            Box::new(input),
            AggregateKind::Sum,
        );
        let through_two = Predicate::at_or_below(Value::UInt(2));
        let (source, reader) = (PipelineId(0), PipelineId(1));
        sums.base_mut()
            .pushing_to(Arc::new(Entry::new(reader, output.clone())));
        let chain: BreakerHandle = Arc::new(sums);
        let dispatcher = Dispatcher::new(vec![vec![], vec![0]], 32).with_source(&*chain);
        let consume = |region| {
            dispatcher.queue_for(source, &paths_guard(Predicate::qualified(point(0), region)));
            let morsel = dispatcher.claim_morsel(source).expect("input morsel");
            crate::interpreter::dispatcher::consume(
                &dispatcher,
                std::slice::from_ref(&chain),
                morsel,
            );
        };
        consume(through_two.clone());
        assert!(
            dispatcher.claim_morsel(reader).is_none(),
            "the partial sum stays private"
        );
        consume(Predicate::True.minus(&through_two));
        let morsel = dispatcher
            .claim_morsel(reader)
            .expect("the last claim publishes group 0");
        assert_eq!(morsel.guard, Projection::admitting(point(0)).guard(&output));
        let answer = chain.get(morsel.guard.clone());
        dispatcher.acknowledge(morsel);
        assert!(
            dispatcher.claim_morsel(reader).is_none(),
            "one announcement for group 0"
        );
        let Tile::DataFunction {
            codomain,
            domain_predicate,
            ..
        } = &answer
        else {
            panic!("a collection of sums, got {answer:?}")
        };
        assert!(domain_predicate.contains(&Value::UInt(0)), "{answer:?}");
        assert!(codomain.is_terminal(), "{answer:?}");
        let Tile::Aggregation { accumulator, .. } = &**codomain else {
            panic!("a sum")
        };
        assert_eq!(
            **accumulator,
            Tile::Scalar(ColumnValue::ints(vec![(1..=count as i64).sum()]))
        );
    }

    /// An `Aggregate`'s accumulator *is* its whole output, so once the consumer
    /// has released it there is nothing left to hand back. Re-emitting it would
    /// return released data, which a caching consumer merges into itself twice.
    #[test]
    fn aggregate_goes_quiet_after_a_universal_release() {
        let in_tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (spy, _released) = ReleaseSpy::new(int_list(vec![10, 20]), in_tiling.clone());
        let tiling = Tiling::Aggregation {
            kind: AggregateKind::Sum,
            accumulator: Box::new(Tiling::cells(Extent::Base(BaseType::Int))),
        };
        let producer = AggregateProducer::new(
            ProducerBase::unowned(AggregateProducer::alloc_id(), &tiling),
            Box::new(spy),
        );

        producer.consume_in_pipeline(InputId::ONLY, in_tiling.universal_guard());
        let first = producer.get(tiling.universal_guard());
        let Tile::Aggregation { accumulator, .. } = &first else {
            panic!("expected an Aggregation tile, got {first:?}");
        };
        assert_eq!(
            *accumulator,
            Box::new(Tile::Scalar(ColumnValue::ints(vec![30])))
        );

        producer.release(tiling.universal_guard());
        assert_eq!(
            producer.get(tiling.universal_guard()),
            tiling.empty_tile(),
            "a released accumulator must not be handed back"
        );
    }

    /// The release also has to reach the input in full. A consume releases only what was
    /// delivered, so an aggregate finishing before its source ran dry would otherwise strand
    /// the remainder upstream.
    #[test]
    fn aggregate_releases_its_input_universally() {
        let in_tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (spy, released) = ReleaseSpy::new(int_list(vec![10]), in_tiling.clone());
        let tiling = Tiling::Aggregation {
            kind: AggregateKind::Sum,
            accumulator: Box::new(Tiling::cells(Extent::Base(BaseType::Int))),
        };
        let producer = AggregateProducer::new(
            ProducerBase::unowned(AggregateProducer::alloc_id(), &tiling),
            Box::new(spy),
        );

        producer.release(tiling.universal_guard());
        assert!(
            released
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .iter()
                .any(TileGuard::is_universal),
            "expected a universal release to reach the input, got {:?}",
            released.read().unwrap_or_else(PoisonError::into_inner)
        );
        let _ = in_tiling;
    }

    /// A per-key release drops exactly those accumulators. `get_impl` builds its output from
    /// every accumulator it holds, so a key kept after its release would be emitted again.
    ///
    /// The input here declares itself final, so the consume already releases it whole
    /// ([`Tile::to_guard`]) and every later guard is covered by that one. Forwarding is
    /// therefore not observable on this fixture, and
    /// [`map_aggregate_forwards_a_per_key_release_to_an_open_input`] pins it on one where
    /// it is.
    #[test]
    fn map_aggregate_drops_a_per_key_release() {
        let key_extent = Extent::Base(BaseType::Int);
        let in_tiling = Tiling::data_function(
            key_extent.clone(),
            Tiling::data_function(
                Extent::Base(BaseType::Int),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        // Keys 1 and 2, each with two values: 1 -> [10, 20], 2 -> [30, 40].
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2])),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::Scalar(ColumnValue::ints(vec![0, 1, 0, 1])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20, 30, 40]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let (spy, released) = QuietSpy::new(tile, in_tiling.clone());
        let out_tiling = Tiling::data_function(
            key_extent,
            Tiling::Aggregation {
                kind: AggregateKind::Sum,
                accumulator: Box::new(Tiling::cells(Extent::Base(BaseType::Int))),
            },
        );
        let producer = MapAggregateProducer::new(
            ProducerBase::unowned(MapAggregateProducer::alloc_id(), &out_tiling),
            Box::new(spy),
            AggregateKind::Sum,
        );

        producer.consume_in_pipeline(InputId::ONLY, in_tiling.universal_guard());
        let first = producer.get(out_tiling.universal_guard());
        let Tile::DataFunction { domain, .. } = &first else {
            panic!("expected a collection, got {first:?}");
        };
        assert_eq!(domain.len(), 2, "both keys aggregate on the consume");

        // Release key 1 only.
        let key_one = TileGuard::Function(FunctionGuard::Domain(Predicate::Intervals(
            intervalsets::IntervalSet::from(intervalsets::Interval::closed(
                Value::int(1),
                Value::int(1),
            )),
        )));
        producer.release(key_one.clone());

        // Key 1 is released at the input, by the universal release the consume already
        // issued. Which guard covered it is the sibling test's subject, not this one's.
        assert!(
            released
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .iter()
                .any(|g| g.is_universal() || *g == key_one),
            "the released key must be covered at the input, got {:?}",
            released.read().unwrap_or_else(PoisonError::into_inner)
        );
        let second = producer.get(out_tiling.universal_guard());
        let Tile::DataFunction { domain, .. } = &second else {
            panic!("expected a collection, got {second:?}");
        };
        assert_eq!(
            domain.index_at(0),
            Value::int(2),
            "only the unreleased key may be emitted, got {second:?}"
        );
        assert_eq!(domain.len(), 1, "the released key must be gone: {second:?}");
    }

    /// A per-key release **reaches the input**, which the case above cannot show.
    ///
    /// Key 2's group is still growing, so [`Tile::to_guard`] stops inside it and the consume
    /// releases only the path as far as it got. Releasing key 2 whole reaches past that path,
    /// so the producer forwards it for the key to be reclaimed: the input's keys are this
    /// producer's accumulator keys.
    #[test]
    fn map_aggregate_forwards_a_per_key_release_to_an_open_input() {
        let key_extent = Extent::Base(BaseType::Int);
        let in_tiling = Tiling::data_function(
            key_extent.clone(),
            Tiling::data_function(
                Extent::Base(BaseType::Int),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        // Key 1 holds its whole group; key 2 has delivered the first of its two.
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2])),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::Scalar(ColumnValue::ints(vec![0, 1, 0])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20, 30]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::at_or_below(Value::int(1)),
            BitSet::new(),
        );
        let (spy, released) = QuietSpy::new(tile, in_tiling.clone());
        let out_tiling = Tiling::data_function(
            key_extent,
            Tiling::Aggregation {
                kind: AggregateKind::Sum,
                accumulator: Box::new(Tiling::cells(Extent::Base(BaseType::Int))),
            },
        );
        let producer = MapAggregateProducer::new(
            ProducerBase::unowned(MapAggregateProducer::alloc_id(), &out_tiling),
            Box::new(spy),
            AggregateKind::Sum,
        );
        producer.consume_in_pipeline(InputId::ONLY, in_tiling.universal_guard());
        assert!(
            !released
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .iter()
                .any(TileGuard::is_universal),
            "a bounded predicate is not released whole, got {:?}",
            released.read().unwrap_or_else(PoisonError::into_inner)
        );

        let key_two = TileGuard::Function(FunctionGuard::Domain(Predicate::Intervals(
            intervalsets::IntervalSet::from(intervalsets::Interval::closed(
                Value::int(2),
                Value::int(2),
            )),
        )));
        producer.release(key_two.clone());
        assert!(
            released
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .contains(&key_two),
            "the per-key release must reach the input, got {:?}",
            released.read().unwrap_or_else(PoisonError::into_inner)
        );
    }

    /// An input holding the group `[0, 2, 1]` under an open outer key, the order `Tile::merge`
    /// gives two interleaving deliveries. The first consume sums 330 and releases what it read,
    /// so a second consume adds nothing.
    #[test]
    fn a_sum_over_a_group_held_out_of_order_counts_each_element_once() {
        let uint = || Extent::UInt;
        let int = || Extent::Base(BaseType::Int);
        let in_tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int())));
        let tile = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![0, 2, 1]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![100, 120, 110]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let (spy, _) = QuietSpy::new(tile, in_tiling.clone());
        let out_tiling = Tiling::data_function(
            uint(),
            Tiling::Aggregation {
                kind: AggregateKind::Sum,
                accumulator: Box::new(Tiling::cells(int())),
            },
        );
        let producer = MapAggregateProducer::new(
            ProducerBase::unowned(MapAggregateProducer::alloc_id(), &out_tiling),
            Box::new(spy),
            AggregateKind::Sum,
        );
        producer.consume_in_pipeline(InputId::ONLY, in_tiling.universal_guard());
        producer.consume_in_pipeline(InputId::ONLY, in_tiling.universal_guard());
        let second = producer.get(out_tiling.universal_guard());
        let Tile::Aggregation { accumulator, .. } = second.values_at(CurryLevel::new(1)) else {
            panic!("the fold sits beneath one level, got {second:?}")
        };
        assert_eq!(
            **accumulator,
            Tile::Scalar(ColumnValue::ints(vec![330])),
            "each element counted once"
        );
    }

    /// Two answers unite whether the groups' keys follow the level beneath as a merge of their
    /// tiles would: an answer holding no group and stating nothing leaves the other's flag, an
    /// answer stating that its keys do not follow keeps the union from following whether or not it
    /// holds groups, and two holding groups follow only where both do. The order does not matter.
    #[test]
    fn answers_unite_the_groups_flag_as_a_merge_of_their_tiles_does() {
        use KeysFollow::{DoesNot, Follows as Follow, Unstated};
        let answer = |follows: KeysFollow, keys: usize| Stated {
            levels: vec![StatedLevel {
                predicate: Predicate::False,
                follows: FollowEvidence::from_level(follows, keys),
            }],
            elements: Predicate::False,
            complete: Predicate::False,
        };
        let united = |a: (KeysFollow, usize), b: (KeysFollow, usize)| {
            let one = answer(a.0, a.1).union(&answer(b.0, b.1)).levels[0].follows;
            let other = answer(b.0, b.1).union(&answer(a.0, a.1)).levels[0].follows;
            assert_eq!(one, other, "{a:?} and {b:?} unite in either order");
            one
        };
        assert_eq!(united((Follow, 2), (Unstated, 0)), FollowEvidence::Follows);
        assert_eq!(united((Unstated, 0), (Follow, 0)), FollowEvidence::Follows);
        assert_eq!(
            united((Unstated, 0), (Unstated, 0)),
            FollowEvidence::UnstatedEmpty
        );
        assert_eq!(united((DoesNot, 0), (Follow, 0)), FollowEvidence::DoesNot);
        assert_eq!(united((DoesNot, 0), (Follow, 2)), FollowEvidence::DoesNot);
        assert_eq!(united((Follow, 2), (Unstated, 1)), FollowEvidence::DoesNot);
        assert_eq!(united((Follow, 2), (Follow, 1)), FollowEvidence::Follows);
        assert_eq!(
            united((Unstated, 0), (Unstated, 1)),
            FollowEvidence::UnstatedWithKeys
        );
    }

    /// An answer that follows states the groups' level complete once it states the level beneath
    /// complete, and a union with an earlier answer that holds no group and states its keys do not
    /// follow keeps that statement, in either order, though the union no longer follows.
    #[test]
    fn a_union_that_does_not_follow_keeps_what_an_answer_that_follows_states() {
        let withheld = Stated {
            levels: vec![StatedLevel {
                predicate: Predicate::False,
                follows: FollowEvidence::DoesNot,
            }],
            elements: Predicate::False,
            complete: Predicate::False,
        };
        let whole = Stated {
            levels: vec![StatedLevel {
                predicate: Predicate::False,
                follows: FollowEvidence::Follows,
            }],
            elements: Predicate::True,
            complete: Predicate::False,
        };
        for united in [withheld.union(&whole), whole.union(&withheld)] {
            assert_eq!(united.levels[0].follows, FollowEvidence::DoesNot);
            assert!(united.levels[0].predicate.is_true());
        }
    }

    /// Groups whose keys follow the level beneath are complete once the answers consumed state
    /// that level complete under every path, each answer stating part of it: a group no answer
    /// holds is complete then, as every held one is.
    #[test]
    fn groups_following_the_level_beneath_settle_once_their_parts_cover_it() {
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpy;
        let uint = || Extent::UInt;
        let int = || Extent::Base(BaseType::Int);
        let in_tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int())));
        let mut tile = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![0, 1]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let Tile::DataFunction {
            keys_follow_beneath,
            ..
        } = &mut tile
        else {
            unreachable!("a collection")
        };
        *keys_follow_beneath = KeysFollow::Follows;
        let (spy, _, _) = ProjectionSpy::new(tile, in_tiling);
        let out_tiling = Tiling::data_function(
            uint(),
            Tiling::Aggregation {
                kind: AggregateKind::Sum,
                accumulator: Box::new(Tiling::cells(int())),
            },
        );
        let producer = MapAggregateProducer::new(
            ProducerBase::unowned(MapAggregateProducer::alloc_id(), &out_tiling),
            Box::new(spy),
            AggregateKind::Sum,
        );
        let beneath = |keys: Predicate| {
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
                FunctionGuard::Domain(keys),
            ))))
        };
        let first = Predicate::point(Value::UInt(0));
        producer.consume_in_pipeline(InputId::ONLY, beneath(first.clone()));
        assert!(
            !producer.complete().covers_path(&[Value::UInt(5)]),
            "{:?}",
            producer.complete()
        );
        producer.consume_in_pipeline(InputId::ONLY, beneath(Predicate::True.minus(&first)));
        let held = producer.complete();
        assert!(held.covers_path(&[Value::UInt(5)]), "{held:?}");
        assert!(held.covers_path(&[Value::UInt(0)]), "{held:?}");
    }

    /// A group the input settles at an inner level is stated settled at the same level of
    /// the output, which holds the input's keys there.
    #[test]
    fn map_aggregate_states_a_settled_group_at_its_own_level() {
        let uint = || Extent::UInt;
        let int = || Extent::Base(BaseType::Int);
        let in_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int()))),
        );
        // Outer row 0 is open; the level beneath calls key 0 under row 0 complete, so the
        // group at (0, 0) is whole.
        let tile = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![0]),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::from_uints(vec![0, 1]),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20]))),
                    Predicate::False,
                    BitSet::new(),
                )),
                Predicate::qualified(Predicate::point(Value::UInt(0)), Predicate::True),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let (spy, _released) = QuietSpy::new(tile, in_tiling.clone());
        let out_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(
                uint(),
                Tiling::Aggregation {
                    kind: AggregateKind::Sum,
                    accumulator: Box::new(Tiling::cells(int())),
                },
            ),
        );
        let producer = MapAggregateProducer::new(
            ProducerBase::unowned(MapAggregateProducer::alloc_id(), &out_tiling),
            Box::new(spy),
            AggregateKind::Sum,
        );
        producer.consume_in_pipeline(InputId::ONLY, in_tiling.universal_guard());
        let out = producer.get(out_tiling.universal_guard());
        let Tile::Aggregation { terminal, .. } = out.values_at(CurryLevel::new(2)) else {
            panic!("the fold sits beneath two levels, got {out:?}")
        };
        assert!(
            out.level_statement().contains(&Value::UInt(0)),
            "key 0's one group settles, so the answer states key 0: {out:?}"
        );
        assert_eq!(
            terminal.as_slice(),
            &[true],
            "the any-level rule settles the group: {out:?}"
        );
        let Tile::DataFunction {
            domain_predicate, ..
        } = out.values_at(CurryLevel::new(1))
        else {
            panic!("the output's second level is a collection, got {out:?}")
        };
        assert!(
            domain_predicate.contains_path(&[Value::UInt(0), Value::UInt(0)]),
            "the input settles (0, 0) at this level, and the output says nothing: \
             {domain_predicate:?}"
        );
    }

    /// A key above the groups with nothing beneath it maps to the empty collection, so the
    /// output keeps it, after the consume that delivers it and after later ones. Outer key 0
    /// holds no group and outer key 1 holds the group `(1, 0) -> [10, 20]`.
    #[test]
    fn map_aggregate_keeps_a_key_with_nothing_beneath() {
        let uint = || Extent::UInt;
        let int = || Extent::Base(BaseType::Int);
        let in_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int()))),
        );
        let tile = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 0],
                Tile::from_uints(vec![0]),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::from_uints(vec![0, 1]),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20]))),
                    Predicate::False,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let (spy, _released) = QuietSpy::new(tile, in_tiling.clone());
        let out_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(
                uint(),
                Tiling::Aggregation {
                    kind: AggregateKind::Sum,
                    accumulator: Box::new(Tiling::cells(int())),
                },
            ),
        );
        let producer = MapAggregateProducer::new(
            ProducerBase::unowned(MapAggregateProducer::alloc_id(), &out_tiling),
            Box::new(spy),
            AggregateKind::Sum,
        );
        for consume in ["first", "second"] {
            producer.consume_in_pipeline(InputId::ONLY, in_tiling.universal_guard());
            let out = producer.get(out_tiling.universal_guard());
            let Tile::DataFunction { domain, .. } = &out else {
                panic!("the output is a collection, got {out:?}")
            };
            assert_eq!(
                domain.as_ref(),
                &Tile::from_uints(vec![0, 1]),
                "both outer keys stand after the {consume} consume: {out:?}"
            );
            let groups = out.values_at(CurryLevel::new(1));
            assert_eq!(groups.row_run(0), (0, 0), "key 0 holds nothing: {out:?}");
            assert_eq!(groups.row_run(1), (0, 1), "key 1 holds its group: {out:?}");
        }
    }
}

#[cfg(test)]
mod aggregate_projection_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, ProjectionSpy, indices_between, ints_by_position,
    };
    use crate::interpreter::{BaseType, Extent, Tile};

    /// `sum(xs)` over a finished stream `[1, 2, 3, 4]`, with the stream's pulls logged.
    fn sum_of_finished_stream() -> (AggregateProducer, GuardLog) {
        let in_tiling = Tiling::data_function(
            Extent::uint_range(4),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (stream, pulled, _) =
            ProjectionSpy::new(ints_by_position(&[1, 2, 3, 4], true), in_tiling);
        let tiling = Tiling::Aggregation {
            kind: AggregateKind::Sum,
            accumulator: Box::new(Tiling::cells(Extent::Base(BaseType::Int))),
        };
        (
            AggregateProducer::new(
                ProducerBase::unowned(AggregateProducer::alloc_id(), &tiling),
                Box::new(stream),
            ),
            pulled,
        )
    }

    /// `sum(evens ++ odds)` while the odd arm delivers late. Each consume pulls the union, which
    /// returns what the arms hold and have not had released, and the aggregate releases what it
    /// folded, so a row is folded once however many times the union is pulled: the sum grows by
    /// the rows that arrive and by nothing else.
    #[test]
    fn a_sum_over_a_union_folds_each_row_once_across_pulls() {
        use crate::interpreter::tile_operators::UnionOperator;
        use crate::interpreter::tile_operators::test_helpers::{
            ScriptedOp, indices_between, int_list_column,
        };
        use crate::interpreter::{FunctionGuard, Predicate, SubscribeContext, Value};

        let stream = Tiling::data_function(
            Extent::uint_range(8),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let TileGuard::Function(FunctionGuard::Domain(through_3)) = indices_between(0, 3) else {
            unreachable!("indices_between names a key region")
        };
        let (even, _) = ScriptedOp::new(
            int_list_column(vec![0, 2, 4, 6], Predicate::True),
            stream.clone(),
        );
        let (odd, odd_cell) = ScriptedOp::new(int_list_column(vec![1, 3], through_3), stream);
        let union = UnionOperator::new_flat(
            vec![Arc::new(even), Arc::new(odd)],
            Extent::Base(BaseType::Int),
        );
        let sum = Arc::new(Aggregate::new(Arc::new(union), AggregateKind::Sum));
        let mut cx = SubscribeContext::new();
        let producer =
            sum.clone()
                .subscribe(sum.tiling().universal_guard(), Box::new(|| {}), &mut cx);
        let breaker = breaker_of(&*producer);
        let consume_and_read = || {
            let whole = breaker.input_tiling(InputId::ONLY).universal_guard();
            breaker.consume_in_pipeline(InputId::ONLY, whole);
            producer.get(sum.tiling().universal_guard())
        };
        let total = |tile: Tile| {
            let Tile::Aggregation {
                accumulator,
                terminal,
                ..
            } = tile
            else {
                panic!("an aggregation, got {tile:?}")
            };
            (*accumulator, terminal)
        };
        let open = || vec![false];

        // The odd arm has decided `0..=3` only, so the sum is a running one.
        let (first, terminal) = total(consume_and_read());
        assert_eq!(
            first,
            Tile::Scalar(ColumnValue::ints(vec![1 + 2 + 3 + 4 + 6]))
        );
        assert_eq!(terminal, open());

        // Nothing has arrived since, so the same consume adds nothing and stays open.
        let (again, terminal) = total(consume_and_read());
        assert_eq!(again, first);
        assert_eq!(terminal, open());

        // The odd arm delivers row 5 without finishing: the sum takes it once and stays open.
        *odd_cell.write().unwrap_or_else(PoisonError::into_inner) =
            int_list_column(vec![1, 3, 5], Predicate::exactly(&[Value::index(5)]));
        let (partial, terminal) = total(consume_and_read());
        assert_eq!(partial, Tile::Scalar(ColumnValue::ints(vec![16 + 5])));
        assert_eq!(terminal, open());

        // Both arms have now decided every position, so the sum is final.
        *odd_cell.write().unwrap_or_else(PoisonError::into_inner) =
            int_list_column(vec![1, 3, 5, 7], Predicate::True);
        let (last, terminal) = total(consume_and_read());
        assert_eq!(last, Tile::Scalar(ColumnValue::ints(vec![(0..8).sum()])));
        assert_eq!(terminal, vec![true]);
    }

    /// The fold reads the whole stream, and what it answers is one terminal accumulator.
    #[test]
    fn a_sum_reads_the_whole_stream() {
        let (sum, pulled) = sum_of_finished_stream();
        let whole = sum.input.tiling().universal_guard();
        sum.consume_in_pipeline(InputId::ONLY, whole);
        let tile = sum.get(sum.tiling().universal_guard());
        let Tile::Aggregation {
            accumulator,
            terminal,
            ..
        } = tile
        else {
            panic!("an aggregation")
        };
        assert_eq!(*accumulator, Tile::Scalar(ColumnValue::ints(vec![10])));
        assert_eq!(terminal, vec![true]);
        assert_eq!(
            pulled.read().unwrap_or_else(PoisonError::into_inner).len(),
            1
        );
        assert!(pulled.read().unwrap_or_else(PoisonError::into_inner)[0].is_universal());
    }

    #[test]
    fn a_sum_asked_for_nothing_reads_nothing() {
        let (mut sum, pulled) = sum_of_finished_stream();
        let tile = sum.read_in_pipeline(sum.tiling().empty_guard());
        assert_eq!(tile, sum.tiling().empty_tile());
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }

    #[test]
    #[should_panic(expected = "one accumulator")]
    fn a_key_projection_of_a_sum_is_rejected() {
        let (mut sum, _) = sum_of_finished_stream();
        sum.read_in_pipeline(indices_between(0, 1));
    }
}

#[cfg(test)]
mod extract_aggregate_projection_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{GuardLog, ProjectionSpy, keys_between};
    use crate::interpreter::{BaseType, Extent, Tile};

    /// `sum(xs)` extracted once the aggregation is terminal: an accumulator holding `10`.
    fn extract_of_finished_sum() -> (ExtractAggregateProducer, GuardLog) {
        let accumulator = Tiling::cells(Extent::Base(BaseType::Int));
        let in_tiling = Tiling::Aggregation {
            kind: AggregateKind::Sum,
            accumulator: Box::new(accumulator.clone()),
        };
        let finished = Tile::Aggregation {
            kind: AggregateKind::Sum,
            accumulator: Box::new(Tile::Scalar(ColumnValue::ints(vec![10]))),
            terminal: vec![true],
        };
        let (input, pulled, _) = ProjectionSpy::new(finished, in_tiling);
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        (
            ExtractAggregateProducer::new(
                ProducerBase::unowned(ExtractAggregateProducer::alloc_id(), &tiling),
                Box::new(input),
                AggregateKind::Sum,
            ),
            pulled,
        )
    }

    #[test]
    fn a_finished_sum_extracts_whole() {
        let (extract, pulled) = extract_of_finished_sum();
        let whole = extract.input.tiling().universal_guard();
        extract.consume_in_pipeline(InputId::ONLY, whole);
        let tile = extract.get(extract.tiling().universal_guard());
        assert_eq!(tile, Tile::Scalar(ColumnValue::ints(vec![10])));
        assert!(pulled.read().unwrap_or_else(PoisonError::into_inner)[0].is_universal());
    }

    #[test]
    fn an_extract_asked_for_nothing_reads_nothing() {
        let (mut extract, pulled) = extract_of_finished_sum();
        let tile = extract.read_in_pipeline(extract.tiling().empty_guard());
        assert_eq!(tile, extract.tiling().empty_tile());
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }

    #[test]
    #[should_panic(expected = "extracts one value")]
    fn a_key_projection_of_an_extracted_value_is_rejected() {
        let (mut extract, _) = extract_of_finished_sum();
        extract.read_in_pipeline(keys_between(0, 1));
    }
}

#[cfg(test)]
mod map_aggregate_nested_projection_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{
        ProjectionSpyOp, assert_conforms_beneath,
    };
    use crate::interpreter::{BaseType, Extent, Tile};

    /// `k ⤇ j ⤇ z ⤇ Int`: the keys 0 and 1, each holding the positions 0 to 2, each holding the
    /// positions 0 and 1 valued `100k + 10j + z`, every level stated complete.
    fn three_levels_of_ints() -> Arc<dyn TileOperator> {
        let tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::data_function(
                Extent::uint_range(3),
                Tiling::data_function(
                    Extent::uint_range(2),
                    Tiling::cells(Extent::Base(BaseType::Int)),
                ),
            ),
        );
        let values = (0..2)
            .flat_map(|k| (0..3).flat_map(move |j| (0..2).map(move |z| 100 * k + 10 * j + z)))
            .collect();
        let tile = Tile::data_function(
            Tile::from_indices(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 3],
                Tile::from_indices(vec![0, 1, 2, 0, 1, 2]),
                Box::new(Tile::grouped(
                    vec![0, 2, 4, 6, 8, 10],
                    Tile::from_indices(vec![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]),
                    Box::new(Tile::Scalar(ColumnValue::ints(values))),
                    Predicate::True,
                    BitSet::new(),
                )),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        Arc::new(ProjectionSpyOp::new(tile, tiling).0)
    }

    /// The sum of each `(k, j)`'s positions, pulled at paths of `(k, j)`, answers what the whole
    /// answer cut to those paths answers: a loop's round pulls a sum at its position's path.
    #[test]
    fn a_sum_of_each_path_answers_a_projection_of_paths() {
        assert_conforms_beneath(|| {
            Arc::new(MapAggregate::new(
                three_levels_of_ints(),
                AggregateKind::Sum,
            ))
        });
    }

    /// The final sum of each `(k, j)` answers a projection of paths as the whole answer cut to
    /// them: `MapExtractAggregate` keeps every level of its input.
    #[test]
    fn a_final_sum_of_each_path_answers_a_projection_of_paths() {
        assert_conforms_beneath(|| {
            Arc::new(MapExtractAggregate::new(
                Arc::new(MapAggregate::new(
                    three_levels_of_ints(),
                    AggregateKind::Sum,
                )),
                AggregateKind::Sum,
            ))
        });
    }

    /// `op` subscribed, with the breaker it reads consumed at `guard`, a guard of its input's
    /// tiling, or at the whole input where `guard` is `None`.
    fn consumed(op: MapAggregate, guard: Option<TileGuard>) -> Box<dyn TileProducer> {
        let whole = op.tiling().universal_guard();
        let reader = Arc::new(op).subscribe(whole, Box::new(|| {}), &mut SubscribeContext::new());
        let breaker = breaker_of(&*reader);
        let guard = guard.unwrap_or_else(|| breaker.input_tiling(InputId::ONLY).universal_guard());
        breaker.consume_in_pipeline(InputId::ONLY, guard);
        reader
    }

    /// A sum consumed at paths of `(k, j)` offers at those paths what a sum consumed whole
    /// answers a pull there: its accumulators are keyed by the whole path.
    #[test]
    fn a_consuming_sum_offers_a_projection_of_paths_as_a_pull_answers_it() {
        use crate::interpreter::tile_operators::test_helpers::paths_guard;
        use crate::interpreter::{Predicate, Value};
        let point = |k: u64| Predicate::point(Value::index(k));
        let paths = paths_guard(
            Predicate::qualified(point(0), point(1))
                .union(&Predicate::qualified(point(1), point(0))),
        );
        let expected = consumed(
            MapAggregate::new(three_levels_of_ints(), AggregateKind::Sum),
            None,
        )
        .get(paths.clone());
        let input = three_levels_of_ints();
        let input_guard = input.tiling().universal_guard();
        let out_tiling = fold_innermost(input.tiling(), AggregateKind::Sum);
        let consuming = MapAggregateProducer::new(
            ProducerBase::unowned(MapAggregateProducer::alloc_id(), &out_tiling),
            input
                .clone()
                .subscribe(input_guard, Box::new(|| {}), &mut SubscribeContext::new()),
            AggregateKind::Sum,
        );
        consuming.consume_in_pipeline(InputId::ONLY, paths.clone());
        assert_eq!(consuming.get(paths), expected);
    }

    /// A sum consumed at one path and then at another answers a pull at the second as a sum
    /// consumed at the second alone does: the accumulators the first consume left held are cut
    /// from the answer.
    #[test]
    fn a_sum_pulled_at_two_paths_in_turn_answers_the_second_alone() {
        use crate::interpreter::tile_operators::test_helpers::paths_guard;
        use crate::interpreter::{Predicate, Value};
        let path = |k: u64, j: u64| {
            paths_guard(Predicate::qualified(
                Predicate::point(Value::index(k)),
                Predicate::point(Value::index(j)),
            ))
        };
        let sum = || MapAggregate::new(three_levels_of_ints(), AggregateKind::Sum);
        let expected = consumed(sum(), Some(path(1, 0))).get(path(1, 0));
        assert!(!expected.is_empty(), "the sum at (1, 0) holds a value");
        let sums = consumed(sum(), Some(path(0, 1)));
        breaker_of(&*sums).consume_in_pipeline(InputId::ONLY, path(1, 0));
        assert_eq!(sums.get(path(1, 0)), expected);
    }

    /// `k ⤇ j ⤇ z ⤇ w ⤇ Int`: every level holds the positions 0 and 1, the values
    /// `1000k + 100j + 10z + w`, every level stated complete.
    fn four_levels_of_ints() -> Arc<dyn TileOperator> {
        let level = |inner: Tiling| Tiling::data_function(Extent::uint_range(2), inner);
        let tiling = level(level(level(level(Tiling::cells(Extent::Base(
            BaseType::Int,
        ))))));
        let values = (0..16).map(|i| 1000 * (i / 8) + 100 * (i / 4 % 2) + 10 * (i / 2 % 2) + i % 2);
        let positions = |n: usize| Tile::from_indices((0..n as u64).map(|i| i % 2));
        let offsets = |groups: usize| (0..groups).map(|g| 2 * g).collect::<Vec<_>>();
        let tile = Tile::data_function(
            positions(2),
            Box::new(Tile::grouped(
                offsets(2),
                positions(4),
                Box::new(Tile::grouped(
                    offsets(4),
                    positions(8),
                    Box::new(Tile::grouped(
                        offsets(8),
                        positions(16),
                        Box::new(Tile::Scalar(ColumnValue::ints(values.collect()))),
                        Predicate::True,
                        BitSet::new(),
                    )),
                    Predicate::True,
                    BitSet::new(),
                )),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        Arc::new(ProjectionSpyOp::new(tile, tiling).0)
    }

    /// The sum of each `(k, j, z)`'s positions, consumed at paths of `(k, j, z)`, answers what
    /// the sum consumed whole answers cut to those paths: `Restates::Every` holds beneath level 1
    /// too.
    #[test]
    fn a_sum_of_each_path_of_three_keys_answers_a_projection_of_them() {
        use crate::interpreter::{FunctionGuard, Predicate, Value, sort_function_by_domain};
        let path = |k: u64, j: u64, z: u64| {
            Predicate::qualified(
                Predicate::exactly(&[Value::index(k), Value::index(j)]),
                Predicate::point(Value::index(z)),
            )
        };
        let paths = path(0, 1, 1).union(&path(1, 0, 0));
        let guard =
            CurryLevel::new(2).wrap_guard(TileGuard::Function(FunctionGuard::Domain(paths)));
        let sum = || MapAggregate::new(four_levels_of_ints(), AggregateKind::Sum);
        let whole = consumed(sum(), None);
        let mut expected = whole.get(whole.tiling().universal_guard());
        assert!(
            !expected.is_empty(),
            "the whole aggregate fixture holds values before testing its projections"
        );
        expected.restrict_to(
            &Projection::of(&guard).expect("a projection guard"),
            whole.tiling(),
        );
        let mut answer = consumed(sum(), Some(guard.clone())).get(guard);
        answer.compact();
        expected.compact();
        assert_eq!(
            sort_function_by_domain(answer),
            sort_function_by_domain(expected)
        );
    }
}

#[cfg(test)]
mod map_extract_aggregate_nested_projection_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::ProjectionSpy;
    use crate::interpreter::{BaseType, Extent};

    /// A `Sole` element that is a collection adds a level beneath the keys, which is no level of
    /// the input, so it is not restated.
    #[test]
    fn the_levels_of_a_sole_collection_are_not_restated() {
        let element = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let in_tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::Aggregation {
                kind: AggregateKind::Sole,
                accumulator: Box::new(element),
            },
        );
        let (spy, _, _) = ProjectionSpy::new(in_tiling.empty_tile(), in_tiling.clone());
        let producer = MapExtractAggregateProducer {
            base: ProducerBase::unowned(
                MapExtractAggregateProducer::alloc_id(),
                &extract_innermost(&in_tiling),
            ),
            input: Box::new(spy),
            kind: AggregateKind::Sole,
        };
        assert!(producer.restates().refuses(CurryLevel::new(1)));
        assert!(!producer.restates().refuses(CurryLevel::OUTERMOST));
    }
}

#[cfg(test)]
mod map_aggregate_projection_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, ProjectionSpy, assert_conforms, indices_between,
    };
    use crate::interpreter::{BaseType, Extent, Tile};

    const GROUPS: u64 = 4;

    /// `{k: sum(group) for k, group in groups}` over the groups `0: [1, 2]`, `1: [3]`,
    /// `2: [4, 5]`, `3: [6]`, each stated whole, with the pulls of the groups logged.
    fn sums_of_groups() -> (MapAggregateProducer, GuardLog) {
        let uint = || Extent::UInt;
        let int = || Extent::Base(BaseType::Int);
        let in_tiling = Tiling::data_function(
            Extent::uint_range(GROUPS),
            Tiling::data_function(uint(), Tiling::cells(int())),
        );
        let groups = Tile::data_function(
            Tile::from_indices(vec![0, 1, 2, 3]),
            Box::new(Tile::grouped(
                vec![0, 2, 3, 5],
                Tile::from_uints(vec![0, 1, 0, 0, 1, 0]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2, 3, 4, 5, 6]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let (input, pulled, _) = ProjectionSpy::new(groups, in_tiling);
        let out_tiling = Tiling::data_function(
            Extent::uint_range(GROUPS),
            Tiling::Aggregation {
                kind: AggregateKind::Sum,
                accumulator: Box::new(Tiling::cells(int())),
            },
        );
        (
            MapAggregateProducer::new(
                ProducerBase::unowned(MapAggregateProducer::alloc_id(), &out_tiling),
                Box::new(input),
                AggregateKind::Sum,
            ),
            pulled,
        )
    }

    /// The group keys and sums an answer holds.
    fn sums(tile: &Tile) -> Vec<(Value, i64)> {
        let Tile::DataFunction {
            domain, codomain, ..
        } = tile
        else {
            panic!("a collection, got {tile:?}")
        };
        let Tile::Aggregation { accumulator, .. } = &**codomain else {
            panic!("an aggregation per key, got {codomain:?}")
        };
        let Tile::Scalar(ColumnValue::Ints(sums)) = &**accumulator else {
            panic!("integer sums, got {accumulator:?}")
        };
        (0..domain.len())
            .map(|i| (domain.index_at(i), sums.as_small().unwrap()[i]))
            .collect()
    }

    #[rstest_log::rstest]
    fn a_sole_member_accepts_a_late_scalar_while_its_collection_grows(
        #[values(false, true)] tagged: bool,
    ) {
        let scalar = Tiling::cells(Extent::Base(BaseType::Int));
        let element = Tiling::Record(
            [
                (
                    "history".into(),
                    Tiling::data_function(Extent::uint_range(4), scalar.clone()),
                ),
                ("code".into(), scalar),
            ]
            .into(),
        );
        let element = if tagged {
            Tiling::Union(crate::ccl::TagMap::from_positional(vec![element]))
        } else {
            element
        };
        let record = |keys: Vec<u64>, items: Vec<i64>, code: Vec<i64>| {
            let missing = code.is_empty();
            let mut record = Tile::record(
                [
                    (
                        "history".into(),
                        Tile::data_function(
                            Tile::from_indices(keys),
                            Box::new(Tile::Scalar(ColumnValue::ints(items))),
                            Predicate::False,
                            BitSet::new(),
                        ),
                    ),
                    ("code".into(), Tile::Scalar(ColumnValue::ints(code))),
                ]
                .into(),
            );
            if let Tile::Record { absent, .. } = &mut record
                && missing
            {
                absent.insert("code".into(), [0].into_iter().collect());
            }
            if tagged {
                Tile::Union(crate::ccl::TagMap::from_positional(vec![
                    crate::interpreter::UnionArm {
                        rows: vec![0],
                        tile: record,
                    },
                ]))
            } else {
                record
            }
        };
        let output = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::Aggregation {
                kind: AggregateKind::Sole,
                accumulator: Box::new(element),
            },
        );
        // Both deliveries name member 1 of group 0.
        let delivery = |value: Tile, complete: Predicate| {
            Tile::data_function(
                Tile::from_indices(vec![0]),
                Box::new(Tile::data_function(
                    Tile::from_indices(vec![1]),
                    Box::new(value),
                    complete.clone(),
                    BitSet::new(),
                )),
                complete,
                BitSet::new(),
            )
        };
        let mut state = MapAggregateState::new(AggregateKind::Sole);
        let release = output.empty_guard();
        state.fold(
            &delivery(record(vec![0], vec![10], vec![]), Predicate::False),
            &output,
            &release,
        );
        let stated = state.fold(
            &delivery(record(vec![1], vec![20], vec![42]), Predicate::True),
            &output,
            &release,
        );
        let answer = state.build(&stated, &Projection::Everything, &output);
        assert!(answer.check_from(&output));
        assert!(validate_tile(&answer));
        let Tile::Aggregation { accumulator, .. } = answer.deepest_values() else {
            panic!("expected one Sole group")
        };
        assert_eq!(**accumulator, record(vec![0, 1], vec![10, 20], vec![42]));
    }

    #[test]
    fn exact_integer_folds_allocate_in_proportion_to_group_count() {
        use crate::int::Int;
        use crate::it::alloc_probe::allocated_bytes;

        let fold_bytes = |groups: usize, kind| {
            let mut values = vec![Int::ONE; groups];
            values[groups - 1] = Int::from(1_u64 << 63);
            let input = Tile::data_function(
                Tile::from_indices(0..groups as u64),
                Box::new(Tile::grouped(
                    (0..groups).collect(),
                    Tile::from_indices(vec![0; groups]),
                    Box::new(Tile::Scalar(ColumnValue::from_int_values(values))),
                    Predicate::True,
                    BitSet::new(),
                )),
                Predicate::True,
                BitSet::new(),
            );
            let output = Tiling::data_function(
                Extent::uint_range(groups as u64),
                Tiling::Aggregation {
                    kind,
                    accumulator: Box::new(Tiling::cells(Extent::Base(BaseType::Int))),
                },
            );
            let obsolete = output.empty_guard();
            let mut state = MapAggregateState::new(kind);
            let bytes = allocated_bytes(|| {
                state.fold(&input, &output, &obsolete);
            });
            assert_eq!(state.accumulators.len(), groups);
            assert_eq!(
                state.accumulators[&vec![Value::index((groups - 1) as u64)]]
                    .tile()
                    .index_at(0),
                Value::Int(Int::from(1_u64 << 63)),
            );
            bytes
        };
        for kind in [AggregateKind::Sum, AggregateKind::Min, AggregateKind::Max] {
            let small = fold_bytes(64, kind);
            let large = fold_bytes(512, kind);
            assert!(
                large < small * 16,
                "{kind:?} allocated {small} and {large} bytes"
            );
        }
    }

    #[test]
    fn folding_groups_does_not_clone_the_input_record_fields() {
        use crate::it::alloc_probe::allocations;

        // Drain ignores its values. Widening the input record should only cost
        // allocations when constructing the fixture, outside the fold.
        let fold_allocations = |width: usize| {
            let values = Tile::record(
                (0..width)
                    .map(|field| (format!("f{field}").into(), Tile::from_indices(vec![1, 2])))
                    .collect(),
            );
            let groups = Tile::data_function(
                Tile::from_indices(vec![0, 1]),
                Box::new(Tile::grouped(
                    vec![0, 1],
                    Tile::from_indices(vec![0, 0]),
                    Box::new(values),
                    Predicate::True,
                    BitSet::new(),
                )),
                Predicate::True,
                BitSet::new(),
            );
            let output = Tiling::data_function(
                Extent::uint_range(2),
                Tiling::Aggregation {
                    kind: AggregateKind::Drain,
                    accumulator: Box::new(Tiling::cells(Extent::Base(BaseType::Unit))),
                },
            );
            let obsolete = output.empty_guard();
            let mut state = MapAggregateState::new(AggregateKind::Drain);
            let count = allocations(|| {
                state.fold(&groups, &output, &obsolete);
            });
            assert_eq!(state.accumulators.len(), 2);
            count
        };
        assert_eq!(fold_allocations(1), fold_allocations(64));
    }

    #[test]
    fn a_sole_group_waiting_for_its_member_does_not_shift_a_ready_groups_row() {
        let keys = Extent::uint_range(2);
        let element =
            Tiling::data_function(keys.clone(), Tiling::cells(Extent::Base(BaseType::Int)));
        let output = Tiling::data_function(
            keys,
            Tiling::Aggregation {
                kind: AggregateKind::Sole,
                accumulator: Box::new(element.clone()),
            },
        );
        // Group 0 has no member yet. Group 1 already holds one member, an empty collection.
        let groups = Tile::data_function(
            Tile::from_indices(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 0],
                Tile::from_indices(vec![0]),
                Box::new(element.empty_tile()),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let mut state = MapAggregateState::new(AggregateKind::Sole);
        let stated = state.fold(&groups, &output, &output.empty_guard());
        let answer = state.build(&stated, &Projection::Everything, &output);
        assert_eq!(
            answer.paths_at(CurryLevel::OUTERMOST),
            vec![vec![Value::index(1)]]
        );
        let Tile::Aggregation {
            accumulator,
            terminal,
            ..
        } = answer.deepest_values()
        else {
            panic!("one accumulator per materialized group");
        };
        assert_eq!(terminal.len(), 1);
        assert_eq!(accumulator.rows(), 1);
    }

    /// `Sole` over key 0's members, each a collection of `Int`s: member 0 holding `[5]` and still
    /// growing, then member 0 grown to `[5, 6]` beside member 1 holding `[7]`. The second member
    /// is a second element under the key though it arrives in one pull with the held member's
    /// grown element.
    #[test]
    #[should_panic(expected = "sole: 2 elements under one key")]
    fn a_second_member_beside_the_held_members_growth_is_rejected() {
        let int = || Tiling::cells(Extent::Base(BaseType::Int));
        let uint = || Extent::uint_range(2);
        let element = Tiling::data_function(uint(), int());
        let input_tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), element.clone()));
        let output_tiling = Tiling::data_function(
            uint(),
            Tiling::Aggregation {
                kind: AggregateKind::Sole,
                accumulator: Box::new(element),
            },
        );
        // Key 0's members, the `values` of each under its member key, none stated complete.
        let members = |members: &[(u64, &[i64])]| {
            let mut starts = Vec::new();
            let (mut keys, mut ints) = (Vec::new(), Vec::new());
            for (_, values) in members {
                starts.push(keys.len());
                keys.extend(0..values.len() as u64);
                ints.extend(values.iter());
            }
            Tile::data_function(
                Tile::from_indices(vec![0]),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::from_indices(members.iter().map(|(member, _)| *member)),
                    Box::new(Tile::grouped(
                        starts,
                        Tile::from_indices(keys),
                        Box::new(Tile::Scalar(ColumnValue::ints(ints))),
                        Predicate::False,
                        BitSet::new(),
                    )),
                    Predicate::False,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )
        };
        let (input, script) = ProjectionSpy::scripted(members(&[(0, &[5])]), input_tiling);
        let aggregate = MapAggregateProducer::new(
            ProducerBase::unowned(MapAggregateProducer::alloc_id(), &output_tiling),
            Box::new(input),
            AggregateKind::Sole,
        );
        aggregate.consume_in_pipeline(InputId::ONLY, indices_between(0, 0));
        *script.write().unwrap() = members(&[(0, &[5, 6]), (1, &[7])]);
        aggregate.consume_in_pipeline(InputId::ONLY, indices_between(0, 0));
    }

    #[test]
    fn small_morsels_preserve_an_empty_enclosing_group() {
        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let uint = || Extent::uint_range(2);
        let input_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(uint(), Tiling::data_function(uint(), int.clone())),
        );
        let output_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(
                uint(),
                Tiling::Aggregation {
                    kind: AggregateKind::Sum,
                    accumulator: Box::new(int),
                },
            ),
        );
        let source = Tile::data_function(
            Tile::from_indices(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 0],
                Tile::from_indices(vec![0]),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::from_indices(vec![0]),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![7]))),
                    Predicate::True,
                    BitSet::new(),
                )),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let (input, _, _) = ProjectionSpy::new(source, input_tiling);
        let aggregate = MapAggregateProducer::new(
            ProducerBase::unowned(MapAggregateProducer::alloc_id(), &output_tiling),
            Box::new(input),
            AggregateKind::Sum,
        );
        aggregate.consume_in_pipeline(InputId::ONLY, indices_between(0, 0));
        let first = aggregate.get(indices_between(0, 0));
        assert_eq!(
            first.paths_at(CurryLevel::OUTERMOST),
            vec![vec![Value::index(0)]]
        );
        assert!(first.paths_at(CurryLevel::new(1)).is_empty());
        assert!(
            first
                .completion_at(CurryLevel::new(1))
                .within(&[Value::index(0)], 0)
                .is_true()
        );
        aggregate.release(indices_between(0, 0));
        aggregate.consume_in_pipeline(InputId::ONLY, indices_between(1, 1));
        let next = aggregate.get(indices_between(1, 1));
        assert_eq!(
            next.paths_at(CurryLevel::new(1)),
            vec![vec![Value::index(1), Value::index(0)]]
        );
    }

    /// A morsel of groups consumed pulls the input at the morsel and answers the morsel's sums,
    /// which is what a worker that owns those groups reads.
    #[test]
    fn a_morsel_of_groups_is_summed_from_a_morsel_of_the_input() {
        let (sums_of, pulled) = sums_of_groups();
        sums_of.consume_in_pipeline(InputId::ONLY, indices_between(1, 2));
        let morsel = sums_of.get(indices_between(1, 2));
        assert_eq!(
            sums(&morsel),
            vec![(Value::index(1), 3), (Value::index(2), 9)]
        );
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            vec![indices_between(1, 2)]
        );
    }

    /// The consumer releases a morsel before the next, which drops the first morsel's
    /// accumulators, so the second's answer holds its own groups.
    #[test]
    fn successive_morsels_answer_their_own_groups() {
        let (sums_of, _) = sums_of_groups();
        sums_of.consume_in_pipeline(InputId::ONLY, indices_between(0, 1));
        sums_of.release(indices_between(0, 1));
        sums_of.consume_in_pipeline(InputId::ONLY, indices_between(2, 3));
        let next = sums_of.get(indices_between(2, 3));
        assert_eq!(
            sums(&next),
            vec![(Value::index(2), 9), (Value::index(3), 6)]
        );
    }

    #[test]
    fn sums_asked_for_nothing_read_nothing() {
        let (mut sums_of, pulled) = sums_of_groups();
        let tile = sums_of.read_in_pipeline(sums_of.tiling().empty_guard());
        assert_eq!(tile, sums_of.tiling().empty_tile());
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }

    #[test]
    fn the_morsels_together_are_the_whole_pull() {
        for guard in [
            indices_between(0, 3),
            indices_between(2, 5),
            indices_between(5, 5),
        ] {
            assert_conforms(|| Box::new(sums_of_groups().0), guard);
        }
    }
}

#[cfg(test)]
mod map_extract_aggregate_projection_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, ProjectionSpy, assert_conforms, indices_between,
    };
    use crate::interpreter::{BaseType, Extent, Tile};

    const GROUPS: u64 = 4;

    fn extracted_pair_of_groups(element: Tiling, values: Tile) -> MapExtractAggregateProducer {
        let input_tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::Aggregation {
                kind: AggregateKind::Sole,
                accumulator: Box::new(element),
            },
        );
        let source = Tile::data_function(
            Tile::from_indices(vec![0, 1]),
            Box::new(Tile::Aggregation {
                kind: AggregateKind::Sole,
                accumulator: Box::new(values),
                terminal: vec![true, true],
            }),
            Predicate::True,
            BitSet::new(),
        );
        let (input, _, _) = ProjectionSpy::new(source, input_tiling.clone());
        MapExtractAggregateProducer {
            base: ProducerBase::unowned(
                MapExtractAggregateProducer::alloc_id(),
                &extract_innermost(&input_tiling),
            ),
            input: Box::new(input),
            kind: AggregateKind::Sole,
        }
    }

    fn extracted_collections() -> MapExtractAggregateProducer {
        extracted_pair_of_groups(
            Tiling::data_function(
                Extent::uint_range(2),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
            Tile::grouped(
                vec![0, 2],
                Tile::from_indices(vec![0, 1, 0, 1]),
                Box::new(Tile::from_ints(vec![1, 2, 3, 4])),
                Predicate::True,
                BitSet::new(),
            ),
        )
    }

    #[test]
    fn releasing_both_fields_of_an_extracted_record_retires_its_group() {
        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let mut extract = extracted_pair_of_groups(
            Tiling::Record([("a".into(), int.clone()), ("b".into(), int)].into()),
            Tile::record(
                [
                    ("a".into(), Tile::from_ints(vec![1, 3])),
                    ("b".into(), Tile::from_ints(vec![2, 4])),
                ]
                .into(),
            ),
        );
        let field = |name| {
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
                ["a", "b"]
                    .into_iter()
                    .map(|field| {
                        (
                            field.into(),
                            TileGuard::Scalar(if field == name {
                                Predicate::qualified(
                                    Predicate::point(Value::index(0)),
                                    Predicate::True,
                                )
                            } else {
                                Predicate::False
                            }),
                        )
                    })
                    .collect(),
            ))))
        };
        let a = field("a");
        extract.release(a.clone());
        assert!(extract.input.obsolete_guard().is_empty());
        let all = extract.tiling().universal_guard();
        let tile = extract.read_in_pipeline(all.clone());
        assert!(!tile.contains_guarded(&a));
        assert!(tile.contains_guarded(&field("b")));
        extract.release(field("b"));
        assert!(
            extract
                .input
                .obsolete_guard()
                .covers_path(&[Value::index(0)])
        );
        let mut rest = extract.read_in_pipeline(all);
        rest.compact();
        assert_eq!(
            rest.paths_at(CurryLevel::OUTERMOST),
            [vec![Value::index(1)]]
        );
    }

    #[test]
    fn extracted_collections_require_whole_group_releases() {
        let mut extract = extracted_collections();
        let group = indices_between(0, 0);
        let item = Projection::of_path(&[Value::index(1), Value::index(0)]).guard(extract.tiling());
        for invalid in [item.clone(), group.union(&item)] {
            let error =
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| extract.release(invalid)))
                    .expect_err("an item inside the extracted collection has no input position");
            assert!(
                error
                    .downcast_ref::<String>()
                    .unwrap()
                    .contains("cannot release items inside an extracted group")
            );
            assert!(extract.input.obsolete_guard().is_empty());
            assert!(extract.base.local_release.get().is_none());
        }

        extract.release(group.clone());
        assert_eq!(extract.input.obsolete_guard(), group);
        assert!(extract.base.local_release.get().is_none());
        let mut answer = extract.read_in_pipeline(extract.tiling().universal_guard());
        answer.compact();
        assert_eq!(
            answer.paths_at(CurryLevel::new(1)),
            [
                vec![Value::index(1), Value::index(0)],
                vec![Value::index(1), Value::index(1)]
            ]
        );
    }

    #[test]
    fn small_morsels_bound_a_collections_extracted_completeness() {
        let mut extract = extracted_collections();
        for key in 0..2 {
            let guard = indices_between(key, key);
            let actual = extract.read_in_pipeline(guard.clone());
            assert_eq!(
                actual.paths_at(CurryLevel::OUTERMOST),
                vec![vec![Value::index(key)]]
            );
            let Tile::DataFunction { codomain, .. } = &actual else {
                unreachable!()
            };
            let Tile::DataFunction {
                domain_predicate, ..
            } = codomain.as_ref()
            else {
                unreachable!()
            };
            assert!(domain_predicate.within(&[Value::index(key)], 0).is_true());
            assert!(
                domain_predicate
                    .within(&[Value::index(1 - key)], 0)
                    .is_false()
            );
            extract.release(guard);
        }
    }

    /// The per-group sums `[3, 3, 9, 6]` of a grouped fold, of which group 2 is still open,
    /// extracted for the finished ones, with the pulls of the sums logged.
    fn finished_sums() -> (MapExtractAggregateProducer, GuardLog) {
        let int = || Extent::Base(BaseType::Int);
        let in_tiling = Tiling::data_function(
            Extent::uint_range(GROUPS),
            Tiling::Aggregation {
                kind: AggregateKind::Sum,
                accumulator: Box::new(Tiling::cells(int())),
            },
        );
        let sums = Tile::data_function(
            Tile::from_indices(vec![0, 1, 2, 3]),
            Box::new(Tile::Aggregation {
                kind: AggregateKind::Sum,
                accumulator: Box::new(Tile::Scalar(ColumnValue::ints(vec![3, 3, 9, 6]))),
                terminal: vec![true, true, false, true],
            }),
            // Groups 0 and 1 are stated settled. Group 3 is terminal but not yet stated.
            Predicate::at_or_below(Value::index(1)),
            BitSet::new(),
        );
        let (input, pulled, _) = ProjectionSpy::new(sums, in_tiling);
        let out_tiling = Tiling::data_function(Extent::uint_range(GROUPS), Tiling::cells(int()));
        (
            MapExtractAggregateProducer {
                base: ProducerBase::unowned(MapExtractAggregateProducer::alloc_id(), &out_tiling),
                input: Box::new(input),
                kind: AggregateKind::Sum,
            },
            pulled,
        )
    }

    fn extracted(tile: &Tile) -> Vec<(Value, i64)> {
        let Tile::DataFunction {
            domain, codomain, ..
        } = tile
        else {
            panic!("a collection, got {tile:?}")
        };
        let Tile::Scalar(ColumnValue::Ints(sums)) = &**codomain else {
            panic!("integer sums, got {codomain:?}")
        };
        (0..domain.len())
            .map(|i| (domain.index_at(i), sums.as_small().unwrap()[i]))
            .collect()
    }

    /// A morsel pulls the sums at the morsel, and answers the finished groups in it: group 2 is
    /// open, so it is not there yet.
    #[test]
    fn a_morsel_extracts_the_finished_groups_in_it() {
        let (mut extract, pulled) = finished_sums();
        let morsel = extract.read_in_pipeline(indices_between(1, 2));
        assert_eq!(extracted(&morsel), vec![(Value::index(1), 3)]);
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            vec![indices_between(1, 2)]
        );
    }

    /// Group 2 is still open, so it is not emitted and the statement, the input's, does not
    /// name it. Group 3 is finished and emitted though the input has not stated it settled. A
    /// consumer releases what the tile holds and states complete, which does not reach group 2.
    #[test]
    fn an_open_group_is_not_emitted_stated_complete_or_released() {
        let (mut extract, _) = finished_sums();
        let tile = extract.read_in_pipeline(extract.tiling().universal_guard());
        let Tile::DataFunction {
            domain_predicate, ..
        } = &tile
        else {
            panic!("a collection, got {tile:?}")
        };
        assert_eq!(*domain_predicate, Predicate::at_or_below(Value::index(1)));
        assert_eq!(
            extracted(&tile),
            vec![
                (Value::index(0), 3),
                (Value::index(1), 3),
                (Value::index(3), 6)
            ]
        );
        extract.release(tile.to_guard());
        let released = extract.input.obsolete_guard();
        let TileGuard::Function(FunctionGuard::Domain(region)) = released else {
            panic!("a key region, got {released:?}")
        };
        assert!(
            region.intersect(&Predicate::exactly(&[Value::index(2)])) == Predicate::False,
            "group 2 is still open: {region:?}"
        );
        for held in [0, 1, 3] {
            assert!(
                region.contains(&Value::index(held)),
                "group {held} was emitted, so its release is forwarded: {region:?}"
            );
        }
    }

    #[test]
    fn extracts_asked_for_nothing_read_nothing() {
        let (mut extract, pulled) = finished_sums();
        let tile = extract.read_in_pipeline(extract.tiling().empty_guard());
        assert_eq!(tile, extract.tiling().empty_tile());
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }

    #[test]
    fn the_morsels_together_are_the_whole_pull() {
        for guard in [
            indices_between(0, 3),
            indices_between(2, 5),
            indices_between(5, 5),
        ] {
            assert_conforms(|| Box::new(finished_sums().0), guard);
        }
    }
}

/// A consuming `Aggregate` over an input that grows and is released: what its accumulator holds,
/// what its final guard names and what reaches the input, against a model of the rows consumed.
#[cfg(test)]
mod aggregate_consuming_tests {
    use super::*;
    use std::collections::BTreeSet;

    use crate::interpreter::BaseType;
    use crate::interpreter::dispatcher::{BreakerHandle, Dispatcher, PipelineId};
    use crate::interpreter::tile_operators::fanout::MemoProducer;
    use crate::interpreter::tile_operators::growing::{
        Input, InputModel, KEYS, Region, Rng, Shared, Step, growing_source, ints, predicate,
        source, value,
    };
    use crate::interpreter::tile_operators::test_helpers::indices_between;
    use crate::interpreter::tile_operators::test_helpers::push_to;
    use Region::{All, Keys};
    use Step::{Add, Close, Consume, Release};

    fn sum_tiling() -> Tiling {
        Tiling::Aggregation {
            kind: AggregateKind::Sum,
            accumulator: Box::new(Tiling::cells(Extent::Base(BaseType::Int))),
        }
    }

    fn sum_over(source: &Shared) -> AggregateProducer {
        AggregateProducer::new(
            ProducerBase::unowned(AggregateProducer::alloc_id(), &sum_tiling()),
            Box::new(Input::over(source)),
        )
    }

    /// The accumulator's sum and whether it is terminal.
    fn held(aggregate: &AggregateProducer) -> (i64, bool) {
        let Tile::Aggregation {
            accumulator,
            terminal,
            ..
        } = &*aggregate.accumulator.read().unwrap()
        else {
            panic!("an accumulator, got {:?}", aggregate.accumulator)
        };
        let Tile::Scalar(ColumnValue::Ints(sum)) = accumulator.as_ref() else {
            panic!("an integer sum, got {accumulator:?}")
        };
        (sum.as_small().unwrap()[0], terminal[0])
    }

    fn sum_of(keys: impl IntoIterator<Item = u64>) -> i64 {
        keys.into_iter().map(value).sum()
    }

    /// A consume at a region folds the rows of that region, pulls the input at it and releases
    /// the input at it; the accumulator is not terminal until the input is released whole.
    #[test]
    fn a_region_is_folded_pulled_and_released_once() {
        let source = source(0..10);
        let aggregate = sum_over(&source);
        aggregate.consume_in_pipeline(InputId::ONLY, indices_between(2, 5));
        assert_eq!(held(&aggregate), (sum_of(2..=5), false));
        assert!(
            aggregate.final_guard().is_empty(),
            "a running sum has no result to publish"
        );
        assert_eq!(
            source.read().unwrap_or_else(PoisonError::into_inner).pulled,
            vec![indices_between(2, 5)]
        );
        assert_eq!(
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .released,
            vec![indices_between(2, 5)]
        );
    }

    #[test]
    fn redundant_wakes_during_a_flat_union_pull_fold_each_row_once() {
        use crate::interpreter::dispatcher::{Next, consume, finish_pipeline};
        use crate::interpreter::tile_operators::test_helpers::{NotifyingOp, int_list_column};
        use std::sync::{Mutex, mpsc};
        use std::time::Duration;
        for late in [false, true] {
            let (left, _) = NotifyingOp::new(int_list_column(vec![3], Predicate::True), ints());
            let (mut right, _, cell, _) =
                NotifyingOp::scripted(int_list_column(vec![], Predicate::False), ints());
            let (captured, blocked) = mpsc::channel();
            let (resume, permit) = mpsc::channel();
            right.after_snapshot = Some(Arc::new(Mutex::new(Some(Box::new(move || {
                captured.send(()).unwrap();
                permit.recv_timeout(Duration::from_secs(10)).unwrap();
            })))));
            let union = Arc::new(UnionOperator::new_flat(
                vec![Arc::new(left), Arc::new(right)],
                Extent::Base(BaseType::Int),
            ));
            let guard = ints().universal_guard();
            let input =
                union.subscribe(guard.clone(), Box::new(|| {}), &mut SubscribeContext::new());
            let sum = Arc::new(AggregateProducer::new(
                ProducerBase::unowned(AggregateProducer::alloc_id(), &sum_tiling()),
                input,
            ));
            let breakers: [BreakerHandle; 1] = [sum.clone()];
            let d = Dispatcher::new(vec![vec![]], usize::MAX);
            let id = PipelineId(0);
            d.admit(id, &guard);
            std::thread::scope(|scope| {
                scope.spawn(|| consume(&d, &breakers, d.claim_morsel(id).unwrap()));
                blocked.recv_timeout(Duration::from_secs(10)).unwrap();
                *cell.write().unwrap() =
                    int_list_column(if late { vec![5] } else { vec![] }, Predicate::True);
                d.admit(id, &guard);
                d.admit(id, &guard);
                d.close(id);
                assert!(
                    matches!(d.try_claim(None), Next::Wait(_)),
                    "overlapping wakes wait for release and acknowledgement"
                );
                resume.send(()).unwrap();
            });
            assert_eq!(held(&sum), (3, false));
            for _ in 0..2 {
                consume(
                    &d,
                    &breakers,
                    d.claim_morsel(id)
                        .expect("a queued wake survives the older pull"),
                );
                assert_eq!(held(&sum), (if late { 8 } else { 3 }, true));
            }
            finish_pipeline(&d, &breakers, id);
            assert!(matches!(d.try_claim(None), Next::Done));
        }
    }

    #[test]
    fn a_sum_pipeline_stays_open_when_the_upper_morsel_arrives_first() {
        use crate::interpreter::dispatcher::{Next, consume, finish_pipeline};
        use crate::interpreter::tile_operators::growing::source_of;

        let source = source_of(0..=10, |key| key as i64);
        let sum = Arc::new(sum_over(&source));
        let breakers: [BreakerHandle; 1] = [sum.clone()];
        let dispatcher = Dispatcher::new(vec![vec![]], usize::MAX);
        let pipeline = PipelineId(0);
        let deliver = |guard: &TileGuard| {
            dispatcher.admit(pipeline, guard);
            let morsel = dispatcher
                .claim_morsel(pipeline)
                .expect("the delivered morsel");
            consume(&dispatcher, &breakers, morsel);
        };

        let lower = indices_between(0, 4);
        // The upper morsel holds 5 through 10 and settles the empty tail above 10.
        deliver(&guard_minus(&ints().universal_guard(), &lower));
        assert_eq!(held(&sum), (45, false));
        assert!(sum.complete().is_empty());
        assert!(matches!(dispatcher.try_claim(None), Next::Wait(_)));

        deliver(&lower);
        assert_eq!(held(&sum), (55, true));
        assert!(matches!(dispatcher.try_claim(None), Next::Wait(_)));
        dispatcher.close(pipeline);
        finish_pipeline(&dispatcher, &breakers, pipeline);
        assert!(matches!(dispatcher.try_claim(None), Next::Done));
    }

    /// A second disjoint region adds its rows, and an overlapping one adds only the rows the
    /// input still holds, so no row is folded twice.
    #[test]
    fn disjoint_and_overlapping_regions_fold_each_row_once() {
        let source = source(0..10);
        let aggregate = sum_over(&source);
        aggregate.consume_in_pipeline(InputId::ONLY, indices_between(1, 2));
        aggregate.consume_in_pipeline(InputId::ONLY, indices_between(7, 9));
        assert_eq!(held(&aggregate).0, sum_of([1, 2, 7, 8, 9]));
        aggregate.consume_in_pipeline(InputId::ONLY, indices_between(2, 7));
        assert_eq!(
            held(&aggregate).0,
            sum_of(1..=9),
            "rows 2 and 7 are not folded again"
        );
    }

    /// Everything consumed drains the input: the accumulator is terminal and `final_guard` holds
    /// the whole value.
    #[test]
    fn everything_consumed_is_terminal_and_the_final_guard_holds_the_value() {
        let source = source(0..10);
        let aggregate = sum_over(&source);
        aggregate.consume_in_pipeline(InputId::ONLY, ints().universal_guard());
        assert_eq!(held(&aggregate), (sum_of(0..10), true));
        assert_eq!(aggregate.final_guard(), sum_tiling().universal_guard());
        assert_eq!(
            aggregate.get(sum_tiling().universal_guard()),
            aggregate.accumulator.read().unwrap().clone(),
            "the offer is the accumulator"
        );
    }

    /// Nothing consumed pulls nothing.
    #[test]
    fn nothing_consumed_pulls_nothing() {
        let source = source(0..10);
        let aggregate = sum_over(&source);
        aggregate.consume_in_pipeline(InputId::ONLY, ints().empty_guard());
        assert!(
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .pulled
                .is_empty()
        );
        assert_eq!(held(&aggregate), (0, false));
    }

    /// A release of the whole output leaves nothing held, and the input is released whole.
    #[test]
    fn final_guard_after_a_release_holds_nothing() {
        let source = source(0..4);
        let aggregate = sum_over(&source);
        aggregate.consume_in_pipeline(InputId::ONLY, ints().universal_guard());
        aggregate.release(sum_tiling().universal_guard());
        assert_eq!(aggregate.final_guard(), sum_tiling().empty_guard());
        assert!(aggregate.get(sum_tiling().universal_guard()).is_empty());
    }

    /// An input released in part by the finish leaves a partial accumulator that no later consume
    /// completes, so the finish panics rather than push nothing.
    #[test]
    #[should_panic(expected = "finishes after its input was released whole")]
    fn finish_over_a_partial_input_panics() {
        let source = source(0..10);
        let aggregate = sum_over(&source);
        aggregate.consume_in_pipeline(InputId::ONLY, indices_between(0, 4));
        aggregate.finish(
            InputId::ONLY,
            &mut Dispatcher::new(vec![vec![]], usize::MAX).pushes(PipelineId(0)),
        );
    }

    /// An aggregate whose output was released needs no value, so its finish over a partial input
    /// neither panics nor pushes.
    #[test]
    fn finish_after_the_output_was_released_pushes_nothing() {
        let source = source(0..10);
        let mut aggregate = sum_over(&source);
        aggregate.consume_in_pipeline(InputId::ONLY, indices_between(0, 4));
        aggregate.release(sum_tiling().universal_guard());
        push_to(&mut aggregate, &[1]);
        let dispatcher = Dispatcher::new(vec![vec![], vec![0]], usize::MAX).with_source(&aggregate);
        dispatcher.finish_by_hand(PipelineId(0), |pushes| {
            aggregate.finish(InputId::ONLY, pushes)
        });
        assert!(
            dispatcher.claim_any_morsel().is_none(),
            "a released output pushes nothing"
        );
    }

    /// A consuming aggregate answers from its accumulator and pulls nothing.
    #[test]
    fn a_consuming_aggregate_offers_without_pulling() {
        let source = source(0..10);
        let aggregate = sum_over(&source);
        aggregate.consume_in_pipeline(InputId::ONLY, ints().universal_guard());
        let pulls = source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .pulled
            .len();
        for _ in 0..3 {
            aggregate.get(sum_tiling().universal_guard());
        }
        assert_eq!(
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .pulled
                .len(),
            pulls
        );
    }

    /// A breaker placed in a pipeline answers a pull before its first consume with the fold of
    /// nothing, not terminal, and pulls its input nothing, as in a dispatched run before its first
    /// morsel.
    #[test]
    fn a_consuming_aggregate_pulled_before_its_first_consume_pulls_nothing() {
        let source = source(0..10);
        let aggregate = sum_over(&source);
        let tile = aggregate.get(sum_tiling().universal_guard());
        assert!(!tile.is_terminal(), "{tile:?}");
        assert!(
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .pulled
                .is_empty()
        );
        let (extract, _sum) = extract_over(&source);
        assert_eq!(
            scalar_of(&extract.get(scalar_tiling().universal_guard())),
            None
        );
        assert!(
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .pulled
                .is_empty()
        );
    }

    /// A growing input withholds a key it does not hold yet: the release leaves it, and a row that
    /// arrives there later is folded by the next consume and released.
    #[test]
    fn a_key_the_input_withheld_is_folded_by_a_later_consume() {
        let source = growing_source([0, 1, 2, 4, 5]);
        let aggregate = sum_over(&source);
        aggregate.consume_in_pipeline(InputId::ONLY, indices_between(0, 5));
        assert!(
            !predicate(
                &source
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .released[0]
            )
            .contains(&Value::index(3))
        );
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .rows
            .insert(3, value(3));
        aggregate.consume_in_pipeline(InputId::ONLY, indices_between(0, 5));
        assert_eq!(held(&aggregate).0, sum_of(0..=5));
        assert!(
            predicate(
                source
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .released
                    .last()
                    .unwrap()
            )
            .contains(&Value::index(3))
        );
    }

    /// A consume after the output was released pulls nothing: the input was released whole.
    #[test]
    fn a_consume_after_a_release_pulls_nothing() {
        let source = growing_source(0..4);
        let aggregate = sum_over(&source);
        aggregate.consume_in_pipeline(InputId::ONLY, indices_between(0, 1));
        aggregate.release(sum_tiling().universal_guard());
        let pulls = source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .pulled
            .len();
        aggregate.consume_in_pipeline(InputId::ONLY, ints().universal_guard());
        assert_eq!(
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .pulled
                .len(),
            pulls
        );
        assert_eq!(
            source.read().unwrap_or_else(PoisonError::into_inner).wasted,
            0
        );
    }

    /// The model of a run over a growing input: which rows were folded, whether the output was
    /// released, and the input.
    struct Run {
        sut: AggregateProducer,
        sut_source: Shared,
        input: InputModel,
        folded: BTreeSet<u64>,
        released: bool,
        trace: String,
    }

    impl Run {
        fn new(initial: &[u64], trace: String) -> Self {
            let sut_source = growing_source(initial.iter().copied());
            Self {
                sut: sum_over(&sut_source),
                sut_source,
                input: InputModel::new(initial),
                folded: BTreeSet::new(),
                released: false,
                trace,
            }
        }

        fn apply(&mut self, step: Step) {
            self.trace.push_str(&format!(" {step:?}"));
            match step {
                Add(key) => {
                    if self.input.add(key) {
                        self.sut_source
                            .write()
                            .unwrap_or_else(PoisonError::into_inner)
                            .rows
                            .insert(key, value(key));
                    }
                }
                Close => {
                    self.input.closed = true;
                    self.sut_source
                        .write()
                        .unwrap_or_else(PoisonError::into_inner)
                        .closed = true;
                }
                Consume(region) => {
                    self.sut.consume_in_pipeline(InputId::ONLY, region.guard());
                    if !self.released {
                        self.folded.extend(self.input.pull(region).0);
                    }
                }
                // An accumulator has no sub-regions, so only the whole output is released. Each
                // release reaches `release_impl`, which releases the input whole.
                Release(_) => {
                    self.sut.release(sum_tiling().universal_guard());
                    self.released = true;
                    self.input.release(All);
                }
            }
        }

        fn check(&mut self) {
            let trace = &self.trace;
            if !self.released {
                let (sum, terminal) = held(&self.sut);
                assert_eq!(sum, sum_of(self.folded.iter().copied()), "{trace}: the sum");
                assert_eq!(terminal, self.input.drained(), "{trace}: the terminal flag");
            }
            self.input.check(&self.sut_source, trace);
            if self.input.drained() {
                let expected = match self.released {
                    true => sum_tiling().empty_guard(),
                    false => sum_tiling().universal_guard(),
                };
                assert_eq!(self.sut.final_guard(), expected, "{trace}: final guard");
            } else {
                assert!(
                    self.sut.complete().is_empty(),
                    "{trace}: a partial accumulator is held by no guard"
                );
            }
        }

        /// Close the input and consume everything: an aggregate that consumes exactly the rows the
        /// consuming one folded offers what it offers.
        fn finish(&mut self) {
            if !self.input.closed {
                self.apply(Close);
            }
            self.apply(Consume(All));
            self.check();
            if self.released {
                return;
            }
            let twin_source = source(self.folded.iter().copied());
            let twin = sum_over(&twin_source);
            twin.consume_in_pipeline(InputId::ONLY, ints().universal_guard());
            assert_eq!(
                self.sut.get(sum_tiling().universal_guard()),
                twin.get(sum_tiling().universal_guard()),
                "{}: the offer is that of an aggregate that consumed the rows folded",
                self.trace
            );
        }

        fn run(steps: &[Step], initial: &[u64]) {
            let mut run = Run::new(initial, format!("initial {initial:?} steps"));
            for step in steps {
                run.apply(*step);
                run.check();
            }
            run.finish();
        }
    }

    #[test]
    fn enumerated_interleavings_keep_the_model() {
        let sequences: &[&[Step]] = &[
            &[Consume(Keys(0, 3)), Add(3), Add(8), Consume(Keys(0, 11))],
            &[
                Consume(Keys(0, 3)),
                Add(2),
                Add(9),
                Close,
                Consume(Keys(0, 11)),
            ],
            &[
                Add(3),
                Consume(Keys(2, 4)),
                Add(3),
                Consume(Keys(2, 4)),
                Release(All),
            ],
            &[
                Consume(Keys(0, 5)),
                Consume(Keys(3, 8)),
                Release(All),
                Consume(All),
            ],
            &[Close, Consume(All), Add(4), Consume(Keys(0, 6))],
        ];
        for steps in sequences {
            Run::run(steps, &[0, 1, 2, 4, 5, 6]);
        }
    }

    #[test]
    fn random_interleavings_keep_the_model() {
        const SEED: u64 = 0x5851_f42d_4c95_7f2d;
        let mut rng = Rng(SEED);
        for iteration in 0..300 {
            let initial: Vec<u64> = (0..KEYS).filter(|_| rng.below(2) == 0).collect();
            let trace = format!("seed {SEED:#x} iteration {iteration} initial {initial:?} steps");
            let mut run = Run::new(&initial, trace);
            for _ in 0..14 {
                let step = rng.step_among(&run.folded);
                run.apply(step);
                run.check();
            }
            run.finish();
        }
    }

    /// An aggregate over a memo: the memo's final guard is the aggregate's consume guard.
    #[test]
    fn an_aggregate_consumes_the_final_guard_of_a_memo() {
        let source = source(0..10);
        let memo = MemoProducer::over(Box::new(Input::over(&source)), &ints());
        memo.consume_in_pipeline(InputId::ONLY, ints().universal_guard());
        memo.release(indices_between(2, 3));
        let handed = memo.final_guard();
        let aggregate = AggregateProducer::new(
            ProducerBase::unowned(AggregateProducer::alloc_id(), &sum_tiling()),
            Box::new(memo),
        );
        aggregate.consume_in_pipeline(InputId::ONLY, handed);
        assert_eq!(held(&aggregate), (sum_of([0, 1, 4, 5, 6, 7, 8, 9]), true));
    }

    fn scalar_tiling() -> Tiling {
        Tiling::cells(Extent::Base(BaseType::Int))
    }

    fn extract_over_input(input: Box<dyn TileProducer>) -> ExtractAggregateProducer {
        ExtractAggregateProducer::new(
            ProducerBase::unowned(ExtractAggregateProducer::alloc_id(), &scalar_tiling()),
            input,
            AggregateKind::Sum,
        )
    }

    /// An extraction of a sum over `source`, and the sum's breaker. The sum's pipeline runs before
    /// the extraction's, so a test consumes the sum before a consume of the extraction
    /// ([`consume_sum_then_extract`]).
    fn extract_over(source: &Shared) -> (ExtractAggregateProducer, BreakerHandle) {
        let reader = share_breaker(sum_over(source));
        let sum = breaker_of(&*reader);
        (extract_over_input(reader), sum)
    }

    /// Consume the sum whole, then the extraction.
    fn consume_sum_then_extract(extract: &mut ExtractAggregateProducer, sum: &BreakerHandle) {
        sum.consume_in_pipeline(InputId::ONLY, ints().universal_guard());
        extract.consume_in_pipeline(InputId::ONLY, sum_tiling().universal_guard());
    }

    /// The pulls the sum `sum` has answered.
    fn reads(sum: &BreakerHandle) -> u64 {
        sum.base().reads.load(std::sync::atomic::Ordering::Relaxed)
    }

    fn scalar_of(tile: &Tile) -> Option<i64> {
        match tile {
            Tile::Scalar(ColumnValue::Ints(values)) => values.as_small().unwrap().first().copied(),
            other if other.is_empty() => None,
            other => panic!("an integer, got {other:?}"),
        }
    }

    /// A terminal aggregation is extracted, and its input is released at what it stated: all of
    /// it. Nothing is pulled from the source for an answer after that.
    #[test]
    fn a_terminal_aggregation_is_extracted_and_released() {
        let source = source(0..10);
        let sum = sum_over(&source);
        sum.consume_in_pipeline(InputId::ONLY, ints().universal_guard());
        let extract = extract_over_input(Box::new(sum));
        extract.consume_in_pipeline(InputId::ONLY, sum_tiling().universal_guard());
        assert_eq!(
            scalar_of(&extract.get(scalar_tiling().universal_guard())),
            Some(sum_of(0..10))
        );
        assert!(extract.input.obsolete_guard().is_universal());
        assert_eq!(extract.final_guard(), scalar_tiling().universal_guard());
        assert_eq!(extract.complete(), scalar_tiling().universal_guard());
        extract.release(scalar_tiling().universal_guard());
        assert_eq!(extract.complete(), scalar_tiling().universal_guard());
        assert_eq!(extract.final_guard(), scalar_tiling().empty_guard());
        let pulls = source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .pulled
            .len();
        extract.get(scalar_tiling().universal_guard());
        assert_eq!(
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .pulled
                .len(),
            pulls,
            "the offer pulls nothing"
        );
    }

    /// An aggregation that is not terminal yields no value and releases nothing.
    #[test]
    fn a_partial_aggregation_extracts_nothing() {
        let source = source(0..10);
        let sum = sum_over(&source);
        sum.consume_in_pipeline(InputId::ONLY, indices_between(0, 3));
        let extract = extract_over_input(Box::new(sum));
        extract.consume_in_pipeline(InputId::ONLY, sum_tiling().universal_guard());
        assert_eq!(
            scalar_of(&extract.get(scalar_tiling().universal_guard())),
            None
        );
        assert!(!extract.input.obsolete_guard().is_universal());
    }

    /// Once the value is extracted, a second consume pulls nothing.
    #[test]
    fn a_second_consume_after_extraction_pulls_nothing() {
        let source = source(0..4);
        let (mut extract, sum) = extract_over(&source);
        consume_sum_then_extract(&mut extract, &sum);
        let pulls = (
            reads(&sum),
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .pulled
                .len(),
        );
        extract.consume_in_pipeline(InputId::ONLY, sum_tiling().universal_guard());
        assert_eq!(
            (
                reads(&sum),
                source
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .pulled
                    .len()
            ),
            pulls
        );
    }

    /// A released output is not extracted again either: the input is not pulled.
    #[test]
    fn an_extraction_after_a_release_pulls_nothing() {
        let source = source(0..4);
        let (mut extract, sum) = extract_over(&source);
        consume_sum_then_extract(&mut extract, &sum);
        extract.release(scalar_tiling().universal_guard());
        let pulls = reads(&sum);
        extract.consume_in_pipeline(InputId::ONLY, sum_tiling().universal_guard());
        assert_eq!(reads(&sum), pulls);
    }

    #[test]
    fn release_before_extraction_does_not_establish_completion() {
        let source = source(0..4);
        let (extract, _sum) = extract_over(&source);
        extract.release(scalar_tiling().universal_guard());
        assert_eq!(extract.complete(), scalar_tiling().empty_guard());
    }

    /// `Nothing` consumed pulls nothing.
    #[test]
    fn an_extraction_of_nothing_pulls_nothing() {
        let source = source(0..10);
        let (extract, sum) = extract_over(&source);
        extract.consume_in_pipeline(InputId::ONLY, sum_tiling().empty_guard());
        assert!(
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .pulled
                .is_empty()
        );
        assert_eq!(reads(&sum), 0, "the input is not pulled either");
    }

    /// Releasing the extracted value leaves nothing held.
    #[test]
    fn final_guard_after_a_release_holds_nothing_extracted() {
        let source = source(0..4);
        let (mut extract, sum) = extract_over(&source);
        consume_sum_then_extract(&mut extract, &sum);
        extract.release(scalar_tiling().universal_guard());
        assert_eq!(extract.final_guard(), scalar_tiling().empty_guard());
        assert_eq!(
            scalar_of(&extract.get(scalar_tiling().universal_guard())),
            None
        );
    }

    /// An aggregation that is not terminal yields nothing and is not released; the next consume,
    /// once the input has closed, extracts the sum and releases the aggregation whole.
    #[test]
    fn a_partial_then_terminal_aggregation_is_extracted_once_terminal() {
        let source = growing_source(0..4);
        let (mut extract, sum) = extract_over(&source);
        consume_sum_then_extract(&mut extract, &sum);
        assert_eq!(
            scalar_of(&extract.get(scalar_tiling().universal_guard())),
            None
        );
        assert!(
            extract.input.obsolete_guard().is_empty(),
            "nothing is released"
        );

        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .closed = true;
        consume_sum_then_extract(&mut extract, &sum);
        assert_eq!(
            scalar_of(&extract.get(scalar_tiling().universal_guard())),
            Some(sum_of(0..4))
        );
        assert!(extract.input.obsolete_guard().is_universal());
    }

    /// A consuming extraction of a sum over a growing script, against a model: the sum the first
    /// consume after the close extracts.
    struct ExtractRun {
        sut: ExtractAggregateProducer,
        sum: BreakerHandle,
        sut_source: Shared,
        input: InputModel,
        taken: Option<i64>,
        released: bool,
        trace: String,
    }

    impl ExtractRun {
        fn new(initial: &[u64], trace: String) -> Self {
            let sut_source = growing_source(initial.iter().copied());
            let (sut, sum) = extract_over(&sut_source);
            Self {
                sut,
                sum,
                sut_source,
                input: InputModel::new(initial),
                taken: None,
                released: false,
                trace,
            }
        }

        fn apply(&mut self, step: Step) {
            self.trace.push_str(&format!(" {step:?}"));
            match step {
                Add(key) => {
                    if self.input.add(key) {
                        self.sut_source
                            .write()
                            .unwrap_or_else(PoisonError::into_inner)
                            .rows
                            .insert(key, value(key));
                    }
                }
                Close => {
                    self.input.closed = true;
                    self.sut_source
                        .write()
                        .unwrap_or_else(PoisonError::into_inner)
                        .closed = true;
                }
                // An aggregation has no keys: a consume and a release name all of it.
                Consume(_) => {
                    consume_sum_then_extract(&mut self.sut, &self.sum);
                    // The aggregation is terminal once the input has closed, and the first
                    // consume then reads every row there is.
                    if self.taken.is_none() && !self.released && self.input.closed {
                        self.taken = Some(sum_of(self.input.rows.iter().copied()));
                    }
                }
                Release(_) => {
                    self.sut.release(scalar_tiling().universal_guard());
                    self.released = true;
                }
            }
        }

        fn check(&mut self) {
            let trace = &self.trace;
            let expected = match self.released {
                true => None,
                false => self.taken,
            };
            // A pull before the first consume answers nothing, as a consuming breaker does.
            assert_eq!(
                scalar_of(&self.sut.get(scalar_tiling().universal_guard())),
                expected,
                "{trace}: the extracted value"
            );
            if self.taken.is_some() || self.released {
                let guard = match self.released {
                    true => scalar_tiling().empty_guard(),
                    false => scalar_tiling().universal_guard(),
                };
                assert_eq!(self.sut.final_guard(), guard, "{trace}: final guard");
            }
        }

        fn run(steps: &[Step], initial: &[u64]) {
            let mut run = ExtractRun::new(initial, format!("initial {initial:?} steps"));
            for step in steps {
                run.apply(*step);
                run.check();
            }
        }
    }

    #[test]
    fn enumerated_extraction_interleavings_keep_the_model() {
        let sequences: &[&[Step]] = &[
            &[Consume(All), Close, Consume(All)],
            &[Add(8), Consume(All), Add(9), Close, Consume(All)],
            &[Close, Consume(All), Release(All), Consume(All), Add(3)],
            &[Release(All), Add(3), Close, Consume(All)],
            &[
                Add(1),
                Add(2),
                Consume(All),
                Release(All),
                Close,
                Consume(All),
            ],
        ];
        for steps in sequences {
            ExtractRun::run(steps, &[0, 4, 5]);
        }
    }

    #[test]
    fn random_extraction_interleavings_keep_the_model() {
        const SEED: u64 = 0x2545_f491_4f6c_dd1d;
        let mut rng = Rng(SEED);
        for iteration in 0..300 {
            let initial: Vec<u64> = (0..KEYS).filter(|_| rng.below(2) == 0).collect();
            let trace = format!("seed {SEED:#x} iteration {iteration} initial {initial:?} steps");
            let mut run = ExtractRun::new(&initial, trace);
            for _ in 0..10 {
                let step = match rng.step_among(&BTreeSet::new()) {
                    Consume(_) => Consume(All),
                    Release(_) => Release(All),
                    other => other,
                };
                run.apply(step);
                run.check();
            }
        }
    }
}

/// A consuming `MapAggregate` over an input of groups that grows and is released: the
/// accumulators it holds, what its final guard names and what reaches the input, against a model.
#[cfg(test)]
mod map_aggregate_consuming_tests {
    use super::*;
    use std::collections::{BTreeMap, BTreeSet};

    use crate::interpreter::BaseType;
    use crate::interpreter::tile_operators::fanout::MemoProducer;
    use crate::interpreter::tile_operators::growing::{
        KEYS, NestedInput, Region, Rng, Shared, Step, growing_source, members, members_of,
        nested_tiling, source, value,
    };
    use crate::interpreter::tile_operators::test_helpers::indices_between;
    use Region::{All, Keys};
    use Step::{Add, Close, Consume, Release};

    fn out_tiling() -> Tiling {
        Tiling::data_function(
            Extent::uint_range(KEYS),
            Tiling::Aggregation {
                kind: AggregateKind::Sum,
                accumulator: Box::new(Tiling::cells(Extent::Base(BaseType::Int))),
            },
        )
    }

    fn sums_over_input(input: Box<dyn TileProducer>) -> MapAggregateProducer {
        MapAggregateProducer::new(
            ProducerBase::unowned(MapAggregateProducer::alloc_id(), &out_tiling()),
            input,
            AggregateKind::Sum,
        )
    }

    fn sums_over(source: &Shared) -> MapAggregateProducer {
        sums_over_input(Box::new(NestedInput::over(source)))
    }

    /// The guard of the input's tiling that names `region`'s groups.
    fn input_guard(region: Region) -> TileGuard {
        region.projection().guard(&nested_tiling())
    }

    /// The guard of the output's tiling that names `region`'s groups.
    fn output_guard(region: Region) -> TileGuard {
        match region {
            All => out_tiling().universal_guard(),
            Keys(first, last) => indices_between(first, last),
        }
    }

    fn group_sum(key: u64) -> i64 {
        members(key).iter().sum()
    }

    /// The group sums the accumulators hold, by key.
    fn held(map: &MapAggregateProducer) -> BTreeMap<u64, i64> {
        map.state
            .read()
            .unwrap()
            .accumulators
            .iter()
            .map(|(path, accumulator)| {
                let key = path[0].as_position();
                let Tile::Scalar(ColumnValue::Ints(sum)) = accumulator.tile() else {
                    panic!("a sum per group, got {:?}", accumulator.tile())
                };
                (key, sum.as_small().unwrap()[0])
            })
            .collect()
    }

    fn sums_of(keys: impl IntoIterator<Item = u64>) -> BTreeMap<u64, i64> {
        keys.into_iter().map(|key| (key, group_sum(key))).collect()
    }

    /// The group sums an offer holds, by key, each with its terminal flag.
    fn offered(tile: &Tile) -> BTreeMap<u64, (i64, bool)> {
        let Tile::DataFunction {
            domain, codomain, ..
        } = tile
        else {
            panic!("a collection of sums, got {tile:?}")
        };
        let Tile::Aggregation {
            accumulator,
            terminal,
            ..
        } = &**codomain
        else {
            panic!("an aggregation per group, got {codomain:?}")
        };
        let Tile::Scalar(ColumnValue::Ints(sums)) = &**accumulator else {
            panic!("a sum per group, got {accumulator:?}")
        };
        (0..domain.len())
            .map(|row| {
                let key = domain.index_at(row).as_position();
                (key, (sums.as_small().unwrap()[row], terminal[row]))
            })
            .collect()
    }

    /// The offer of the groups `sums` names, each terminal or not as `terminal` says.
    fn offer_of(sums: BTreeMap<u64, i64>, terminal: bool) -> BTreeMap<u64, (i64, bool)> {
        sums.into_iter()
            .map(|(key, sum)| (key, (sum, terminal)))
            .collect()
    }

    /// The outermost keys of the universe a guard names, wherever it names them.
    fn outer_keys(guard: &TileGuard) -> BTreeSet<u64> {
        match guard {
            TileGuard::Function(FunctionGuard::Domain(predicate)) => (0..KEYS)
                .filter(|key| predicate.contains(&Value::index(*key)))
                .collect(),
            TileGuard::Or(arms) => arms.iter().flat_map(outer_keys).collect(),
            _ => BTreeSet::new(),
        }
    }

    fn released_keys(source: &Shared) -> BTreeSet<u64> {
        source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .released
            .iter()
            .flat_map(outer_keys)
            .collect()
    }

    /// A map aggregate placed in a pipeline answers a pull before its first consume with nothing and
    /// pulls its input nothing.
    #[test]
    fn a_consuming_map_aggregate_pulled_before_its_first_consume_pulls_nothing() {
        let source = source(0..10);
        let sums = sums_over(&source);
        let tile = sums.get(out_tiling().universal_guard());
        assert!(tile.is_empty() && !tile.is_terminal(), "{tile:?}");
        assert!(
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .pulled
                .is_empty()
        );
    }

    #[test]
    fn a_region_is_folded_pulled_and_released() {
        let source = source(0..10);
        let map = sums_over(&source);
        map.consume_in_pipeline(InputId::ONLY, input_guard(Keys(2, 5)));
        assert_eq!(held(&map), sums_of(2..=5));
        assert_eq!(
            source.read().unwrap_or_else(PoisonError::into_inner).pulled,
            vec![input_guard(Keys(2, 5))]
        );
        assert_eq!(released_keys(&source), (2..=5).collect());
    }

    #[test]
    fn disjoint_and_overlapping_regions_fold_each_group_once() {
        let source = source(0..10);
        let map = sums_over(&source);
        map.consume_in_pipeline(InputId::ONLY, input_guard(Keys(1, 2)));
        map.consume_in_pipeline(InputId::ONLY, input_guard(Keys(7, 9)));
        assert_eq!(held(&map), sums_of([1, 2, 7, 8, 9]));
        map.consume_in_pipeline(InputId::ONLY, input_guard(Keys(2, 7)));
        assert_eq!(
            held(&map),
            sums_of(1..=9),
            "groups 2 and 7 are not folded again"
        );
    }

    #[test]
    fn nothing_consumed_pulls_nothing() {
        let source = source(0..10);
        let map = sums_over(&source);
        map.consume_in_pipeline(InputId::ONLY, nested_tiling().empty_guard());
        assert!(
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .pulled
                .is_empty()
        );
        assert!(held(&map).is_empty());
    }

    /// Everything consumed drains the input: the offer holds every group's sum, terminal, states
    /// every key complete, and `final_guard` names all of it.
    #[test]
    fn everything_consumed_offers_every_group_complete() {
        let source = source(0..10);
        let consuming = sums_over(&source);
        consuming.consume_in_pipeline(InputId::ONLY, nested_tiling().universal_guard());
        let offer = consuming.get(out_tiling().universal_guard());
        assert_eq!(offered(&offer), offer_of(sums_of(0..10), true));
        let Tile::DataFunction {
            domain_predicate, ..
        } = &offer
        else {
            panic!("a collection of sums, got {offer:?}")
        };
        assert!(domain_predicate.is_true(), "{offer:?}");
        assert_eq!(consuming.final_guard(), out_tiling().universal_guard());
    }

    #[test]
    fn final_guard_excludes_what_was_released() {
        let source = source(0..10);
        let map = sums_over(&source);
        map.consume_in_pipeline(InputId::ONLY, nested_tiling().universal_guard());
        map.release(output_guard(Keys(2, 3)));
        assert_eq!(held(&map), sums_of([0, 1, 4, 5, 6, 7, 8, 9]));
        let guard = map.final_guard();
        let kept: BTreeSet<u64> = outer_keys(&guard);
        assert_eq!(kept, (0..KEYS).filter(|k| ![2, 3].contains(k)).collect());
    }

    #[test]
    fn a_consuming_map_aggregate_offers_without_pulling() {
        let source = source(0..10);
        let map = sums_over(&source);
        map.consume_in_pipeline(InputId::ONLY, nested_tiling().universal_guard());
        let pulls = source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .pulled
            .len();
        for _ in 0..3 {
            map.get(out_tiling().universal_guard());
            map.get(indices_between(1, 3));
        }
        assert_eq!(
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .pulled
                .len(),
            pulls
        );
    }

    /// What the answers state is united: an offer at an earlier region still states its keys
    /// complete after a later consume has been merged.
    #[test]
    fn a_later_consume_does_not_withdraw_what_an_earlier_one_stated() {
        let source = source(0..10);
        let map = sums_over(&source);
        map.consume_in_pipeline(InputId::ONLY, input_guard(Keys(1, 2)));
        map.consume_in_pipeline(InputId::ONLY, input_guard(Keys(5, 6)));
        let Tile::DataFunction {
            domain_predicate, ..
        } = map.get(output_guard(Keys(1, 2)))
        else {
            panic!("a collection of sums")
        };
        assert!(
            domain_predicate.contains(&Value::index(1))
                && domain_predicate.contains(&Value::index(2))
        );
        assert!(
            !domain_predicate.contains(&Value::index(5)),
            "the offer is cut to its region"
        );
    }

    /// Groups stated open fold into their accumulators and are not terminal: the offer holds each
    /// group's sum open and states no key complete.
    #[test]
    fn open_groups_are_folded_and_offered_open() {
        let consuming = sums_over_input(Box::new(NestedInput::open_over(&source(0..6))));
        consuming.consume_in_pipeline(InputId::ONLY, nested_tiling().universal_guard());
        let offer = consuming.get(out_tiling().universal_guard());
        assert_eq!(
            offered(&offer),
            offer_of(sums_of(0..6), false),
            "no group is complete"
        );
        let Tile::DataFunction {
            domain_predicate, ..
        } = &offer
        else {
            panic!("a collection of sums, got {offer:?}")
        };
        assert!(domain_predicate.is_false(), "{offer:?}");
        assert_eq!(held(&consuming), sums_of(0..6));
    }

    /// A map aggregate over a memo consumes the final guard of the memo.
    #[test]
    fn a_map_aggregate_consumes_the_final_guard_of_a_memo() {
        let source = source(0..10);
        let memo = MemoProducer::over(Box::new(NestedInput::over(&source)), &nested_tiling());
        memo.consume_in_pipeline(InputId::ONLY, nested_tiling().universal_guard());
        let handed = memo.final_guard();
        let map = sums_over_input(Box::new(memo));
        map.consume_in_pipeline(InputId::ONLY, handed);
        assert_eq!(held(&map), sums_of(0..10));
    }

    /// A growing input of groups withholds a group it does not hold yet; one that arrives later
    /// is folded by the next consume.
    #[test]
    fn a_group_the_input_withheld_is_folded_by_a_later_consume() {
        let source = growing_source([0, 1, 2, 4, 5]);
        let map = sums_over(&source);
        map.consume_in_pipeline(InputId::ONLY, input_guard(Keys(0, 5)));
        assert!(
            !released_keys(&source).contains(&3),
            "the input did not answer group 3"
        );
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .rows
            .insert(3, value(3));
        map.consume_in_pipeline(InputId::ONLY, input_guard(Keys(0, 5)));
        assert_eq!(held(&map), sums_of(0..=5));
    }

    /// Open groups release only the members answered, never a group's key, so a member that
    /// arrives later is folded into its group by the next consume.
    #[test]
    fn a_member_added_to_an_open_group_is_folded_by_a_later_consume() {
        let source = source(0..8);
        let map = sums_over_input(Box::new(NestedInput::open_over(&source)));
        map.consume_in_pipeline(InputId::ONLY, input_guard(Keys(2, 5)));
        assert!(
            released_keys(&source).is_empty(),
            "no group key is released: {:?}",
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .released
        );
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .members
            .insert(3, 4);
        map.consume_in_pipeline(InputId::ONLY, input_guard(Keys(2, 5)));
        let mut expected = sums_of(2..=5);
        expected.insert(3, members_of(3, 4).iter().sum());
        assert_eq!(held(&map), expected);
    }

    /// A release of the whole output leaves nothing held.
    #[test]
    fn final_guard_after_releasing_everything_holds_nothing() {
        let map = sums_over(&source(0..6));
        map.consume_in_pipeline(InputId::ONLY, nested_tiling().universal_guard());
        map.release(out_tiling().universal_guard());
        assert_eq!(map.final_guard(), out_tiling().empty_guard());
    }

    /// A release of nothing changes neither the groups nor what `final_guard` returns.
    #[test]
    fn a_release_of_nothing_changes_nothing() {
        let map = sums_over(&source(0..6));
        map.consume_in_pipeline(InputId::ONLY, nested_tiling().universal_guard());
        let before = (held(&map), map.final_guard());
        map.release(out_tiling().empty_guard());
        assert_eq!((held(&map), map.final_guard()), before);
    }

    /// A consuming map aggregate over a growing input, against a model of the groups each consume
    /// must fold, whole and once: the groups the input holds in the region that no consume folded
    /// and no release named, less the keys the input was released at, which a nested answer names
    /// as a prefix of what it held. The offer at a consumed region is the held groups cut to it.
    struct Run {
        sut: MapAggregateProducer,
        sut_source: Shared,
        rows: BTreeSet<u64>,
        closed: bool,
        folded_ever: BTreeSet<u64>,
        groups: BTreeSet<u64>,
        memo_released: BTreeSet<u64>,
        touched: BTreeSet<u64>,
        trace: String,
    }

    impl Run {
        fn new(initial: &[u64], trace: String) -> Self {
            let sut_source = growing_source(initial.iter().copied());
            Self {
                sut: sums_over(&sut_source),
                sut_source,
                rows: initial.iter().copied().collect(),
                closed: false,
                folded_ever: BTreeSet::new(),
                groups: BTreeSet::new(),
                memo_released: BTreeSet::new(),
                touched: BTreeSet::new(),
                trace,
            }
        }

        fn apply(&mut self, step: Step) {
            self.trace.push_str(&format!(" {step:?}"));
            match step {
                Add(_) if self.closed => {}
                Add(key) => {
                    self.rows.insert(key);
                    self.sut_source
                        .write()
                        .unwrap_or_else(PoisonError::into_inner)
                        .rows
                        .insert(key, value(key));
                }
                Close => {
                    self.closed = true;
                    self.sut_source
                        .write()
                        .unwrap_or_else(PoisonError::into_inner)
                        .closed = true;
                }
                Consume(region) => {
                    let released_before = released_keys(&self.sut_source);
                    self.sut
                        .consume_in_pipeline(InputId::ONLY, input_guard(region));
                    let keys = region.keys();
                    let answered: Vec<u64> = self
                        .rows
                        .iter()
                        .copied()
                        .filter(|key| {
                            keys.contains(key)
                                && !self.folded_ever.contains(key)
                                && !self.memo_released.contains(key)
                                && !released_before.contains(key)
                        })
                        .collect();
                    self.folded_ever.extend(answered.iter().copied());
                    self.groups.extend(answered);
                    let sums: BTreeMap<u64, i64> = offered(&self.sut.get(output_guard(region)))
                        .into_iter()
                        .map(|(key, (sum, _))| (key, sum))
                        .collect();
                    assert_eq!(
                        sums,
                        sums_of(self.groups.intersection(&keys).copied()),
                        "{}: the offer at {region:?}",
                        self.trace
                    );
                    self.touched.extend(keys);
                }
                Release(region) => {
                    self.sut.release(output_guard(region));
                    let keys = region.keys();
                    self.groups.retain(|key| !keys.contains(key));
                    self.memo_released.extend(keys.iter().copied());
                    self.touched.extend(keys);
                }
            }
        }

        fn check(&mut self) {
            let trace = &self.trace;
            assert_eq!(
                held(&self.sut),
                sums_of(self.groups.iter().copied()),
                "{trace}: the groups"
            );
            assert!(
                released_keys(&self.sut_source).is_subset(&self.touched),
                "{trace}: the input is released only at keys a consume or a release named"
            );
        }

        fn run(steps: &[Step], initial: &[u64]) {
            let mut run = Run::new(initial, format!("initial {initial:?} steps"));
            for step in steps {
                run.apply(*step);
                run.check();
            }
            if !run.closed {
                run.apply(Close);
            }
            run.apply(Consume(All));
            run.check();
        }
    }

    #[test]
    fn enumerated_interleavings_keep_the_model() {
        let sequences: &[&[Step]] = &[
            &[Consume(Keys(0, 3)), Add(3), Add(8), Consume(Keys(0, 11))],
            &[
                Consume(Keys(0, 3)),
                Release(Keys(1, 2)),
                Add(9),
                Close,
                Consume(Keys(4, 11)),
            ],
            &[Add(2), Consume(Keys(0, 3)), Add(3), Consume(Keys(0, 3))],
            &[
                Release(Keys(5, 6)),
                Add(5),
                Add(6),
                Add(7),
                Consume(Keys(4, 8)),
            ],
            &[
                Consume(Keys(0, 5)),
                Consume(Keys(3, 8)),
                Release(Keys(4, 6)),
                Consume(All),
            ],
            &[Release(All), Add(3), Consume(All)],
        ];
        for steps in sequences {
            Run::run(steps, &[0, 1, 2, 4, 5, 6]);
        }
    }

    #[test]
    fn random_interleavings_keep_the_model() {
        const SEED: u64 = 0x3c6e_f372_fe94_f82b;
        let mut rng = Rng(SEED);
        for iteration in 0..300 {
            let initial: Vec<u64> = (0..KEYS).filter(|_| rng.below(2) == 0).collect();
            let trace = format!("seed {SEED:#x} iteration {iteration} initial {initial:?} steps");
            let mut run = Run::new(&initial, trace);
            for _ in 0..14 {
                let step = rng.step_among(&run.groups);
                run.apply(step);
                run.check();
            }
            if !run.closed {
                run.apply(Close);
            }
            run.apply(Consume(All));
            run.check();
        }
    }
}

/// One group's accumulator in a map aggregate.
enum GroupAccumulator {
    /// The group's elements folded by the aggregate's law ([`AggregateKind::accumulate`]).
    Fold(Tile),
    /// A `Sole` group whose element holds a collection: the element, and the path of the member
    /// it came from, `None` before the first. A collection the element holds arrives in parts,
    /// so a later delivery of the same member is the element grown and merges into it; a
    /// delivery of another member is a second element under the key, which the law rejects.
    Element {
        member: Option<Vec<Value>>,
        element: Tile,
    },
}

impl GroupAccumulator {
    /// An empty accumulator for `kind` folding into `tiling`, one that tracks its element's
    /// member where `holds_element` says the fold is `Sole` over elements holding a collection.
    fn new(kind: AggregateKind, tiling: &Tiling, holds_element: bool) -> Self {
        let empty = kind.initial_accumulator(tiling);
        match holds_element {
            true => GroupAccumulator::Element {
                member: None,
                element: empty,
            },
            false => GroupAccumulator::Fold(empty),
        }
    }

    /// What the accumulator holds, as the output's aggregation carries it.
    fn tile(&self) -> &Tile {
        match self {
            GroupAccumulator::Fold(tile) | GroupAccumulator::Element { element: tile, .. } => tile,
        }
    }

    /// Fold `values`' rows `start..end` into the accumulator.
    fn fold(&mut self, kind: AggregateKind, values: &Tile, start: usize, end: usize) {
        debug_assert!(
            matches!(self, GroupAccumulator::Fold(_)),
            "a group tracking its element takes it whole (`add_element`)"
        );
        if let GroupAccumulator::Fold(tile) = self {
            kind.accumulate(tile, values, start, end);
        }
    }

    /// Take `element`, a delivery of member `member`'s element, stated within its own path: the
    /// element grown where it is the member held, merging its collections by key and keeping its
    /// plain values once delivered, and otherwise a new element, which the law accepts only as the
    /// group's first.
    fn add_element(&mut self, kind: AggregateKind, element: Tile, member: &[Value]) {
        let GroupAccumulator::Element {
            member: held,
            element: tile,
        } = self
        else {
            unreachable!("only a `Sole` group over elements holding a collection takes an element")
        };
        if held.as_deref() == Some(member) {
            Self::extend_member(tile, element);
            return;
        }
        let rows = element.rows();
        kind.accumulate(tile, &element, 0, rows);
        *held = Some(member.to_vec());
    }

    /// A delivery of the same single member can fill a field for the first time.
    /// Keep a present plain value, and merge new collection keys under that member.
    fn extend_member(held: &mut Tile, incoming: Tile) {
        match (held, incoming) {
            (
                Tile::Record { fields, absent },
                Tile::Record {
                    fields: added,
                    absent: missing,
                },
            ) => {
                for (name, value) in added {
                    if missing.get(&name).is_some_and(|rows| rows.contains(0)) {
                        continue;
                    }
                    if value.rows() != 0 {
                        absent.remove(&name);
                    }
                    Self::extend_member(
                        fields.get_mut(&name).expect("same member record shape"),
                        value,
                    );
                }
            }
            (Tile::Union(held), Tile::Union(added)) => {
                for (tag, arm) in added {
                    let prior = held.get_mut(&tag).expect("same member variant shape");
                    assert_eq!(prior.rows, arm.rows, "a held Sole member keeps its tag");
                    if !arm.rows.is_empty() {
                        Self::extend_member(&mut prior.tile, arm.tile);
                    }
                }
            }
            (held, value) if value.holds_a_level() => held.merge(value),
            (held, value) if held.rows() == 0 && value.rows() != 0 => *held = value,
            (held, value) if value.rows() != 0 => debug_assert_eq!(*held, value),
            _ => {}
        }
    }
}

/// The compacted statement of a map aggregate (`Stated::compacted`): the groups it settles, the
/// contract that makes its added region true, and its size. A debug build checks every consume
/// against the uncompacted statement (`Stated::check_against`).
#[cfg(test)]
mod stated_compaction_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::ScriptedProducer;
    use crate::interpreter::{BaseType, Extent, FunctionGuard, Tile};

    fn point(k: u64) -> Predicate {
        Predicate::point(Value::UInt(k))
    }

    fn below(k: u64) -> Predicate {
        Predicate::at_or_below(Value::UInt(k))
    }

    fn values(path: &[u64]) -> Vec<Value> {
        path.iter().map(|&k| Value::UInt(k)).collect()
    }

    /// Integer elements keyed by `UInt` beneath `depth` levels of `UInt` keys.
    fn input_tiling(depth: usize) -> Tiling {
        (0..depth).fold(
            Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(BaseType::Int))),
            |inner, _| Tiling::data_function(Extent::UInt, inner),
        )
    }

    /// A sum per group beneath `depth` levels of `UInt` keys.
    fn output_tiling(depth: usize) -> Tiling {
        (0..depth).fold(
            Tiling::Aggregation {
                kind: AggregateKind::Sum,
                accumulator: Box::new(Tiling::cells(Extent::Base(BaseType::Int))),
            },
            |inner, _| Tiling::data_function(Extent::UInt, inner),
        )
    }

    /// One group of an answer: its path, its elements as `(key, value)`, and what the answer
    /// states of its elements.
    struct Group {
        path: Vec<u64>,
        elements: Vec<(u64, i64)>,
        stated: Predicate,
    }

    fn group(path: &[u64], elements: &[(u64, i64)], stated: Predicate) -> Group {
        Group {
            path: path.to_vec(),
            elements: elements.to_vec(),
            stated,
        }
    }

    /// An answer holding `groups`, in path order, whose levels state `levels`, outermost first,
    /// each over whole paths.
    fn answer(groups: &[Group], levels: &[Predicate]) -> Tile {
        let depth = levels.len();
        let prefixes: Vec<Vec<&[u64]>> = (1..=depth)
            .map(|len| {
                let mut at: Vec<&[u64]> = groups.iter().map(|g| &g.path[..len]).collect();
                at.dedup();
                at
            })
            .collect();
        let mut row_starts = Vec::new();
        let (mut keys, mut elements) = (Vec::new(), Vec::new());
        for group in groups {
            row_starts.push(keys.len());
            keys.extend(group.elements.iter().map(|&(k, _)| k));
            elements.extend(group.elements.iter().map(|&(_, v)| v));
        }
        let stated = Predicate::union_all(
            groups
                .iter()
                .map(|g| {
                    Predicate::qualified(Predicate::exactly(&values(&g.path)), g.stated.clone())
                })
                .collect(),
        );
        let mut tile = Tile::grouped(
            row_starts,
            Tile::from_uints(keys),
            Box::new(Tile::Scalar(ColumnValue::ints(elements))),
            stated,
            BitSet::new(),
        );
        for level in (0..depth).rev() {
            let here = &prefixes[level];
            let row_starts = match level {
                0 => vec![0],
                _ => prefixes[level - 1]
                    .iter()
                    .map(|parent| {
                        here.iter()
                            .position(|p| p.starts_with(parent))
                            .expect("a parent has a child")
                    })
                    .collect(),
            };
            tile = Tile::grouped(
                row_starts,
                Tile::from_uints(here.iter().map(|p| *p.last().expect("a key")).collect()),
                Box::new(tile),
                levels[level].clone(),
                BitSet::new(),
            );
        }
        tile
    }

    /// A sum per group over a scripted input, consuming each of `answers` in turn.
    struct Sums {
        depth: usize,
        producer: MapAggregateProducer,
        script: Arc<RwLock<Tile>>,
    }

    impl Sums {
        fn new(depth: usize) -> Self {
            let (input, script) =
                ScriptedProducer::new(input_tiling(depth).empty_tile(), input_tiling(depth));
            Self {
                depth,
                producer: MapAggregateProducer::new(
                    ProducerBase::unowned(MapAggregateProducer::alloc_id(), &output_tiling(depth)),
                    Box::new(input),
                    AggregateKind::Sum,
                ),
                script,
            }
        }

        fn consume(&self, answer: Tile) {
            *self.script.write().unwrap_or_else(PoisonError::into_inner) = answer;
            self.producer
                .consume_in_pipeline(InputId::ONLY, input_tiling(self.depth).universal_guard());
        }

        fn state(&self) -> std::sync::RwLockReadGuard<'_, MapAggregateState> {
            self.producer
                .state
                .read()
                .unwrap_or_else(PoisonError::into_inner)
        }

        /// Each group the aggregate holds, in path order: its path, its sum, and whether it is
        /// settled.
        fn held(&self) -> Vec<(Vec<u64>, i64, bool)> {
            let state = self.state();
            let complete = &state.stated.as_ref().expect("consumed").complete;
            let mut held: Vec<(Vec<u64>, i64, bool)> = state
                .accumulators
                .iter()
                .map(|(path, acc)| {
                    let Tile::Scalar(ColumnValue::Ints(sum)) = acc.tile() else {
                        panic!("an integer sum, got {:?}", acc.tile())
                    };
                    let keys = path
                        .iter()
                        .map(|k| match k {
                            Value::UInt(k) => *k,
                            other => panic!("a `UInt` key, got {other:?}"),
                        })
                        .collect();
                    let sum = sum.as_small().expect("small sums")[0];
                    (keys, sum, complete.contains_path(path))
                })
                .collect();
            held.sort();
            held
        }

        /// Whether the statement calls the group at `path` complete, held or not.
        fn complete_at(&self, path: &[u64]) -> bool {
            self.state()
                .stated
                .as_ref()
                .expect("consumed")
                .complete
                .contains_path(&values(path))
        }

        /// How many top-level arms the elements' statement and the complete groups hold.
        fn sizes(&self) -> (usize, usize) {
            let state = self.state();
            let stated = state.stated.as_ref().expect("consumed");
            (top_arms(&stated.elements), top_arms(&stated.complete))
        }
    }

    fn settled(path: &[u64], sum: i64) -> (Vec<u64>, i64, bool) {
        (path.to_vec(), sum, true)
    }

    fn open(path: &[u64], sum: i64) -> (Vec<u64>, i64, bool) {
        (path.to_vec(), sum, false)
    }

    /// A group's elements stated in two parts, the later elements first, settle the group once
    /// both have arrived; a sibling stated whole in the first answer settles at once.
    #[test]
    fn a_group_stated_in_pieces_out_of_order_settles_once_they_cover_it() {
        let sums = Sums::new(1);
        sums.consume(answer(
            &[
                group(&[0], &[(3, 4), (4, 5)], Predicate::True.minus(&below(2))),
                group(&[1], &[(0, 10)], Predicate::True),
            ],
            &[Predicate::False],
        ));
        assert_eq!(sums.held(), vec![open(&[0], 9), settled(&[1], 10)]);
        sums.consume(answer(
            &[group(&[0], &[(0, 1), (1, 2), (2, 3)], below(2))],
            &[Predicate::False],
        ));
        assert_eq!(sums.held(), vec![settled(&[0], 15), settled(&[1], 10)]);
    }

    /// A settled group's statement is compacted away while a sibling group is stated in parts by
    /// later answers; the sibling settles once its parts cover it, and an empty group stated whole
    /// settles with the sum of nothing.
    #[test]
    fn a_sibling_of_a_settled_group_settles_from_later_parts() {
        let sums = Sums::new(1);
        sums.consume(answer(
            &[group(&[0], &[(0, 1)], Predicate::True)],
            &[Predicate::False],
        ));
        assert_eq!(sums.held(), vec![settled(&[0], 1)]);
        sums.consume(answer(
            &[group(&[1], &[(0, 2)], below(0))],
            &[Predicate::False],
        ));
        assert_eq!(sums.held(), vec![settled(&[0], 1), open(&[1], 2)]);
        sums.consume(answer(
            &[
                group(&[1], &[(1, 3)], Predicate::True.minus(&below(0))),
                group(&[2], &[], Predicate::True),
            ],
            &[Predicate::False],
        ));
        assert_eq!(
            sums.held(),
            vec![settled(&[0], 1), settled(&[1], 5), settled(&[2], 0)]
        );
    }

    /// Beneath two levels, a group that only the outer level states complete settles, and the
    /// elements the compaction adds under it settle nothing beside it. One arm states the keys
    /// past 2 under both the complete group `(0, 0)` and the open group `(1, 0)`; once `(0, 0)`'s
    /// elements are all stated complete, that arm and the added one together state every key
    /// under `(0, 0)` and still leave key 2 of `(1, 0)` open through the next consume, which
    /// settles from the compacted statement. A group under the complete outer key that has not
    /// arrived is complete, and one under the open key is not.
    #[test]
    fn a_group_completed_by_an_enclosing_level_settles_no_open_group_beside_it() {
        let past_two = Predicate::True.minus(&below(2));
        let both =
            Predicate::exactly(&values(&[0, 0])).union(&Predicate::exactly(&values(&[1, 0])));
        let sums = Sums::new(2);
        let mut first = answer(
            &[
                group(&[0, 0], &[(0, 1)], Predicate::False),
                group(&[1, 0], &[(0, 10), (1, 10), (3, 10)], below(1)),
            ],
            &[point(0), Predicate::False],
        );
        // The arm qualified by both groups, which `answer` states per group.
        let Tile::DataFunction {
            domain_predicate, ..
        } = first.values_at_mut(CurryLevel::new(2))
        else {
            unreachable!("the elements are a collection")
        };
        *domain_predicate = domain_predicate.union(&Predicate::qualified(both, past_two));
        sums.consume(first);
        assert_eq!(sums.held(), vec![settled(&[0, 0], 1), open(&[1, 0], 30)]);
        assert!(sums.complete_at(&[0, 5]) && !sums.complete_at(&[1, 1]));
        // A consume settles the groups from the statement the previous one compacted.
        sums.consume(answer(
            &[group(&[1, 0], &[], Predicate::False)],
            &[Predicate::False, Predicate::False],
        ));
        assert_eq!(sums.held(), vec![settled(&[0, 0], 1), open(&[1, 0], 30)]);
        sums.consume(answer(
            &[group(&[1, 0], &[(2, 10)], point(2))],
            &[Predicate::False, Predicate::False],
        ));
        assert_eq!(sums.held(), vec![settled(&[0, 0], 1), settled(&[1, 0], 40)]);
        assert!(!sums.complete_at(&[1, 1]));
    }

    /// The contract that makes the compacted region true: once a level states a path complete,
    /// an answer that adds an element beneath it, at any depth, is reported
    /// (`completeness_violation`). An element added beneath an outer key stated complete, two
    /// levels down, is reported; the same element beneath an open key is not.
    #[test]
    fn an_element_added_beneath_a_complete_group_at_depth_is_reported() {
        let tile = |elements: &[(u64, i64)], outer: Predicate| {
            answer(
                &[group(&[0, 0], elements, Predicate::False)],
                &[outer, Predicate::False],
            )
        };
        let released = input_tiling(2).empty_guard();
        let (last, grown) = (tile(&[(0, 1)], point(0)), tile(&[(0, 1), (1, 2)], point(0)));
        let violation = completeness_violation("complete", &last, &grown, &released)
            .expect("an element added beneath a complete group is reported");
        assert!(
            violation.contains("beneath a path it had called complete"),
            "{violation}"
        );
        let (last, grown) = (
            tile(&[(0, 1)], Predicate::False),
            tile(&[(0, 1), (1, 2)], Predicate::False),
        );
        assert_eq!(
            completeness_violation("open", &last, &grown, &released,),
            None
        );
    }

    /// An arm whose groups are all complete leaves nothing: its groups less the complete ones are
    /// empty, and `Predicate::qualified` over empty groups is `False`, at one level and at two.
    #[test]
    fn an_arm_of_complete_groups_compacts_to_nothing() {
        assert_eq!(
            Predicate::qualified(point(1).minus(&below(3)), Predicate::True),
            Predicate::False
        );
        let nested = Predicate::exactly(&values(&[0, 1]));
        let complete = Predicate::qualified(point(0), below(3));
        assert!(nested.minus(&complete).is_false());
        assert_eq!(
            Predicate::qualified(nested.minus(&complete), below(5)),
            Predicate::False
        );
        let elements = Predicate::flatten_or(vec![
            Predicate::qualified(nested.clone(), below(5)),
            Predicate::qualified(Predicate::exactly(&values(&[2, 1])), below(5)),
        ]);
        assert_eq!(
            without_groups(&elements, &complete),
            Predicate::qualified(Predicate::exactly(&values(&[2, 1])), below(5))
        );
        assert_eq!(
            without_groups(&Predicate::qualified(nested, below(5)), &complete),
            Predicate::False
        );
    }

    /// The check a debug build runs on every consume refuses a statement that names elements
    /// no answer and no complete group names.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "names the elements the uncompacted one names")]
    fn the_check_refuses_an_overstated_statement() {
        let sums = Sums::new(1);
        sums.consume(answer(
            &[group(&[0], &[(0, 1)], below(0))],
            &[Predicate::False],
        ));
        let state = sums.state();
        let uncompacted = state.uncompacted.clone().expect("checked");
        let mut overstated = state.stated.clone().expect("consumed");
        overstated.elements = overstated
            .elements
            .union(&Predicate::qualified(point(0), point(1)));
        overstated.check_against(
            &uncompacted,
            &Predicate::False,
            &state.accumulators,
            &output_tiling(1),
        );
    }

    /// Settled groups leave no arm of their own in the statement, and the work of a consume does
    /// not grow with the groups settled before it. Each answer settles group `g` through the
    /// enclosing level and states the first element of group `g + 1`, which stays open, and each
    /// states its groups' elements through a bound of its own, which no union of arms joins. A
    /// consumer releases each settled group, as one downstream of the aggregate does.
    #[rstest::rstest]
    #[case(40)]
    #[case(400)]
    fn the_statement_and_the_work_of_a_consume_follow_the_open_groups(#[case] n: u64) {
        let sums = Sums::new(1);
        sums.consume(answer(
            &[group(&[0], &[(0, 1)], below(0))],
            &[Predicate::False],
        ));
        let mut work = Vec::new();
        for g in 0..n {
            let elements: Vec<(u64, i64)> = (1..=g).map(|k| (k, 1)).collect();
            let before = STATEMENT_WORK.with(std::cell::Cell::get);
            sums.consume(answer(
                &[
                    group(&[g], &elements, below(g)),
                    group(&[g + 1], &[(0, 1)], below(0)),
                ],
                &[below(g)],
            ));
            work.push(STATEMENT_WORK.with(std::cell::Cell::get) - before);
            assert_eq!(
                sums.held(),
                vec![settled(&[g], g as i64 + 1), open(&[g + 1], 1)]
            );
            let (elements, complete) = sums.sizes();
            let open_groups = 1;
            assert!(
                elements <= open_groups + complete,
                "the elements' statement holds an arm per open group and per arm of the complete \
                 groups: {elements} arms, {complete} complete"
            );
            sums.producer
                .release(TileGuard::Function(FunctionGuard::Domain(point(g))));
        }
        #[cfg(debug_assertions)]
        assert!(
            top_arms(&sums.state().uncompacted.as_ref().expect("checked").elements) as u64 >= n,
            "the uncompacted statement holds an arm per group"
        );
        let last = *work.last().expect("consumed");
        assert!(
            work[1..].iter().all(|&w| w == last) && last <= 32,
            "a consume's work does not grow with the groups settled before it: {work:?}"
        );
    }
}
