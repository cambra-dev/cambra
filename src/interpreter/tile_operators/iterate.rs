use crate::interpreter::Tile;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ReadInPipeline as _;
use std::sync::PoisonError;
#[cfg(test)]
mod cartesian;

use crate::int::Int;

use bit_set::BitSet;
use intervalsets::{
    Bounding, Interval, IntervalSet, MaybeEmpty,
    ops::{Difference, Intersection},
};
use smol_str::SmolStr;
use std::sync::RwLock;
use std::{collections::HashMap, sync::Arc};

use super::*;
use crate::ccl::TagMap;
use crate::interpreter::{
    BaseType, ColumnValue, Consumer, Extent, Projection, SubscribeContext, UnionArm, Value,
    notifications::shared_consumer,
};

/// Produces a function tile keyed by `extent` whose values are its keys.
///
/// Used to enumerate all values in an extent: the resulting tile maps each element to itself
/// (`identity`). The values take the extent of the keys read as values ([`Extent::as_values`]),
/// which is `Int` for a list index.
pub struct IterateExtent {
    /// The extent to iterate over.
    pub extent: Extent,
    plan: ExtentPlan,
}

enum ExtentPlan {
    Direct(OperatorBase),
    Record(Arc<dyn TileOperator>),
}

impl IterateExtent {
    pub fn new(extent: Extent) -> Self {
        let plan = match &extent {
            Extent::Record(_) => ExtentPlan::Record(Self::over(extent.clone())),
            _ => ExtentPlan::Direct(OperatorBase::new(Tiling::data_function(
                extent.clone(),
                Tiling::cells(extent.as_values()),
            ))),
        };
        Self { extent, plan }
    }

    /// Enumerate a record by pairing its dimensions in key order.
    pub(crate) fn over(extent: Extent) -> Arc<dyn TileOperator> {
        let Extent::Record(fields) = &extent else {
            return Arc::new(Self::new(extent));
        };
        let names: Vec<_> = crate::interpreter::fields_in_order(fields.keys())
            .into_iter()
            .cloned()
            .collect();
        Self::record_in_order(extent, names)
    }

    fn record_in_order(extent: Extent, names: Vec<SmolStr>) -> Arc<dyn TileOperator> {
        let fields = extent.record_fields().expect("record iteration");
        if fields.is_empty() || (!extent.reads_a_source() && fields.values().any(statically_empty))
        {
            let keys = if fields.is_empty() {
                Tile::record(HashMap::new())
            } else {
                Tile::from_values(Vec::new(), &extent)
            };
            let tile = Tile::data_function(
                keys.clone(),
                Box::new(keys),
                extent.complete_region(),
                BitSet::new(),
            );
            let tiling = Tiling::data_function(extent.clone(), Tiling::cells(extent.as_values()));
            return Arc::new(Constant::collection(tile, tiling));
        }
        if names.len() > 2 && extent.reads_a_source() {
            // Complete the suffix as a flat collection before pairing it with the first
            // field. An empty later field then never requires materializing a product of prefixes.
            let (first, rest) = names.split_first().expect("record fields");
            let suffix = Extent::Record(
                rest.iter()
                    .map(|n| (n.clone(), fields[n].clone()))
                    .collect(),
            );
            let rows = Arc::new(Product::keys_at(
                Self::over(fields[first].clone()),
                Self::record_in_order(suffix, rest.to_vec()),
                CurryLevel::new(1),
                InnerSide::CrossProduct,
            ));
            return Arc::new(Uncurry::record_keys(
                rows,
                extent,
                vec![vec![first.clone()], rest.to_vec()],
            ));
        }
        let mut dimensions = names.iter().map(|name| Self::over(fields[name].clone()));
        let mut rows = dimensions.next().expect("a nonempty set of dimensions");
        for (i, inner) in dimensions.enumerate() {
            rows = Arc::new(Product::keys_at(
                rows,
                inner,
                CurryLevel::new(i + 1),
                InnerSide::CrossProduct,
            ));
        }
        Arc::new(Uncurry::record_keys(
            rows,
            extent,
            names.into_iter().map(|name| vec![name]).collect(),
        ))
    }

    fn add_all_source_handles(extent: &Extent, cx: &mut SubscribeContext) {
        extent.for_each_source(&mut |source| {
            cx.source_registry().add_source_handle(source.clone());
        });
    }
}

/// An empty factor decides the whole product before any prefix is materialized.
pub(super) fn statically_empty(extent: &Extent) -> bool {
    match extent {
        Extent::UIntRange(range) => range.is_empty(),
        Extent::Record(fields) => fields.values().any(statically_empty),
        Extent::Union(arms) => arms.values().all(statically_empty),
        _ => false,
    }
}

impl TileOperator for IterateExtent {
    fn tiling(&self) -> &Tiling {
        match &self.plan {
            ExtentPlan::Direct(base) => &base.tiling,
            ExtentPlan::Record(record) => record.tiling(),
        }
    }

    fn operator_id(&self) -> Option<NodeId> {
        match &self.plan {
            ExtentPlan::Direct(base) => Some(base.id),
            ExtentPlan::Record(record) => record.operator_id(),
        }
    }

    fn kind(&self) -> &'static str {
        match &self.plan {
            ExtentPlan::Direct(_) => short_type_name::<Self>(),
            ExtentPlan::Record(record) => record.kind(),
        }
    }

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        if let ExtentPlan::Record(record) = &self.plan {
            record.visit_inputs(visit);
        }
    }

    fn subscribe(
        self: Arc<Self>,
        intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        if let ExtentPlan::Record(record) = &self.plan {
            return record.clone().subscribe(intent_guard, consumer, cx);
        }
        let leaf = shared_consumer(consumer);
        let mut producer = Box::new(IterateExtentProducer {
            base: ProducerBase::new(
                IterateExtentProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            )
            .leaf(leaf.clone()),
            _retirements: Vec::new(),
            extent: RwLock::new(self.extent.clone()),
            delivered: None,
        });
        if self.extent.reads_a_source() {
            Self::add_all_source_handles(&self.extent, cx);
            let name = producer.name();
            // Register this producer with every source in the extent before execution starts, so
            // each source holds what it has for this producer.
            self.extent.for_each_source(&mut |source| {
                producer._retirements.push(
                    source
                        .write()
                        .unwrap_or_else(PoisonError::into_inner)
                        .register_reader(&name),
                );
            });
            if let Some(fields) = &mut cx.record_dimensions {
                let field = Arc::new(DimensionDelivery {
                    op: self.clone(),
                    reader: name.clone(),
                    keys: RwLock::new(DeliveredKeys {
                        tile: self.tiling().empty_tile(),
                        released: Predicate::False,
                    }),
                });
                producer.delivered = Some(field.clone());
                fields.push(field);
            }
            cx.note_source_producer(name);
        }

        producer
    }

    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        Some(Vec::new())
    }
}

/// Producer for [`IterateExtent`]: emits an identity function tile.
struct IterateExtentProducer {
    base: ProducerBase,
    // shared-state-ok: this producer alone narrows its remaining extent on release.
    extent: RwLock<Extent>,
    delivered: Option<Arc<DimensionDelivery>>,
    _retirements: Vec<crate::interpreter::SourceReaderRetirement>,
}

/// The keys a source has delivered to one dimension of a record range.
struct DeliveredKeys {
    tile: Tile,
    released: Predicate,
}

/// The field's input boundary takes its keys from the source on delivery.
struct DimensionDelivery {
    op: Arc<IterateExtent>,
    reader: String,
    // shared-state-ok: this source consumer fills the keys its own producer reads.
    keys: RwLock<DeliveredKeys>,
}

impl Consumer for DimensionDelivery {
    fn notify(
        &self,
        region: &Projection,
        landing: &mut crate::interpreter::dispatcher::Landing<'_>,
    ) {
        if landing.is_delivery() {
            let decided = region.guard(self.op.tiling()).whole_keys();
            let mut keys = self.keys.write().unwrap_or_else(PoisonError::into_inner);
            keys.capture(&self.op, &self.reader, decided);
        }
    }
}

impl DeliveredKeys {
    fn capture(&mut self, op: &IterateExtent, reader: &str, decided: Predicate) {
        let pending =
            Predicate::True.minus(&self.tile.to_guard().whole_keys().union(&self.released));
        if !pending.is_false() {
            let keys = iterate_extent(&op.extent, reader);
            let mut arrived =
                Tile::data_function(keys.clone(), Box::new(keys), decided.clone(), BitSet::new());
            arrived.restrict_to(&Projection::admitting(pending), op.tiling());
            self.tile.merge(arrived);
        }
        let Tile::DataFunction {
            domain_predicate, ..
        } = &mut self.tile
        else {
            unreachable!()
        };
        *domain_predicate = domain_predicate.union(&decided);
    }
}

/// The positions of the list indices in `intervals`, a region of a range's domain. The region
/// ranges over every `Int`, and the part below 0 holds no position.
///
/// Discrete `Value` intervals are normalised to closed form by `intervalsets`,
/// so the resulting `u64` intervals are also closed.
fn predicate_intervals_to_u64(intervals: &IntervalSet<Value>) -> IntervalSet<u64> {
    let zero = Int::from(0);
    IntervalSet::from_iter(intervals.intervals().iter().filter_map(|iv| {
        let left: u64 = iv
            .lval()
            .filter(|l| *l.as_int() > zero)
            .map_or(0, Value::as_position);
        match iv.rval() {
            Some(r) if *r.as_int() < zero => None,
            Some(r) => Some(Interval::closed(left, r.as_position())),
            None => Some(Interval::closed_unbound(left)),
        }
    }))
}

/// Release values from `extent` that are covered by `pred`.
///
/// For [`Extent::UIntRange`] extents, released sub-intervals are subtracted
/// directly from the stored [`IntervalSet<u64>`], so arbitrary non-contiguous
/// releases are handled without any external accumulator.
fn release_extent(extent: &mut Extent, pred: &Predicate, releaser: &str) {
    if matches!(extent, Extent::Record(_))
        && let Some(arms) = pred.alternatives()
    {
        for arm in arms.iter() {
            release_extent(extent, arm, releaser);
        }
        return;
    }
    match extent {
        Extent::Record(fields) => match pred {
            p if p.as_bool().is_some_and(|p| p) => {
                for e in fields.values_mut() {
                    release_extent(e, &Predicate::True, releaser);
                }
            }
            p if p.as_bool().is_some_and(|p| !p) => {
                for e in fields.values_mut() {
                    release_extent(e, &Predicate::False, releaser);
                }
            }
            p => {
                // A Record predicate is a conjunction: {f0: p0, f1: p1} means
                // "release pairs where p0(f0) AND p1(f1)".  We can only safely
                // advance a dimension's extent when all other dimensions are
                // unconstrained (Predicate::True), because the AND means the
                // full cross-product sub-space is released along that axis.
                let field_preds = p.split_record(fields);
                for (f, e) in fields.iter_mut() {
                    let others_all_true = field_preds
                        .iter()
                        .all(|(k, p)| k == f || *p == Predicate::True);
                    if others_all_true {
                        release_extent(e, &field_preds[f], releaser);
                    } else {
                        // TODO: handle the case where multiple fields have
                        // non-trivial predicates; requires releasing the
                        // intersection of projected ranges per dimension.
                    }
                }
            }
        },
        Extent::DataSourceDomain(source) => {
            source
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .release(releaser, pred.clone());
        }
        Extent::UIntRange(remaining) => match pred {
            Predicate::True => {
                *remaining = IntervalSet::from(Interval::<u64>::empty());
            }
            Predicate::False => {}
            Predicate::Intervals(intervals) => {
                // Subtract the released sub-intervals directly from the remaining set.
                let to_remove = predicate_intervals_to_u64(intervals);
                *remaining = remaining.difference(&to_remove);
            }
            _ => todo!("Got {pred:?} for UIntRange"),
        },
        Extent::Base(BaseType::Unit) => {}
        Extent::Union(ext_arms) => match pred {
            p if p.as_bool().is_some_and(|p| p) => {
                for (_, e) in ext_arms.iter_mut() {
                    release_extent(e, &Predicate::True, releaser);
                }
            }
            p if p.as_bool().is_some_and(|p| !p) => {
                for (_, e) in ext_arms.iter_mut() {
                    release_extent(e, &Predicate::False, releaser);
                }
            }
            // A Union predicate pairs with the extent's arms **by tag**, so each
            // arm releases its own sub-extent. Pairing positionally would release
            // the wrong sub-extent whenever the predicate covers a different tag
            // set than the extent — which width subtyping makes legal.
            Predicate::Union { .. } => {
                for (tag, e) in ext_arms.iter_mut() {
                    // A tag the predicate does not name releases what its `rest` says.
                    let arm = pred
                        .under_tag(tag)
                        .unwrap_or_else(|| unreachable!("matched as a union predicate"));
                    release_extent(e, &arm, releaser);
                }
            }
            _ => todo!("Got {pred:?} for Union extent"),
        },
        _ => panic!("Unexpected extent: {extent:?}"),
    }
}

/// Produce all values for the given extent.
fn iterate_extent(extent: &Extent, producer: &str) -> Tile {
    match extent {
        Extent::Base(BaseType::Unit) => Tile::Scalar(ColumnValue::Units(1)),
        Extent::UIntRange(remaining) => {
            // Discrete intervals are normalised to closed bounds, so iterate
            // each [a, b] as a..=b to produce all remaining indices.
            let values: Vec<u64> = remaining
                .intervals()
                .iter()
                .flat_map(|iv| {
                    let left = *iv
                        .lval()
                        .expect("UIntRange: unexpected left-unbounded interval");
                    let right = *iv
                        .rval()
                        .expect("UIntRange: unexpected right-unbounded interval");
                    left..=right
                })
                .collect();
            Tile::from_indices(values)
        }
        Extent::DataSourceDomain(source_impl) => source_impl
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .get_elements(producer),
        Extent::Record(fields) => iterate_record(fields, producer),
        Extent::Union(arms) => iterate_union(arms, producer),
        Extent::Restricted { .. } => {
            panic!("Iterating over restricted extents not supported; use Filter operators instead")
        }
        other => panic!("Attempted to iterate on infinite Extent: {other:?}"),
    }
}

/// Iterate an [`Extent::Union`] by enumerating each arm in turn, laying the arms
/// out in tag order so each occupies a contiguous run of rows.
fn iterate_union(ext_arms: &TagMap<Extent>, producer: &str) -> Tile {
    let mut next_row = 0usize;
    let arms = ext_arms.map(|_, ext| {
        let values = iterate_extent(ext, producer);
        let rows: Vec<usize> = (next_row..next_row + values.len()).collect();
        next_row += values.len();
        UnionArm::new(rows, values)
    });
    let cv = Tile::Union(arms);
    cv.debug_assert_union_invariants();
    cv
}

fn iterate_record(fields: &HashMap<SmolStr, Extent>, producer: &str) -> Tile {
    let data: HashMap<SmolStr, Tile> = fields
        .iter()
        .map(|(field, field_extent)| (field.clone(), iterate_extent(field_extent, producer)))
        .collect();
    Tile::cartesian_product(data)
}

impl Source for Extent {
    fn available(&self) -> Projection {
        Projection::admitting(self.complete_region())
    }

    fn morsels(&self, fresh: &Projection, rows: usize) -> Vec<Projection> {
        let keys = match fresh {
            Projection::Everything => &Predicate::True,
            Projection::Keys { keys, .. } => keys,
            _ => unreachable!("a range yields outermost keys"),
        };
        let cuts = match self {
            Extent::UIntRange(_) => morsels::cut_extent(self, keys, rows),
            Extent::DataSourceDomain(source) => source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .morsels(keys, rows),
            _ => return vec![fresh.clone()],
        };
        cuts.into_iter().map(Projection::admitting).collect()
    }
}

impl SourceSubscription {
    pub(super) fn range(extent: Extent) -> Self {
        fn probe(extent: &Extent) -> Predicate {
            match extent {
                Extent::Record(fields) => Predicate::record(
                    fields
                        .iter()
                        .map(|(name, extent)| (name.clone(), probe(extent)))
                        .collect(),
                ),
                Extent::Union(arms) => {
                    Predicate::over_every_tag(arms.map(|_, extent| probe(extent)))
                }
                Extent::DataSourceDomain(_) => Predicate::point(Value::UInt(0)),
                _ => Predicate::True,
            }
        }
        let mut handles = Vec::new();
        extent.for_each_source(&mut |source| handles.push(source.clone()));
        if handles.is_empty() {
            Self::ready(Arc::new(extent))
        } else {
            let one = Projection::admitting(probe(&extent));
            Self::live(Arc::new(extent), one, handles)
        }
    }
}

impl TileProducer for IterateExtentProducer {
    fn source(&self) -> SourceSubscription {
        // Snapshot the remaining positions after a release. External handles in
        // the extent continue to report progress after placement.
        let remaining = self
            .extent
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .clone();
        SourceSubscription::range(remaining)
    }

    impl_producer_base!();

    fn state_info(&self) -> ProducerStateInfo {
        ProducerStateInfo::holding(self.delivered.as_ref().map_or(0, |keys| {
            keys.keys
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .tile
                .cell_count()
        }))
    }

    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        if let Some(keys) = &self.delivered {
            let mut tile = keys
                .keys
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .tile
                .clone();
            tile.restrict_to(&projection_guard.projection_for(self), self.tiling());
            self.base.remove_locally_released(&mut tile);
            return tile;
        }
        let direct = self.extent.read().unwrap_or_else(PoisonError::into_inner);
        let projection = projection_guard.projection(&self.name());
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let extent = match (&*direct, &projection) {
            (
                Extent::UIntRange(remaining),
                Projection::Keys {
                    keys: Predicate::Intervals(admitted),
                    ..
                },
            ) => Extent::UIntRange(remaining.intersection(&predicate_intervals_to_u64(admitted))),
            (extent, _) => extent.clone(),
        };
        let keys = iterate_extent(&extent, &self.name());
        let domain_predicate = extent.complete_region();
        let mut tile = Tile::data_function(
            keys.clone(),
            Box::new(keys),
            domain_predicate,
            BitSet::new(),
        );
        tile.restrict_to(&projection, self.tiling());
        // A release reaches the base before it can take the extent lock and reclaim keys.
        self.base().remove_locally_released(&mut tile);
        tile
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        let name = self.name();
        let TileGuard::Function(FunctionGuard::Domain(pred)) = &obsolete_guard else {
            panic!("IterateExtent::release expected Domain guard, got {obsolete_guard:?}")
        };
        if let Some(keys) = &self.delivered {
            let mut keys = keys.keys.write().unwrap_or_else(PoisonError::into_inner);
            keys.released = keys.released.union(pred);
            keys.tile.remove_guarded(obsolete_guard.clone());
            keys.tile.compact();
        }
        let mut extent = self.extent.write().unwrap_or_else(PoisonError::into_inner);
        // A slice of a compound field is in that field's coordinates. Its source readers
        // can all retire when the entire field is released.
        if self.delivered.is_none()
            || matches!(*extent, Extent::DataSourceDomain(_))
            || pred.is_true()
        {
            release_extent(&mut extent, pred, &name);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::RecordPredicate;
    use crate::interpreter::{BaseType, Extent, Value, tuple_field};
    use intervalsets::ops::Contains;

    #[test]
    fn public_record_iteration_subscribes_the_graph_it_exposes() {
        let source = crate::interpreter::TestDataSource::new(
            "source",
            crate::ccl::Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        );
        let op = Arc::new(IterateExtent::new(Extent::Record(HashMap::from([
            ("a".into(), Extent::DataSourceDomain(source.runtime())),
            ("b".into(), Extent::uint_range(2)),
        ]))));
        fn operator_ids(op: &dyn TileOperator, ids: &mut Vec<NodeId>) {
            ids.push(op.operator_id().unwrap());
            op.visit_inputs(&mut |edge| operator_ids(edge.target, ids));
        }
        fn producer_ids(p: &dyn TileProducer, ids: &mut Vec<NodeId>) {
            ids.push(p.operator_id().unwrap());
            p.visit_input_producers(&mut |_, input| producer_ids(input, ids));
        }
        let mut planned = Vec::new();
        operator_ids(&*op, &mut planned);
        assert_eq!(op.kind(), "Uncurry");
        assert_eq!(planned.len(), 4);
        for _ in 0..2 {
            let p = op.clone().subscribe(
                op.tiling().universal_guard(),
                Box::new(|| {}),
                &mut SubscribeContext::new(),
            );
            let mut actual = Vec::new();
            producer_ids(&*p, &mut actual);
            assert_eq!(actual, planned);
        }
    }

    #[test]
    fn static_record_iteration_flattens_a_product_over_each_dimension() {
        let extent = Extent::Record(
            ["red", "green", "blue"]
                .map(|field| (field.into(), Extent::uint_range(2)))
                .into(),
        );
        let op = IterateExtent::over(extent);
        fn kinds(op: &dyn TileOperator, found: &mut Vec<&'static str>) {
            found.push(op.kind());
            op.visit_inputs(&mut |edge| kinds(edge.target, found));
        }
        let mut found = Vec::new();
        kinds(&*op, &mut found);
        assert_eq!(
            found,
            [
                "Uncurry",
                "Product",
                "Product",
                "IterateExtent",
                "IterateExtent",
                "IterateExtent"
            ]
        );
    }

    #[test]
    fn static_record_iteration_keeps_the_direct_key_order_and_identity() {
        let record = |fields: &[(&str, u64)]| {
            Extent::Record(
                fields
                    .iter()
                    .map(|(name, size)| ((*name).into(), Extent::uint_range(*size)))
                    .collect(),
            )
        };
        let nested = Extent::Record(HashMap::from([
            ("color".into(), record(&[("a", 2), ("b", 2)])),
            ("size".into(), Extent::uint_range(3)),
        ]));
        let wide = Extent::Record(
            (0..12)
                .map(|i| {
                    (
                        tuple_field(i),
                        Extent::uint_range(if matches!(i, 2 | 10) { 2 } else { 1 }),
                    )
                })
                .collect(),
        );
        for extent in [
            record(&[]),
            record(&[("name", 3)]),
            record(&[("z", 2), ("a", 3), ("q", 2)]),
            record(&[("a", 0), ("b", 2)]),
            record(&[("a", 3), ("b", 4), ("c", 0)]),
            nested,
            wide,
        ] {
            let keys = iterate_extent(&extent, "reference");
            let expected = Tile::data_function(
                keys.clone(),
                Box::new(keys),
                extent.complete_region(),
                BitSet::new(),
            );
            let expected_tiling =
                Tiling::data_function(extent.clone(), Tiling::cells(extent.as_values()));
            let op = IterateExtent::over(extent);
            assert_eq!(op.tiling(), &expected_tiling);
            let all = op.tiling().universal_guard();
            let producer = op.subscribe(all.clone(), Box::new(|| {}), &mut SubscribeContext::new());
            assert_eq!(producer.get(all), expected);
        }
    }

    #[test]
    fn static_record_iteration_skips_a_large_prefix_before_a_nested_empty_dimension() {
        let extent = Extent::Record(HashMap::from([
            ("a".into(), Extent::uint_range(10_000)),
            ("b".into(), Extent::uint_range(10_000)),
            (
                "c".into(),
                Extent::Record(HashMap::from([("x".into(), Extent::uint_range(0))])),
            ),
        ]));
        let op = IterateExtent::over(extent);
        assert_eq!(op.kind(), "Constant");
        let all = op.tiling().universal_guard();
        let producer = op.subscribe(all.clone(), Box::new(|| {}), &mut SubscribeContext::new());
        assert!(producer.get(all).row_paths_at(1).is_empty());
    }

    #[test]
    fn static_record_iteration_preserves_correlated_projections_and_partial_releases() {
        let extent = Extent::Record(
            ["a", "b", "c"]
                .map(|name| (name.into(), Extent::uint_range(2)))
                .into(),
        );
        let op = IterateExtent::over(extent.clone());
        let all = op.tiling().universal_guard();
        let same_ends = |value| {
            Predicate::record(HashMap::from([
                ("a".into(), Predicate::point(Value::index(value))),
                ("b".into(), Predicate::True),
                ("c".into(), Predicate::point(Value::index(value))),
            ]))
        };
        let diagonal = same_ends(0).union(&same_ends(1));
        let guard = TileGuard::Function(FunctionGuard::Domain(diagonal.clone()));
        let producer = op.subscribe(all.clone(), Box::new(|| {}), &mut SubscribeContext::new());
        let mut selected = producer.get(guard.clone());
        selected.compact();
        assert_eq!(selected.row_paths_at(1).len(), 4);
        assert!(
            selected
                .row_paths_at(1)
                .iter()
                .all(|p| diagonal.contains(&p[0]))
        );
        producer.release(guard);
        let mut kept = producer.get(all.clone());
        kept.compact();
        assert_eq!(kept.row_paths_at(1).len(), 4);
        assert!(
            kept.row_paths_at(1)
                .iter()
                .all(|p| !diagonal.contains(&p[0]))
        );
        producer.release(all.clone());
        assert!(producer.get(all).row_paths_at(1).is_empty());
    }

    #[rstest::rstest]
    fn dropping_a_reader_retires_it_while_another_worker_holds_the_source(
        #[values(false, true)] product: bool,
    ) {
        let source = crate::interpreter::TestDataSource::new(
            "retirement",
            crate::ccl::Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        );
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .release("other", Predicate::True);
        let domain = Extent::DataSourceDomain(source.runtime());
        let extent = if product {
            Extent::Record(HashMap::from([
                ("source".into(), domain),
                ("unit".into(), Extent::Base(BaseType::Unit)),
            ]))
        } else {
            domain
        };
        let op = IterateExtent::over(extent);
        assert_eq!(op.kind(), if product { "Uncurry" } else { "IterateExtent" });
        let reader = op.clone().subscribe(
            op.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        let held = source.write().unwrap_or_else(PoisonError::into_inner);
        assert_eq!(held.get_released_predicate(), Predicate::False);
        let (done_tx, done_rx) = std::sync::mpsc::channel();
        let worker = std::thread::spawn(move || {
            drop(reader);
            done_tx.send(()).unwrap();
        });
        let retired = done_rx.recv_timeout(std::time::Duration::from_secs(5));
        let agreement = held.get_released_predicate();
        drop(held);
        worker.join().unwrap();
        retired.expect("reader retirement must not wait for the source data lock");
        assert_eq!(agreement, Predicate::True);
    }

    /// A producer's release record is retired from a source reached through a
    /// `Union` arm, not only from one reached directly or through a `Record`.
    ///
    /// Subscribing registers the record through every compound arm
    /// ([`release_extent`]), so retiring has to reach the same set. A record
    /// left behind pins the source's agreement at wherever the dead producer
    /// stopped, and the source never drops that data again.
    #[test]
    fn retire_reaches_a_source_under_a_union_arm() {
        use crate::ccl::FieldKey;
        use crate::interpreter::{DataSourceDomainExtentImpl, test_source::TestDataSource};

        let src = TestDataSource::new(
            "s",
            crate::ccl::Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        );
        let as_domain: Arc<RwLock<dyn DataSourceDomainExtentImpl>> = src.runtime();
        let extent = Extent::Union(TagMap::from_arms(vec![(
            FieldKey::Name("only".into()),
            Extent::DataSourceDomain(as_domain),
        )]));

        src.write()
            .unwrap_or_else(PoisonError::into_inner)
            .release("p", Predicate::True);
        assert_eq!(
            src.read()
                .unwrap_or_else(PoisonError::into_inner)
                .get_released_predicate(),
            Predicate::True,
            "`p` holds a record for the retire to find"
        );

        extent.for_each_source(&mut |source| {
            drop(
                source
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .producer_retirement("p"),
            );
        });

        assert_eq!(
            src.read()
                .unwrap_or_else(PoisonError::into_inner)
                .get_released_predicate(),
            Predicate::False,
            "`p` is gone, so its record is gone: an empty agreement, not `p`'s last one"
        );
    }

    /// Helper: extract the `IntervalSet<u64>` from a `UIntRange` extent.
    fn uint_range_set(extent: &Extent) -> &IntervalSet<u64> {
        let Extent::UIntRange(s) = extent else {
            panic!("expected UIntRange, got {extent:?}");
        };
        s
    }

    /// `Predicate::True` releases everything — extent becomes empty.
    #[test]
    fn release_extent_predicate_true_clears_uint_range() {
        let mut extent = Extent::uint_range(5); // [0, 4]
        release_extent(&mut extent, &Predicate::True, "");
        assert!(
            uint_range_set(&extent).is_empty(),
            "True release should empty the extent"
        );
    }

    /// `Predicate::False` releases nothing — extent is unchanged.
    #[test]
    fn release_extent_predicate_false_is_noop() {
        let mut extent = Extent::uint_range(5); // [0, 4]
        release_extent(&mut extent, &Predicate::False, "");
        let s = uint_range_set(&extent);
        for i in 0..5u64 {
            assert!(s.contains(&i), "{i} should still be present");
        }
    }

    /// `Predicate::at_or_below(v)` releases [0, v] inclusive.
    #[test]
    fn release_extent_at_or_below_releases_prefix() {
        let mut extent = Extent::uint_range(10); // [0, 9]
        release_extent(&mut extent, &Predicate::at_or_below(Value::index(4)), "");
        let s = uint_range_set(&extent);
        for i in 0..=4u64 {
            assert!(!s.contains(&i), "{i} should be released");
        }
        for i in 5..10u64 {
            assert!(s.contains(&i), "{i} should remain");
        }
    }

    /// `Predicate::Intervals` with only bounded intervals subtracts each one.
    #[test]
    fn release_extent_bounded_intervals_predicate() {
        // Release {2, 3} ∪ {7} from [0, 9].
        let p = Predicate::from_column_value(&Tile::from_indices(vec![2, 3, 7]));
        let mut extent = Extent::uint_range(10);
        release_extent(&mut extent, &p, "");
        let s = uint_range_set(&extent);
        assert!(!s.contains(&2u64), "2 should be released");
        assert!(!s.contains(&3u64), "3 should be released");
        assert!(!s.contains(&7u64), "7 should be released");
        for i in [0, 1, 4, 5, 6, 8, 9u64] {
            assert!(s.contains(&i), "{i} should remain");
        }
    }

    /// `Predicate::Intervals` with a right-unbounded interval (e.g. [5, +∞))
    /// releases everything from 5 to the end of the extent.
    #[test]
    fn release_extent_right_unbounded_intervals_predicate() {
        // Everything not at or below 4: [5, +∞).
        let p = Predicate::True.minus(&Predicate::at_or_below(Value::index(4)));
        let mut extent = Extent::uint_range(10); // [0, 9]
        release_extent(&mut extent, &p, "");
        let s = uint_range_set(&extent);
        for i in 0..5u64 {
            assert!(s.contains(&i), "{i} should remain");
        }
        for i in 5..10u64 {
            assert!(!s.contains(&i), "{i} should be released");
        }
    }

    /// A prefix release unioned with a later point subtracts both from the `UIntRange`
    /// extent: `[0, 3] ∪ {7}`.
    #[test]
    fn release_extent_prefix_and_point_predicate() {
        let p = Predicate::at_or_below(Value::index(3))
            .union(&Predicate::from_column_value(&Tile::from_indices(vec![7])));

        let mut extent = Extent::uint_range(10); // [0, 9]
        release_extent(&mut extent, &p, "");

        // After releasing [0, 3] ∪ {7}, remaining should be {4, 5, 6, 8, 9}.
        let Extent::UIntRange(ref remaining) = extent else {
            panic!("expected UIntRange");
        };
        assert!(!remaining.contains(&0u64), "0 should be released");
        assert!(!remaining.contains(&3u64), "3 should be released");
        assert!(remaining.contains(&4u64), "4 should remain");
        assert!(!remaining.contains(&7u64), "7 should be released");
        assert!(remaining.contains(&9u64), "9 should remain");
    }

    #[test]
    fn iterate_extent_fragmented_uint_range() {
        // Simulate [0,5) with indices 1,2,3 already released → {[0,0],[4,4]}
        let mut extent = Extent::uint_range(5);
        // release [1,3]
        if let Extent::UIntRange(ref mut set) = extent {
            let to_remove = IntervalSet::from(Interval::closed(1u64, 3u64));
            *set = set.difference(&to_remove);
        }
        let tiling = Tiling::data_function(extent.clone(), Tiling::cells(extent.as_values()));
        let mut producer = IterateExtentProducer {
            base: ProducerBase::unowned(0, &tiling),
            _retirements: Vec::new(),
            extent: RwLock::new(extent),
            delivered: None,
        };
        let tile = producer.read_in_pipeline(producer.tiling().universal_guard());
        let Tile::DataFunction { domain, .. } = tile else {
            panic!()
        };
        assert_eq!(*domain, Tile::from_indices([0, 4]));
    }

    #[test]
    fn iterate_extent_predicate_with_record() {
        // A record is decided where every field is decided.
        let extent = Extent::Record(
            [
                (tuple_field(0), Extent::UInt),
                (tuple_field(1), Extent::Base(BaseType::Int)),
            ]
            .into_iter()
            .collect(),
        );

        let predicate = extent.complete_region();

        match predicate {
            Predicate::Record(RecordPredicate::Factorized(fields)) => {
                assert_eq!(fields.len(), 2, "Record should have 2 fields");
                assert_eq!(
                    fields.get(&tuple_field(0)),
                    Some(&Predicate::True),
                    "_0 field should be True"
                );
                assert_eq!(
                    fields.get(&tuple_field(1)),
                    Some(&Predicate::True),
                    "_1 field should be True"
                );
            }
            Predicate::True => {
                // Also accept True if all record fields are True
            }
            Predicate::Or(preds) => {
                // Or accept OR if it wasn't simplified
                assert!(!preds.is_empty(), "OR predicate should have terms");
                for pred in &preds {
                    match pred {
                        Predicate::Record(RecordPredicate::Factorized(fields)) => {
                            assert_eq!(fields.len(), 2, "Record predicate should have all fields");
                        }
                        _ => panic!("Expected Record predicates in OR, got {pred:?}"),
                    }
                }
            }
            other => panic!("Unexpected predicate for record extent with base types: {other:?}"),
        }
    }
}

/// The projection a chain head is pulled with: a pipeline cuts its source into morsels, and a
/// worker pulls its chain at one morsel at a time.
#[cfg(test)]
mod projection_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{indices_between, keys_between};
    use crate::interpreter::{DataSourceDomainExtentImpl, test_source::TestDataSource};

    fn head(extent: Extent) -> IterateExtentProducer {
        let tiling = Tiling::data_function(extent.clone(), Tiling::cells(extent.as_values()));
        IterateExtentProducer {
            base: ProducerBase::unowned(0, &tiling),
            _retirements: Vec::new(),
            extent: RwLock::new(extent),
            delivered: None,
        }
    }

    /// The positions a head tile holds, which it keys and values alike.
    fn positions(tile: &Tile) -> Vec<u64> {
        let Tile::DataFunction { domain, .. } = tile else {
            panic!("a collection of positions, got {tile:?}")
        };
        let mut keys = test_helpers::key_positions(domain);
        keys.sort_unstable();
        keys
    }

    fn completeness(tile: &Tile) -> Predicate {
        let Tile::DataFunction {
            domain_predicate, ..
        } = tile
        else {
            panic!("a collection, got {tile:?}")
        };
        domain_predicate.clone()
    }

    fn keys_of(morsel: TileGuard) -> Predicate {
        let TileGuard::Function(FunctionGuard::Domain(keys)) = morsel else {
            unreachable!("a morsel is a domain guard")
        };
        keys
    }

    /// A chain over `iterate([0, 10))` is pulled one morsel at a time. Each morsel holds its own
    /// positions and calls only them complete, and the morsels together are the whole range.
    #[test]
    fn a_range_head_answers_one_morsel_at_a_time() {
        let mut head = head(Extent::uint_range(10));
        let mut seen = Vec::new();
        for (first, last) in [(0, 3), (4, 7), (8, 9)] {
            let morsel = head.read_in_pipeline(indices_between(first, last));
            assert_eq!(positions(&morsel), (first..=last).collect::<Vec<_>>());
            assert_eq!(
                completeness(&morsel),
                keys_of(indices_between(first, last)),
                "a morsel is complete over its own interval"
            );
            seen.extend(positions(&morsel));
            // The next morsel is pulled after this one is released.
            head.release(indices_between(first, last));
        }
        assert_eq!(seen, (0..10).collect::<Vec<_>>());
    }

    /// The last morsel of a range is usually cut past its end: the head answers the positions it
    /// has, and the range is complete over the rest of the morsel because nothing lies there.
    #[test]
    fn a_morsel_past_the_end_holds_what_the_range_holds() {
        let mut head = head(Extent::uint_range(10));
        let morsel = head.read_in_pipeline(indices_between(8, 20));
        assert_eq!(positions(&morsel), [8, 9]);
        assert_eq!(completeness(&morsel), keys_of(indices_between(8, 20)));
    }

    #[test]
    fn a_released_morsel_is_not_answered_again() {
        let mut head = head(Extent::uint_range(10));
        head.read_in_pipeline(indices_between(0, 3));
        head.release(indices_between(0, 3));
        let rest = head.read_in_pipeline(head.tiling().universal_guard());
        assert_eq!(positions(&rest), (4..10).collect::<Vec<_>>());
    }

    /// A pull that falls between a release's update of the base and its `release_impl` answers
    /// none of the released positions.
    #[test]
    fn a_pull_inside_a_release_answers_none_of_its_positions() {
        let head = head(Extent::uint_range(10));
        *head
            .base()
            .release_record()
            .write()
            .unwrap_or_else(PoisonError::into_inner) = indices_between(0, 3);
        let answer = head.get(head.tiling().universal_guard());
        let Tile::DataFunction {
            domain, deleted, ..
        } = &answer
        else {
            panic!("a collection of positions, got {answer:?}")
        };
        let live: std::collections::BTreeSet<_> = (0..domain.len())
            .filter(|at| !deleted.contains(*at))
            .map(|at| domain.index_at(at).as_int().clone())
            .collect();
        assert_eq!(live, (4..10).map(Int::from).collect());
    }

    #[test]
    fn nothing_names_no_positions() {
        let mut head = head(Extent::uint_range(10));
        assert_eq!(
            head.read_in_pipeline(head.tiling().empty_guard()),
            head.tiling().empty_tile()
        );
    }

    #[test]
    fn only_a_live_range_registers_a_probe_and_its_handles() {
        assert!(
            SourceSubscription::range(Extent::uint_range(3))
                .external
                .is_none()
        );
        let source = TestDataSource::new(
            "s",
            crate::ccl::Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        );
        let handle: ExternalSource = source.runtime();
        let range = SourceSubscription::range(Extent::DataSourceDomain(handle.clone()));
        let external = range.external.unwrap();
        assert_eq!(external.handles.len(), 1);
        assert!(Arc::ptr_eq(&handle, &external.handles[0]));
        assert_eq!(
            external.probe,
            Projection::admitting(Predicate::point(Value::UInt(0)))
        );
    }

    /// The head of a program over a live source. A morsel is cut from what has arrived, and the
    /// head says nothing about positions that may still arrive in the morsel.
    #[test]
    fn a_live_source_head_is_complete_only_over_what_has_arrived() {
        let source = TestDataSource::new(
            "s",
            crate::ccl::Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        );
        let as_domain: Arc<RwLock<dyn DataSourceDomainExtentImpl>> = source.runtime();
        let mut head = head(Extent::DataSourceDomain(as_domain));
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .release(&head.name(), Predicate::False);
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .add_data(&[
                (Value::UInt(0), Value::int(10)),
                (Value::UInt(1), Value::int(20)),
                (Value::UInt(2), Value::int(30)),
                (Value::UInt(3), Value::int(40)),
                (Value::UInt(4), Value::int(50)),
            ]);
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .set_yield_predicate(Predicate::at_or_below(Value::UInt(4)));

        let inside = head.read_in_pipeline(keys_between(1, 2));
        assert_eq!(positions(&inside), [1, 2]);
        assert_eq!(completeness(&inside), keys_of(keys_between(1, 2)));
        head.release(keys_between(1, 2));

        // Positions 5 to 9 have not arrived, so the morsel is complete over 3 and 4 only.
        let straddling = head.read_in_pipeline(keys_between(3, 9));
        assert_eq!(positions(&straddling), [3, 4]);
        assert_eq!(completeness(&straddling), keys_of(keys_between(3, 4)));
    }

    /// A cross product's keys are records, which the projection cuts by field.
    #[test]
    fn a_cross_product_is_cut_by_the_fields_of_its_keys() {
        let extent = Extent::Record(
            [
                (SmolStr::new("a"), Extent::uint_range(3)),
                (SmolStr::new("b"), Extent::uint_range(2)),
            ]
            .into_iter()
            .collect(),
        );
        let mut head = head(extent);
        let first_a = Predicate::record(
            [
                (SmolStr::new("a"), Predicate::point(Value::index(0))),
                (SmolStr::new("b"), Predicate::True),
            ]
            .into_iter()
            .collect(),
        );
        let tile = head.read_in_pipeline(TileGuard::Function(FunctionGuard::Domain(first_a)));
        let Tile::DataFunction { domain, .. } = &tile else {
            panic!("a collection")
        };
        assert_eq!(domain.len(), 2, "(0, 0) and (0, 1)");
    }
}
