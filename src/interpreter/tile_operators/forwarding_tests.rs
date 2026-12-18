//! The region an operator's consumer receives for a region of keys that changed at one of its
//! inputs: the keys unchanged where the operator's row of the projection table pulls that input
//! at the projection, the keys under the arm's tag for an arm of a tagged union, and `Everything`
//! where it re-keys or reads the input whole.
//! See `src/interpreter/design-operators.md`, "The notification contract".

use smol_str::SmolStr;
use std::sync::PoisonError;

use super::test_helpers::{InputConsumer, NotifyingOp, RegionLog, keys_between, notify_input};
use super::*;
use crate::interpreter::{
    BaseType, CurryLevel, Extent, Predicate, Projection, SubscribeContext, Tiling,
};

/// An operator and the consumers it installed on its inputs, which a test notifies through.
type Built = (Arc<dyn TileOperator>, Vec<InputConsumer>);

/// A stream of integers keyed by position.
fn ints() -> Tiling {
    Tiling::data_function(
        Extent::uint_range(8),
        Tiling::cells(Extent::Base(BaseType::Int)),
    )
}

/// An operator that keeps the consumer it is subscribed with, for the test to notify through.
fn feed(tiling: Tiling) -> (Arc<dyn TileOperator>, InputConsumer) {
    let (op, consumer) = NotifyingOp::new(tiling.empty_tile(), tiling);
    (Arc::new(op), consumer)
}

fn region() -> Projection {
    Projection::of(&keys_between(2, 4)).expect("keys")
}

fn another_region() -> Projection {
    Projection::of(&keys_between(6, 7)).expect("keys")
}

/// What a recording consumer of the operator `build` makes receives when `region` is notified at
/// its input `notified` before any other input delivers.
fn received(build: &dyn Fn() -> Built, notified: usize, region: &Projection) -> Vec<Projection> {
    let (operator, inputs) = build();
    let (log, regions) = RegionLog::new();
    let guard = operator.tiling().universal_guard();
    let _producer = operator
        .clone()
        .subscribe(guard, Box::new(log), &mut SubscribeContext::new());
    notify_input(&inputs[notified], region);
    let seen = regions.write().unwrap_or_else(PoisonError::into_inner);
    seen.clone()
}

/// The operator forwards a region of input `notified` unchanged.
fn assert_keeps(build: &dyn Fn() -> Built, notified: usize) {
    assert_eq!(received(build, notified, &region()), [region()]);
}

/// The operator carries nothing from one notification to the next: `Everything` stays
/// `Everything`, and a different region is delivered as itself.
fn assert_keeps_without_state(build: &dyn Fn() -> Built, notified: usize) {
    assert_eq!(
        received(build, notified, &Projection::Everything),
        [Projection::Everything]
    );
    assert_eq!(
        received(build, notified, &another_region()),
        [another_region()]
    );
}

fn record_wrap() -> Built {
    let (input, consumer) = feed(ints());
    let op = RecordWrap::new_at(SmolStr::new("a"), input, CurryLevel::new(1));
    (Arc::new(op), vec![consumer])
}

#[test]
fn record_wrap_forwards_its_inputs_region() {
    assert_keeps(&record_wrap, 0);
}

#[test]
fn record_wrap_carries_no_region_between_notifications() {
    assert_keeps_without_state(&record_wrap, 0);
}

fn map_domain() -> Built {
    let (input, consumer) = feed(ints());
    (Arc::new(MapDomain::new(input)), vec![consumer])
}

#[test]
fn map_domain_forwards_its_inputs_region() {
    assert_keeps(&map_domain, 0);
}

#[test]
fn map_domain_carries_no_region_between_notifications() {
    assert_keeps_without_state(&map_domain, 0);
}

fn bools() -> Tiling {
    Tiling::data_function(
        Extent::uint_range(8),
        Tiling::cells(Extent::Base(BaseType::Bool)),
    )
}

fn restrict() -> Built {
    let (predicate, consumer) = feed(bools());
    (Arc::new(Restrict::new(predicate)), vec![consumer])
}

#[test]
fn restrict_forwards_its_predicates_region() {
    assert_keeps(&restrict, 0);
}

#[test]
fn restrict_carries_no_region_between_notifications() {
    assert_keeps_without_state(&restrict, 0);
}

fn map_result_with_source() -> Built {
    use crate::interpreter::TestDataSource;

    let source = TestDataSource::new(
        "source1",
        crate::ccl::Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    let domain = IterateExtent::new(Extent::DataSourceDomain(source.runtime()));
    let (input, consumer) = feed(domain.tiling().clone());
    let op = MapResultWithSource::new(source.runtime(), input);
    (Arc::new(op), vec![consumer])
}

#[test]
fn map_result_with_source_forwards_its_inputs_region() {
    assert_keeps(&map_result_with_source, 0);
}

#[test]
fn map_result_with_source_carries_no_region_between_notifications() {
    assert_keeps_without_state(&map_result_with_source, 0);
}

fn nested() -> Tiling {
    Tiling::data_function(Extent::uint_range(8), ints())
}

fn map_aggregate() -> Built {
    let (input, consumer) = feed(nested());
    let op = MapAggregate::new(input, crate::ccl::AggregateKind::Sum);
    (Arc::new(op), vec![consumer])
}

#[test]
fn map_aggregate_forwards_its_inputs_outermost_region() {
    assert_keeps(&map_aggregate, 0);
}

#[test]
fn map_aggregate_carries_no_region_between_notifications() {
    assert_keeps_without_state(&map_aggregate, 0);
}

/// The extract reads the groups a `MapAggregate` folds, so the region passes both.
fn map_extract_aggregate() -> Built {
    let (input, consumer) = feed(nested());
    let fold = MapAggregate::new(input, crate::ccl::AggregateKind::Sum);
    let op = MapExtractAggregate::new(Arc::new(fold), crate::ccl::AggregateKind::Sum);
    (Arc::new(op), vec![consumer])
}

#[test]
fn map_extract_aggregate_forwards_its_inputs_outermost_region() {
    assert_keeps(&map_extract_aggregate, 0);
}

#[test]
fn map_extract_aggregate_carries_no_region_between_notifications() {
    assert_keeps_without_state(&map_extract_aggregate, 0);
}

fn memo() -> Built {
    let (input, consumer) = feed(ints());
    (Arc::new(Memo::new(input)), vec![consumer])
}

#[test]
fn a_memo_forwards_its_inputs_region() {
    assert_keeps(&memo, 0);
}

#[test]
fn a_memo_carries_no_region_between_notifications() {
    assert_keeps_without_state(&memo, 0);
}

/// A region that changes at the bottom of `feed → MapDomain → RecordWrap → Memo` reaches the
/// chain's consumer as it was named: each operator on the way keeps keys.
#[test]
fn a_region_crosses_a_chain_of_operators_that_keep_keys() {
    let chain = || {
        let (input, consumer) = feed(ints());
        let domain = MapDomain::new(input);
        let wrapped = RecordWrap::new_at(SmolStr::new("a"), Arc::new(domain), CurryLevel::new(1));
        (
            Arc::new(Memo::new(Arc::new(wrapped))) as Arc<dyn TileOperator>,
            vec![consumer],
        )
    };
    assert_keeps(&chain, 0);
}

fn zip() -> Built {
    let (a, first) = feed(ints());
    let (b, second) = feed(ints());
    let op = Zip::new_at(
        vec![SmolStr::new("_0"), SmolStr::new("_1")],
        vec![a, b],
        CurryLevel::new(1),
    );
    (Arc::new(op), vec![first, second])
}

#[test]
fn either_zip_arm_can_announce_rows_first() {
    for arm in [0, 1] {
        assert_keeps(&zip, arm);
        assert_keeps_without_state(&zip, arm);
    }
}

fn product() -> Built {
    let (outer, first) = feed(ints());
    let (inner, second) = feed(nested());
    let op = Product::per_row_at(outer, inner, CurryLevel::new(1));
    (Arc::new(op), vec![first, second])
}

#[test]
fn product_rows_wake_before_the_inner_side_delivers() {
    for sent in [region(), another_region(), Projection::Everything] {
        assert_eq!(received(&product, 0, &sent), [sent]);
    }
}

#[test]
fn product_inner_keys_wake_only_under_delivered_rows() {
    let (operator, inputs) = product();
    let (log, seen) = RegionLog::new();
    let guard = operator.tiling().universal_guard();
    let _reader = operator.subscribe(guard, Box::new(log), &mut SubscribeContext::new());

    let rows = region();
    let inside = Projection::of_path(&[Value::UInt(2), Value::UInt(1)]);
    let outside = Projection::of_path(&[Value::UInt(6), Value::UInt(1)]);
    notify_input(&inputs[1], &inside);
    assert!(seen.read().unwrap().is_empty());

    notify_input(&inputs[0], &rows);
    assert_eq!(std::mem::take(&mut *seen.write().unwrap()), [rows]);

    notify_input(&inputs[1], &outside);
    assert!(seen.read().unwrap().is_empty());
    notify_input(&inputs[1], &inside);
    assert_eq!(*seen.read().unwrap(), [inside]);
}

fn int() -> Extent {
    Extent::Base(BaseType::Int)
}

/// The operator sends `Everything` for any region of input `notified`.
fn assert_widens(build: &dyn Fn() -> Built, notified: usize) {
    for sent in [region(), another_region(), Projection::Everything] {
        assert_eq!(
            received(build, notified, &sent),
            [Projection::Everything],
            "{sent:?}"
        );
    }
}

fn union(flat: bool) -> Built {
    let (a, first) = feed(ints());
    let (b, second) = feed(ints());
    let arms = vec![a, b];
    let op: Arc<dyn TileOperator> = match flat {
        true => Arc::new(UnionOperator::new_flat(arms, int())),
        false => Arc::new(UnionOperator::new(arms, int())),
    };
    (op, vec![first, second])
}

#[test]
fn a_flat_union_forwards_the_region_of_each_arm() {
    for arm in [0, 1] {
        assert_keeps(&|| union(true), arm);
    }
    assert_keeps_without_state(&|| union(true), 1);
}

/// `keys` of a tagged union's arm `arm`, as the union's own keys.
fn under_arm(arm: usize, keys: Predicate) -> Projection {
    Projection::admitting(Predicate::tagged(
        crate::ccl::TagMap::from_arms(vec![(crate::ccl::FieldKey::Index(arm), keys)]),
        false,
    ))
}

/// The keys of a region of the test streams.
fn keys_of(region: &Projection) -> Predicate {
    match region {
        Projection::Everything => Predicate::True,
        Projection::Keys { keys, .. } => keys.clone(),
        other => panic!("a region of keys: {other:?}"),
    }
}

/// A tagged union keys an arm's rows by the arm's keys under its tag, so an arm's region reaches
/// the union's consumer under that tag, and `Everything` as every key under it.
#[test]
fn a_tagged_union_forwards_the_region_of_each_arm_under_its_tag() {
    for arm in [0, 1] {
        assert_eq!(
            received(&|| union(false), arm, &region()),
            [under_arm(arm, keys_of(&region()))]
        );
        assert_eq!(
            received(&|| union(false), arm, &Projection::Everything),
            [under_arm(arm, Predicate::True)]
        );
    }
}

/// A tagged union's arms notify one region of their own keys between pulls, which names different
/// keys of the union under each arm's tag, so the union's gate passes both.
#[test]
fn a_tagged_union_passes_the_regions_of_two_arms_between_pulls() {
    let (operator, inputs) = union(false);
    let (log, regions) = RegionLog::new();
    let guard = operator.tiling().universal_guard();
    let _producer = operator
        .clone()
        .subscribe(guard, Box::new(log), &mut SubscribeContext::new());
    regions
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .clear();
    notify_input(&inputs[0], &region());
    notify_input(&inputs[1], &region());
    assert_eq!(
        *regions.write().unwrap_or_else(PoisonError::into_inner),
        [
            under_arm(0, keys_of(&region())),
            under_arm(1, keys_of(&region()))
        ]
    );
}

/// A bounded region stays bounded through a fan-out slot under the arm of a tagged union: the
/// union restates it under the arm's tag and narrows nothing to `Everything`.
#[test]
fn a_region_crosses_a_fan_out_slot_and_a_tagged_union() {
    let (input, consumer) = feed(ints());
    let fan = FanOut::new(input);
    let (other, _) = feed(ints());
    let union = Arc::new(UnionOperator::new(vec![other, fan.slot()], int()));
    let (log, regions) = RegionLog::new();
    let guard = union.tiling().universal_guard();
    let _producer = union
        .clone()
        .subscribe(guard, Box::new(log), &mut SubscribeContext::new());
    regions
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .clear();
    notify_input(&consumer, &region());
    assert_eq!(
        *regions.write().unwrap_or_else(PoisonError::into_inner),
        [under_arm(1, keys_of(&region()))]
    );
}

fn option_of_int() -> Extent {
    use crate::ccl::{FieldKey, TagMap, V_NONE, V_SOME};

    Extent::Union(TagMap::from_arms(vec![
        (FieldKey::Name(V_NONE), Extent::Base(BaseType::Unit)),
        (FieldKey::Name(V_SOME), int()),
    ]))
}

fn lookup(keys: Tiling) -> Built {
    let (collection, table) = feed(ints());
    let (keys, stream) = feed(keys);
    let op = CheckedLookup::split(collection, keys, &option_of_int()).expect("a shared collection");
    (Arc::new(op), vec![table, stream])
}

fn lookup_of_a_stream() -> Built {
    lookup(ints())
}

#[test]
fn a_lookup_forwards_the_region_of_a_stream_of_keys() {
    assert_keeps(&lookup_of_a_stream, 1);
}

#[test]
fn a_lookup_of_a_stream_carries_no_region_between_notifications() {
    assert_keeps_without_state(&lookup_of_a_stream, 1);
}

/// One key has no keys to project.
#[test]
fn a_lookup_of_one_key_sends_everything_for_any_region() {
    let one_key = || lookup(Tiling::cells(Extent::UInt));
    assert_widens(&one_key, 1);
}

/// The pairs are one stream, and each answer sits at its row's position.
fn paired_lookup() -> Built {
    let pairs = Tiling::data_function(
        Extent::uint_range(8),
        Tiling::Record(
            [
                (
                    crate::interpreter::tuple_field(0),
                    Tiling::cells(Extent::Function {
                        domain: Box::new(Extent::UInt),
                        codomain: Box::new(int()),
                    }),
                ),
                (
                    crate::interpreter::tuple_field(1),
                    Tiling::cells(Extent::UInt),
                ),
            ]
            .into_iter()
            .collect(),
        ),
    );
    let (input, consumer) = feed(pairs);
    let op = CheckedLookup::paired(input, &option_of_int()).expect("a stream of pairs");
    (Arc::new(op), vec![consumer])
}

#[test]
fn a_paired_lookup_forwards_the_region_of_its_rows() {
    assert_keeps(&paired_lookup, 0);
}

#[test]
fn a_paired_lookup_carries_no_region_between_notifications() {
    assert_keeps_without_state(&paired_lookup, 0);
}

fn filter(predicate: Tiling) -> Built {
    let (input, data) = feed(ints());
    let (predicate, mask) = feed(predicate);
    let op = Filter::new_at(input, predicate, CurryLevel::OUTERMOST);
    (Arc::new(op), vec![data, mask])
}

#[test]
fn filter_forwards_the_region_of_each_collection_side() {
    for side in [0, 1] {
        assert_keeps(&|| filter(bools()), side);
    }
    assert_keeps_without_state(&|| filter(bools()), 1);
}

/// A predicate that is one function value is read whole.
#[test]
fn filter_sends_everything_for_a_function_valued_predicate() {
    let function = || {
        filter(Tiling::cells(Extent::Function {
            domain: Box::new(int()),
            codomain: Box::new(Extent::Base(BaseType::Bool)),
        }))
    };
    assert_widens(&function, 1);
    assert_keeps(&function, 0);
}

fn map_result_to_const(level: CurryLevel) -> Built {
    let (input, data) = feed(match level == CurryLevel::OUTERMOST {
        true => ints(),
        false => nested(),
    });
    let (constant, constant_consumer) = feed(Tiling::cells(int()));
    let op = MapResultToConst::new_at(input, constant, MapResultToConstMode::Replace, level);
    (Arc::new(op), vec![data, constant_consumer])
}

fn beneath_a_level() -> Built {
    map_result_to_const(CurryLevel::new(1))
}

#[test]
fn map_result_to_const_forwards_its_inputs_region_beneath_a_level() {
    assert_keeps(&beneath_a_level, 0);
    assert_keeps_without_state(&beneath_a_level, 0);
}

/// Every row reads all of the constant, so a change to it is a change at every key.
#[test]
fn map_result_to_const_sends_everything_for_its_constant() {
    assert_widens(&beneath_a_level, 1);
}

/// Applied at the outermost level the constant replaces the whole input, so the input's keys are
/// not the output's.
#[test]
fn map_result_to_const_at_the_outermost_level_sends_everything_for_its_inputs_region() {
    assert_widens(&|| map_result_to_const(CurryLevel::OUTERMOST), 0);
}

fn select_field(input: Tiling) -> Built {
    let (input, consumer) = feed(input);
    (Arc::new(SelectField::new(input, "a")), vec![consumer])
}

fn a_stream_of_records() -> Built {
    select_field(Tiling::data_function(
        Extent::uint_range(8),
        Tiling::Record(
            [(SmolStr::new("a"), Tiling::cells(int()))]
                .into_iter()
                .collect(),
        ),
    ))
}

#[test]
fn select_field_forwards_the_region_of_a_stream_of_records() {
    assert_keeps(&a_stream_of_records, 0);
    assert_keeps_without_state(&a_stream_of_records, 0);
}

fn a_product_of_collections() -> Built {
    select_field(Tiling::Record(
        [(SmolStr::new("a"), ints()), (SmolStr::new("b"), ints())]
            .into_iter()
            .collect(),
    ))
}

/// A region of the selected field of a record of values is the field's own region, and a region
/// of another field names none of it.
#[test]
fn select_field_over_a_product_of_collections_forwards_the_part_of_its_field() {
    assert_eq!(
        received(
            &a_product_of_collections,
            0,
            &Projection::of_field("a", region())
        ),
        [region()]
    );
    assert_eq!(
        received(
            &a_product_of_collections,
            0,
            &Projection::of_field("b", region())
        ),
        []
    );
    assert_eq!(
        received(&a_product_of_collections, 0, &Projection::Everything),
        [Projection::Everything]
    );
}

fn variant_wrap(input: Tiling, level: CurryLevel) -> Built {
    let (input, consumer) = feed(input);
    let wrap = VariantWrap::new_at(
        input,
        crate::ccl::FieldKey::Index(0),
        crate::ccl::TagMap::from_arms(vec![(crate::ccl::FieldKey::Index(0), int())]),
        level,
    );
    (Arc::new(wrap), vec![consumer])
}

fn wrapped_stream() -> Built {
    variant_wrap(ints(), CurryLevel::new(1))
}

#[test]
fn variant_wrap_forwards_the_region_of_a_stream() {
    assert_keeps(&wrapped_stream, 0);
    assert_keeps_without_state(&wrapped_stream, 0);
}

/// At the outermost level the payload becomes one union value, which has no keys.
#[test]
fn variant_wrap_at_the_outermost_level_sends_everything() {
    assert_widens(
        &|| variant_wrap(Tiling::cells(int()), CurryLevel::OUTERMOST),
        0,
    );
}

fn union_extent() -> Extent {
    Extent::Union(crate::ccl::TagMap::from_arms(vec![(
        crate::ccl::FieldKey::Index(0),
        int(),
    )]))
}

fn union_stream() -> Tiling {
    Tiling::data_function(Extent::uint_range(8), Tiling::cells(union_extent()))
}

fn variant_project(input: Tiling) -> Built {
    let (input, consumer) = feed(input);
    let op = VariantProject::new(input, crate::ccl::FieldKey::Index(0), int());
    (Arc::new(op), vec![consumer])
}

#[test]
fn variant_project_forwards_the_region_of_a_stream() {
    assert_keeps(&|| variant_project(union_stream()), 0);
    assert_keeps_without_state(&|| variant_project(union_stream()), 0);
}

/// A bare union has no keys of its own.
#[test]
fn variant_project_over_a_bare_union_sends_everything() {
    assert_widens(&|| variant_project(Tiling::cells(union_extent())), 0);
}

fn variant_is(input: Tiling) -> Built {
    let (input, consumer) = feed(input);
    let op = VariantIs::new(input, crate::ccl::FieldKey::Index(0));
    (Arc::new(op), vec![consumer])
}

#[test]
fn variant_is_forwards_the_region_of_a_stream() {
    assert_keeps(&|| variant_is(union_stream()), 0);
    assert_keeps_without_state(&|| variant_is(union_stream()), 0);
}

/// A bare union has no keys of its own.
#[test]
fn variant_is_over_a_bare_union_sends_everything() {
    assert_widens(&|| variant_is(Tiling::cells(union_extent())), 0);
}

fn converse(level: CurryLevel) -> Built {
    let (input, consumer) = feed(match level == CurryLevel::OUTERMOST {
        true => ints(),
        false => nested(),
    });
    (Arc::new(Converse::new_at(input, level)), vec![consumer])
}

#[test]
fn converse_beneath_a_standing_level_forwards_the_region() {
    let beneath = || converse(CurryLevel::new(1));
    assert_keeps(&beneath, 0);
    assert_keeps_without_state(&beneath, 0);
}

/// Inverting the outermost collection makes its values the keys and puts the input's keys one
/// level in, beneath every value, where a region of them is restated.
#[test]
fn converse_at_the_outermost_level_restates_the_keys_one_level_in() {
    let build = || converse(CurryLevel::OUTERMOST);
    for sent in [region(), another_region()] {
        let Projection::Keys { keys, .. } = &sent else {
            unreachable!("a region of keys")
        };
        assert_eq!(
            received(&build, 0, &sent),
            [Projection::keys_at(CurryLevel::new(1), keys.clone())],
            "{sent:?}"
        );
    }
    assert_eq!(
        received(&build, 0, &Projection::Everything),
        [Projection::Everything]
    );
}

/// An inverse under the arm of a tagged union restates its input's keys one level in, beneath
/// every value; the union keeps that path, beneath every key of the arm's tag.
#[test]
fn an_inverse_under_a_tagged_union_reaches_the_union_beneath_the_arms_keys() {
    let build = || {
        let (a, first) = feed(ints());
        let (b, second) = feed(ints());
        let arms: Vec<Arc<dyn TileOperator>> = vec![
            Arc::new(Converse::new_at(a, CurryLevel::OUTERMOST)),
            Arc::new(Converse::new_at(b, CurryLevel::OUTERMOST)),
        ];
        let codomain = match arms[0].tiling() {
            Tiling::DataFunction { codomain, .. } => codomain.extent(),
            other => panic!("an inverse is a collection: {other}"),
        };
        let op: Arc<dyn TileOperator> = Arc::new(UnionOperator::new(arms, codomain));
        (op, vec![first, second])
    };
    for arm in [0, 1] {
        let every_key_of_the_arm = keys_of(&under_arm(arm, Predicate::True));
        assert_eq!(
            received(&build, arm, &region()),
            [Projection::keys_at(
                CurryLevel::new(1),
                Predicate::qualified(every_key_of_the_arm, keys_of(&region()))
            )]
        );
    }
}

fn uncurry(level: CurryLevel) -> Built {
    let (input, consumer) = feed(match level == CurryLevel::OUTERMOST {
        true => nested(),
        false => Tiling::data_function(Extent::uint_range(8), nested()),
    });
    (Arc::new(Uncurry::new_at(input, level)), vec![consumer])
}

#[test]
fn uncurry_beneath_a_standing_level_forwards_the_region() {
    let beneath = || uncurry(CurryLevel::new(1));
    assert_keeps(&beneath, 0);
    assert_keeps_without_state(&beneath, 0);
}

/// Pairing the whole tile names a region of outer keys as the pairs whose first field they are.
#[test]
fn uncurry_at_the_outermost_level_restates_outer_keys_as_the_pairs_they_head() {
    let Projection::Keys { keys: outer, .. } = region() else {
        unreachable!("the region names keys")
    };
    let pairs = Projection::admitting(Predicate::record(HashMap::from([
        (crate::interpreter::tuple_field(0), outer),
        (crate::interpreter::tuple_field(1), Predicate::True),
    ])));
    let outermost = || uncurry(CurryLevel::OUTERMOST);
    assert_eq!(received(&outermost, 0, &region()), [pairs]);
    assert_eq!(
        received(&outermost, 0, &Projection::Everything),
        [Projection::Everything]
    );
}

/// A collection keyed by `()` at `level` whose values are [`ints`], beneath `level` standing
/// levels of positions.
fn drop_unit_level(level: CurryLevel) -> Built {
    let units = Tiling::data_function(Extent::Base(BaseType::Unit), ints());
    let (input, consumer) = feed(match level == CurryLevel::OUTERMOST {
        true => units,
        false => Tiling::data_function(Extent::uint_range(8), units),
    });
    (
        Arc::new(DropUnitLevel::new_at(input, level)),
        vec![consumer],
    )
}

#[test]
fn drop_unit_level_beneath_a_standing_level_forwards_the_region() {
    let beneath = || drop_unit_level(CurryLevel::new(1));
    assert_keeps(&beneath, 0);
    assert_keeps_without_state(&beneath, 0);
}

/// The keys beneath the `()` level are the output's keys at that level.
#[test]
fn drop_unit_level_restates_the_keys_beneath_the_unit_at_its_level() {
    let outermost = || drop_unit_level(CurryLevel::OUTERMOST);
    let beneath = Projection::keys_at(
        CurryLevel::new(1),
        Predicate::qualified(Predicate::True, keys_of(&region())),
    );
    assert_eq!(received(&outermost, 0, &beneath), [region()]);
    assert_eq!(
        received(&outermost, 0, &Projection::Everything),
        [Projection::Everything]
    );
}

fn aggregate() -> Built {
    let (input, consumer) = feed(ints());
    let op = Aggregate::new(input, crate::ccl::AggregateKind::Sum);
    (Arc::new(op), vec![consumer])
}

/// The accumulator has no keys.
#[test]
fn an_aggregate_sends_everything_for_a_region_of_its_input() {
    assert_widens(&aggregate, 0);
}

#[test]
fn an_aggregate_sends_everything_for_a_later_region() {
    assert_eq!(
        received(&aggregate, 0, &another_region()),
        [Projection::Everything]
    );
}

fn extract_aggregate() -> Built {
    let (input, consumer) = feed(ints());
    let op = ExtractAggregate::new(input, crate::ccl::AggregateKind::Sum, true);
    (Arc::new(op), vec![consumer])
}

/// The accumulator has no keys.
#[test]
fn an_extract_aggregate_sends_everything_for_a_region_of_its_input() {
    assert_widens(&extract_aggregate, 0);
}

#[test]
fn an_extract_aggregate_sends_everything_for_a_later_region() {
    assert_eq!(
        received(&extract_aggregate, 0, &another_region()),
        [Projection::Everything]
    );
}

fn extract_final() -> Built {
    let (source, keys) = feed(ints());
    let (default, fallback) = feed(Tiling::cells(int()));
    let op = ExtractFinal::new(source, default);
    (Arc::new(op), vec![keys, fallback])
}

/// The final value is the last position's, which a region of keys does not name.
#[test]
fn extract_final_sends_everything_for_a_region_of_its_source() {
    assert_widens(&extract_final, 0);
}

#[test]
fn extract_final_sends_everything_for_a_later_region() {
    assert_eq!(
        received(&extract_final, 0, &another_region()),
        [Projection::Everything]
    );
}

fn two_keys() -> Extent {
    Extent::Record(
        [
            (crate::interpreter::tuple_field(0), Extent::uint_range(8)),
            (crate::interpreter::tuple_field(1), Extent::uint_range(8)),
        ]
        .into_iter()
        .collect(),
    )
}

fn permute_record_domain() -> Built {
    let (input, consumer) = feed(Tiling::data_function(two_keys(), Tiling::cells(int())));
    let op = PermuteRecordDomain::new(input, vec![1, 0]);
    (Arc::new(op), vec![consumer])
}

/// Tuple keys named field by field: field `i` admits the key `fields[i]`.
fn tuple_keys(fields: &[Predicate]) -> Predicate {
    Predicate::record(
        fields
            .iter()
            .enumerate()
            .map(|(at, field)| (crate::interpreter::tuple_field(at), field.clone()))
            .collect(),
    )
}

fn position(key: u64) -> Predicate {
    Predicate::point(Value::UInt(key))
}

/// The keys are the input's with their fields renamed, so a region of the input's keys is the
/// same keys renamed: `(1, 2)` is `(2, 1)` with the fields swapped.
#[test]
fn permute_record_domain_renames_the_fields_of_a_region_of_its_input() {
    let sent = Projection::admitting(tuple_keys(&[position(1), position(2)]));
    assert_eq!(
        received(&permute_record_domain, 0, &sent),
        [Projection::admitting(tuple_keys(&[
            position(2),
            position(1)
        ]))]
    );
}

fn flatten_tuple_domain() -> Built {
    let outer = Extent::Record(
        [(crate::interpreter::tuple_field(0), two_keys())]
            .into_iter()
            .collect(),
    );
    let (input, consumer) = feed(Tiling::data_function(outer, Tiling::cells(int())));
    let op = FlattenTupleDomain::new(input, vec![0]);
    (Arc::new(op), vec![consumer])
}

/// The keys are the input's with the flattened field's fields spliced in, so a region of the
/// input's keys is the same keys spliced: `((1, 2))` is `(1, 2)`. A union inside the flattened
/// field splices each arm.
#[test]
fn flatten_tuple_domain_splices_the_fields_of_a_region_of_its_input() {
    let pair = |a, b| tuple_keys(&[position(a), position(b)]);
    assert_eq!(
        received(
            &flatten_tuple_domain,
            0,
            &Projection::admitting(tuple_keys(&[pair(1, 2)]))
        ),
        [Projection::admitting(pair(1, 2))]
    );
    let either = pair(1, 2).union(&pair(3, 4));
    assert_eq!(
        received(
            &flatten_tuple_domain,
            0,
            &Projection::admitting(tuple_keys(&[either]))
        ),
        [Projection::admitting(pair(1, 2).union(&pair(3, 4)))]
    );
}

fn make_record() -> Built {
    let (a, first) = feed(ints());
    let (b, second) = feed(ints());
    let op = MakeRecord::new(vec![a, b]);
    (Arc::new(op), vec![first, second])
}

/// A record of values has no keys of its own, so a region of a field names that field of it.
#[test]
fn make_record_names_a_region_of_a_field_as_that_part_of_the_record() {
    for (field, name) in [(0, "_0"), (1, "_1")] {
        for sent in [region(), another_region(), Projection::Everything] {
            assert_eq!(
                received(&make_record, field, &sent),
                [Projection::of_field(name, sent.clone())],
                "{sent:?}"
            );
        }
    }
}

/// Every key is answered against all of the collection.
#[test]
fn a_lookup_sends_everything_for_its_collection() {
    assert_widens(&lookup_of_a_stream, 0);
}

#[test]
fn a_lookup_sends_everything_for_a_later_region_at_its_collection() {
    assert_eq!(
        received(&lookup_of_a_stream, 0, &another_region()),
        [Projection::Everything]
    );
}

/// A fan-out over a feed with a recording consumer on each of its two slots, as the bindings
/// `logs`, `producers` and `consumer`: the consumers' logs, the slots' producers, and the consumer
/// the feed notifies through.
macro_rules! fan_out_with_two_slots {
    ($logs:ident, $producers:ident, $consumer:ident) => {
        let ($logs, $producers, $consumer) = {
            let (input, consumer) = feed(ints());
            let fan = FanOut::new(input);
            let mut cx = SubscribeContext::new();
            let mut logs = Vec::new();
            let mut producers = Vec::new();
            for _ in 0..2 {
                let (log, regions) = RegionLog::new();
                let slot = fan.slot();
                let guard = slot.tiling().universal_guard();
                producers.push(slot.clone().subscribe(guard, Box::new(log), &mut cx));
                logs.push(regions);
            }
            for regions in &logs {
                regions
                    .write()
                    .unwrap_or_else(PoisonError::into_inner)
                    .clear();
            }
            (logs, producers, consumer)
        };
    };
}

#[test]
fn a_fan_out_forwards_a_region_to_every_live_slot_unchanged() {
    fan_out_with_two_slots!(logs, _producers, consumer);
    notify_input(&consumer, &region());
    for regions in &logs {
        assert_eq!(
            *regions.write().unwrap_or_else(PoisonError::into_inner),
            [region()]
        );
    }
}

/// Between pulls a fan-out passes a notification only for keys it has not passed since the last
/// pull; a pull reopens it, and the same region passes again.
#[test]
fn a_fan_out_passes_each_notification_to_its_readers() {
    fan_out_with_two_slots!(logs, producers, consumer);
    notify_input(&consumer, &region());
    notify_input(&consumer, &region());
    notify_input(&consumer, &another_region());
    assert_eq!(
        *logs[0].write().unwrap_or_else(PoisonError::into_inner),
        [region(), region(), another_region()]
    );
    let guard = producers[0].tiling().universal_guard();
    producers[0].get(guard);
    notify_input(&consumer, &region());
    assert_eq!(
        *logs[0].write().unwrap_or_else(PoisonError::into_inner),
        [region(), region(), another_region(), region()]
    );
}

#[test]
fn a_zip_and_a_flat_union_wake_on_either_arm() {
    for (operator, inputs) in [zip(), union(true)] {
        let (log, regions) = RegionLog::new();
        let guard = operator.tiling().universal_guard();
        let _producer = operator.subscribe(guard, Box::new(log), &mut SubscribeContext::new());
        notify_input(&inputs[0], &region());
        notify_input(&inputs[1], &another_region());
        let first = std::mem::take(&mut *regions.write().unwrap());
        assert_eq!(first, [region(), another_region()]);
        notify_input(&inputs[1], &region());
        notify_input(&inputs[0], &another_region());
        assert_eq!(*regions.read().unwrap(), [region(), another_region()]);
    }
}

#[test]
fn zip_names_the_row_of_an_inherited_arm_region() {
    use super::test_helpers::subscribed;
    use crate::interpreter::dispatcher::{Dispatcher, Landing};

    let (a, first) = feed(Tiling::data_function(
        Extent::uint_range(8),
        Tiling::Record([("x".into(), Tiling::cells(int()))].into()),
    ));
    let (b, second) = feed(nested());
    let zip = Arc::new(Zip::new_at(
        vec!["a".into(), "b".into()],
        vec![a, b],
        CurryLevel::new(1),
    ));
    let (log, seen) = RegionLog::new();
    let guard = zip.tiling().universal_guard();
    let _reader = zip.subscribe(guard, Box::new(log), &mut SubscribeContext::new());
    let row = Predicate::point(Value::index(7));
    let field = Projection::within(
        CurryLevel::OUTERMOST,
        row.clone(),
        Projection::of_field("x", Projection::Everything),
    );
    let item = Projection::of_path(&[Value::index(7), Value::index(3)]);
    let dispatcher = Dispatcher::new(vec![vec![]], usize::MAX);
    Landing::inherited_arrivals(
        &dispatcher,
        &[(subscribed(&first), field), (subscribed(&second), item)],
    );
    assert_eq!(*seen.read().unwrap(), [Projection::admitting(row)]);
}

#[rstest::rstest]
#[case::filter(false)]
#[case::map(true)]
fn a_settled_input_waits_for_a_late_scalar_function(#[case] map: bool) {
    use super::test_helpers::ReadInPipeline as _;
    use crate::interpreter::{ColumnValue, FunctionDef, UnaryOpKind};

    let boolean = Extent::Base(BaseType::Bool);
    let stream = Tiling::data_function(boolean.clone(), Tiling::cells(boolean.clone()));
    let tile = Tile::data_function(
        Tile::Scalar(ColumnValue::Bools(vec![false])),
        Box::new(Tile::Scalar(ColumnValue::Bools(vec![true]))),
        Predicate::True,
        Default::default(),
    );
    let (data, input) = NotifyingOp::new(tile, stream.clone());
    let ty = Tiling::cells(Extent::Function {
        domain: Box::new(boolean.clone()),
        codomain: Box::new(boolean),
    });
    let (func, notify, value, _) = NotifyingOp::scripted(ty.empty_tile(), ty);
    let op: Arc<dyn TileOperator> = if map {
        Arc::new(MapResult::new_at(
            Arc::new(data),
            Arc::new(func),
            CurryLevel::new(1),
        ))
    } else {
        Arc::new(Filter::new_at(
            Arc::new(data),
            Arc::new(func),
            CurryLevel::OUTERMOST,
        ))
    };
    let (log, seen) = RegionLog::new();
    let guard = stream.universal_guard();
    let mut reader = op.subscribe(guard.clone(), Box::new(log), &mut SubscribeContext::new());
    notify_input(&input, &Projection::Everything);
    assert_eq!(*seen.read().unwrap(), [Projection::Everything]);
    let early = reader.read_in_pipeline(guard.clone());
    assert!(validate_tile(&early));
    assert!(early.is_empty());
    assert!(!early.level_statement().contains(&Value::Bool(false)));
    reader.release(early.to_guard());
    *value.write().unwrap() = Tile::single(Value::ComputableFunction(FunctionDef::UnaryOp(
        UnaryOpKind::Not,
    )));
    notify_input(&notify, &Projection::Everything);
    assert_eq!(
        *seen.read().unwrap(),
        [Projection::Everything, Projection::Everything]
    );
    let final_tile = reader.read_in_pipeline(guard);
    assert!(validate_tile(&final_tile));
    assert!(final_tile.is_terminal());
    assert_eq!(
        final_tile.deepest_values(),
        &Tile::Scalar(ColumnValue::Bools(vec![!map]))
    );
}

#[test]
#[should_panic(expected = "Filter predicate is not a function")]
fn a_scalar_filter_rejects_multiple_predicates() {
    use super::test_helpers::ReadInPipeline as _;
    use crate::interpreter::{ColumnValue, FunctionDef, UnaryOpKind};

    let boolean = Extent::Base(BaseType::Bool);
    let stream = Tiling::data_function(boolean.clone(), Tiling::cells(boolean.clone()));
    let (data, _) = NotifyingOp::new(stream.empty_tile(), stream.clone());
    let function = Value::ComputableFunction(FunctionDef::UnaryOp(UnaryOpKind::Not));
    let (predicate, _) = NotifyingOp::new(
        Tile::Scalar(ColumnValue::Variants(vec![function; 2])),
        Tiling::cells(Extent::Function {
            domain: Box::new(boolean.clone()),
            codomain: Box::new(boolean),
        }),
    );
    let filter = Arc::new(Filter::new_at(
        Arc::new(data),
        Arc::new(predicate),
        CurryLevel::OUTERMOST,
    ));
    let guard = stream.universal_guard();
    let mut reader = filter.subscribe(guard.clone(), Box::new(|| {}), &mut SubscribeContext::new());
    reader.read_in_pipeline(guard);
}

#[test]
fn a_late_mask_keeps_the_children_of_an_unanswered_row() {
    use super::test_helpers::{ReadInPipeline as _, int_list_column};
    use crate::interpreter::{ColumnValue, FunctionDef, UnaryOpKind};

    let boolean = Extent::Base(BaseType::Bool);
    let stream = Tiling::data_function(boolean.clone(), ints());
    let tile = Tile::data_function(
        Tile::Scalar(ColumnValue::Bools(vec![false])),
        Box::new(int_list_column(vec![3], Predicate::True)),
        Predicate::True,
        Default::default(),
    );
    let (data, input) = NotifyingOp::new(tile.clone(), stream.clone());
    let ty = Tiling::cells(Extent::Function {
        domain: Box::new(boolean.clone()),
        codomain: Box::new(boolean),
    });
    let (func, notify, value, _) = NotifyingOp::scripted(ty.empty_tile(), ty);
    let op = Filter::new_at(Arc::new(data), Arc::new(func), CurryLevel::OUTERMOST);
    let (log, _seen) = RegionLog::new();
    let guard = stream.universal_guard();
    let mut reader =
        Arc::new(op).subscribe(guard.clone(), Box::new(log), &mut SubscribeContext::new());
    notify_input(&input, &Projection::Everything);
    let early = reader.read_in_pipeline(guard.clone());
    assert!(
        !early
            .to_guard()
            .covers_path(&[Value::Bool(false), Value::index(3)]),
        "a pending mask keeps the row's children live"
    );
    reader.release(early.to_guard());
    *value.write().unwrap() = Tile::single(Value::ComputableFunction(FunctionDef::UnaryOp(
        UnaryOpKind::Not,
    )));
    notify_input(&notify, &Projection::Everything);
    let answer = reader.read_in_pipeline(guard);
    assert_eq!(answer, tile);
}

#[test]
fn a_level_one_filter_preserves_children_until_the_mask_arrives() {
    use super::test_helpers::{ReadInPipeline as _, int_list_column};
    use crate::interpreter::ColumnValue;

    let nested = |values| {
        Tiling::data_function(
            Extent::uint_range(8),
            Tiling::data_function(Extent::uint_range(8), values),
        )
    };
    let row = |key, values| {
        Tile::data_function(
            Tile::from_indices(vec![key]),
            Box::new(values),
            Predicate::True,
            Default::default(),
        )
    };
    let stream = nested(ints());
    let tile = row(1, row(2, int_list_column(vec![3], Predicate::True)));
    let (data, input) = NotifyingOp::new(tile.clone(), stream.clone());
    let mask = nested(Tiling::cells(Extent::Base(BaseType::Bool)));
    let (predicate, notify, value, _) = NotifyingOp::scripted(mask.empty_tile(), mask);
    let op = Filter::new_at(Arc::new(data), Arc::new(predicate), CurryLevel::new(1));
    let (log, _) = RegionLog::new();
    let guard = stream.universal_guard();
    let mut reader =
        Arc::new(op).subscribe(guard.clone(), Box::new(log), &mut SubscribeContext::new());

    notify_input(&input, &Projection::Everything);
    let early = reader.read_in_pipeline(guard.clone()).to_guard();
    let path = |k| [Value::index(1), Value::index(k), Value::index(3)];
    assert!(
        !early.covers_path(&path(2)),
        "a pending mask keeps the nested value live"
    );
    assert!(
        early.covers_path(&path(4)),
        "an absent sibling stays complete"
    );
    reader.release(early);
    *value.write().unwrap() = row(1, row(2, Tile::Scalar(ColumnValue::Bools(vec![true]))));
    notify_input(&notify, &Projection::Everything);
    let answer = reader.read_in_pipeline(guard);
    assert_eq!(answer.paths_at(CurryLevel::new(2)), vec![path(2).to_vec()]);
    assert_eq!(answer.deepest_values(), tile.deepest_values());
}
