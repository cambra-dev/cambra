mod tests {
    use super::super::*;
    use crate::interpreter::RecordPredicate;
    use crate::{ccl::Type, interpreter::TestDataSource};

    fn source(name: &str) -> crate::ccl::SourceDefinition<TestDataSource> {
        TestDataSource::new(name, Type::Base(BaseType::Int), Extent::Base(BaseType::Int))
    }
    fn add(
        source: &crate::ccl::SourceDefinition<TestDataSource>,
        keys: &[u64],
        decided: Predicate,
    ) {
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .add_data(
                &keys
                    .iter()
                    .map(|&k| (Value::UInt(k), Value::Int(k as i64)))
                    .collect::<Vec<_>>(),
            );
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .set_yield_predicate(decided);
    }
    fn prefix(last: u64) -> Predicate {
        Predicate::at_or_below(Value::UInt(last))
    }
    fn product(a: Predicate, b: Predicate) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::record(HashMap::from([
            ("a".into(), a),
            ("b".into(), b),
        ]))))
    }
    type SubscribedRange = (
        Box<dyn TileProducer>,
        Arc<crate::interpreter::SourceSubscriptions>,
    );

    fn head(a: Extent, b: Extent) -> SubscribedRange {
        subscribe_head(a, b, false)
    }
    fn subscribe_head(a: Extent, b: Extent, direct_constructor: bool) -> SubscribedRange {
        let extent = Extent::Record(HashMap::from([("a".into(), a), ("b".into(), b)]));
        let op: Arc<dyn TileOperator> = if direct_constructor {
            Arc::new(IterateExtent::new(extent))
        } else {
            IterateExtent::over(extent)
        };
        subscribe(op, Box::new(|| {}))
    }

    fn subscribe(op: Arc<dyn TileOperator>, reader: Box<dyn Consumer>) -> SubscribedRange {
        let guard = op.tiling().universal_guard();
        SubscribeContext::new().capture_subscriptions(|cx| op.subscribe(guard, reader, cx))
    }
    fn deliver(
        head: &dyn TileProducer,
        subscriptions: &crate::interpreter::SourceSubscriptions,
    ) -> Predicate {
        let mut sources = subscriptions.claim_sources().unwrap();
        let mut deliveries = subscriptions.deliveries(&sources);
        sources.poll();
        let reader = head.base().downstream.as_ref().unwrap();
        let delivery = deliveries
            .get_mut(&(Arc::as_ptr(reader) as *const () as usize))
            .unwrap();
        delivery.deliver(&sources);
        delivery.published.clone()
    }
    fn rows(
        head: &mut dyn TileProducer,
        subscriptions: &crate::interpreter::SourceSubscriptions,
    ) -> usize {
        deliver(head, subscriptions);
        let mut tile = head.read_in_pipeline(head.tiling().universal_guard());
        tile.compact();
        let Tile::DataFunction { domain, .. } = tile else {
            panic!("a product is a collection")
        };
        domain.len()
    }

    #[test]
    fn release_of_a_pair_retains_both_inputs_for_future_partners() {
        let (a, b) = (source("a"), source("b"));
        add(&a, &[0], prefix(0));
        add(&b, &[0], prefix(0));
        let (mut p, subscriptions) = head(
            Extent::DataSourceDomain(a.runtime()),
            Extent::DataSourceDomain(b.runtime()),
        );
        assert_eq!(rows(&mut *p, &subscriptions), 1);
        p.release(product(prefix(0), prefix(0)));
        assert!(
            a.read()
                .unwrap_or_else(PoisonError::into_inner)
                .get_released_predicate()
                .is_false()
        );
        assert!(
            b.read()
                .unwrap_or_else(PoisonError::into_inner)
                .get_released_predicate()
                .is_false()
        );
        add(&a, &[1], prefix(1));
        add(&b, &[1], prefix(1));
        assert_eq!(rows(&mut *p, &subscriptions), 3);
        p.release(p.tiling().universal_guard());
        assert!(
            a.read()
                .unwrap_or_else(PoisonError::into_inner)
                .get_released_predicate()
                .is_true()
        );
        assert!(
            b.read()
                .unwrap_or_else(PoisonError::into_inner)
                .get_released_predicate()
                .is_true()
        );
    }

    #[test]
    fn a_released_slice_reclaims_only_its_dimension() {
        let a = source("a");
        add(&a, &[0], prefix(0));
        let (mut p, subscriptions) =
            head(Extent::DataSourceDomain(a.runtime()), Extent::uint_range(2));
        assert_eq!(rows(&mut *p, &subscriptions), 2);
        p.release(product(prefix(0), Predicate::True));
        assert!(
            a.read()
                .unwrap_or_else(PoisonError::into_inner)
                .get_released_predicate()
                .contains(&Value::UInt(0))
        );
        add(&a, &[1], prefix(1));
        assert_eq!(rows(&mut *p, &subscriptions), 2);
    }

    #[test]
    fn separate_releases_together_free_a_broadcast_key() {
        let (a, b) = (source("a"), source("b"));
        add(&a, &[0, 1], prefix(1));
        add(&b, &[0, 1], prefix(1));
        let (mut p, subscriptions) = head(
            Extent::DataSourceDomain(a.runtime()),
            Extent::DataSourceDomain(b.runtime()),
        );
        assert_eq!(rows(&mut *p, &subscriptions), 4);
        p.release(product(prefix(0), prefix(0)));
        assert!(b.read().unwrap().get_released_predicate().is_false());
        p.release(product(Predicate::True.minus(&prefix(0)), prefix(0)));
        assert!(
            b.read()
                .unwrap()
                .get_released_predicate()
                .contains(&Value::UInt(0))
        );
        assert!(a.read().unwrap().get_released_predicate().is_false());
    }

    #[test]
    fn releasing_an_inner_key_across_all_rows_reclaims_the_broadcast_input() {
        let (a, b) = (source("a"), source("b"));
        add(&a, &[0], prefix(0));
        add(&b, &[0, 1], prefix(1));
        let (mut p, subscriptions) = head(
            Extent::DataSourceDomain(a.runtime()),
            Extent::DataSourceDomain(b.runtime()),
        );
        assert_eq!(rows(&mut *p, &subscriptions), 2);
        p.release(product(Predicate::True, prefix(0)));
        assert!(
            b.read()
                .unwrap()
                .get_released_predicate()
                .contains(&Value::UInt(0))
        );
        assert!(a.read().unwrap().get_released_predicate().is_false());
        add(&a, &[1], prefix(1));
        assert_eq!(rows(&mut *p, &subscriptions), 2);
    }

    #[rstest::rstest]
    fn repeated_source_occurrences_hold_their_dimensions_independently(
        #[values(false, true)] direct_constructor: bool,
    ) {
        let a = source("a");
        add(&a, &[0, 1], prefix(1));
        let (mut p, subscriptions) = subscribe_head(
            Extent::DataSourceDomain(a.runtime()),
            Extent::DataSourceDomain(a.runtime()),
            direct_constructor,
        );
        assert_eq!(rows(&mut *p, &subscriptions), 4);
        p.release(product(prefix(0), Predicate::True));
        assert!(
            !a.read()
                .unwrap_or_else(PoisonError::into_inner)
                .get_released_predicate()
                .contains(&Value::UInt(0))
        );
        add(&a, &[2], prefix(2));
        assert_eq!(rows(&mut *p, &subscriptions), 6);
    }

    #[test]
    fn missing_keys_are_decided_without_becoming_product_values() {
        let (a, b) = (source("a"), source("b"));
        add(&a, &[0, 2], prefix(2));
        add(&b, &[0], prefix(0));
        let (mut p, subscriptions) = head(
            Extent::DataSourceDomain(a.runtime()),
            Extent::DataSourceDomain(b.runtime()),
        );
        assert_eq!(rows(&mut *p, &subscriptions), 2);
        let held = p.read_in_pipeline(p.tiling().universal_guard()).to_guard();
        let pair = |x, y| {
            Value::Record(HashMap::from([
                ("a".into(), Value::UInt(x)),
                ("b".into(), Value::UInt(y)),
            ]))
        };
        assert!(held.covers_path(&[pair(1, 0)]));
        assert!(held.covers_path(&[pair(1, 20)]));
        assert!(!held.covers_path(&[pair(0, 20)]));
    }

    #[test]
    fn an_absent_key_in_a_record_valued_axis_decides_only_its_slice() {
        let (x, b) = (source("x"), source("b"));
        add(&x, &[1], prefix(1));
        add(&b, &[10], prefix(10));
        let (p, subscriptions) = head(
            Extent::Record(HashMap::from([(
                "x".into(),
                Extent::DataSourceDomain(x.runtime()),
            )])),
            Extent::DataSourceDomain(b.runtime()),
        );
        let decided = deliver(&*p, &subscriptions);
        let pair = |x| {
            Value::Record(HashMap::from([
                (
                    "a".into(),
                    Value::Record(HashMap::from([("x".into(), Value::UInt(x))])),
                ),
                ("b".into(), Value::UInt(20)),
            ]))
        };
        assert!(decided.contains(&pair(0)));
        assert!(!decided.contains(&pair(1)));
    }

    #[rstest::rstest]
    fn a_statically_empty_axis_decides_every_pair_before_its_partner_yields(
        #[values(false, true)] under_live_union: bool,
    ) {
        let b = source("b");
        let empty = if under_live_union {
            Extent::Union(TagMap::from_arms(vec![(
                crate::ccl::FieldKey::Name("only".into()),
                Extent::Record(HashMap::from([
                    ("empty".into(), Extent::uint_range(0)),
                    (
                        "live".into(),
                        Extent::DataSourceDomain(source("a").runtime()),
                    ),
                ])),
            )]))
        } else {
            Extent::uint_range(0)
        };
        let (p, subscriptions) = head(empty, Extent::DataSourceDomain(b.runtime()));
        assert!(deliver(&*p, &subscriptions).is_true());
        assert!(
            p.get(p.tiling().universal_guard())
                .to_guard()
                .is_universal()
        );
    }

    #[test]
    fn an_empty_suffix_axis_decides_the_three_field_range_while_its_partners_are_idle() {
        let (a, b, c) = (source("a"), source("b"), source("c"));
        let op = IterateExtent::over(Extent::Record(HashMap::from([
            ("a".into(), Extent::DataSourceDomain(a.runtime())),
            ("b".into(), Extent::DataSourceDomain(b.runtime())),
            ("c".into(), Extent::DataSourceDomain(c.runtime())),
        ])));
        let (p, subscriptions) = subscribe(op, Box::new(|| {}));
        assert!(deliver(&*p, &subscriptions).is_false());
        add(&b, &[], Predicate::True);
        assert!(deliver(&*p, &subscriptions).is_true());
    }

    #[rstest::rstest]
    #[case::batch_union(true)]
    #[case::separate_union_arms(false)]
    fn read_and_release_two_correlated_key_batches(#[case] normalize: bool) {
        fn read(p: &mut dyn TileProducer, guard: TileGuard) -> Vec<(u64, u64)> {
            let mut tile = p.read_in_pipeline(guard);
            tile.compact();
            let Tile::DataFunction { domain, .. } = tile else {
                panic!("expected pairs");
            };
            let mut pairs: Vec<_> = (0..domain.len())
                .map(|i| {
                    let Value::Record(pair) = domain.index_at(i) else {
                        panic!("expected a pair");
                    };
                    (pair["a"].as_uint(), pair["b"].as_uint())
                })
                .collect();
            pairs.sort_unstable();
            pairs
        }

        let a = source("a");
        add(&a, &[0, 1], prefix(1));
        let (mut p, subscriptions) =
            head(Extent::DataSourceDomain(a.runtime()), Extent::uint_range(4));
        deliver(&*p, &subscriptions);
        let batch = |b| {
            Predicate::from_column_value(&Tile::record(HashMap::from([
                ("a".into(), Tile::from_uints(vec![0, 1])),
                ("b".into(), Tile::from_uints(b)),
            ])))
        };
        let arms = vec![batch(vec![0, 1]), batch(vec![2, 3])];
        assert!(
            arms.iter()
                .all(|arm| matches!(arm, Predicate::Record(RecordPredicate::Indexed(_))))
        );
        let keys = if normalize {
            let keys = Predicate::union_all(arms);
            assert!(matches!(
                keys,
                Predicate::Record(RecordPredicate::Indexed(_))
            ));
            keys
        } else {
            Predicate::Or(arms)
        };
        let guard = TileGuard::Function(FunctionGuard::Domain(keys));
        let all = p.tiling().universal_guard();
        assert_eq!(
            read(&mut *p, guard.clone()),
            [(0, 0), (0, 2), (1, 1), (1, 3)]
        );
        p.release(guard.clone());
        assert!(read(&mut *p, guard).is_empty());
        assert_eq!(read(&mut *p, all), [(0, 1), (0, 3), (1, 0), (1, 2)]);
    }

    #[test]
    fn overlapping_product_regions_offer_each_requested_pair_once() {
        let a = source("a");
        add(&a, &[0, 1, 2], prefix(2));
        let (mut p, subscriptions) =
            head(Extent::DataSourceDomain(a.runtime()), Extent::uint_range(3));
        assert_eq!(rows(&mut *p, &subscriptions), 9);
        let guard = product(prefix(1), prefix(0)).union(&product(prefix(0), prefix(1)));
        let mut tile = p.read_in_pipeline(guard.clone());
        tile.compact();
        let Tile::DataFunction { domain, .. } = tile else {
            panic!("a product is a collection")
        };
        assert_eq!(domain.len(), 3);
        for row in 0..domain.len() {
            assert!(guard.covers_path(&[domain.index_at(row)]));
        }
        p.release(guard);
        assert_eq!(rows(&mut *p, &subscriptions), 6);
    }

    #[test]
    fn three_dimensions_retain_future_partners_after_a_slice_release() {
        let (a, b, c) = (source("a"), source("b"), source("c"));
        for source in [&a, &b, &c] {
            add(source, &[0, 1], prefix(1));
        }
        let op = IterateExtent::over(Extent::Record(HashMap::from([
            ("a".into(), Extent::DataSourceDomain(a.runtime())),
            ("b".into(), Extent::DataSourceDomain(b.runtime())),
            ("c".into(), Extent::DataSourceDomain(c.runtime())),
        ])));
        let (mut p, subscriptions) = subscribe(op, Box::new(|| {}));
        assert_eq!(rows(&mut *p, &subscriptions), 8);
        p.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::record(HashMap::from([
                ("a".into(), prefix(0)),
                ("b".into(), Predicate::True),
                ("c".into(), Predicate::True),
            ])),
        )));
        assert!(
            a.read()
                .unwrap_or_else(PoisonError::into_inner)
                .get_released_predicate()
                .contains(&Value::UInt(0))
        );
        assert!(
            b.read()
                .unwrap_or_else(PoisonError::into_inner)
                .get_released_predicate()
                .is_false()
        );
        assert!(
            c.read()
                .unwrap_or_else(PoisonError::into_inner)
                .get_released_predicate()
                .is_false()
        );
        add(&a, &[2], prefix(2));
        assert_eq!(rows(&mut *p, &subscriptions), 8);
    }

    #[rstest::rstest]
    fn an_empty_dimension_skips_the_product_prefix(#[values(false, true)] empty_static: bool) {
        let late = source("last");
        let extent = Extent::Record(HashMap::from([
            ("a".into(), Extent::uint_range(100)),
            ("b".into(), Extent::uint_range(100)),
            (
                "c".into(),
                Extent::uint_range(if empty_static { 0 } else { 1 }),
            ),
            ("d".into(), Extent::DataSourceDomain(late.runtime())),
        ]));
        let op = IterateExtent::over(extent);
        let all = op.tiling().universal_guard();
        let (p, subscriptions) = subscribe(op, Box::new(|| {}));
        if empty_static {
            add(&late, &[0], prefix(0));
        }
        fn check_factors(node: &dyn TileProducer) -> usize {
            let is_product = node.name().starts_with("Product#");
            let mut count = usize::from(is_product);
            node.visit_input_producers(&mut |role, child| {
                if is_product && role == "outer" {
                    assert!(
                        child.name().starts_with("IterateExtent#"),
                        "{}",
                        child.name()
                    );
                }
                count += check_factors(child);
            });
            count
        }
        // Every outer factor is a single dimension, so an empty last factor cannot
        // cause the two 100-key prefixes to be paired before we discover it.
        assert_eq!(check_factors(&*p), 3);
        deliver(&*p, &subscriptions);
        assert!(p.get(all).row_paths_at(1).is_empty());
        if empty_static {
            p.visit_input_producers(&mut |_, input| {
                assert_eq!(
                    input
                        .base()
                        .reads
                        .load(std::sync::atomic::Ordering::Relaxed),
                    0
                );
            });
        }
    }

    #[rstest::rstest]
    fn field_subscriptions_publish_new_product_keys(
        #[values(false, true)] separate_landings: bool,
    ) {
        let (a, c) = (source("a"), source("c"));
        add(&a, &[0, 1], prefix(1));
        add(&c, &[0], prefix(0));
        let op = IterateExtent::over(Extent::Record(HashMap::from([
            ("a".into(), Extent::DataSourceDomain(a.runtime())),
            ("b".into(), Extent::uint_range(2)),
            ("c".into(), Extent::DataSourceDomain(c.runtime())),
        ])));
        let all = op.tiling().universal_guard();
        let (reader, log) = test_helpers::RegionLog::new();
        let (mut p, subscriptions) = subscribe(op, Box::new(reader));
        let dispatcher = crate::interpreter::dispatcher::Dispatcher::new(vec![vec![]], 1);
        let mut landing = crate::interpreter::dispatcher::Landing::push(
            &dispatcher,
            crate::interpreter::dispatcher::PipelineId(0),
        );
        let mut sources = subscriptions.claim_sources().unwrap();
        let mut subscriptions_in_run: Vec<_> = subscriptions
            .inputs(p.base().downstream.as_ref().unwrap())
            .iter()
            .map(|input| input.bind(&sources))
            .collect();
        for key in [0, 1] {
            if key == 1 {
                add(&c, &[1], prefix(1));
                if separate_landings {
                    landing = crate::interpreter::dispatcher::Landing::push(
                        &dispatcher,
                        crate::interpreter::dispatcher::PipelineId(0),
                    );
                }
            }
            sources.poll();
            for (input, delivered) in subscriptions
                .inputs(p.base().downstream.as_ref().unwrap())
                .iter()
                .zip(&mut subscriptions_in_run)
            {
                input.deliver(delivered, &sources, &mut landing);
            }
            let tile = p.read_in_pipeline(all.clone());
            assert_eq!(tile.row_paths_at(1).len(), 4 * (key as usize + 1));
            let published = log
                .write()
                .unwrap()
                .drain(..)
                .fold(Projection::Nothing, |a, b| a.union(&b));
            let published = published.collection_guard().whole_keys();
            let pair = |c| {
                Value::Record(HashMap::from([
                    ("a".into(), Value::UInt(1)),
                    ("b".into(), Value::UInt(0)),
                    ("c".into(), Value::UInt(c)),
                ]))
            };
            if key == 1 {
                assert!(!published.contains(&pair(0)));
            }
            assert!(published.contains(&pair(key)));
            assert!(!published.contains(&pair(key + 1)));
        }
    }

    #[test]
    fn a_nested_record_dimension_keeps_keys_for_later_arrivals() {
        let a = source("a");
        add(&a, &[0, 1], prefix(1));
        let nested = Extent::Record(HashMap::from([
            ("x".into(), Extent::DataSourceDomain(a.runtime())),
            ("y".into(), Extent::uint_range(2)),
        ]));
        let (mut p, subscriptions) = head(nested, Extent::uint_range(2));
        assert_eq!(rows(&mut *p, &subscriptions), 8);
        p.release(product(
            Predicate::record(HashMap::from([
                ("x".into(), prefix(0)),
                ("y".into(), Predicate::True),
            ])),
            Predicate::True,
        ));
        assert!(
            a.read()
                .unwrap()
                .get_released_predicate()
                .contains(&Value::UInt(0))
        );
        add(&a, &[2], prefix(2));
        assert_eq!(rows(&mut *p, &subscriptions), 8);
        p.release(p.tiling().universal_guard());
        assert!(
            a.read()
                .unwrap_or_else(PoisonError::into_inner)
                .get_released_predicate()
                .is_true()
        );
    }

    #[test]
    fn a_stale_delivery_cannot_duplicate_or_restore_a_key() {
        let mut cx = SubscribeContext::new();
        cx.record_dimensions = Some(Vec::new());
        let op = IterateExtent::over(Extent::DataSourceDomain(source("a").runtime()));
        let producer =
            op.clone()
                .subscribe(op.tiling().universal_guard(), Box::new(|| {}), &mut cx);
        let dimension = cx.record_dimensions.unwrap().pop().unwrap();
        let present = Tile::from_uints(vec![7]);
        let key = Predicate::point(Value::UInt(7));
        dimension.capture(&[], Some(present.clone()), Predicate::False);
        dimension.capture(&[], Some(present.clone()), Predicate::False);
        assert_eq!(
            producer
                .get(producer.tiling().universal_guard())
                .row_paths_at(1)
                .len(),
            1
        );
        producer.release(TileGuard::Function(FunctionGuard::Domain(key.clone())));
        dimension.capture(&[], Some(present), key);
        assert_eq!(producer.state_info().values, 0);
    }

    #[test]
    fn a_union_field_delivers_each_append_beside_its_static_arm() {
        let a = source("a");
        let field = Extent::Union(TagMap::from_arms(vec![
            (
                crate::ccl::FieldKey::Name("fixed".into()),
                Extent::uint_range(2),
            ),
            (
                crate::ccl::FieldKey::Name("live".into()),
                Extent::DataSourceDomain(a.runtime()),
            ),
        ]));
        let (p, subscriptions) = head(field, Extent::uint_range(1));
        let mut sources = subscriptions.claim_sources().unwrap();
        let mut deliveries = subscriptions.deliveries(&sources);
        let delivery = deliveries.values_mut().next().unwrap();
        let count = || p.get(p.tiling().universal_guard()).row_paths_at(1).len();
        let source_reads = || {
            a.read()
                .unwrap()
                .key_reads
                .load(std::sync::atomic::Ordering::Relaxed)
        };
        sources.poll();
        delivery.deliver(&sources);
        assert_eq!(count(), 2);
        let initial_reads = source_reads();
        for (key, rows) in [(0, 3), (1, 4)] {
            add(&a, &[key], Predicate::False);
            sources.poll();
            delivery.deliver(&sources);
            assert_eq!(count(), rows);
            assert_eq!(source_reads(), initial_reads);
            let before_idle = source_reads();
            sources.poll();
            delivery.deliver(&sources);
            assert_eq!(
                source_reads(),
                before_idle,
                "an idle poll keeps the compound keys"
            );
            assert_eq!(count(), rows);
        }
        add(&a, &[], Predicate::True);
        sources.poll();
        delivery.deliver(&sources);
        assert!(delivery.published.is_true());
        assert_eq!(count(), 4);
    }

    #[test]
    fn appended_keys_decide_their_product_rows() {
        let a = source("a");
        let (p, subscriptions) = head(Extent::DataSourceDomain(a.runtime()), Extent::uint_range(2));
        let mut sources = subscriptions.claim_sources().unwrap();
        let mut deliveries = subscriptions.deliveries(&sources);
        let delivery = deliveries.values_mut().next().unwrap();
        let read = || {
            let tile = p.get(p.tiling().universal_guard());
            let Tile::DataFunction { domain, .. } = tile else {
                panic!("product rows")
            };
            domain.len()
        };
        sources.poll();
        delivery.deliver(&sources);
        assert_eq!(read(), 0);
        for (key, count) in [(10, 2), (5, 4)] {
            add(&a, &[key], Predicate::False);
            sources.poll();
            delivery.deliver(&sources);
            assert!(delivery.published.contains(&Value::Record(HashMap::from([
                ("a".into(), Value::UInt(key)),
                ("b".into(), Value::UInt(0))
            ]))));
            assert!(!delivery.published.contains(&Value::Record(HashMap::from([
                ("a".into(), Value::UInt(9)),
                ("b".into(), Value::UInt(0)),
            ]))));
            assert_eq!(read(), count);
            sources.poll();
            delivery.deliver(&sources);
            assert_eq!(read(), count);
        }
        add(&a, &[], Predicate::True);
        sources.poll();
        delivery.deliver(&sources);
        assert!(delivery.published.is_true());
        assert_eq!(read(), 4);
    }

    #[rstest::rstest]
    fn point_decisions_keep_later_prefix_progress(#[values(false, true)] live_partner: bool) {
        let a = source("a");
        add(&a, &[0], Predicate::False);
        let b = source("b");
        add(&b, &[0, 1], Predicate::False);
        let partner = if live_partner {
            Extent::DataSourceDomain(b.runtime())
        } else {
            Extent::uint_range(2)
        };
        let (mut p, subscriptions) = head(Extent::DataSourceDomain(a.runtime()), partner);
        assert_eq!(rows(&mut *p, &subscriptions), 2);
        let before = p.get(p.tiling().universal_guard());
        assert!(!before.to_guard().is_universal());
        if live_partner {
            add(&b, &[], prefix(1));
        }
        a.write()
            .unwrap_or_else(PoisonError::into_inner)
            .set_yield_predicate(prefix(0));
        deliver(&*p, &subscriptions);
        let tile = p.read_in_pipeline(p.tiling().universal_guard());
        let Tile::DataFunction {
            domain_predicate,
            domain,
            ..
        } = tile
        else {
            panic!("a product is a collection")
        };
        assert_eq!(domain.len(), 2);
        assert!(domain_predicate.contains(&Value::Record(HashMap::from([
            ("a".into(), Value::UInt(0)),
            ("b".into(), Value::UInt(0)),
        ]))));
    }

    #[test]
    fn a_live_record_reads_delivered_arrivals_through_a_product() {
        let (a, b) = (source("a"), source("b"));
        add(&a, &[0], prefix(0));
        add(&b, &[0], prefix(0));
        let (mut p, subscriptions) = head(
            Extent::DataSourceDomain(a.runtime()),
            Extent::DataSourceDomain(b.runtime()),
        );
        let mut inputs = Vec::new();
        p.visit_input_producers(&mut |_, input| inputs.push(input.name()));
        assert_eq!(inputs.len(), 1);
        assert!(inputs[0].starts_with("Product#"));
        assert_eq!(rows(&mut *p, &subscriptions), 1);
        add(&a, &[1], prefix(1));
        assert_eq!(rows(&mut *p, &subscriptions), 2);
        assert_eq!(rows(&mut *p, &subscriptions), 2);
    }
    #[rstest::rstest]
    fn source_delivery_ingests_domains_while_reads_and_probes_only_observe(
        #[values(false, true)] direct_constructor: bool,
    ) {
        let (a, b) = (source("a"), source("b"));
        add(&a, &[0], prefix(0));
        add(&b, &[0], prefix(0));
        let (mut p, subscriptions) = subscribe_head(
            Extent::DataSourceDomain(a.runtime()),
            Extent::DataSourceDomain(b.runtime()),
            direct_constructor,
        );
        let consumer = p.base().downstream.clone().unwrap();
        let mut probe = crate::interpreter::dispatcher::Landing::probe(
            crate::interpreter::dispatcher::PipelineId(0),
        );
        consumer.notify(&Projection::Everything, &mut probe);
        for input in subscriptions.inputs(p.base().downstream.as_ref().unwrap()) {
            let mut sources = subscriptions.claim_sources().unwrap();
            let mut subscription = input.bind(&sources);
            sources.poll();
            input.deliver(&mut subscription, &sources, &mut probe);
        }
        let before = p.read_in_pipeline(p.tiling().universal_guard());
        let Tile::DataFunction { domain, .. } = before else {
            panic!("product rows")
        };
        assert_eq!(
            domain.len(),
            0,
            "planning probes and reads do not ingest source data"
        );
        assert_eq!(rows(&mut *p, &subscriptions), 1);
        add(&a, &[1], prefix(1));
        let before_delivery = p.read_in_pipeline(p.tiling().universal_guard());
        let Tile::DataFunction { domain, .. } = before_delivery else {
            panic!("product rows")
        };
        assert_eq!(
            domain.len(),
            1,
            "a read observes only delivered source news"
        );
        assert_eq!(rows(&mut *p, &subscriptions), 2);
    }
}
