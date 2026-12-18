use super::*;
use crate::interpreter::tile_operators::{CheckedLookup, StoreCell};

struct Fixture {
    slot: Box<dyn TileProducer>,
    cell: StoreCell,
    _fan: FanOut,
    _writers: [Arc<ItemSource>; 2],
    map: Value,
    extent: Extent,
}
impl Fixture {
    fn new(n: i64) -> Self {
        let map = acct("map");
        let extent = Extent::Function {
            domain: Box::new(value_extent()),
            codomain: Box::new(value_extent()),
        };
        let initial = Value::Function(
            (0..n)
                .map(|k| crate::interpreter::FuncBinding {
                    input: int(k),
                    output: int(k),
                })
                .collect(),
        );
        let store = Arc::new(CommitOperator::new(
            HashMap::from([(map.clone(), initial)]),
            HashMap::from([("map".into(), Tiling::cells(extent.clone()))]),
            vec![vec![map.clone()], vec![]],
            vec![vec![], vec![map.clone()]],
        ));
        let writers = [
            Arc::new(ItemSource::new(&[])),
            Arc::new(ItemSource::new(&[])),
        ];
        for (i, w) in writers.iter().enumerate() {
            store.writer_input_setter(i)(w.clone());
        }
        let fan = FanOut::new_cyclic(store);
        let slot = fan
            .view(StoreOutput::Decisions(0))
            .current_recurrence_slot()
            .subscribe(
                fan.tiling().universal_guard(),
                Box::new(|| {}),
                &mut SubscribeContext::new(),
            );
        let cell = fan.store().unwrap();
        Self {
            slot,
            cell,
            _fan: fan,
            _writers: writers,
            map,
            extent,
        }
    }
    fn capture(&self, reference: bool) -> (u64, AttemptMap) {
        let read = self.slot.snapshot_read().unwrap();
        let (tick, map) = if reference {
            let (tick, snap) = read.point_map(&self.map).expect("a published map");
            (tick, AttemptMap::Reference(snap))
        } else {
            let tile = self.slot.get(self.slot.tiling().universal_guard());
            let frontier = store_frontier(&tile).unwrap();
            let map = store_value_at(&tile, &frontier, &self.map).unwrap();
            (
                frontier.value().as_uint(),
                AttemptMap::Materialized(stored_value_tile(vec![map], &self.extent)),
            )
        };
        read.retain(tick);
        (tick, map)
    }
    fn publish(&self) {
        let borrow = self.cell.write();
        let p = borrow.as_transaction_store().unwrap();
        let mut state = p.state.lock().unwrap();
        let tile = p.render_store(&mut state);
        state.breaker.publish(tile);
    }
    fn edit(&self, change: Change) {
        let borrow = self.cell.write();
        let p = borrow.as_transaction_store().unwrap();
        let state = p.state.lock().unwrap();
        let mut engine = state.engine.write().unwrap();
        let p = Effect {
            snapshot: engine.watermark(),
            writes: HashMap::from([(self.map.clone(), change)]),
        };
        assert!(matches!(
            engine.attempt_static(&[], p, None),
            CommitOutcome::Committed { .. }
        ));
    }
    fn put(&self, i: i64) {
        self.edit(Change::bindings(vec![(int(0), Some(int(i)))]));
    }
    fn release(&self, tick: u64) {
        self.slot.snapshot_read().unwrap().pending(None);
        self.slot.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::at_or_below(Value::UInt(tick)),
        )));
    }
    fn len(&self) -> usize {
        let borrow = self.cell.read();
        let s = borrow.as_transaction_store().unwrap().state.lock().unwrap();
        s.engine.read().unwrap().transactions().commits.len()
    }
}
enum AttemptMap {
    Reference(MapReference),
    Materialized(Tile),
}
impl AttemptMap {
    fn at(&self, k: &Value) -> Value {
        match self {
            Self::Reference(map) => CheckedLookup::at_snapshot(map, k),
            Self::Materialized(tile) => CheckedLookup::at_materialized_row(tile, k),
        }
    }
}

#[test]
fn old_reads_follow_the_published_tick_and_survive_replacement() {
    let f = Fixture::new(64);
    let (_, old) = f.capture(true);
    let (_, expected) = f.capture(false);
    for change in [
        Change::bindings(vec![(int(0), Some(int(9)))]),
        Change::bindings(vec![(int(0), None)]),
        Change::Replace(int_map(&[(2, 77), (4, 88)])),
        Change::bindings(vec![(int(0), Some(int(42)))]),
    ] {
        let (prior, prev) = f.capture(true);
        f.edit(change);
        let (before, pending) = f.capture(true);
        assert_eq!(prior, before);
        for k in [0, 2, 4, 50, 200].map(int) {
            assert_eq!(pending.at(&k), prev.at(&k));
            assert_eq!(old.at(&k), expected.at(&k));
        }
        f.publish();
        let (tick, map) = f.capture(true);
        assert_eq!(tick, prior + 1);
        let (_, materialized) = f.capture(false);
        for k in [0, 2, 4, 50, 200].map(int) {
            assert_eq!(map.at(&k), materialized.at(&k));
        }
    }
    assert_eq!(old.at(&int(0)), expected.at(&int(0)));
    drop((old, expected));
    f.release(4);
    assert_eq!(f.len(), 0);
}

#[test]
fn held_reference_survives_concurrent_writes() {
    let f = Fixture::new(1000);
    let (_, old) = f.capture(true);
    let (_, materialized) = f.capture(false);
    let expected = materialized.at(&int(0));
    let start = std::sync::Barrier::new(5);
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| {
                start.wait();
                for _ in 0..8192 {
                    assert_eq!(old.at(&int(0)), expected);
                }
            });
        }
        start.wait();
        for i in 1..=4096 {
            f.put(i);
            if i % 512 == 0 {
                f.publish();
            }
        }
    });
    assert_eq!(old.at(&int(0)), expected);
    drop(old);
    f.release(0);
    assert_eq!(f.len(), 0);
    let (_, latest) = f.capture(true);
    assert_ne!(latest.at(&int(0)), expected);
}

#[test]
fn nested_edits_read_the_correct_base_after_reclamation() {
    let key = acct("map");
    let row = |x| Value::Record(HashMap::from([("x".into(), int(x)), ("y".into(), int(7))]));
    let map = Value::Function(vec![crate::interpreter::FuncBinding {
        input: int(1),
        output: row(10),
    }]);
    let owner = Arc::new(RwLock::new(CommitEngine::new(HashMap::from([(
        key.clone(),
        map,
    )]))));
    let snap = |tick| {
        let e = owner.read().unwrap();
        e.transactions().lookup(&e, &key, &int(1), tick)
    };
    let mut roots = Vec::new();
    for x in 11..=14 {
        let change = Change::Entries(indexmap::IndexMap::from([(
            int(1),
            Change::Fields(indexmap::IndexMap::from([(
                "x".into(),
                Change::Replace(int(x)),
            )])),
        )]));
        let p = Effect {
            snapshot: pos((x - 11) as u64),
            writes: HashMap::from([(key.clone(), change)]),
        };
        assert!(matches!(
            owner.write().unwrap().attempt_static(&[], p, None),
            CommitOutcome::Committed { .. }
        ));
        roots.push(MapReference::Published(
            owner
                .read()
                .unwrap()
                .transactions()
                .current(&key)
                .unwrap()
                .clone(),
        ));
    }
    for tick in 0..=4 {
        assert_eq!(snap(tick), Some(row(10 + tick as i64)));
    }
    owner.write().unwrap().gc_released_prefix(&pos(2));
    for (i, map) in roots.iter().enumerate() {
        assert_eq!(map.lookup(&int(1)), Some(row(11 + i as i64)));
    }
    for tick in 2..=4 {
        assert_eq!(snap(tick), Some(row(10 + tick as i64)));
    }
}

#[test]
fn pages_share_untouched_bindings_and_survive_reclamation() {
    let f = Fixture::new(10000);
    let (_, old) = f.capture(true);
    let expected = old.at(&int(0));
    f.put(1234);
    f.publish();
    let (_, next) = f.capture(true);
    assert_ne!(next.at(&int(0)), expected);
    if let (
        AttemptMap::Reference(MapReference::Published(a)),
        AttemptMap::Reference(MapReference::Published(b)),
    ) = (&old, &next)
    {
        assert!(
            (1..10000)
                .filter(|k| std::ptr::eq(a.get(&int(*k)).unwrap(), b.get(&int(*k)).unwrap()))
                .count()
                > 9800,
            "a single edit shares the untouched pages"
        );
        f.release(1);
        assert_eq!(f.len(), 0);
        assert_eq!(old.at(&int(0)), expected);
    } else {
        panic!("the fixture captures immutable map roots");
    }
}

#[test]
fn a_growing_map_preserves_old_roots() {
    let mut root = MapRoot::from(Vec::new());
    for i in 0..1024 {
        root.insert(int(i), int(i));
    }
    let first = root.clone();
    for i in 0..10000 {
        root.insert(int(i), int(i + 1));
    }
    assert_eq!(first.len(), 1024);
    for i in 0..10000 {
        assert_eq!(root.get(&int(i)), Some(&int(i + 1)));
        assert_eq!(first.get(&int(i)).cloned(), (i < 1024).then(|| int(i)));
    }
}

#[test]
fn the_oldest_pending_attempt_bounds_validation_during_a_concurrent_pull() {
    let f = Fixture::new(8);
    let sibling = f
        ._fan
        .view(StoreOutput::Decisions(1))
        .current_recurrence_slot()
        .subscribe(
            f._fan.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
    let check = |floor, count| {
        let borrow = f.cell.read();
        let state = borrow.as_transaction_store().unwrap().state.lock().unwrap();
        let e = state.engine.read().unwrap();
        let log = e.transactions();
        assert_eq!(log.commits.len(), 0, "pending attempts retain no value log");
        assert_eq!(
            log.validation_size(&f.map),
            (floor, count),
            "the oldest unvalidated snapshot bounds retained entry ticks"
        );
    };
    let reading = f.slot.snapshot_read().unwrap();
    let (tick, root) = reading.point_map(&f.map).unwrap();
    f.put(55);
    f.publish();
    check(0, 1);
    reading.retain(tick);
    drop(reading);
    let later = sibling.snapshot_read().unwrap();
    let (tick2, root2) = later.point_map(&f.map).unwrap();
    later.retain(tick2);
    drop(later);
    f.edit(Change::bindings(vec![(int(1), None)]));
    f.publish();
    check(0, 2);
    f.release(tick);
    check(1, 1);
    sibling.snapshot_read().unwrap().pending(None);
    check(2, 0);
    assert_eq!(root.lookup(&int(0)), Some(int(0)));
    assert_eq!(root2.lookup(&int(0)), Some(int(55)));
}

#[test]
fn an_entry_reader_carries_the_published_root_in_its_attempt() {
    use crate::interpreter::tile_operators::test_helpers::NotifyingOp;
    let key = acct("map");
    let extent = Extent::Function {
        domain: Box::new(value_extent()),
        codomain: Box::new(value_extent()),
    };
    let tiling = full_store_tiling(
        commit_clock_domain(),
        HashMap::from([("map".into(), Tiling::cells(extent.clone()))]),
    );
    let mut engine = CommitEngine::new(HashMap::from([(key.clone(), int_map(&[(1, 10)]))]));
    let proposal = Effect {
        snapshot: pos(0),
        writes: HashMap::from([(key.clone(), Change::bindings(vec![(int(1), Some(int(11)))]))]),
    };
    assert!(matches!(
        engine.attempt_static(&[], proposal, None),
        CommitOutcome::Committed { .. }
    ));
    let published = engine.transactions().current(&key).unwrap();
    let (store, _) = NotifyingOp::new(engine.render_full_store_tile(&tiling), tiling);
    let mut driver = TransactDriver::new(
        Arc::new(store),
        0,
        Arc::new(ItemSource::new(&[1])),
        vec![key],
        &[],
        vec![extent],
        value_extent(),
        None,
    );
    driver.share_map(0);
    let driver = Arc::new(driver);
    let mut reader = driver.clone().subscribe(
        driver.tiling().universal_guard(),
        Box::new(|| {}),
        &mut SubscribeContext::new(),
    );
    let attempt = advance_drive(&mut reader);
    let (row, fields) = driver_row(&attempt, &attempt_key(0, &pos(0), &pos(1)));
    let Tile::Scalar(ColumnValue::Changes(c)) = &fields[&tuple_field(0)] else {
        panic!("an entry slot carries a shared map")
    };
    let ChangeRow::Snapshot(map) = &c.rows[row] else {
        panic!("an entry slot carries the root at its tick")
    };
    assert!(map.shares_root(published));
    assert_eq!(map.get(&int(1)), Some(&int(11)));
}

#[test]
fn the_oldest_snapshot_holds_the_suffix_until_its_reader_releases_it() {
    let f = Fixture::new(32);
    f.put(1);
    f.publish();
    let read = f.slot.snapshot_read().unwrap();
    read.retain(1);
    read.enable_history();
    read.retain_history(Some(1));
    drop(read);
    for i in 2..=2049 {
        f.put(i);
        if i % 256 == 1 {
            f.publish();
        }
    }
    {
        let borrow = f.cell.read();
        let state = borrow.as_transaction_store().unwrap().state.lock().unwrap();
        let tile = state.breaker.snapshot.as_ref().unwrap();
        let Tile::Store { decided, .. } = tile else {
            unreachable!()
        };
        assert_eq!(
            changelog(tile, &f.map).unwrap().0.len(),
            256,
            "the output omits edits released by every live reader"
        );
        assert_eq!(
            store_decided_positions(decided, 0).len(),
            256,
            "the output omits released decision rows"
        );
        assert_eq!(
            store_frontier(tile),
            Some(pos(2049)),
            "trimming the output preserves its frontier"
        );
        assert_eq!(
            {
                let Value::Function(rows) = store_base_value(tile, &f.map).unwrap() else {
                    unreachable!()
                };
                rows.into_iter().find(|r| r.input == int(0)).unwrap().output
            },
            int(1793),
            "the tile starts from the last released value"
        );
    }
    assert_eq!(f.len(), 2048, "the base can absorb only the first tick");
    let read = f.slot.snapshot_read().unwrap();
    read.pending(None);
    read.retain_history(None);
    drop(read);
    assert_eq!(
        f.len(),
        0,
        "dropping the last snapshot releases the entire suffix"
    );
}

#[test]
fn a_history_reader_can_lag_behind_publication_and_ahead_of_recovery() {
    let f = Fixture::new(4);
    let history = f._fan.slot().subscribe(
        f._fan.tiling().universal_guard(),
        Box::new(|| {}),
        &mut SubscribeContext::new(),
    );
    let read = f.slot.snapshot_read().unwrap();
    read.enable_history();
    read.retain_history(Some(0));
    drop(read);
    f.put(10);
    f.edit(Change::bindings(vec![(int(1), None)]));
    f.put(30);
    f.publish();
    history.release(TileGuard::Function(FunctionGuard::Domain(
        Predicate::at_or_below(Value::UInt(2)),
    )));
    f.edit(Change::bindings(vec![(int(1), Some(int(40)))]));
    f.publish();
    {
        let borrow = f.cell.read();
        let state = borrow.as_transaction_store().unwrap().state.lock().unwrap();
        let tile = state.breaker.snapshot.as_ref().unwrap();
        let engine = state.engine.read().unwrap();
        let Tile::Store { decided, .. } = tile else {
            unreachable!()
        };
        assert_eq!(
            store_decided_positions(decided, 0),
            vec![pos(3), pos(4)],
            "only the live suffix appears in the tile"
        );
        for t in 3..=4 {
            assert_eq!(
                store_value_at(tile, &pos(t), &f.map),
                engine.read_as_of(&pos(t), &f.map),
                "each live tick folds from the released prefix"
            );
        }
    }
    assert_eq!(f.len(), 4, "recovery still owns the original four edits");
    f.slot.snapshot_read().unwrap().retain_history(None);
    assert_eq!(f.len(), 2, "the history reader still owns two ticks");
    history.release(history.tiling().universal_guard());
    assert_eq!(f.len(), 0, "the final reader releases the remaining suffix");
}

#[test]
fn a_concurrent_snapshot_read_defers_the_final_reclaim() {
    let f = Fixture::new(4);
    let other = f
        ._fan
        .view(StoreOutput::Decisions(1))
        .current_recurrence_slot()
        .subscribe(
            f._fan.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
    let read = f.slot.snapshot_read().unwrap();
    read.enable_history();
    read.retain_history(Some(0));
    drop(read);
    f.put(10);
    f.publish();
    let later = other.snapshot_read().unwrap();
    later.enable_history();
    f.slot.snapshot_read().unwrap().retain_history(None);
    f.put(20);
    f.publish();
    assert_eq!(
        f.len(),
        2,
        "an overlapping pull can still register the earlier snapshot"
    );
    later.retain_history(Some(1));
    drop(later);
    assert_eq!(
        f.len(),
        1,
        "the known snapshot permits reclamation up to its tick"
    );
    other.snapshot_read().unwrap().retain_history(None);
    assert_eq!(
        f.len(),
        0,
        "the last reader releases history without another publication"
    );
}

#[test]
fn the_live_suffix_matches_fully_reclaimed_map_and_scalar_cells() {
    let map = acct("map");
    let count = acct("count");
    let tiling = full_store_tiling(
        commit_clock_domain(),
        HashMap::from([
            (
                "map".into(),
                Tiling::Scalar(Extent::Function {
                    domain: Box::new(value_extent()),
                    codomain: Box::new(value_extent()),
                }),
            ),
            ("count".into(), Tiling::cells(value_extent())),
        ]),
    );
    let build = || {
        let mut engine = CommitEngine::new(HashMap::from([
            (map.clone(), int_map(&[(0, 10), (1, 20)])),
            (count.clone(), int(1)),
        ]));
        for (key, edit) in [
            (&count, Change::Replace(int(7))),
            (&map, Change::bindings(vec![(int(0), None)])),
            (&map, Change::Replace(int_map(&[(1, 12), (3, 21)]))),
            (&count, Change::Replace(int(9))),
            (&map, Change::bindings(vec![(int(0), Some(int(50)))])),
        ] {
            let effect = Effect {
                snapshot: engine.watermark(),
                writes: HashMap::from([(key.clone(), edit)]),
            };
            assert!(matches!(
                engine.attempt_static(&[], effect, None),
                CommitOutcome::Committed { .. }
            ));
        }
        engine
    };
    for physical in 0..=5 {
        let mut held = build();
        held.gc_released_prefix(&pos(physical));
        let mut live = LiveBase::default();
        for logical in physical..=5 {
            let mut reference = build();
            reference.gc_released_prefix(&pos(logical));
            let released = Predicate::at_or_below(Value::UInt(logical));
            live.advance(&held, &released);
            let tile =
                super::super::store_tile(&[(Vec::new(), &held)], &tiling, false, Some(&live));
            let expected = reference.render_full_store_tile(&tiling);
            assert_eq!(
                tile.store_change_positions(),
                expected.store_change_positions(),
                "published ticks depend only on the readers"
            );
            for key in [&map, &count] {
                assert_eq!(
                    store_base_value(&tile, key),
                    store_base_value(&expected, key),
                    "the seed absorbs exactly the released edits"
                );
                for tick in logical + 1..=5 {
                    assert_eq!(
                        store_value_at(&tile, &pos(tick), key),
                        store_value_at(&expected, &pos(tick), key),
                        "live values are independent of recovery retention"
                    );
                }
            }
        }
    }
}

#[test]
fn the_driver_checkpoint_names_a_snapshot_without_copying_its_root() {
    fn capture(size: i64) -> usize {
        let f = Fixture::new(size);
        let subscribe = || {
            let mut driver = TransactDriver::new(
                f._fan
                    .view(StoreOutput::Decisions(0))
                    .current_recurrence_slot(),
                0,
                Arc::new(ItemSource::new(&[1])),
                vec![f.map.clone()],
                &[],
                vec![f.extent.clone()],
                value_extent(),
                None,
            );
            driver.share_map(0);
            let driver = Arc::new(driver);
            driver.clone().subscribe(
                driver.tiling().universal_guard(),
                Box::new(|| {}),
                &mut SubscribeContext::new(),
            )
        };
        let mut reader = subscribe();
        f.put(10);
        f.publish();
        reader.visit_chain_inputs(&mut |_, p| p.as_breaking().unwrap().recovered());
        advance_drive(&mut reader);
        f.put(50);
        f.publish();
        let mut later = subscribe();
        later.visit_chain_inputs(&mut |_, p| p.as_breaking().unwrap().recovered());
        advance_drive(&mut later);
        f.put(90);
        f.publish();
        let mut total = 0;
        for (driver, tick, expected) in [(&reader, 1, 10), (&later, 2, 50)] {
            let mut saved = None;
            driver.visit_chain_inputs(&mut |_, p| {
                let mut reserve = p
                    .as_breaking()
                    .unwrap()
                    .reserve_checkpoint(checkpoint::Reservation::Independent)
                    .unwrap();
                saved = Some(reserve());
            });
            let (bytes, guards) = saved.unwrap()().whole();
            let restored = subscribe();
            restored.visit_chain_inputs(&mut |_, p| {
                let b = p.as_breaking().unwrap();
                b.restore(
                    &bytes,
                    &checkpoint::decode::<Vec<TileGuard>>("guards", &guards),
                );
                {
                    let store = f.cell.read();
                    let state = store.as_transaction_store().unwrap().state.lock().unwrap();
                    b.restore_attempts(&state.engine.read().unwrap());
                }
                b.recovered();
            });
            let tile = crate::interpreter::dispatcher::read_for_test(
                &*restored,
                restored.tiling().universal_guard(),
            );
            let (row, fields) = driver_row(&tile, &attempt_key(0, &pos(0), &pos(tick)));
            let Tile::Scalar(ColumnValue::Changes(column)) = &fields[&tuple_field(0)] else {
                panic!("the first parameter holds shared roots")
            };
            let ChangeRow::Snapshot(root) = &column.rows[row] else {
                panic!("the restored attempt has a snapshot")
            };
            assert_eq!(
                root.get(&int(0)),
                Some(&int(expected)),
                "each driver reads the shared entry at its own tick"
            );
            total += bytes.len();
        }
        total
    }
    assert_eq!(
        capture(2),
        capture(4096),
        "the number of map entries does not affect the driver record size"
    );
}
