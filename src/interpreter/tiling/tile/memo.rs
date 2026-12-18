//! Insert-only writes to a memo's materialized tile.
use super::*;
use crate::interpreter::{Projection, tile_operators::guard_minus};

// A broad delivery may inspect prior coverage once. Reading this same cache a
// second time inside the direct calculation would reintroduce the snapshot fallback.
// Track the tile on its worker thread; input tiles and the test oracle are independent.
#[cfg(test)]
thread_local! {
    static MIXED_ROWS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static OPEN_FIELD_APPENDS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static CACHE_SNAPSHOTS: std::cell::Cell<Option<(*const Tile, bool)>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
struct CacheSnapshotCheck(Option<(*const Tile, bool)>);

#[cfg(test)]
impl CacheSnapshotCheck {
    fn enter(cache: &Tile) -> Self {
        Self(CACHE_SNAPSHOTS.replace(Some((cache, false))))
    }
}

#[cfg(test)]
impl Drop for CacheSnapshotCheck {
    fn drop(&mut self) {
        CACHE_SNAPSHOTS.set(self.0);
    }
}

#[cfg(test)]
pub(super) fn check_cache_snapshot(tile: &Tile) {
    if let Some((cache, already_read)) = CACHE_SNAPSHOTS.get()
        && std::ptr::eq(cache, tile)
    {
        assert!(
            !already_read,
            "memo append took two whole-cache snapshots to produce a delta"
        );
        CACHE_SNAPSHOTS.set(Some((cache, true)));
    }
}

impl Tile {
    /// Materialize a delivery and return the newly completed region. Reclaimed
    /// regions are excluded even when a later statement covers them. Below two or more
    /// collection levels, a record delivery carries all its unreleased scalar siblings or none.
    pub(crate) fn append(
        &mut self,
        mut incoming: Tile,
        projection: &Projection,
        tiling: &Tiling,
        released: &TileGuard,
    ) -> TileGuard {
        #[cfg(test)]
        let before = self.to_guard(tiling).union(released);
        #[cfg(test)]
        let snapshots = CacheSnapshotCheck::enter(self);
        // A direct insertion bypasses Tile::merge. Record only this delivery's evidence.
        incoming.state_held_complete(tiling);
        let delta = self.append_direct(incoming, projection, tiling, released);
        #[cfg(debug_assertions)]
        debug_assert_eq!(
            self.unstated_complete_paths(tiling),
            None,
            "a memo reader can observe completion before release: {self:?}"
        );
        #[cfg(test)]
        {
            drop(snapshots);
            // Whole-cache reads are an independent oracle for all the direct append paths.
            let after = self.to_guard(tiling).union(released);
            let expected = guard_minus(&after, &before);
            assert!(
                delta.subsumes(&expected) && expected.subsumes(&delta),
                "memo append must return its exact delta for {projection:?}: returned {delta:?}, expected {expected:?}"
            );
        }
        delta
    }

    fn append_direct(
        &mut self,
        mut incoming: Tile,
        projection: &Projection,
        tiling: &Tiling,
        released: &TileGuard,
    ) -> TileGuard {
        #[cfg(any(test, debug_assertions))]
        self.check_memo_row(
            &incoming,
            Some(0),
            0,
            &mut Vec::new(),
            false,
            Some(released),
        );

        // The fast paths track cells still in the cache. A closing statement can
        // also cover cells the reader previously took and the cache has reclaimed.
        let unreleased = |delta: TileGuard| guard_minus(&delta, released);

        if let (
            Tile::DataFunction {
                codomain,
                domain: existing_keys,
                domain_predicate: before,
                ..
            },
            Tile::DataFunction {
                domain,
                codomain: values,
                domain_predicate: stated,
                ..
            },
        ) = (&*self, &mut incoming)
            && matches!((&**codomain, &**values), (Tile::Scalar(_), Tile::Scalar(_)))
            && codomain.holds_plain_values(existing_keys.len())
            && values.holds_plain_values(domain.len())
        {
            // Scalar rows are final on arrival. Keep that fact in the collection's own
            // statement so a subsequent close can subtract the keys any worker appended.
            let before = before.clone();
            if !values.is_empty() {
                *stated = stated.union(&Predicate::from_column_value_in(domain, tiling.level().0));
            }
            self.append_keys(incoming, true);
            self.close_memo_positions(tiling);
            let after = self.level_statement();
            return unreleased(TileGuard::Function(FunctionGuard::Domain(
                after.minus(&before),
            )));
        }

        if let Some(delta) = self.insert_memo_items(&mut incoming, projection, tiling) {
            return unreleased(delta);
        }

        if projection.names_part_of_values() && incoming.to_guard(tiling).is_empty() {
            // A field release can leave only its enclosing key in an input answer.
            return tiling.empty_guard();
        }

        if let Some(nested) = NestedAppend::prepare(self, &incoming, projection, tiling) {
            if self.can_concatenate_finished_rows(&incoming, projection, tiling) {
                self.append_keys(incoming, true);
            } else if self.append_nested_items(&mut incoming).is_none() {
                self.merge_part(incoming, true);
            }
            self.drop_covered_completion();
            // A read below a newly closed ancestor still needs the child statement from settle.
            return unreleased(nested.settle(self, tiling));
        }

        incoming.state_nested_memo_items(tiling);
        let arrived = incoming.to_guard(tiling);
        let known = self.memo_coverage_for(&arrived, tiling).union(released);
        let nested = nested_answer(&incoming, &arrived, projection);
        let scope = incoming.memo_scope(&arrived, tiling);
        self.merge_stated_part(incoming);
        if let Some(nested) = nested {
            nested.merge_into(self, tiling);
        }
        // A mixed delivery can finish a row using fields already in the cache.
        // Record that evidence before closing a finite outer domain.
        #[cfg(debug_assertions)]
        let mut reference = self.clone();
        self.state_mixed_completion(&scope, tiling);
        #[cfg(debug_assertions)]
        {
            reference.state_held_complete(tiling);
            debug_assert_eq!(*self, reference, "mixed append missed a completed path");
        }
        self.close_memo_positions(tiling);
        // A closure can add a statement without adding a physical item.
        guard_minus(&arrived.union(&self.statements_guard(0)), &known)
    }

    /// Insert new leaf items under their physical parent rows. A repeated parent can
    /// retain just its completion statement after a reader releases its last item.
    fn append_nested_items(&mut self, incoming: &mut Tile) -> Option<()> {
        let (
            Self::DataFunction {
                domain: parents,
                codomain: items,
                domain_predicate: known,
                deleted,
                keys_follow_beneath: follow,
                ..
            },
            Self::DataFunction {
                domain: added_parents,
                codomain: added_items,
                domain_predicate: stated,
                deleted: added_deleted,
                keys_follow_beneath: added_follow,
                ..
            },
        ) = (self, incoming)
        else {
            return None;
        };
        if parents.is_empty()
            || follow != added_follow
            || !deleted.is_empty()
            || !added_deleted.is_empty()
        {
            return None;
        }
        if items.dense_item_runs(parents.len())?
            != added_items.dense_item_runs(added_parents.len())?
        {
            return None;
        }
        let runs = ItemParents::resolve(parents, added_parents)?;
        items.append_item_runs(added_items, &runs)?;
        *known = known.union(stated);
        Some(())
    }

    /// Whole rows whose UInt keys are disjoint from the cache can be concatenated.
    /// Check the physical keys too: an earlier partial delivery may already hold a row.
    fn can_concatenate_finished_rows(
        &self,
        incoming: &Tile,
        projection: &Projection,
        tiling: &Tiling,
    ) -> bool {
        let (
            Self::DataFunction { domain: held, .. },
            Self::DataFunction { domain: added, .. },
            Projection::Keys { level, keys },
        ) = (self, incoming, projection)
        else {
            return false;
        };
        let (Tile::Scalar(ColumnValue::UInts(held)), Tile::Scalar(ColumnValue::UInts(added))) =
            (&**held, &**added)
        else {
            return false;
        };
        if level.index() != 0
            || added.is_empty()
            || !matches!(incoming.to_guard(tiling), TileGuard::Function(FunctionGuard::Domain(ref completed)) if completed == keys)
        {
            return false;
        }
        // A finished region can include keys absent from the incoming tile.
        if let Some(range) = keys.as_uint_range() {
            if range.start() == range.end() {
                let key = range.start();
                return added.iter().all(|added| added == key) && !held.contains(key);
            }
            return added.iter().all(|key| range.contains(key))
                && !held.iter().any(|key| range.contains(key));
        }
        added.iter().all(|&key| keys.contains(&Value::UInt(key)))
            && held.iter().all(|&key| !keys.contains(&Value::UInt(key)))
    }

    /// A guard includes statements without physical rows, but can omit an open
    /// key carrying no releasable values. Either can meet a part already cached.
    fn memo_scope(&self, arrived: &TileGuard, tiling: &Tiling) -> TileGuard {
        match (self, arrived) {
            (Tile::Record { fields, .. }, TileGuard::Record(parts)) => TileGuard::Record(
                fields
                    .iter()
                    .map(|(name, field)| {
                        (
                            name.clone(),
                            field.memo_scope(&parts[name], tiling.field(name)),
                        )
                    })
                    .collect(),
            ),
            (Tile::Union(arms), TileGuard::Union(parts)) => {
                TileGuard::Union(arms.map(|tag, arm| {
                    arm.tile
                        .memo_scope(parts.get(tag).unwrap(), tiling.arm(tag))
                }))
            }
            (
                Tile::DataFunction {
                    domain, codomain, ..
                },
                _,
            ) if codomain.holds_a_level() => {
                let touched = arrived.touched_keys();
                let keys = if touched.is_true() {
                    touched
                } else {
                    touched.union(&outer_row_keys(domain, tiling.level().0))
                };
                TileGuard::Function(FunctionGuard::Domain(keys))
            }
            _ => TileGuard::Scalar(Predicate::False),
        }
    }

    fn state_mixed_completion(&mut self, scope: &TileGuard, tiling: &Tiling) {
        match (self, scope) {
            (Tile::Record { fields, .. }, TileGuard::Record(parts)) => {
                for (name, field) in fields {
                    field.state_mixed_completion(&parts[name], tiling.field(name));
                }
            }
            (Tile::Union(arms), TileGuard::Union(parts)) => {
                for (tag, arm) in arms.iter_mut() {
                    arm.tile
                        .state_mixed_completion(parts.get(tag).unwrap(), tiling.arm(tag));
                }
            }
            (
                tile @ Tile::DataFunction { .. },
                TileGuard::Function(FunctionGuard::Domain(keys)),
            ) => {
                let stated = tile.level_statement();
                if stated.is_true() || keys.is_false() {
                    return;
                }
                let Tile::DataFunction {
                    domain,
                    codomain,
                    deleted,
                    ..
                } = tile
                else {
                    unreachable!()
                };
                if keys.is_true() {
                    #[cfg(test)]
                    MIXED_ROWS.set(MIXED_ROWS.get() + domain.len());
                    tile.state_held_complete(tiling);
                    return;
                }
                // A merge can reorder keys. Resolve indices in the merged domain.
                let mut rows = memo_rows_for(domain, keys);
                #[cfg(test)]
                MIXED_ROWS.set(MIXED_ROWS.get() + rows.len());
                if rows.len() == domain.len() {
                    tile.state_held_complete(tiling);
                    return;
                }
                rows.retain(|&i| !deleted.contains(i) && !stated.contains(&domain.index_at(i)));
                if rows.is_empty() {
                    return;
                }
                let mut selected = Tile::data_function(
                    domain.select_indices(rows.iter().copied(), rows.len()),
                    Box::new(codomain.select_rows(&rows)),
                    stated,
                    BitSet::new(),
                );
                selected.state_held_complete(tiling);
                tile.take_memo_statements(selected);
            }
            _ => {}
        }
    }

    /// A gather retains all original statements and their full key paths. Only
    /// statements can change during the walk, including inside fields and arms.
    fn take_memo_statements(&mut self, selected: Tile) {
        match (self, selected) {
            (
                Tile::DataFunction {
                    domain_predicate,
                    codomain,
                    ..
                },
                Tile::DataFunction {
                    domain_predicate: new,
                    codomain: values,
                    ..
                },
            ) => {
                *domain_predicate = new;
                codomain.take_memo_statements(*values);
            }
            (
                Tile::Record { fields, .. },
                Tile::Record {
                    fields: selected, ..
                },
            ) => {
                for (name, field) in selected {
                    fields.get_mut(&name).unwrap().take_memo_statements(field);
                }
            }
            (Tile::Union(arms), Tile::Union(mut selected)) => {
                for (tag, arm) in selected.iter_mut() {
                    arms.get_mut(tag)
                        .unwrap()
                        .tile
                        .take_memo_statements(arm.tile.take());
                }
            }
            _ => {}
        }
    }

    /// Previously held facts relevant to this delivery or a row end it can establish.
    /// Statements may cover absent rows and so are retained even for an empty selection.
    fn memo_coverage_for(&self, arrived: &TileGuard, ty: &Tiling) -> TileGuard {
        if let (Tile::Record { fields, .. }, Tiling::Record(types), TileGuard::Record(parts)) =
            (self, ty, arrived)
        {
            return TileGuard::Record(
                fields
                    .iter()
                    .map(|(name, field)| {
                        let ty = &types[name];
                        let known = match parts.get(name) {
                            Some(part) if !part.is_empty() => field.memo_coverage_for(part, ty),
                            _ => field.statements_guard(0),
                        };
                        (name.clone(), known)
                    })
                    .collect(),
            );
        }
        let Tile::DataFunction {
            domain, codomain, ..
        } = self
        else {
            return self.to_guard(ty);
        };
        let touched = arrived.touched_keys();
        if touched.is_true()
            || self
                .level_statement()
                .union(&touched)
                .covers_extent(ty.domain_extent().as_ref())
        {
            return self.to_guard(ty);
        }
        let selected = memo_rows_for(domain, &touched);
        if selected.is_empty() {
            return self.statements_guard(0);
        }
        let rows = Tile::data_function(
            domain.select_indices(selected.iter().copied(), selected.len()),
            Box::new(codomain.select_rows(&selected)),
            self.level_statement(),
            Default::default(),
        );
        rows.to_guard(ty).union(&self.statements_guard(0))
    }

    fn state_nested_memo_items(&mut self, tiling: &Tiling) {
        let nested_scalars = |tile: &Tile| {
            tile.innermost_depth().is_some_and(|d| d > 0)
                && matches!(tile.deepest_values(), Tile::Scalar(_))
        };
        if let Tile::DataFunction {
            codomain, domain, ..
        } = self
            && let Tile::Record { fields, .. } = &mut **codomain
        {
            let (key_extent, values) = tiling.level();
            let mut paths = None;
            for (name, field) in fields.iter_mut().filter(|(_, v)| nested_scalars(v)) {
                let rows = paths.get_or_insert_with(|| {
                    (0..domain.len())
                        .map(|i| vec![domain.index_at(i)])
                        .collect::<Vec<_>>()
                });
                field.state_held_values_under(rows, values.field(name), &[key_extent]);
            }
        } else if nested_scalars(self) {
            self.state_held_values_complete(tiling);
        }
    }

    fn close_memo_positions(&mut self, tiling: &Tiling) {
        for depth in (0..tiling.levels()).rev() {
            let level = CurryLevel::new(depth);
            if let Some(closed) = position_closure(self.values_at(level), tiling.values_at(level))
                && let Tile::DataFunction {
                    domain_predicate, ..
                } = self.values_at_mut(level)
            {
                *domain_predicate = closed;
            }
        }
    }

    /// Validate a delivery before mutating the cache. A repeated parent can carry new
    /// children or only a completion statement. A settled leaf can carry no second value,
    /// and a previously closed group can acquire no key, even one with an empty collection.
    #[cfg(any(test, debug_assertions))]
    fn check_memo_row(
        &self,
        incoming: &Tile,
        cached_row: Option<usize>,
        row: usize,
        path: &mut Vec<Value>,
        closed: bool,
        released: Option<&TileGuard>,
    ) {
        let release = released.map(|guard| super::super::guard::Parts::of(Some(guard)));
        match (self, incoming) {
            (
                Self::DataFunction {
                    domain, codomain, ..
                },
                Self::DataFunction {
                    domain: added,
                    codomain: values,
                    ..
                },
            ) => {
                let (begin, end) = incoming.row_run(row);
                if begin == end {
                    return;
                }
                let (from, to) = cached_row.map(|i| self.row_run(i)).unwrap_or_default();
                let existing: HashMap<_, _> = (from..to).map(|i| (domain.index_at(i), i)).collect();
                let statement = self.level_statement();
                let mut seen = HashSet::new();
                for i in begin..end {
                    path.push(added.index_at(i));
                    let key = path.last().expect("just appended");
                    let previous = existing.get(key).copied();
                    let final_key = closed || statement.contains_path(path);
                    assert!(
                        seen.insert(key.clone()) && (!final_key || previous.is_some()),
                        "memo received a value for an already completed key at {path:?}"
                    );
                    codomain.check_memo_row(
                        values,
                        previous,
                        i,
                        path,
                        final_key,
                        release.as_ref().and_then(|p| p.codomain.as_ref()),
                    );
                    path.pop();
                }
            }
            (
                Self::Record { fields, absent },
                Self::Record {
                    fields: added,
                    absent: missing,
                },
            ) => {
                // An empty record is a complete value carried by its enclosing key.
                if fields.is_empty() && !path.is_empty() {
                    assert!(
                        cached_row.is_none() && !closed,
                        "memo received a value for an already completed key at {path:?}"
                    );
                }
                let physical = |field: &Tile, absent: Option<&BitSet>, i: usize| {
                    if let Some(bits) = absent {
                        if bits.contains(i) {
                            return None;
                        }
                        let i = i - bits.iter().take_while(|&r| r < i).count();
                        return (i < field.rows()).then_some(i);
                    }
                    (i < field.rows()).then_some(i)
                };
                let released_fields = release.as_ref().and_then(|p| p.record.as_ref());
                if path.len() >= 2 {
                    // Readers can release an unused field before the item reaches this Memo.
                    // Among the remaining scalar siblings a delivery carries all or none.
                    let mut present = added.iter().filter_map(|(name, value)| {
                        if !matches!(value, Tile::Scalar(_)) {
                            return None;
                        }
                        if let Some(TileGuard::Scalar(rows)) =
                            released_fields.and_then(|f| f.get(name))
                            && TileGuard::leaf_rows(rows).contains_path(path)
                        {
                            return None;
                        }
                        Some(physical(value, missing.get(name), row).is_some())
                    });
                    if let Some(first) = present.next() {
                        assert!(
                            present.all(|here| here == first),
                            "memo needs direct delta support for split scalar fields of a nested record at {path:?}"
                        );
                    }
                }
                for (name, value) in added {
                    if let Some(at) = physical(value, missing.get(name), row) {
                        let old = &fields[name];
                        let cached = cached_row.and_then(|i| physical(old, absent.get(name), i));
                        old.check_memo_row(
                            value,
                            cached,
                            at,
                            path,
                            closed,
                            released_fields.and_then(|f| f.get(name)),
                        );
                    }
                }
            }
            (Self::Union(arms), Self::Union(added)) => {
                for (tag, arm) in added.iter() {
                    if let Ok(at) = arm.rows.binary_search(&row) {
                        let old = arms.get(tag).expect("memo and input share a tiling");
                        let cached = cached_row.and_then(|r| old.rows.binary_search(&r).ok());
                        if let Some(r) = cached_row {
                            assert!(
                                cached.is_some()
                                    || arms
                                        .values()
                                        .all(|other| other.rows.binary_search(&r).is_err()),
                                "memo received a different tag for a previously delivered key at \
                                 {path:?}"
                            );
                        }
                        old.tile.check_memo_row(
                            &arm.tile,
                            cached,
                            at,
                            path,
                            closed,
                            release.as_ref().and_then(|p| p.union.as_ref()?.get(tag)),
                        );
                        break;
                    }
                }
            }
            _ if !path.is_empty() && row < incoming.rows() => {
                let already_final =
                    cached_row.is_some_and(|i| i < self.rows() && self.finished_field_at(i));
                assert!(
                    !closed && !already_final,
                    "memo received a value for an already completed key at {path:?}"
                );
            }
            _ => {}
        }
    }

    /// Append complete items to a collection field of existing outer rows.
    /// The projection guarantees that no sibling field contributed data or completeness.
    fn insert_memo_items(
        &mut self,
        incoming: &mut Tile,
        projection: &Projection,
        tiling: &Tiling,
    ) -> Option<TileGuard> {
        let name = projected_field(projection)?;
        let Tile::DataFunction {
            domain: parents,
            domain_predicate: closed_parents,
            codomain,
            keys_follow_beneath: follow,
            ..
        } = self
        else {
            return None;
        };
        let Tile::DataFunction {
            domain: added_parents,
            codomain: added_record,
            keys_follow_beneath: added_follow,
            domain_predicate: added_complete,
            ..
        } = incoming
        else {
            return None;
        };
        if !added_complete.is_false() || follow != added_follow {
            return None;
        }
        let (
            Tile::Record { fields, .. },
            Tile::Record {
                fields: added_fields,
                ..
            },
        ) = (codomain.as_mut(), added_record.as_mut())
        else {
            return None;
        };
        let existing = fields.get_mut(name)?;
        let addition = added_fields.get_mut(name)?;
        if existing.dense_item_runs(parents.len())?
            != addition.dense_item_runs(added_parents.len())?
        {
            return None;
        }
        let runs = ItemParents::resolve(parents, added_parents)?;
        let (parent_domain, values) = tiling.level();
        let field_tiling = values.field(name);
        let statement = addition.level_statement();
        let affected = runs.affected_row(&statement, parent_domain);
        let arrived = existing.memo_item_delta(
            &runs,
            addition,
            closed_parents,
            affected,
            field_tiling,
            parent_domain,
        )?;
        existing.append_item_runs(addition, &runs)?;
        let completion = runs.completion(existing, affected, &statement, parent_domain);
        let items = TileGuard::Function(FunctionGuard::Domain(arrived));
        Some(self.finish_field(tiling, name, items, completion))
    }

    /// Both direct item inserts and nested appends deliver a field delta. Only
    /// that field can finish a record, including via a statement with no physical keys.
    fn finish_field(
        &mut self,
        tiling: &Tiling,
        name: &SmolStr,
        field: TileGuard,
        completion: FieldCompletion,
    ) -> TileGuard {
        let TileGuard::Record(mut fields) = tiling.values_at(CurryLevel::new(1)).empty_guard()
        else {
            unreachable!()
        };
        fields.insert(name.clone(), field);
        let delta =
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(fields))));
        let complete = match completion {
            FieldCompletion::Open => {
                #[cfg(test)]
                OPEN_FIELD_APPENDS.set(OPEN_FIELD_APPENDS.get() + 1);
                #[cfg(debug_assertions)]
                debug_assert!(
                    self.level_statement().subsumes(&self.complete_keys(tiling)),
                    "an open field cannot complete a new record"
                );
                return delta;
            }
            FieldCompletion::Closed(keys) if self.siblings_complete(name) => {
                self.level_statement().union(&keys)
            }
            FieldCompletion::Closed(keys) => self.complete_field_rows(&keys, tiling),
            FieldCompletion::Check(rows) => self.complete_selected_records(rows, tiling),
        };
        #[cfg(debug_assertions)]
        {
            let expected = self.complete_keys(tiling);
            debug_assert!(
                complete.subsumes(&expected) && expected.subsumes(&complete),
                "incremental field completion disagrees with complete_keys: {complete:?} vs {expected:?}"
            );
        }
        let Tile::DataFunction {
            domain_predicate, ..
        } = self
        else {
            unreachable!()
        };
        if !complete.is_true() && complete.covers_extent(tiling.domain_extent().as_ref()) {
            let rest = Predicate::True.minus(&complete);
            *domain_predicate = Predicate::True;
            return delta.union(&TileGuard::Function(FunctionGuard::Domain(rest)));
        }
        *domain_predicate = complete;
        delta
    }

    /// The keys whose records are complete among those `keys` names. `tiling` is the collection's
    /// own.
    fn complete_field_rows(&self, keys: &Predicate, tiling: &Tiling) -> Predicate {
        let Tile::DataFunction { domain, .. } = self else {
            unreachable!()
        };
        let rows = memo_rows_for(domain, keys);
        self.complete_selected_records(rows, tiling)
    }

    /// Check only changed records. A released field packs its remaining values, so
    /// select the records together with their absence masks before checking them. `tiling` is
    /// the collection's own.
    fn complete_selected_records(&self, mut rows: Vec<usize>, tiling: &Tiling) -> Predicate {
        let Tile::DataFunction {
            domain,
            codomain,
            deleted,
            ..
        } = self
        else {
            unreachable!()
        };
        let stated = self.level_statement();
        rows.retain(|&row| !deleted.contains(row) && !stated.contains(&domain.index_at(row)));
        if rows.is_empty() {
            return stated;
        }
        let (key_extent, values) = tiling.level();
        let paths: Vec<_> = rows.iter().map(|&row| vec![domain.index_at(row)]).collect();
        let complete = codomain.select_rows(&rows).rows_complete(&paths, values);
        let closed: Vec<_> = rows
            .into_iter()
            .zip(complete)
            .filter_map(|(row, ready)| ready.then_some(row))
            .collect();
        stated.union(&selected_outer_keys(domain, &closed, key_extent))
    }

    /// A closed field finishes its records immediately if every sibling is present
    /// and complete throughout the column. Otherwise check the affected records.
    fn siblings_complete(&self, name: &SmolStr) -> bool {
        let Tile::DataFunction {
            domain,
            codomain,
            deleted,
            ..
        } = self
        else {
            unreachable!()
        };
        let Tile::Record { fields, absent } = &**codomain else {
            unreachable!()
        };
        deleted.is_empty()
            && absent.is_empty()
            && fields.iter().all(|(other, field)| {
                other == name || (field.rows() == domain.len() && field.is_complete_column())
            })
    }

    /// Dense, insert-only leaves can share the same physical append under a projected
    /// record field or directly under a collection.
    fn dense_item_runs(&self, parent_count: usize) -> Option<KeysFollow> {
        let Tile::DataFunction {
            domain,
            codomain,
            row_starts,
            deleted,
            keys_follow_beneath,
            ..
        } = self
        else {
            return None;
        };
        (row_starts.len() == parent_count
            && deleted.is_empty()
            && codomain.holds_plain_values(domain.len())
            && !codomain.has_absent_fields())
        .then_some(*keys_follow_beneath)
    }

    /// Append each incoming run to its existing parent, preserving the cached parent order.
    /// A missing parent leaves both tiles untouched so the caller can align whole rows.
    fn append_item_runs(&mut self, addition: &mut Tile, runs: &ItemParents<'_>) -> Option<()> {
        let (parents, added_parents) = (runs.cached, runs.added);
        let Tile::DataFunction {
            domain,
            codomain,
            row_starts,
            domain_predicate,
            ..
        } = self
        else {
            return None;
        };
        let Tile::DataFunction {
            domain: keys,
            codomain: values,
            row_starts: added_starts,
            domain_predicate: stated,
            ..
        } = addition
        else {
            return None;
        };
        if added_parents.is_empty() {
            *domain_predicate = domain_predicate.union(stated);
            return Some(());
        }
        if parents == added_parents && domain.is_empty() {
            // The previous items have been released. The new columns already have
            // exactly the cache's row order, including empty runs.
            std::mem::swap(row_starts, added_starts);
            std::mem::swap(domain, keys);
            std::mem::swap(codomain, values);
        } else if let Some(row) = runs.single {
            if !keys.is_empty() {
                let end = row_starts.get(row + 1).copied().unwrap_or(domain.len());
                domain.insert_column(end, *keys.clone());
                codomain.insert_plain_rows(end, values);
                for offset in &mut row_starts[row + 1..] {
                    *offset += keys.len();
                }
            }
        } else {
            // Resolve every parent before changing either tile. A new parent needs
            // whole-row alignment, including any sibling record fields.
            let mut incoming: HashMap<_, _> = (0..added_parents.len())
                .map(|r| {
                    (
                        added_parents.index_at(r),
                        level_run(added_starts, r, keys.len()),
                    )
                })
                .collect();
            let runs: Vec<_> = (0..parents.len())
                .map(|r| incoming.remove(&parents.index_at(r)).unwrap_or_default())
                .collect();
            if !incoming.is_empty() {
                return None;
            }
            if !keys.is_empty() {
                // Gather the old run followed by the new run for each parent. Moving
                // each suffix separately would copy the same later rows repeatedly.
                let old_len = domain.len();
                let mut order = Vec::with_capacity(old_len + keys.len());
                for (r, (from, to)) in runs.into_iter().enumerate() {
                    let (start, end) = level_run(row_starts, r, old_len);
                    row_starts[r] = order.len();
                    order.extend(start..end);
                    order.extend(old_len + from..old_len + to);
                }
                domain.extend_from(keys);
                codomain.insert_plain_rows(old_len, values);
                **domain = domain.select_indices(order.iter().copied(), order.len());
                **codomain = codomain.select_rows(&order);
            }
        }
        *domain_predicate = domain_predicate.union(stated);
        Some(())
    }

    /// Compute the delta of a dense, single-assignment item column before inserting it.
    /// `tiling` is this item collection's own, and `parent_domain` the key extent of the
    /// parents its rows stand under.
    fn memo_item_delta(
        &self,
        runs: &ItemParents<'_>,
        addition: &Tile,
        closed_parents: &Predicate,
        affected: Option<usize>,
        tiling: &Tiling,
        parent_domain: &Extent,
    ) -> Option<Predicate> {
        let (parents, added_parents) = (runs.cached, runs.added);
        let Tile::DataFunction {
            domain,
            domain_predicate: known,
            ..
        } = self
        else {
            return None;
        };
        let Tile::DataFunction {
            domain_predicate: stated,
            ..
        } = addition
        else {
            return None;
        };
        // Items are single-assignment. Only a completion statement can also name
        // previously appended items (including a peer's items awaiting input release).
        let paths = |column: &Tile| {
            (0..column.len())
                .map(|i| vec![column.index_at(i)])
                .collect::<Vec<_>>()
        };
        let key_extent = tiling.level().0;
        let mut end = stated.minus(known).minus(&closed_parents.descend(1));
        if !end.is_false() && !domain.is_empty() {
            let held = if let Some(row) = affected {
                let (start, stop) = self.row_run(row);
                let keys = domain.select_indices(start..stop, stop - start);
                Predicate::qualified(
                    Predicate::point_in(parents.index_at(row), parent_domain),
                    Predicate::from_column_value_in(&keys, key_extent),
                )
            } else {
                self.unstated_held_keys(&paths(parents), key_extent, &[parent_domain])
            };
            end = end.minus(&held);
        }
        Some(
            addition
                .unstated_held_keys(&paths(added_parents), key_extent, &[parent_domain])
                .union(&end),
        )
    }

    /// Insert a dense run of plain values in each of its columns at the same offset.
    fn insert_plain_rows(&mut self, at: usize, incoming: &Tile) {
        match (self, incoming) {
            (column @ Self::Scalar(_), added @ Self::Scalar(_)) => {
                column.insert_column(at, added.clone())
            }
            (Self::Record { fields, .. }, Self::Record { fields: added, .. }) => {
                for (name, values) in added {
                    fields
                        .get_mut(name)
                        .expect("same record shape")
                        .insert_plain_rows(at, values);
                }
            }
            _ => unreachable!("a plain value is a scalar or a record of plain values"),
        }
    }
}

/// Records keep their collection depth through both fields and variant arms.
/// The single field of existing or arriving outer rows named by an exact pull.
fn projected_field(projection: &Projection) -> Option<&SmolStr> {
    let Projection::Within {
        level: CurryLevel::OUTERMOST,
        values,
        ..
    } = projection
    else {
        return None;
    };
    let Projection::Fields { fields, rest } = values.as_ref() else {
        return None;
    };
    if fields.len() != 1 || **rest != Projection::Nothing {
        return None;
    }
    fields.first_key_value().map(|(name, _)| name)
}

/// One chain of nested collections, optionally rooted in a projected customer field.
/// Its statements use full key paths even inside a record.
struct NestedAppend<'a> {
    field: Option<&'a SmolStr>,
    tiling: &'a Tiling,
    previous: Predicate,
    /// Each level carries its completion statement and the parent paths in this delivery.
    levels: Vec<(Predicate, MemoRows)>,
}

impl<'a> NestedAppend<'a> {
    fn prepare(
        cache: &Tile,
        input: &Tile,
        projection: &'a Projection,
        tiling: &'a Tiling,
    ) -> Option<Self> {
        let field = projected_field(projection);
        let (chain, old, ty, rows, outer_closed) = if let Some(name) = field {
            let Tile::DataFunction {
                domain,
                codomain,
                domain_predicate,
                ..
            } = input
            else {
                return None;
            };
            let Tile::Record { fields, .. } = &**codomain else {
                return None;
            };
            let Tile::Record {
                fields: previous, ..
            } = cache.values_at(CurryLevel::new(1))
            else {
                return None;
            };
            let Tiling::Record(types) = tiling.values_at(CurryLevel::new(1)) else {
                return None;
            };
            if !domain_predicate.is_false() {
                return None;
            }
            (
                fields.get(name)?,
                previous.get(name)?,
                types.get(name)?,
                MemoRows::Outer(domain.clone()),
                cache.level_statement(),
            )
        } else {
            (
                input,
                cache,
                tiling,
                MemoRows::Paths(vec![Vec::new()]),
                Predicate::False,
            )
        };
        let levels = ty.levels();
        if levels < 2 || !matches!(ty.deepest_values(), Tiling::Scalar(_)) {
            return None;
        }
        // The domains a row path at each depth of the chain runs through: a projected field's
        // rows stand under the customer keys, and the chain's own levels follow.
        let outer: Vec<&Extent> = field.map(|_| tiling.level().0).into_iter().collect();
        let chain_levels = ty.level_domains();
        let leaf = CurryLevel::new(levels - 1);
        let mut evidence = Vec::with_capacity(levels);
        let mut parents = rows;
        for depth in 0..levels {
            let node = chain.values_at(CurryLevel::new(depth));
            let mut stated = node.level_statement();
            if depth == leaf.index() {
                // A bare key awaiting a value cannot be recorded as a final scalar.
                let Tile::DataFunction {
                    domain, codomain, ..
                } = node
                else {
                    unreachable!()
                };
                let Tile::DataFunction {
                    domain: held,
                    codomain: values,
                    ..
                } = old.values_at(leaf)
                else {
                    unreachable!()
                };
                if !codomain.holds_plain_values(domain.len())
                    || !values.holds_plain_values(held.len())
                {
                    return None;
                }
                let above = [outer.as_slice(), &chain_levels[..depth]].concat();
                let key_extent = chain_levels[depth];
                let held = match &parents {
                    MemoRows::Outer(keys) => {
                        let [outer_domain] = above.as_slice() else {
                            unreachable!("outer rows are one key deep: {above:?}")
                        };
                        node.unstated_held_keys_by(
                            keys.len(),
                            |stated, i| stated.within(&[keys.index_at(i)], 0),
                            |rows| selected_outer_keys(keys, rows, outer_domain),
                            key_extent,
                        )
                    }
                    MemoRows::Paths(paths) => node.unstated_held_keys(paths, key_extent, &above),
                };
                stated = stated.union(&held);
            }
            let children = if depth < leaf.index() {
                if depth == 0 && field.is_none() {
                    MemoRows::outer(node)
                } else {
                    MemoRows::Paths(node.key_paths(&parents.paths_for_children()))
                }
            } else {
                MemoRows::Paths(Vec::new())
            };
            evidence.push((stated, parents));
            parents = children;
        }
        Some(Self {
            field,
            tiling: ty,
            previous: old.completion_at(leaf).union(&outer_closed.descend(levels)),
            levels: evidence,
        })
    }

    fn settle(self, cache: &mut Tile, root_tiling: &Tiling) -> TileGuard {
        let Self {
            field,
            tiling,
            previous,
            levels,
        } = self;
        let (chain, parents) = if let Some(name) = field {
            let Tile::DataFunction {
                domain, codomain, ..
            } = cache
            else {
                unreachable!()
            };
            let Tile::Record { fields, .. } = &mut **codomain else {
                unreachable!()
            };
            (fields.get_mut(name).unwrap(), Some(&*domain))
        } else {
            (&mut *cache, None)
        };
        let leaf = CurryLevel::new(levels.len() - 1);
        // The domains of the paths `closed_memo_rows` names: a projected field's rows stand under
        // the customer keys, and the chain's own levels follow.
        let outer: Vec<&Extent> = field.map(|_| root_tiling.level().0).into_iter().collect();
        let path_levels = [outer.as_slice(), &tiling.level_domains()].concat();
        let mut from_children = Predicate::False;
        let mut delta = Predicate::False;
        for (depth, (arrived, rows)) in levels.into_iter().enumerate().rev() {
            let level = CurryLevel::new(depth);
            let mut changed = arrived.union(&from_children);
            let ext = tiling.values_at(level).domain_extent();
            let mut stated = chain.values_at(level).level_statement().union(&changed);
            // A statement covering the entire finite extent at a root-chain level
            // also covers future groups. An exact field delivery is scoped to its rows.
            if field.is_none() && stated.covers_extent(ext.as_ref()) {
                stated = Predicate::True;
            }
            if stated.is_true() {
                // Merging a following child can also make the level universal.
                changed = Predicate::True;
            }
            let closed = if depth == 0 && field.is_none() {
                Predicate::False
            } else {
                closed_memo_rows(
                    chain,
                    parents.map(|v| &**v),
                    depth,
                    &changed,
                    &stated,
                    ext.as_ref(),
                    rows,
                    &path_levels,
                )
            };
            let Tile::DataFunction {
                domain_predicate, ..
            } = chain.values_at_mut(level)
            else {
                unreachable!()
            };
            *domain_predicate = stated;
            if depth == 0 {
                let covered = closed.descend(1);
                *domain_predicate = domain_predicate.union(&covered);
                changed = changed.union(&covered);
            }
            delta = delta.union(&changed.descend(leaf.index() - depth));
            from_children = closed;
        }
        let new = delta.minus(&previous);
        let guard = leaf.wrap_guard(TileGuard::Function(FunctionGuard::Domain(new)));
        if let Some(name) = field {
            let completion = if from_children.is_false() {
                FieldCompletion::Open
            } else {
                FieldCompletion::Closed(from_children)
            };
            cache.finish_field(root_tiling, name, guard, completion)
        } else {
            // Keep whole rows in their canonical, shallow representation.
            Projection::of(&guard)
                .expect("a chain of collection keys")
                .guard(tiling)
        }
    }
}

/// Keep the delivery's outer keys across the consuming append. Below that level
/// the same key can occur under different parents, so keep qualified paths.
enum MemoRows {
    Outer(Box<Tile>),
    Paths(Vec<Vec<Value>>),
}

impl MemoRows {
    fn outer(node: &Tile) -> Self {
        let Tile::DataFunction { domain, .. } = node else {
            unreachable!()
        };
        Self::Outer(domain.clone())
    }

    fn paths_for_children(&self) -> Cow<'_, [Vec<Value>]> {
        match self {
            Self::Outer(keys) => {
                Cow::Owned((0..keys.len()).map(|i| vec![keys.index_at(i)]).collect())
            }
            Self::Paths(paths) => Cow::Borrowed(paths),
        }
    }

    /// The rows as a predicate over their paths, which run through levels whose domains are
    /// `levels`, outermost first.
    fn keys(&self, levels: &[&Extent]) -> Predicate {
        match self {
            Self::Outer(keys) => outer_row_keys(keys, levels[0]),
            Self::Paths(paths) => Predicate::union_all(
                paths
                    .iter()
                    .map(|p| Predicate::exactly_in(p, levels))
                    .collect(),
            ),
        }
    }
}

/// What a projected field append establishes about its enclosing records.
enum FieldCompletion {
    Open,
    Closed(Predicate),
    Check(Vec<usize>),
}

/// Resolve a single physical parent once, before computing the delta or moving items.
/// Multi-row insertion aligns all runs together.
struct ItemParents<'a> {
    cached: &'a Tile,
    added: &'a Tile,
    single: Option<usize>,
}

impl<'a> ItemParents<'a> {
    fn resolve(cached: &'a Tile, added: &'a Tile) -> Option<Self> {
        let single = match added.as_single() {
            Some(key) => Some(find_parent(cached, &key)?),
            None => None,
        };
        Some(Self {
            cached,
            added,
            single,
        })
    }

    /// The delivery can state more than its physical rows. A single row suffices
    /// only when it also covers the entire statement.
    /// `parent_domain` is the key extent of the parents.
    fn affected_row(&self, stated: &Predicate, parent_domain: &Extent) -> Option<usize> {
        if stated.is_false() {
            return self.single;
        }
        let (scope, _) = stated.split_qualification();
        let row = if self.added.is_empty() {
            if let Some(key) = scope.single_interval_value() {
                return find_parent(self.cached, key);
            }
            (0..self.cached.len()).find(|&i| scope.contains(&self.cached.index_at(i)))?
        } else {
            self.single?
        };
        Predicate::point_in(self.cached.index_at(row), parent_domain)
            .subsumes(scope)
            .then_some(row)
    }

    /// `parent_domain` is the key extent of the parents.
    fn completion(
        &self,
        field: &Tile,
        affected: Option<usize>,
        statement: &Predicate,
        parent_domain: &Extent,
    ) -> FieldCompletion {
        let Tile::DataFunction {
            domain,
            domain_predicate,
            ..
        } = field
        else {
            unreachable!()
        };
        if domain_predicate.is_false() && domain.needs_membership_statement() {
            return FieldCompletion::Open;
        }
        if let Some(row) = affected {
            let key = self.cached.index_at(row);
            let here = domain_predicate.within(std::slice::from_ref(&key), 0);
            if here.is_true() {
                return FieldCompletion::Closed(Predicate::point_in(key, parent_domain));
            }
            // No finite run of integer or string keys covers the tail beyond a prefix.
            if domain.needs_membership_statement()
                && (here.is_false() || here.as_at_or_below().is_some())
            {
                return FieldCompletion::Open;
            }
            return FieldCompletion::Check(vec![row]);
        }
        // Physical items and statements can name different parents.
        let present = outer_row_keys(self.added, parent_domain);
        FieldCompletion::Check(
            (0..self.cached.len())
                .filter(|&row| {
                    let key = self.cached.index_at(row);
                    present.contains(&key) || !statement.within(&[key], 0).is_false()
                })
                .collect(),
        )
    }
}

fn memo_rows_for(domain: &Tile, keys: &Predicate) -> Vec<usize> {
    if let Some(key) = keys.single_interval_value() {
        find_parent(domain, key).into_iter().collect()
    } else {
        (0..domain.len())
            .filter(|&row| keys.contains(&domain.index_at(row)))
            .collect()
    }
}

fn find_parent(parents: &Tile, key: &Value) -> Option<usize> {
    match (parents, key) {
        (Tile::Scalar(ColumnValue::UInts(column)), Value::UInt(k)) => {
            column.iter().position(|v| v == k)
        }
        (Tile::Scalar(ColumnValue::Ints(column)), Value::Int(k)) => {
            column.iter().position(|v| &v == k)
        }
        (Tile::Scalar(ColumnValue::Strings(column)), Value::String(k)) => {
            column.iter().position(|v| v == k)
        }
        _ => (0..parents.len()).find(|&i| &parents.index_at(i) == key),
    }
}

/// The keys of the column `keys`, of the domain `domain`.
fn outer_row_keys(keys: &Tile, domain: &Extent) -> Predicate {
    match keys {
        Tile::Scalar(ColumnValue::Ints(_) | ColumnValue::UInts(_)) => {
            Predicate::from_column_value_in(keys, domain)
        }
        _ => Predicate::union_all(
            (0..keys.len())
                .map(|i| Predicate::point_in(keys.index_at(i), domain))
                .collect(),
        ),
    }
}

fn selected_outer_keys(keys: &Tile, indices: &[usize], domain: &Extent) -> Predicate {
    // All callers select each input row at most once.
    if indices.len() == keys.len() {
        outer_row_keys(keys, domain)
    } else {
        outer_row_keys(
            &keys.select_indices(indices.iter().copied(), indices.len()),
            domain,
        )
    }
}

fn closed_outer_keys(keys: &Tile, closes: impl Fn(&[Value]) -> bool, domain: &Extent) -> Predicate {
    let rows: Vec<_> = (0..keys.len())
        .filter(|&i| closes(&[keys.index_at(i)]))
        .collect();
    selected_outer_keys(keys, &rows, domain)
}

/// Rows whose children now cover their extent. Usually the input identifies all
/// candidates. A statement of absence may carry no physical rows: look those up
/// in the cache, following only branches reached by the statement. `levels` holds the domains of
/// the rows' paths, outermost first: the parents' domain where there are parents, then the
/// chain's levels.
#[expect(
    clippy::too_many_arguments,
    reason = "the chain, its rows and their domains are one walk's inputs"
)]
fn closed_memo_rows(
    chain: &Tile,
    parents: Option<&Tile>,
    depth: usize,
    changed: &Predicate,
    stated: &Predicate,
    extent: Option<&Extent>,
    supplied: MemoRows,
    levels: &[&Extent],
) -> Predicate {
    if changed.is_false() {
        return Predicate::False;
    }
    let level = CurryLevel::new(depth + usize::from(parents.is_some()));
    let affected = Projection::keys_at(level, changed.clone()).above(level);
    let present = supplied.keys(levels);
    let closes = |path: &[Value]| {
        !changed.within(path, 0).is_false() && stated.within(path, 0).covers_extent(extent)
    };
    let mut rows = if affected.minus(&Projection::keys_at(level.enclosing().unwrap(), present))
        == Projection::Nothing
    {
        match supplied {
            MemoRows::Outer(keys) => return closed_outer_keys(&keys, closes, levels[0]),
            MemoRows::Paths(paths) => paths,
        }
    } else if level == CurryLevel::new(1) {
        let Tile::DataFunction { domain, .. } = chain else {
            unreachable!()
        };
        return closed_outer_keys(parents.unwrap_or(domain), closes, levels[0]);
    } else {
        let mut selected: Vec<_> = match parents {
            Some(keys) => (0..keys.len())
                .filter_map(|r| {
                    let path = vec![keys.index_at(r)];
                    (!changed.within(&path, depth).is_false()).then_some((r, path))
                })
                .collect(),
            None => vec![(0, Vec::new())],
        };
        for d in 0..depth {
            let node = chain.values_at(CurryLevel::new(d));
            let Tile::DataFunction { domain, .. } = node else {
                unreachable!()
            };
            let mut next = Vec::new();
            for (row, path) in selected {
                let (start, end) = node.row_run(row);
                for i in start..end {
                    let mut child = path.clone();
                    child.push(domain.index_at(i));
                    if !changed.within(&child, depth - d - 1).is_false() {
                        next.push((i, child));
                    }
                }
            }
            selected = next;
        }
        selected.into_iter().map(|(_, path)| path).collect()
    };
    rows.retain(|path| closes(path));
    MemoRows::Paths(rows).keys(levels)
}

/// The keys a nested answer settled and the parent paths it physically carries.
/// A closure-only answer can also settle a parent held in the cache.
struct NestedAnswer {
    level: CurryLevel,
    keys: Predicate,
    rows: MemoRows,
}

fn nested_answer(input: &Tile, held: &TileGuard, requested: &Projection) -> Option<NestedAnswer> {
    let Tile::DataFunction { codomain, .. } = input else {
        return None;
    };
    if !codomain.is_data_function() {
        return None;
    }
    let paths = Projection::of(held).ok()?;
    let Projection::Keys { level, keys } = &paths else {
        return None;
    };
    if paths.minus(requested) != Projection::Nothing {
        return None;
    }
    let rows = match level.enclosing() {
        Some(CurryLevel::OUTERMOST) => MemoRows::outer(input),
        Some(parent) => MemoRows::Paths(input.paths_at(parent)),
        None => MemoRows::Paths(Vec::new()),
    };
    Some(NestedAnswer {
        level: *level,
        keys: keys.clone(),
        rows,
    })
}

impl NestedAnswer {
    /// Record this answer's completed paths, propagating newly complete child
    /// collections to their enclosing rows before append computes the delta.
    fn merge_into(self, cache: &mut Tile, tiling: &Tiling) {
        let Self {
            mut level,
            keys: mut arrived,
            mut rows,
        } = self;
        loop {
            let node = cache.values_at_mut(level);
            let Tile::DataFunction {
                domain_predicate, ..
            } = node
            else {
                unreachable!()
            };
            *domain_predicate = domain_predicate.union(&arrived);
            let stated = node.level_statement();
            let extent = tiling.values_at(level).domain_extent();
            let Some(parent) = level.enclosing() else {
                if stated.covers_extent(extent.as_ref()) {
                    let Tile::DataFunction {
                        domain_predicate, ..
                    } = cache
                    else {
                        unreachable!()
                    };
                    *domain_predicate = Predicate::True;
                }
                return;
            };
            let already_closed = cache.completion_at(parent);
            arrived = closed_memo_rows(
                cache,
                None,
                level.index(),
                &arrived,
                &stated,
                extent.as_ref(),
                std::mem::replace(&mut rows, MemoRows::Paths(Vec::new())),
                &tiling.level_domains(),
            )
            .minus(&already_closed);
            if arrived.is_false() {
                return;
            }
            level = parent;
        }
    }
}

/// State `tile` complete where it states every key of its outermost collection, a finite range
/// of positions (`Extent::UIntRange`), without stating `True`.
///
/// A pull at some keys states completeness of those keys alone, so a cache merging the answers
/// to pulls at every key states each of them and not the whole. A reader holding the collection
/// beneath a level of its own states that level complete only where the collection states
/// `True`, so the cache states it once it can.
fn position_closure(tile: &Tile, tiling: &Tiling) -> Option<Predicate> {
    let Tile::DataFunction {
        domain,
        codomain,
        domain_predicate,
        ..
    } = tile
    else {
        return None;
    };
    if domain_predicate.is_true() {
        return None;
    }
    // A held row is whole where the levels down to the one beneath state its group whole: the
    // level beneath states nothing of a row its own level states once a merge dropped it
    // (`Tile::drop_covered_completion`), so it is read through `Tile::completion_at`.
    let whole_held: Vec<usize> = match codomain.as_ref() {
        Tile::DataFunction { .. } => {
            let beneath = tile.completion_at(CurryLevel::new(1));
            (0..domain.len())
                .filter(|&row| beneath.within(&[domain.index_at(row)], 0).is_true())
                .collect()
        }
        _ => Vec::new(),
    };
    let whole_rows = (!whole_held.is_empty()).then(|| {
        domain_predicate.union(&Predicate::from_column_value_in(
            &domain.select_indices(whole_held.iter().copied(), whole_held.len()),
            tiling.level().0,
        ))
    });
    if whole_rows
        .as_ref()
        .unwrap_or(domain_predicate)
        .covers_extent(tiling.domain_extent().as_ref())
    {
        Some(Predicate::True)
    } else {
        whole_rows.filter(|rows| rows != domain_predicate)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::tile_operators::guard_minus;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    impl Tile {
        fn append_unreleased(
            &mut self,
            input: Tile,
            projection: &Projection,
            ty: &Tiling,
        ) -> TileGuard {
            self.append(input, projection, ty, &ty.empty_guard())
        }
    }

    fn keyed(values: Tiling) -> Tiling {
        Tiling::data_function(Extent::Base(crate::interpreter::BaseType::UInt), values)
    }

    fn integer() -> Tiling {
        Tiling::cells(Extent::Base(crate::interpreter::BaseType::Int))
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "release requires every complete collection-valued path")]
    fn stated_release_rejects_an_unstated_complete_row() {
        let mut tile = super::super::tests::part_of_row_zero(0, Predicate::True, true);
        tile.remove_guarded_stated(
            TileGuard::Function(FunctionGuard::Domain(Predicate::True)),
            &Tiling::held_by(&tile),
        );
    }

    #[test]
    fn memo_closes_a_finite_domain_when_its_only_row_arrives_complete_in_parts() {
        use super::super::tests::part_of_row_zero;
        use crate::ccl::BaseType;
        use intervalsets::Interval;

        let first = Predicate::point(Value::UInt(0));
        let mut delivery = part_of_row_zero(0, first.clone(), true);
        delivery.merge(
            part_of_row_zero(1, Predicate::True.minus(&first), false),
            &Tiling::held_by(&delivery),
        );
        assert!(
            delivery
                .complete_keys(&Tiling::held_by(&delivery))
                .contains(&Value::UInt(0))
        );
        assert!(!delivery.level_statement().contains(&Value::UInt(0)));

        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let items = Tiling::data_function(Extent::Base(BaseType::UInt), int.clone());
        let ty = Tiling::data_function(
            Extent::UIntRange(Interval::closed(0, 0).into()),
            Tiling::Record([("k".into(), int), ("items".into(), items)].into()),
        );
        let mut cache = ty.empty_tile();
        cache.append(delivery, &Projection::Everything, &ty, &ty.empty_guard());
        assert!(
            cache.is_terminal(&ty),
            "key 0 covers the entire domain: {cache:?}"
        );
    }

    fn customers_tiling(item: Tiling) -> Tiling {
        keyed(Tiling::Record([("history".into(), keyed(item))].into()))
    }

    fn rejects_update(cache: &mut Tile, update: Tile, projection: &Projection, tiling: &Tiling) {
        let before = cache.clone();
        let fail = catch_unwind(AssertUnwindSafe(|| {
            cache.append_unreleased(update, projection, tiling)
        }));
        let error = fail.expect_err("a completed key must reject a second value");
        let message = error
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| error.downcast_ref::<&str>().copied());
        assert!(
            message
                .unwrap_or_default()
                .contains("already completed key")
        );
        assert_eq!(
            *cache, before,
            "a rejected delivery must leave the old data intact"
        );
    }

    fn ints(keys: &[u64], values: &[i64]) -> Tile {
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(keys.to_vec())),
            Box::new(Tile::Scalar(ColumnValue::ints(values.to_vec()))),
            Predicate::False,
            BitSet::new(),
        )
    }

    /// A record row whose collection completes through a later read of that field alone is
    /// stated complete at the outermost level, as the row delivered whole is: whether that read
    /// brings the last item, or only the statement that no item follows.
    #[rstest::rstest]
    fn a_record_row_completed_in_parts_is_stated_at_its_key(
        #[values(false, true)] statement_only: bool,
        #[values(false, true)] finite: bool,
    ) {
        let record =
            Tiling::Record([("k".into(), integer()), ("items".into(), keyed(integer()))].into());
        let ty = if finite {
            Tiling::data_function(Extent::uint_range(1), record)
        } else {
            keyed(record)
        };
        let row = |items: &[u64], items_stated: Predicate, row_stated: Predicate| {
            let record = Tile::record(
                [
                    ("k".into(), Tile::Scalar(ColumnValue::ints(vec![0]))),
                    (
                        "items".into(),
                        Tile::grouped(
                            vec![0],
                            Tile::from_uints(items.to_vec()),
                            Box::new(Tile::Scalar(ColumnValue::ints(
                                items.iter().map(|&i| i as i64).collect(),
                            ))),
                            Predicate::qualified(Predicate::point(Value::UInt(0)), items_stated),
                            BitSet::new(),
                        ),
                    ),
                ]
                .into(),
            );
            Tile::data_function(
                Tile::from_uints(vec![0]),
                Box::new(record),
                row_stated,
                BitSet::new(),
            )
        };
        let key = Predicate::point(Value::UInt(0));
        let whole_row = Projection::keys_at(CurryLevel::OUTERMOST, key.clone());
        let first = Predicate::from_column_value(&Tile::from_uints(vec![0, 1, 2, 3]));
        let rest = Predicate::True.minus(&Predicate::below(Value::UInt(4)));
        let items_from_four = Projection::within(
            CurryLevel::OUTERMOST,
            key.clone(),
            Projection::of_field("items", Projection::admitting(rest.clone())),
        );

        let mut parts = ty.empty_tile();
        let (held, late) = match statement_only {
            false => {
                let mut late = row(&[4], rest, Predicate::False);
                late.restrict_to(&items_from_four, &ty);
                (vec![0, 1, 2, 3], late)
            }
            // No row reaches the cache: the read finds the items held and states the rest.
            true => {
                let mut late = ty.empty_tile();
                let Tile::Record { fields, .. } = late.deepest_values_mut() else {
                    unreachable!("the values are records")
                };
                let Some(Tile::DataFunction {
                    domain_predicate, ..
                }) = fields.get_mut("items")
                else {
                    unreachable!("items is a collection")
                };
                *domain_predicate = Predicate::qualified(key.clone(), rest);
                (vec![0, 1, 2, 3, 4], late)
            }
        };
        parts.append_unreleased(row(&held, first, Predicate::False), &whole_row, &ty);
        parts.append_unreleased(late, &items_from_four, &ty);
        let mut whole = ty.empty_tile();
        whole.append_unreleased(row(&[0, 1, 2, 3, 4], Predicate::True, key), &whole_row, &ty);
        assert_eq!(parts.complete_keys(&ty), whole.complete_keys(&ty));
        assert_eq!(parts.level_statement(), whole.level_statement());
        assert_eq!(parts.is_terminal(&ty), finite);
        let release = TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
            [
                ("k".into(), TileGuard::Scalar(Predicate::True)),
                (
                    "items".into(),
                    TileGuard::Function(FunctionGuard::Domain(Predicate::False)),
                ),
            ]
            .into(),
        ))));
        parts.remove_guarded(release.clone(), &Tiling::held_by(&parts));
        whole.remove_guarded(release, &ty);
        for tile in [&mut parts, &mut whole] {
            tile.compact();
            assert_eq!(tile.paths_at(CurryLevel::OUTERMOST), [vec![Value::UInt(0)]]);
        }
        assert!(parts.level_statement().contains(&Value::UInt(0)));
        assert_eq!(parts.level_statement(), whole.level_statement());
        let (parts_guard, whole_guard) = (
            parts.to_guard(&Tiling::held_by(&parts)),
            whole.to_guard(&ty),
        );
        assert!(
            parts_guard.subsumes(&whole_guard) && whole_guard.subsumes(&parts_guard),
            "the parts release what the whole row does: {parts_guard:?} and {whole_guard:?}"
        );
    }

    #[test]
    fn concatenating_disjoint_finished_nested_rows_matches_merging_them() {
        let ty = keyed(keyed(integer()));
        let mut actual = ty.empty_tile();
        let mut reference = ty.empty_tile();
        for key in [7, 2, 4] {
            let keys = Predicate::point(Value::UInt(key));
            let projection = Projection::keys_at(CurryLevel::OUTERMOST, keys.clone());
            let row = Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(vec![key])),
                Box::new(ints(&[1, 3], &[11, 33])),
                keys,
                BitSet::new(),
            );
            assert!(actual.can_concatenate_finished_rows(&row, &projection, &ty));
            let delta = actual.append_unreleased(row.clone(), &projection, &ty);
            // Everything takes the ordinary key-matching merge for the same delivery.
            let expected = reference.append_unreleased(row.clone(), &Projection::Everything, &ty);
            assert_eq!(delta, expected);
            assert_eq!(actual, reference);
            assert!(!actual.can_concatenate_finished_rows(&row, &projection, &ty));
        }
    }

    #[test]
    fn bulk_memo_row_keys_agree_with_the_union_of_exact_paths() {
        let uint = Value::UInt;
        let int = Value::int;
        for paths in [
            vec![],
            vec![vec![]],
            vec![vec![uint(9)]],
            vec![
                vec![uint(10)],
                vec![uint(7)],
                vec![uint(8)],
                vec![uint(7)],
                vec![uint(u64::MAX)],
            ],
            vec![
                vec![int(1)],
                vec![int(-2)],
                vec![int(-1)],
                vec![int(-2)],
                vec![int(i64::MIN)],
            ],
            vec![vec![uint(7), uint(2)], vec![uint(8), uint(4)]],
        ] {
            let expected =
                Predicate::union_all(paths.iter().map(|p| Predicate::exactly(p)).collect());
            let levels = paths
                .first()
                .map_or_else(Vec::new, |path| crate::interpreter::held_levels(path));
            let rows = match paths.first().map(Vec::as_slice) {
                Some([Value::UInt(_)]) => MemoRows::Outer(Box::new(Tile::from_uints(
                    paths.iter().map(|p| p[0].as_uint()).collect(),
                ))),
                Some([Value::Int(_)]) => {
                    MemoRows::Outer(Box::new(Tile::Scalar(ColumnValue::from_int_values(
                        paths.iter().map(|p| p[0].as_int().clone()).collect(),
                    ))))
                }
                _ => MemoRows::Paths(paths),
            };
            assert_eq!(rows.keys(&levels.iter().collect::<Vec<_>>()), expected);
        }
    }

    #[rstest::rstest]
    #[case::disjoint(&[12, 7], &[11, 9], &[9, 10, 11], true)]
    #[case::withheld_middle(&[7, 10], &[11, 9], &[9, 10, 11], false)]
    #[case::wider_than_single_row(&[7], &[9], &[7, 8, 9], false)]
    #[case::incoming_outside(&[7], &[9, 12], &[9, 10, 11], false)]
    #[case::sparse_gap(&[10], &[11, 9], &[9, 11], true)]
    #[case::left_edge(&[0], &[1], &[0, 1], false)]
    #[case::right_edge(&[u64::MAX], &[u64::MAX - 1], &[u64::MAX - 1, u64::MAX], false)]
    fn memo_checks_the_entire_finished_region(
        #[case] held: &[u64],
        #[case] incoming: &[u64],
        #[case] finished: &[u64],
        #[case] disjoint: bool,
    ) {
        let rows = |keys: &[u64], stated| {
            Tile::data_function(
                Tile::from_uints(keys.to_vec()),
                Box::new(Tile::grouped(
                    (0..keys.len()).collect(),
                    Tile::from_uints(vec![1; keys.len()]),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![11; keys.len()]))),
                    Predicate::False,
                    BitSet::new(),
                )),
                stated,
                BitSet::new(),
            )
        };
        let keys = Predicate::from_column_value(&Tile::from_uints(finished.to_vec()));
        let cache = rows(held, Predicate::False);
        let batch = rows(incoming, keys.clone());
        let projection = Projection::keys_at(CurryLevel::OUTERMOST, keys);
        assert_eq!(
            cache.can_concatenate_finished_rows(&batch, &projection, &Tiling::held_by(&cache)),
            disjoint
        );
    }

    #[test]
    fn finishing_a_partially_cached_row_keeps_its_earlier_item() {
        let ty = keyed(keyed(integer()));
        let mut cache = ty.empty_tile();
        let mut reference = ty.empty_tile();
        // Interleave distinct deliveries before closing row 7 with its final item.
        for (outer, item, done) in [(0, 1, true), (7, 3, false), (9, 2, true), (7, 4, true)] {
            let keys = Predicate::point(Value::UInt(outer));
            let projection = if done {
                Projection::keys_at(CurryLevel::OUTERMOST, keys.clone())
            } else {
                Projection::Everything
            };
            let row = Tile::data_function(
                Tile::from_uints(vec![outer]),
                Box::new(ints(&[item], &[item as i64])),
                if done { keys } else { Predicate::False },
                BitSet::new(),
            );
            let expected = reference.append_unreleased(row.clone(), &Projection::Everything, &ty);
            let delta = cache.append_unreleased(row, &projection, &ty);
            assert_eq!(delta, expected);
            assert_eq!(cache, reference);
        }
        let paths = cache.paths_at(CurryLevel::new(1));
        for item in [3, 4] {
            assert!(paths.contains(&vec![Value::UInt(7), Value::UInt(item)]));
        }
    }

    #[test]
    fn nested_items_append_to_their_existing_parent_runs() {
        let groups = |parents: &[u64], starts: &[usize], keys: &[u64], values: &[i64]| {
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(parents.to_vec())),
                Box::new(Tile::grouped(
                    starts.to_vec(),
                    Tile::Scalar(ColumnValue::UInts(keys.to_vec())),
                    Box::new(Tile::Scalar(ColumnValue::ints(values.to_vec()))),
                    Predicate::False,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )
        };
        let ty = keyed(keyed(integer()));
        let mut cache = ty.empty_tile();
        let append =
            |cache: &mut Tile, batch| cache.append_unreleased(batch, &Projection::Everything, &ty);
        let close = |mut batch: Tile, parent| {
            let Tile::DataFunction {
                domain_predicate, ..
            } = &mut batch
            else {
                unreachable!()
            };
            *domain_predicate = Predicate::point(Value::UInt(parent));
            batch
        };
        let check_rows = |cache: &Tile, expected: Tile| {
            for depth in [0, 1] {
                let level = CurryLevel::new(depth);
                assert_eq!(cache.paths_at(level), expected.paths_at(level));
            }
            assert_eq!(cache.deepest_values(), expected.deepest_values());
        };
        append(&mut cache, groups(&[7, 9], &[0, 1], &[2, 2], &[72, 92]));
        append(&mut cache, groups(&[7], &[0], &[4], &[74]));
        append(&mut cache, groups(&[9, 7], &[0, 1], &[1, 1], &[91, 71]));
        check_rows(
            &cache,
            groups(&[7, 9], &[0, 3], &[2, 4, 1, 2, 1], &[72, 74, 71, 92, 91]),
        );

        // A mixed delivery must reach the fallback with both tiles intact.
        let mut mixed = groups(&[7, 11], &[0, 1], &[5, 5], &[75, 115]);
        let before = cache.clone();
        let original = mixed.clone();
        assert!(cache.append_nested_items(&mut mixed).is_none());
        assert_eq!(cache, before);
        assert_eq!(mixed, original);
        append(&mut cache, mixed);

        // A closure without items and an item delivered with its closure both settle the parent.
        let close_seven = close(groups(&[], &[], &[], &[]), 7);
        assert!(!append(&mut cache, close_seven.clone()).is_empty());
        assert!(append(&mut cache, close_seven).is_empty());
        assert!(!append(&mut cache, close(groups(&[9], &[0], &[5], &[95]), 9)).is_empty());
        assert_eq!(
            cache.level_statement(),
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![7, 9])))
        );
        check_rows(
            &cache,
            groups(
                &[7, 9, 11],
                &[0, 4, 7],
                &[2, 4, 1, 5, 2, 1, 5, 5],
                &[72, 74, 71, 75, 92, 91, 95, 115],
            ),
        );
    }

    #[test]
    fn a_closure_only_append_excludes_reclaimed_keys_from_its_raw_delta() {
        let ty = keyed(integer());
        let keys = |keys: &[u64]| {
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(keys.to_vec())))
        };
        let guard = |keys| TileGuard::Function(FunctionGuard::Domain(keys));
        let mut cache = ty.empty_tile();
        let mut close = ty.empty_tile();
        let Tile::DataFunction {
            domain_predicate, ..
        } = &mut close
        else {
            unreachable!()
        };
        *domain_predicate = keys(&[4, 5, 6, 7]);
        let released = guard(keys(&[5, 6]));
        let delta = cache.append(close, &Projection::Everything, &ty, &released);
        assert_eq!(delta, guard(keys(&[4, 7])));
    }

    #[test]
    #[should_panic(expected = "memo append took two whole-cache snapshots")]
    fn a_second_snapshot_of_the_same_cache_fails_the_direct_append_check() {
        let cache = ints(&[0], &[1]);
        let input = cache.clone();
        let _check = CacheSnapshotCheck::enter(&cache);
        cache.to_guard(&Tiling::held_by(&cache));
        input.to_guard(&Tiling::held_by(&input));
        cache.to_guard(&Tiling::held_by(&cache));
    }

    #[test]
    fn a_flat_memo_rejects_a_second_value_and_the_rest_of_its_batch() {
        let mut cache = ints(&[], &[]);
        cache.append_unreleased(
            ints(&[3], &[30]),
            &Projection::Everything,
            &keyed(integer()),
        );
        for value in [30, 99] {
            rejects_update(
                &mut cache,
                ints(&[4, 3], &[40, value]),
                &Projection::Everything,
                &keyed(integer()),
            );
        }
        // Build a malformed delivery without the tile constructor's debug-only check.
        let mut duplicate = ints(&[4, 5], &[40, 41]);
        let Tile::DataFunction { domain, .. } = &mut duplicate else {
            unreachable!()
        };
        **domain = Tile::Scalar(ColumnValue::UInts(vec![4, 4]));
        rejects_update(
            &mut cache,
            duplicate,
            &Projection::Everything,
            &keyed(integer()),
        );
    }

    #[test]
    fn a_bare_scalar_key_and_a_later_absence_are_disjoint_deltas() {
        let tiling = keyed(integer());
        let mut cache = tiling.empty_tile();
        let key = ints(&[3], &[]);
        let held = key.to_guard(&Tiling::held_by(&key));
        assert_eq!(
            cache.append_unreleased(key, &Projection::Everything, &tiling),
            held
        );
        let mut absent = ints(&[], &[]);
        let Tile::DataFunction {
            domain_predicate, ..
        } = &mut absent
        else {
            unreachable!()
        };
        *domain_predicate = Predicate::point(Value::UInt(9));
        let expected = absent.to_guard(&Tiling::held_by(&absent));
        let next = cache.append_unreleased(absent, &Projection::Everything, &tiling);
        assert_eq!(next, expected);
        assert!(next.intersect(&held).is_empty());
    }

    #[test]
    fn parent_key_column_closes_only_finished_rows_across_an_absence_only_delivery() {
        let ty = keyed(Tiling::data_function(Extent::uint_range(2), integer()));
        let mut cache = ty.empty_tile();
        // Customer 9 has both items. Customers 7, 12 and 16 have only item 0.
        let batch = Tile::data_function(
            Tile::from_uints(vec![9, 7, 12, 16]),
            Box::new(Tile::grouped(
                vec![0, 2, 3, 4],
                Tile::from_uints(vec![0, 1, 0, 0, 0]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![90, 91, 70, 120, 160]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let initial = cache.append_unreleased(batch, &Projection::Everything, &ty);
        let done = cache.level_statement();
        assert!(done.contains(&Value::UInt(9)));
        for open in [7, 12, 16] {
            assert!(!done.contains(&Value::UInt(open)));
        }

        // Item 1 is absent for 7 and 12. This delivery has no physical parent column entries.
        let mut absent = ty.empty_tile();
        let Tile::DataFunction {
            domain_predicate, ..
        } = absent.values_at_mut(CurryLevel::new(1))
        else {
            unreachable!()
        };
        *domain_predicate = Predicate::qualified(
            Predicate::from_column_value(&Tile::from_uints(vec![7, 12])),
            Predicate::point(Value::UInt(1)),
        );
        let delta = cache.append_unreleased(absent.clone(), &Projection::Everything, &ty);
        assert!(initial.intersect(&delta).is_empty());
        assert!(!delta.is_empty());
        let done = cache.level_statement();
        for closed in [7, 9, 12] {
            assert!(done.contains(&Value::UInt(closed)));
        }
        assert!(!done.contains(&Value::UInt(16)));
        assert!(
            cache
                .append_unreleased(absent, &Projection::Everything, &ty)
                .is_empty()
        );
    }

    #[test]
    fn a_closure_only_delivery_closes_just_its_cached_day_of_records() {
        let record = Tile::record(
            [
                ("sku".into(), Tile::Scalar(ColumnValue::ints(vec![812]))),
                ("qty".into(), Tile::Scalar(ColumnValue::ints(vec![3]))),
            ]
            .into(),
        );
        let ty = keyed(Tiling::data_function(
            Extent::uint_range(2),
            Tiling::Record([("sku".into(), integer()), ("qty".into(), integer())].into()),
        ));
        let mut cache = ty.empty_tile();
        let mut published = ty.empty_guard();
        for day_key in [3, 4] {
            let mut day = ints(&[day_key], &[]);
            let mut items = ints(&[0], &[]);
            *items.deepest_values_mut() = record.clone();
            *day.deepest_values_mut() = items;
            published =
                published.union(&cache.append_unreleased(day, &Projection::Everything, &ty));
        }
        // Day 3 has item 0. Learning that it has no item 1 closes the day,
        // even though this delivery carries no physical row for the worker to visit.
        let mut absent = ty.empty_tile();
        let Tile::DataFunction {
            domain_predicate, ..
        } = absent.values_at_mut(CurryLevel::new(1))
        else {
            unreachable!()
        };
        *domain_predicate = Predicate::exactly(&[Value::UInt(3), Value::UInt(1)]);
        let end = cache.append_unreleased(absent.clone(), &Projection::Everything, &ty);
        let day = Projection::admitting(Predicate::point(Value::UInt(3))).guard(&ty);
        assert!(cache.level_statement().contains(&Value::UInt(3)));
        assert!(!cache.level_statement().contains(&Value::UInt(4)));
        let expected = Projection::of(&day)
            .unwrap()
            .minus(&Projection::of_path_held(&[Value::UInt(3), Value::UInt(0)]));
        let actual = Projection::of(&end).unwrap();
        assert_eq!(
            expected.minus(&actual),
            Projection::Nothing,
            "missing part of the day end: {end:?}, previously {published:?}"
        );
        assert_eq!(
            actual.minus(&expected),
            Projection::Nothing,
            "unexpected part of the day end: {end:?}"
        );
        assert!(published.intersect(&end).is_empty());
        assert!(
            cache
                .append_unreleased(absent, &Projection::Everything, &ty)
                .is_empty()
        );
    }

    #[rstest::rstest]
    #[case::record(false)]
    #[case::tagged_record(true)]
    #[should_panic(expected = "memo needs direct delta support for split scalar fields")]
    fn a_nested_item_cannot_deliver_one_unreleased_scalar_field(#[case] tagged: bool) {
        let record = Tiling::Record([("sku".into(), integer()), ("qty".into(), integer())].into());
        let mut item = record.empty_tile();
        let Tile::Record { fields, absent } = &mut item else {
            unreachable!()
        };
        fields.insert("sku".into(), Tile::Scalar(ColumnValue::ints(vec![812])));
        absent.insert("qty".into(), [0].into_iter().collect());
        let item_ty = if tagged {
            let tag = crate::ccl::FieldKey::Name("sale".into());
            item = Tile::Union(TagMap::from_arms(vec![(
                tag.clone(),
                UnionArm {
                    rows: vec![0],
                    tile: item,
                },
            )]));
            Tiling::Union(TagMap::from_arms(vec![(tag, record)]))
        } else {
            record
        };
        let ty = keyed(keyed(item_ty));
        let mut day = ints(&[3], &[]);
        let mut items = ints(&[0], &[]);
        *items.deepest_values_mut() = item;
        *day.deepest_values_mut() = items;
        ty.empty_tile()
            .append_unreleased(day, &Projection::Everything, &ty);
    }

    #[test]
    fn a_key_holding_an_empty_record_is_already_a_complete_value() {
        let delivery = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![7])),
            Box::new(Tile::record(HashMap::new())),
            Predicate::False,
            BitSet::new(),
        );
        let mut cache = delivery.clone();
        rejects_update(
            &mut cache,
            delivery,
            &Projection::Everything,
            &keyed(Tiling::Record(Default::default())),
        );
    }

    #[test]
    fn a_finished_sum_for_a_key_cannot_be_folded_again_by_the_memo() {
        let total = |amount| {
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(vec![7])),
                Box::new(Tile::Aggregation {
                    kind: AggregateKind::Sum,
                    accumulator: Box::new(Tile::Scalar(ColumnValue::ints(vec![amount]))),
                    terminal: vec![true],
                }),
                Predicate::False,
                BitSet::new(),
            )
        };
        let mut cache = total(30);
        rejects_update(
            &mut cache,
            total(99),
            &Projection::Everything,
            &keyed(Tiling::Aggregation {
                kind: AggregateKind::Sum,
                accumulator: Box::new(integer()),
            }),
        );
    }

    fn customers(parents: &[u64], starts: &[usize], keys: &[u64], amounts: &[i64]) -> Tile {
        let history = Tile::grouped(
            starts.to_vec(),
            Tile::Scalar(ColumnValue::UInts(keys.to_vec())),
            Box::new(Tile::Scalar(ColumnValue::ints(amounts.to_vec()))),
            Predicate::False,
            BitSet::new(),
        );
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(parents.to_vec())),
            Box::new(Tile::record(HashMap::from([("history".into(), history)]))),
            Predicate::False,
            BitSet::new(),
        )
    }

    #[rstest::rstest]
    fn an_exact_insert_preserves_the_next_customers_run_and_rejects_updates(
        #[values(false, true)] record_items: bool,
    ) {
        let orders = |parents: &[u64], starts: &[usize], keys: &[u64], amounts: &[i64]| {
            let mut tile = customers(parents, starts, keys, amounts);
            if record_items {
                let Tile::Record { fields, .. } = tile.deepest_values_mut() else {
                    unreachable!()
                };
                let history = fields.get_mut("history").unwrap().deepest_values_mut();
                *history = Tile::record(HashMap::from([("total".into(), history.clone())]));
            }
            tile
        };
        let mut cache = orders(&[7, 8], &[0, 1], &[1, 4], &[10, 84]);
        let order = |key| {
            Projection::within(
                CurryLevel::OUTERMOST,
                Predicate::point(Value::UInt(7)),
                Projection::of_field(
                    "history",
                    Projection::admitting(Predicate::point(Value::UInt(key))),
                ),
            )
        };
        for key in [4, 2] {
            let mut delivery = orders(&[7], &[0], &[key], &[key as i64 * 10]);
            assert!(
                cache
                    .insert_memo_items(
                        &mut delivery,
                        &order(key),
                        &customers_tiling(if record_items {
                            Tiling::Record([("total".into(), integer())].into())
                        } else {
                            integer()
                        })
                    )
                    .is_some()
            );
        }
        assert_eq!(
            cache,
            orders(&[7, 8], &[0, 3], &[1, 4, 2, 4], &[10, 40, 20, 84])
        );
        let update = orders(&[7], &[0], &[4], &[99]);
        let tiling = customers_tiling(if record_items {
            Tiling::Record([("total".into(), integer())].into())
        } else {
            integer()
        });
        rejects_update(&mut cache, update.clone(), &order(4), &tiling);
        rejects_update(&mut cache, update, &Projection::Everything, &tiling);
    }

    fn histories() -> Projection {
        Projection::within(
            CurryLevel::OUTERMOST,
            Predicate::point(Value::UInt(7)).union(&Predicate::point(Value::UInt(9))),
            Projection::of_field("history", Projection::Everything),
        )
    }

    #[test]
    fn a_prefix_keeps_one_history_open_without_checking_other_parents() {
        let ty = customers_tiling(integer());
        let mut cache = customers(&[7, 8, 9], &[0, 1, 2], &[0, 0, 0], &[1, 2, 3]);
        let parent = Predicate::point(Value::UInt(9));
        let projection = Projection::within(
            CurryLevel::OUTERMOST,
            parent.clone(),
            Projection::of_field("history", Projection::Everything),
        );
        for item in 1..=4 {
            let mut input = customers(&[9], &[0], &[item], &[7]);
            let Tile::Record { fields, .. } = input.deepest_values_mut() else {
                unreachable!()
            };
            let Tile::DataFunction {
                domain_predicate, ..
            } = fields.get_mut("history").unwrap()
            else {
                unreachable!()
            };
            *domain_predicate =
                Predicate::qualified(parent.clone(), Predicate::at_or_below(Value::UInt(item)));
            let before = OPEN_FIELD_APPENDS.get();
            cache.append_unreleased(input, &projection, &ty);
            assert_eq!(
                OPEN_FIELD_APPENDS.get(),
                before + 1,
                "prefix took the record check"
            );
            assert!(cache.level_statement().is_false());
        }
    }

    #[test]
    fn closing_a_history_checks_its_own_packed_and_collection_siblings() {
        let mut cache = customers(&[7, 8, 9], &[0, 1, 2], &[0, 0, 0], &[1, 2, 3]);
        let Tile::Record { fields, absent } = cache.deepest_values_mut() else {
            unreachable!()
        };
        // The scalar was released at 7. Only 8 still has an open sibling collection.
        fields.insert("id".into(), Tile::from_ints(vec![8, 9]));
        absent.insert("id".into(), BitSet::from_iter([0]));
        fields.insert(
            "orders".into(),
            Tile::grouped(
                vec![0, 0, 0],
                Tile::from_uints(vec![]),
                Box::new(Tile::from_ints(vec![])),
                Predicate::qualified(
                    Predicate::point(Value::UInt(7)).union(&Predicate::point(Value::UInt(9))),
                    Predicate::True,
                ),
                BitSet::new(),
            ),
        );
        let ty = keyed(Tiling::Record(
            [
                ("history".into(), keyed(integer())),
                ("orders".into(), keyed(integer())),
                ("id".into(), integer()),
            ]
            .into(),
        ));
        for key in [7, 8, 9] {
            let parent = Predicate::point(Value::UInt(key));
            let projection = Projection::within(
                CurryLevel::OUTERMOST,
                parent.clone(),
                Projection::of_field("history", Projection::Everything),
            );
            let mut input = ty.empty_tile();
            let Tile::Record { fields, .. } = input.deepest_values_mut() else {
                unreachable!()
            };
            let Tile::DataFunction {
                domain_predicate, ..
            } = fields.get_mut("history").unwrap()
            else {
                unreachable!()
            };
            *domain_predicate = Predicate::qualified(parent.clone(), Predicate::True);
            cache.append_unreleased(input, &projection, &ty);
            assert_eq!(
                cache.level_statement(),
                if key == 9 { parent } else { Predicate::False }
            );
        }
    }

    #[test]
    fn a_held_item_fills_the_last_gap_of_only_its_history() {
        let ty = customers_tiling(integer());
        let mut cache = customers(&[7, 9], &[0, 1], &[1, 1], &[70, 90]);
        let mut input = customers(&[], &[], &[], &[]);
        let Tile::Record { fields, .. } = input.deepest_values_mut() else {
            unreachable!()
        };
        let Tile::DataFunction {
            domain_predicate, ..
        } = fields.get_mut("history").unwrap()
        else {
            unreachable!()
        };
        let parent = Predicate::point(Value::UInt(9));
        *domain_predicate = Predicate::qualified(
            parent.clone(),
            Predicate::True.minus(&Predicate::point(Value::UInt(1))),
        );
        cache.append_unreleased(input, &histories(), &ty);
        assert_eq!(cache.level_statement(), parent);
    }

    #[test]
    fn batched_items_follow_the_cached_parent_order_and_preserve_siblings() {
        let mut cache = customers(&[7, 8, 9], &[0, 1, 2], &[1, 1, 1], &[71, 81, 91]);
        // Same item key under different parents; the producer enumerates the parents
        // in the opposite order. Row 8 has no delivery.
        let mut batch = customers(&[9, 7], &[0, 2], &[4, 2, 4], &[94, 92, 74]);
        let mut reference = cache.clone();
        // Compare the placement step directly. Both inputs carry the same statements.
        reference.merge_stated_part(batch.clone());
        assert!(
            cache
                .insert_memo_items(&mut batch, &histories(), &customers_tiling(integer()))
                .is_some()
        );
        assert_eq!(cache, reference);
        assert_eq!(
            cache,
            customers(
                &[7, 8, 9],
                &[0, 2, 3],
                &[1, 4, 1, 1, 4, 2],
                &[71, 74, 81, 91, 94, 92]
            )
        );

        // Closure without an item must survive even if no column is moved.
        let mut close = customers(&[9, 7], &[0, 0], &[], &[]);
        let Tile::Record { fields, .. } = close.deepest_values_mut() else {
            unreachable!()
        };
        let Tile::DataFunction {
            domain_predicate, ..
        } = fields.get_mut("history").unwrap()
        else {
            unreachable!()
        };
        *domain_predicate = Predicate::qualified(Predicate::point(Value::UInt(9)), Predicate::True);
        reference.merge_stated_part(close.clone());
        reference.state_held_complete(&Tiling::held_by(&reference));
        assert!(
            cache
                .insert_memo_items(&mut close, &histories(), &customers_tiling(integer()))
                .is_some()
        );
        assert_eq!(cache, reference);
    }

    /// A collection over a finite range closes once every position is stated or holds a group
    /// the levels down to its own state whole, although the level beneath states only some
    /// rows' groups on its own: a merge drops a statement beneath a key its level states.
    #[test]
    fn a_range_whose_rows_are_whole_through_either_level_closes() {
        let tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::data_function(Extent::uint_range(3), integer()),
        );
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::Scalar(ColumnValue::UInts(vec![0, 0])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 11]))),
                Predicate::qualified(Predicate::point(Value::UInt(1)), Predicate::True),
                Default::default(),
            )),
            Predicate::point(Value::UInt(0)),
            Default::default(),
        );
        assert_eq!(position_closure(&tile, &tiling), Some(Predicate::True));
    }

    #[test]
    fn an_unqualified_finite_child_statement_also_closes_future_groups_once() {
        let ty = keyed(Tiling::data_function(Extent::uint_range(2), integer()));
        let mut cache = ty.empty_tile();
        let mut absent = ty.empty_tile();
        let leaf = CurryLevel::new(1);
        let Tile::DataFunction {
            domain_predicate, ..
        } = absent.values_at_mut(leaf)
        else {
            unreachable!()
        };
        *domain_predicate =
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![0, 1])));
        let delta = cache.append_unreleased(absent.clone(), &Projection::Everything, &ty);
        assert!(cache.values_at(leaf).level_statement().is_true());
        assert_eq!(Projection::of(&delta).unwrap(), Projection::Everything);
        assert!(
            cache
                .append_unreleased(absent, &Projection::Everything, &ty)
                .is_empty()
        );
    }

    #[test]
    fn an_absence_closes_only_its_customers_history_after_a_mixed_record_delivery() {
        let history = Tiling::data_function(
            Extent::uint_range(1),
            Tiling::data_function(Extent::uint_range(3), integer()),
        );
        let ty = keyed(Tiling::Record(
            [("id".into(), integer()), ("history".into(), history)].into(),
        ));
        let column = |starts, keys, values| {
            Tile::grouped(
                starts,
                Tile::Scalar(ColumnValue::UInts(keys)),
                Box::new(values),
                Predicate::False,
                Default::default(),
            )
        };
        // Both customers have day 0. Only customer 7 has its first two items.
        let days = column(
            vec![0, 1],
            vec![0, 0],
            column(
                vec![0, 2],
                vec![0, 1, 0],
                Tile::Scalar(ColumnValue::ints(vec![70, 71, 90])),
            ),
        );
        let batch = column(
            vec![0],
            vec![7, 9],
            Tile::record(
                [
                    ("id".into(), Tile::Scalar(ColumnValue::ints(vec![7, 9]))),
                    ("history".into(), days),
                ]
                .into(),
            ),
        );
        let mut cache = ty.empty_tile();
        let payload = cache.append_unreleased(batch, &Projection::Everything, &ty);
        let history_of = |key| {
            Projection::within(
                CurryLevel::OUTERMOST,
                Predicate::point(Value::UInt(key)),
                Projection::of_field("history", Projection::Everything),
            )
        };
        // No physical customer, day or item accompanies this statement.
        let mut absent = ty.empty_tile();
        let Tile::Record { fields, .. } = absent.deepest_values_mut() else {
            unreachable!()
        };
        let Tile::DataFunction {
            domain_predicate, ..
        } = fields
            .get_mut("history")
            .unwrap()
            .values_at_mut(CurryLevel::new(1))
        else {
            unreachable!()
        };
        *domain_predicate = Predicate::exactly(&[Value::UInt(7), Value::UInt(0), Value::UInt(2)]);
        let region = history_of(7);
        let end = cache.append_unreleased(absent.clone(), &region, &ty);
        let expected = region.minus(&Projection::of(&payload).unwrap());
        let actual = Projection::of(&end).unwrap();
        assert!(cache.level_statement().contains(&Value::UInt(7)));
        assert!(!cache.level_statement().contains(&Value::UInt(9)));
        assert_eq!(expected.minus(&actual), Projection::Nothing);
        assert_eq!(actual.minus(&expected), Projection::Nothing);
        assert_eq!(actual.intersect(&history_of(9)), Projection::Nothing);
        assert!(cache.append_unreleased(absent, &region, &ty).is_empty());
    }

    #[test]
    fn field_completion_uses_the_parent_key_even_without_a_physical_row() {
        use crate::ccl::{BaseType, FieldKey};
        let int = Extent::Base(BaseType::Int);
        let record = |i| Value::Record([("id".into(), Value::int(i))].into());
        let tagged = |tag| Value::Union {
            tag: FieldKey::Index(tag),
            inner: Box::new(Value::int(7)),
        };
        for (extent, first, last) in [
            (int.clone(), Value::int(-9), Value::int(7)),
            (
                Extent::Base(BaseType::String),
                Value::String("b".into()),
                Value::String("a".into()),
            ),
            (
                Extent::Base(BaseType::Bool),
                Value::Bool(true),
                Value::Bool(false),
            ),
            (
                Extent::Record([("id".into(), int.clone())].into()),
                record(9),
                record(7),
            ),
            (
                Extent::Union(TagMap::from_positional(vec![int.clone(), int.clone()])),
                tagged(1),
                tagged(0),
            ),
        ] {
            let ty = Tiling::data_function(
                extent.clone(),
                Tiling::Record(
                    [
                        ("id".into(), integer()),
                        ("history".into(), keyed(integer())),
                    ]
                    .into(),
                ),
            );
            let batch =
                |keys: Vec<Value>, starts: &[usize], items: &[u64], stated, with_id: bool| {
                    let history = Tile::grouped(
                        starts.to_vec(),
                        Tile::from_uints(items.to_vec()),
                        Box::new(Tile::from_ints(vec![7; items.len()])),
                        stated,
                        BitSet::new(),
                    );
                    let (ids, absent) = if with_id {
                        (vec![42; keys.len()], HashMap::new())
                    } else {
                        (vec![], [("id".into(), (0..keys.len()).collect())].into())
                    };
                    Tile::data_function(
                        Tile::from_values(keys, &extent),
                        Box::new(Tile::Record {
                            fields: [
                                ("history".into(), history),
                                ("id".into(), Tile::from_ints(ids)),
                            ]
                            .into(),
                            absent,
                        }),
                        Predicate::False,
                        BitSet::new(),
                    )
                };
            let projection = Projection::within(
                CurryLevel::OUTERMOST,
                Predicate::True,
                Projection::of_field("history", Projection::Everything),
            );
            for physical in [false, true] {
                let mut cache = batch(
                    vec![first.clone(), last.clone()],
                    &[0, 1],
                    &[1, 2],
                    Predicate::False,
                    true,
                );
                let end = Predicate::qualified(Predicate::point(last.clone()), Predicate::True);
                let close = if physical {
                    batch(vec![last.clone()], &[0], &[3], end, false)
                } else {
                    batch(vec![], &[], &[], end, false)
                };
                let delta = cache.append_unreleased(close, &projection, &ty);
                assert!(!delta.is_empty());
                assert!(cache.level_statement().contains(&last), "{cache:?}");
                assert!(!cache.level_statement().contains(&first), "{cache:?}");
            }
        }
    }

    #[test]
    fn mixed_append_checks_physical_and_statement_only_parents() {
        let ty = customers_tiling(integer());
        let mut cache = customers(&[7, 8, 9], &[0, 1, 2], &[1, 1, 1], &[70, 80, 90]);
        let mut input = customers(&[7], &[0], &[2], &[71]);
        let Tile::Record { fields, .. } = input.deepest_values_mut() else {
            unreachable!()
        };
        let Tile::DataFunction {
            domain_predicate, ..
        } = fields.get_mut("history").unwrap()
        else {
            unreachable!()
        };
        *domain_predicate = Predicate::qualified(Predicate::point(Value::UInt(9)), Predicate::True);
        let before = MIXED_ROWS.get();
        cache.append_unreleased(input, &Projection::Everything, &ty);
        assert_eq!(MIXED_ROWS.get() - before, 2);
        assert_eq!(cache.level_statement(), Predicate::point(Value::UInt(9)));
    }

    #[test]
    fn mixed_append_records_the_completed_item_inside_an_open_field() {
        let item = Tiling::Record(
            [
                ("amount".into(), integer()),
                ("sub".into(), keyed(integer())),
            ]
            .into(),
        );
        let ty = customers_tiling(item);
        let mut cache = customers(&[7, 8, 9], &[0, 1, 2], &[1, 1, 1], &[70, 80, 90]);
        let Tile::Record { fields, .. } = cache.deepest_values_mut() else {
            unreachable!()
        };
        let values = fields.get_mut("history").unwrap().deepest_values_mut();
        let sub = Tile::grouped(
            vec![0, 0, 0],
            Tile::from_uints(vec![]),
            Box::new(Tile::from_ints(vec![])),
            Predicate::False,
            BitSet::new(),
        );
        *values = Tile::record([("amount".into(), values.take()), ("sub".into(), sub)].into());

        // The input holds no physical rows. Closing sub completes [8, 1] using
        // the cached amount. Its enclosing history can still grow.
        let mut input = ty.empty_tile();
        let Tile::Record { fields, .. } = input.deepest_values_mut() else {
            unreachable!()
        };
        let Tile::Record { fields, .. } = fields.get_mut("history").unwrap().deepest_values_mut()
        else {
            unreachable!()
        };
        let Tile::DataFunction {
            domain_predicate, ..
        } = fields.get_mut("sub").unwrap()
        else {
            unreachable!()
        };
        let item = Predicate::exactly(&[Value::UInt(8), Value::UInt(1)]);
        *domain_predicate = Predicate::qualified(item.clone(), Predicate::True);
        let before = MIXED_ROWS.get();
        cache.append_unreleased(input, &Projection::Everything, &ty);
        assert_eq!(MIXED_ROWS.get() - before, 1);
        assert!(cache.level_statement().is_false());
        let Tile::Record { fields, .. } = cache.deepest_values_mut() else {
            unreachable!()
        };
        assert_eq!(fields["history"].level_statement(), item);
    }

    #[test]
    fn a_field_delivery_can_close_a_parent_other_than_the_one_with_items() {
        let ty = customers_tiling(integer());
        let mut cache = customers(&[9, 7], &[0, 1], &[1, 2], &[91, 72]);
        let mut input = customers(&[7], &[0], &[3], &[73]);
        let Tile::Record { fields, .. } = input.deepest_values_mut() else {
            unreachable!()
        };
        let Tile::DataFunction {
            domain_predicate, ..
        } = fields.get_mut("history").unwrap()
        else {
            unreachable!()
        };
        *domain_predicate = Predicate::qualified(Predicate::point(Value::UInt(9)), Predicate::True);
        cache.append_unreleased(input, &histories(), &ty);
        assert_eq!(cache.level_statement(), Predicate::point(Value::UInt(9)));
    }

    #[rstest::rstest]
    fn a_history_close_returns_only_the_end_even_before_the_items_are_published(
        #[values(false, true)] statement_only: bool,
    ) {
        let tiling = customers_tiling(integer());
        let mut cache = customers(&[7, 9], &[0, 0], &[], &[]);
        let items = customers(&[9, 7], &[0, 1], &[4, 2], &[94, 72]);
        let payload = items.to_guard(&Tiling::held_by(&items));
        let first = cache.append_unreleased(items, &histories(), &tiling);
        assert_eq!(Projection::of(&first), Projection::of(&payload));

        let mut close = if statement_only {
            tiling.empty_tile()
        } else {
            customers(&[9], &[0], &[], &[])
        };
        let Tile::Record { fields, .. } = close.deepest_values_mut() else {
            unreachable!()
        };
        let Tile::DataFunction {
            domain_predicate, ..
        } = fields.get_mut("history").unwrap()
        else {
            unreachable!()
        };
        *domain_predicate = Predicate::qualified(Predicate::point(Value::UInt(9)), Predicate::True);
        let whole_history = close.to_guard(&Tiling::held_by(&close));
        let end = cache.append_unreleased(close.clone(), &histories(), &tiling);
        assert_eq!(cache.level_statement(), Predicate::point(Value::UInt(9)));
        let expected = guard_minus(&whole_history, &first);
        assert!(!end.is_empty());
        assert!(end.intersect(&first).is_empty());
        assert_eq!(Projection::of(&end), Projection::of(&expected));
        assert!(
            cache
                .append_unreleased(close, &histories(), &tiling)
                .is_empty()
        );
    }

    #[test]
    fn a_new_parent_falls_back_before_any_cached_parent_is_changed() {
        let mut cache = customers(&[7], &[0], &[1], &[71]);
        let before = cache.clone();
        let mut batch = customers(&[7, 9], &[0, 1], &[2, 1], &[72, 91]);
        assert!(
            cache
                .insert_memo_items(&mut batch, &histories(), &customers_tiling(integer()))
                .is_none()
        );
        assert_eq!(cache, before);
        let mut reference = before;
        reference.merge(batch.clone(), &Tiling::held_by(&reference));
        cache.append_unreleased(batch, &histories(), &customers_tiling(integer()));
        assert_eq!(cache, reference);
    }

    #[test]
    fn a_closed_collection_rejects_a_new_customer_with_empty_history() {
        let mut cache = customers(&[7], &[0], &[], &[]);
        let Tile::DataFunction {
            domain_predicate, ..
        } = &mut cache
        else {
            unreachable!()
        };
        *domain_predicate = Predicate::True;
        let mut incoming = customers(&[8], &[0], &[], &[]);
        rejects_update(
            &mut cache,
            incoming.clone(),
            &Projection::Everything,
            &customers_tiling(integer()),
        );
        let Tile::DataFunction { domain, .. } = &mut incoming else {
            unreachable!()
        };
        **domain = Tile::Scalar(ColumnValue::UInts(vec![7]));
        cache.append_unreleased(
            incoming,
            &Projection::Everything,
            &customers_tiling(integer()),
        );
    }
}
