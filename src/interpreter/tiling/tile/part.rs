//! The part of a root value that a guard names, taken out and put back: what a memo's checkpoint
//! delta holds of its cache (`crate::interpreter::tile_operators::fanout`, `MemoProducer`).
//!
//! A root value stands over one row. A region of it names a record's parts field by field, a
//! variant's arm by arm, a collection's by outermost key, a store's by position, and a scalar or an
//! aggregation whole or not at all. A collection reached through records and arms alone is a root
//! collection. It stands over its value's row, or over no row where it is the payload of an arm the
//! row does not carry, and a collection over no row holds no key. So each key of a root collection
//! is one row of its codomain, and the part under a key is that row whole.
//!
//! A store's changelogs and its decided set are root collections keyed by position, so a store's
//! part at some positions is each of them cut to those positions. A store's seed, frontier and
//! closures are its statements.
//!
//! A variant's arms are the tags its tile holds. A whole merge into a variant that carries no row
//! takes the arms of the tile merged in (`Tile::merge_part`), so a tile can hold fewer arms than its
//! tiling. An arm the tile does not hold carries no row.
//!
//! Both operations keep a key's group, its values and its deleted mark together, and leave every
//! level's statement as the value has it. A level's statement is one predicate over all of the
//! level's paths, and no subset of the keys holds it. No other region shape has an exact cut here,
//! and both operations panic on one: a guard naming paths beneath a key, a qualified key or a
//! store's positions qualified by enclosing rows, or a part of a scalar's or an aggregation's cell.
use super::*;
use intervalsets::Bounding;

impl Tile {
    /// The part of this root value that `region` names. A collection's part holds the keys
    /// `region` admits, deleted keys included, each with its group and its deleted mark. A part
    /// outside `region` keeps only its statements ([`statements`](Self::statements)).
    ///
    /// # Panics
    ///
    /// Where `region` has no exact cut (the module documentation).
    pub(crate) fn select_part(&self, region: &TileGuard) -> Tile {
        select(self, Some(region), false)
    }

    /// [`select_part`](Self::select_part) of a root collection whose keys ascend: each key at
    /// or above the key before it. The cut finds the keys of each interval of `region` by binary
    /// search, so it reads the keys `region` admits and a logarithmic number of others.
    ///
    /// # Panics
    ///
    /// As [`select_part`](Self::select_part) does. In a debug build, where the keys do not ascend.
    pub(crate) fn select_part_of_ascending(&self, region: &TileGuard) -> Tile {
        debug_assert!(
            self.root_keys_ascend(),
            "a cut by binary search reads a collection whose keys ascend"
        );
        select(self, Some(region), true)
    }

    /// Whether this value is a root collection whose keys ascend, each at or above the key before
    /// it. Reads every key.
    pub(crate) fn root_keys_ascend(&self) -> bool {
        let Tile::DataFunction { domain, .. } = self else {
            return false;
        };
        (1..domain.len()).all(|at| domain.index_at(at - 1) <= domain.index_at(at))
    }

    /// Check that `incoming`, a later answer appended to this value, holds each store's positions
    /// strictly above the ones this value's store holds, ascending, in the decided set and in each
    /// changelog. A store reached through records and arms alone is checked; a store under a
    /// collection is one row per key, which a part holds whole. Reads the positions of `incoming`
    /// and the last position of each of this value's collections.
    ///
    /// A store's part is cut by binary search (`select_part`), and an append concatenates a
    /// store's collections (`Tile::merge_part`), so both rest on this order.
    ///
    /// # Panics
    ///
    /// Where a store's positions in `incoming` do not ascend strictly from this value's last.
    pub(crate) fn assert_store_appends_ascend(&self, incoming: &Tile) {
        match (self, incoming) {
            (
                Tile::Store { state, decided, .. },
                Tile::Store {
                    state: added_state,
                    decided: added_decided,
                    ..
                },
            ) => {
                positions_ascend_from(decided, added_decided, "the decided set");
                let (
                    Tile::Record { fields: logs, .. },
                    Tile::Record {
                        fields: added_logs, ..
                    },
                ) = (&**state, &**added_state)
                else {
                    panic!("a store's state is a record of changelogs, not {state:?}")
                };
                for (name, added) in added_logs {
                    if let Some(log) = logs.get(name) {
                        positions_ascend_from(log, added, &format!("the changelog of {name}"));
                    }
                }
            }
            (Tile::Record { fields, .. }, Tile::Record { fields: added, .. }) => {
                for (name, added) in added {
                    if let Some(field) = fields.get(name) {
                        field.assert_store_appends_ascend(added);
                    }
                }
            }
            (Tile::Union(arms), Tile::Union(added)) => {
                for (tag, added) in added.iter() {
                    if let Some(arm) = arms.get(tag) {
                        arm.tile.assert_store_appends_ascend(&added.tile);
                    }
                }
            }
            _ => {}
        }
    }

    /// Drop the part `dropped` names, put `part` in its place, and take every statement from
    /// `statements`. `part` is [`select_part`](Self::select_part) of a later state of this value
    /// at a region inside `dropped`, and `statements` is that state's
    /// [`statements`](Self::statements). A collection's kept keys stay in their order, and the
    /// keys of `part` follow them.
    ///
    /// A whole part `dropped` names is taken from `part` as it is, statements included. A
    /// variant's arms are the ones `part` holds. An arm that carries the row in both this value
    /// and `part` is replaced within. Every other arm is taken from `part` as it is: its tag
    /// arrived or left in between, or it carries no row, so every key it holds in either state is
    /// inside `dropped`. A record's absent cells are taken from `statements`.
    ///
    /// # Panics
    ///
    /// Where `dropped` has no exact cut, or `part` holds a key this value keeps.
    pub(crate) fn replace_part(&mut self, dropped: &TileGuard, part: Tile, statements: &Tile) {
        replace(self, Some(dropped), part, statements);
    }

    /// This value with no part: every level's statement and what its keys follow, the arms of each
    /// variant with the rows they carry, the absent cells of each record, and each store's seed,
    /// frontier and closures. `replace_part` takes the absent cells and a store's seed, frontier
    /// and closures from the statements rather than from the part.
    pub(crate) fn statements(&self) -> Tile {
        match self {
            Tile::DataFunction {
                row_starts,
                domain,
                codomain,
                domain_predicate,
                keys_follow_beneath,
                ..
            } => Tile::DataFunction {
                row_starts: vec![0; row_starts.len()],
                domain: Box::new(domain.select_indices(std::iter::empty(), 0)),
                codomain: Box::new(codomain.select_rows(&[])),
                domain_predicate: domain_predicate.clone(),
                deleted: BitSet::new(),
                keys_follow_beneath: *keys_follow_beneath,
            },
            Tile::Record { fields, absent } => Tile::Record {
                fields: fields
                    .iter()
                    .map(|(name, field)| (name.clone(), field.statements()))
                    .collect(),
                absent: absent.clone(),
            },
            Tile::Union(arms) => Tile::Union(arms.map(|_, arm| UnionArm {
                rows: arm.rows.clone(),
                tile: arm.tile.statements(),
            })),
            Tile::Store {
                state,
                seed,
                decided,
                frontier,
                closures,
            } => Tile::Store {
                state: Box::new(state.statements()),
                seed: seed.clone(),
                decided: Box::new(decided.statements()),
                frontier: frontier.clone(),
                closures: closures.clone(),
            },
            Tile::Scalar(_) | Tile::Aggregation { .. } => self.select_rows(&[]),
        }
    }

    /// Set every level's statement and what its keys follow to `from`'s, a tile of this tiling.
    /// A level `from` does not hold, such as an arm no row carries, keeps its own.
    fn take_statements_from(&mut self, from: &Tile) {
        match (self, from) {
            (
                Tile::DataFunction {
                    codomain,
                    domain_predicate,
                    keys_follow_beneath,
                    ..
                },
                Tile::DataFunction {
                    codomain: from_codomain,
                    domain_predicate: from_predicate,
                    keys_follow_beneath: from_follow,
                    ..
                },
            ) => {
                *domain_predicate = from_predicate.clone();
                *keys_follow_beneath = *from_follow;
                codomain.take_statements_from(from_codomain);
            }
            (Tile::Record { fields, .. }, Tile::Record { fields: from, .. }) => {
                for (name, field) in fields.iter_mut() {
                    if let Some(from) = from.get(name) {
                        field.take_statements_from(from);
                    }
                }
            }
            (Tile::Union(arms), Tile::Union(from)) => {
                for (tag, arm) in arms.iter_mut() {
                    if let Some(from) = from.get(tag) {
                        arm.tile.take_statements_from(&from.tile);
                    }
                }
            }
            (
                Tile::Aggregation { accumulator, .. },
                Tile::Aggregation {
                    accumulator: from, ..
                },
            ) => accumulator.take_statements_from(from),
            _ => {}
        }
    }
}

/// [`Tile::select_part`], where `None` names nothing. `keys_ascend` says that `tile` is a root
/// collection whose keys ascend ([`Tile::select_part_of_ascending`]).
fn select(tile: &Tile, region: Option<&TileGuard>, keys_ascend: bool) -> Tile {
    let Some(region) = region.filter(|region| !region.is_empty()) else {
        return tile.statements();
    };
    if region.is_universal() {
        return tile.clone();
    }
    match (tile, region) {
        (Tile::Record { fields, absent }, TileGuard::Record(parts)) => Tile::Record {
            fields: fields
                .iter()
                .map(|(name, field)| (name.clone(), select(field, parts.get(name), false)))
                .collect(),
            absent: absent.clone(),
        },
        (Tile::Union(arms), TileGuard::Union(parts)) => {
            Tile::Union(arms.map(|tag, arm| UnionArm {
                rows: arm.rows.clone(),
                tile: select(&arm.tile, parts.get(tag), false),
            }))
        }
        (Tile::DataFunction { .. }, TileGuard::Function(FunctionGuard::Domain(keys))) => {
            select_keys(tile, &keys_in(tile, keys, keys_ascend))
        }
        (
            Tile::Store {
                state,
                seed,
                decided,
                frontier,
                closures,
            },
            TileGuard::Function(FunctionGuard::Domain(positions)),
        ) => {
            let cut = |positions_of: &Tile| {
                debug_assert!(
                    positions_of.root_keys_ascend(),
                    "a store's changelogs and decided set ascend: {positions_of:?}"
                );
                select_keys(positions_of, &keys_in(positions_of, positions, true))
            };
            Tile::Store {
                state: Box::new(changelogs(state, |_, log| cut(log))),
                seed: seed.clone(),
                decided: Box::new(cut(decided)),
                frontier: frontier.clone(),
                closures: closures.clone(),
            }
        }
        (tile, region) => panic!("no exact cut of {tile:?} to the part {region:?}"),
    }
}

/// [`Tile::replace_part`], where `None` drops nothing.
fn replace(tile: &mut Tile, dropped: Option<&TileGuard>, part: Tile, statements: &Tile) {
    let dropped = dropped.filter(|dropped| !dropped.is_empty());
    if dropped.is_some_and(TileGuard::is_universal) {
        *tile = part;
        return;
    }
    match (&mut *tile, part, statements) {
        (
            Tile::Record { fields, absent },
            Tile::Record {
                fields: mut parts, ..
            },
            Tile::Record {
                fields: stated_fields,
                absent: stated_absent,
            },
        ) => {
            let drops = match dropped {
                Some(TileGuard::Record(drops)) => Some(drops),
                None => None,
                Some(dropped) => panic!("no exact cut of a record to drop the part {dropped:?}"),
            };
            for (name, field) in fields.iter_mut() {
                let part = parts
                    .remove(name)
                    .unwrap_or_else(|| panic!("a part of a record holds its field {name}"));
                let drop = drops.and_then(|drops| drops.get(name));
                replace(field, drop, part, &stated_fields[name]);
            }
            *absent = stated_absent.clone();
        }
        (Tile::Union(arms), Tile::Union(parts), Tile::Union(stated_arms)) => {
            let drops = match dropped {
                Some(TileGuard::Union(drops)) => Some(drops),
                None => None,
                Some(dropped) => panic!("no exact cut of a variant to drop the part {dropped:?}"),
            };
            let mut kept: Vec<_> = std::mem::take(arms).into_iter().collect();
            *arms = parts
                .into_iter()
                .map(|(tag, part)| {
                    let carried = kept
                        .iter()
                        .position(|(kept_tag, kept)| *kept_tag == tag && kept.rows == part.rows)
                        .filter(|_| !part.rows.is_empty());
                    let Some(at) = carried else {
                        return (tag, part);
                    };
                    let (_, mut arm) = kept.swap_remove(at);
                    let stated = &stated_arms
                        .get(&tag)
                        .unwrap_or_else(|| panic!("the statements hold the arm {tag:?}"))
                        .tile;
                    let drop = drops.and_then(|drops| drops.get(&tag));
                    replace(&mut arm.tile, drop, part.tile, stated);
                    (tag, arm)
                })
                .collect();
        }
        (Tile::DataFunction { .. }, part, _) => {
            if let Some(dropped) = dropped {
                let TileGuard::Function(FunctionGuard::Domain(keys)) = dropped else {
                    panic!("no exact cut of {tile:?} to drop the part {dropped:?}")
                };
                let gone = keys_in(tile, keys, false);
                if !gone.is_empty() {
                    let mut keep = vec![true; root_domain(tile).len()];
                    gone.into_iter().for_each(|at| keep[at] = false);
                    tile.retain_keys(&keep);
                }
            }
            debug_assert!(
                keys_in(
                    tile,
                    &Predicate::from_column_value(root_domain(&part)),
                    false
                )
                .is_empty(),
                "the keys of a part are the ones the dropped region took out"
            );
            if !root_domain(&part).is_empty() {
                tile.append_keys(part, true);
            }
            tile.take_statements_from(statements);
        }
        (
            Tile::Store {
                state,
                seed,
                decided,
                frontier,
                closures,
            },
            Tile::Store {
                state: part_state,
                decided: part_decided,
                ..
            },
            Tile::Store {
                state: stated_state,
                seed: stated_seed,
                decided: stated_decided,
                frontier: stated_frontier,
                closures: stated_closures,
            },
        ) => {
            if let Some(dropped) = dropped
                && !matches!(dropped, TileGuard::Function(FunctionGuard::Domain(_)))
            {
                panic!("no exact cut of a store to drop the part {dropped:?}")
            }
            // Each changelog and the decided set are root collections keyed by position, so the
            // positions `dropped` names are replaced in each as a collection's keys are.
            let Tile::Record {
                fields: mut part_logs,
                ..
            } = *part_state
            else {
                panic!("a store's part holds a record of changelogs, not {part_state:?}")
            };
            let Tile::Record {
                fields: stated_logs,
                ..
            } = &**stated_state
            else {
                panic!("a store's statements hold a record of changelogs, not {stated_state:?}")
            };
            **state = changelogs(state, |name, log| {
                let mut log = log.clone();
                let part = part_logs
                    .remove(name)
                    .unwrap_or_else(|| panic!("a part of a store holds the changelog of {name}"));
                replace(&mut log, dropped, part, &stated_logs[name]);
                log
            });
            assert!(
                part_logs.is_empty(),
                "a store's tiling fixes its changelogs, so a part holds none the store lacks: {:?}",
                part_logs.keys().collect::<Vec<_>>()
            );
            replace(decided, dropped, *part_decided, stated_decided);
            for positions_of in std::iter::once(&**decided).chain(store_logs(state)) {
                assert!(
                    positions_of.root_keys_ascend(),
                    "a store's part holds positions above the ones it keeps: {positions_of:?}"
                );
            }
            *seed = stated_seed.clone();
            *frontier = stated_frontier.clone();
            *closures = stated_closures.clone();
        }
        (tile, ..) => match dropped {
            None => tile.take_statements_from(statements),
            Some(dropped) => panic!("no exact cut of {tile:?} to drop the part {dropped:?}"),
        },
    }
}

/// `state`, a store's record of changelogs, with each changelog mapped by `map`, which takes the
/// changelog's key name.
///
/// # Panics
///
/// Where `state` is no record.
fn changelogs(state: &Tile, mut map: impl FnMut(&SmolStr, &Tile) -> Tile) -> Tile {
    let Tile::Record { fields, absent } = state else {
        panic!("a store's state is a record of changelogs, not {state:?}")
    };
    Tile::Record {
        fields: fields
            .iter()
            .map(|(name, log)| (name.clone(), map(name, log)))
            .collect(),
        absent: absent.clone(),
    }
}

/// The changelogs of `state`, a store's record of changelogs.
fn store_logs(state: &Tile) -> impl Iterator<Item = &Tile> {
    let Tile::Record { fields, .. } = state else {
        panic!("a store's state is a record of changelogs, not {state:?}")
    };
    fields.values()
}

/// Panics unless each position of `added`, a store's collection appended to `held`, lies
/// strictly above the one before it, from `held`'s last on. `name` names the collection.
fn positions_ascend_from(held: &Tile, added: &Tile, name: &str) {
    let (held, added) = (root_domain(held), root_domain(added));
    let mut last = held.len().checked_sub(1).map(|at| held.index_at(at));
    for at in 0..added.len() {
        let position = added.index_at(at);
        assert!(
            last.as_ref().is_none_or(|last| *last < position),
            "a store's append holds positions strictly above the ones it is appended to, \
             ascending: {name} appends {position:?} after {last:?}"
        );
        last = Some(position);
    }
}

/// The keys of `collection`, a root collection, that `keys` admits, by index, deleted keys
/// included. Where `ascend` says the keys ascend and `keys` is a set of intervals, each interval's
/// keys are found by binary search; otherwise every key is tested.
///
/// # Panics
///
/// Where `collection` is no root collection, or `keys` names an enclosing path.
fn keys_in(collection: &Tile, keys: &Predicate, ascend: bool) -> Vec<usize> {
    let domain = root_domain(collection);
    assert!(
        !keys.qualifies(),
        "a part of a root collection names outermost keys, not {keys:?}"
    );
    let admitted = |at: usize| {
        #[cfg(test)]
        KEYS_TESTED.set(KEYS_TESTED.get() + 1);
        keys.contains(&domain.index_at(at))
    };
    match (keys.as_bool(), keys) {
        (Some(true), _) => (0..domain.len()).collect(),
        (Some(false), _) => Vec::new(),
        (None, Predicate::Intervals(intervals)) if ascend => {
            // The first key at or above `low`, and the first key above `high`: a bound an
            // interval leaves open is tested with the rest of its keys.
            let first_at_or_above = |low: &Value| partition(domain, |key| key < low);
            let first_above = |high: &Value| partition(domain, |key| key <= high);
            let mut found = Vec::new();
            for interval in intervals.intervals() {
                let from = interval.lval().map_or(0, first_at_or_above);
                let to = interval.rval().map_or(domain.len(), first_above);
                found.extend((from..to).filter(|&at| admitted(at)));
            }
            found
        }
        (None, _) => (0..domain.len()).filter(|&at| admitted(at)).collect(),
    }
}

/// The index of the first key of `domain`, whose keys ascend, for which `below` is false.
fn partition(domain: &Tile, below: impl Fn(&Value) -> bool) -> usize {
    let (mut low, mut high) = (0, domain.len());
    while low < high {
        let middle = low + (high - low) / 2;
        #[cfg(test)]
        KEYS_TESTED.set(KEYS_TESTED.get() + 1);
        match below(&domain.index_at(middle)) {
            true => low = middle + 1,
            false => high = middle,
        }
    }
    low
}

#[cfg(test)]
thread_local! {
    /// How many keys a cut on this thread has read, for the tests that bound a cut's cost.
    pub(crate) static KEYS_TESTED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// `collection`, a root collection, with only the keys at the indices `keys`, in that order, each
/// with its group and its deleted mark. Every level keeps its statement and what its keys follow.
fn select_keys(collection: &Tile, keys: &[usize]) -> Tile {
    let Tile::DataFunction {
        row_starts,
        domain,
        codomain,
        domain_predicate,
        deleted,
        keys_follow_beneath,
        ..
    } = collection
    else {
        panic!("a root collection, not {collection:?}")
    };
    assert!(
        row_starts.len() == 1 || keys.is_empty(),
        "a root collection over no row holds no key: {collection:?}"
    );
    Tile::DataFunction {
        row_starts: row_starts.clone(),
        domain: Box::new(domain.select_indices(keys.iter().copied(), keys.len())),
        codomain: Box::new(codomain.select_rows(keys)),
        domain_predicate: domain_predicate.clone(),
        deleted: keys
            .iter()
            .enumerate()
            .filter(|(_, from)| deleted.contains(**from))
            .map(|(to, _)| to)
            .collect(),
        keys_follow_beneath: *keys_follow_beneath,
    }
}

/// The keys of `tile`, a root collection: none where it stands over no row.
///
/// # Panics
///
/// Where `tile` is no collection, or a collection of more than one row.
fn root_domain(tile: &Tile) -> &Tile {
    let Tile::DataFunction {
        row_starts, domain, ..
    } = tile
    else {
        panic!("a root collection, not {tile:?}")
    };
    assert!(
        row_starts.len() <= 1,
        "a root collection stands over at most one row: {tile:?}"
    );
    debug_assert!(
        !row_starts.is_empty() || domain.is_empty(),
        "a root collection over no row holds no key: {tile:?}"
    );
    domain
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use bit_set::BitSet;
    use smol_str::SmolStr;

    use super::super::{KeysFollow, UnionArm};
    use crate::ccl::{FieldKey, TagMap};
    use crate::interpreter::{ColumnValue, FunctionGuard, Predicate, Tile, TileGuard, Value};

    fn ints(keys: Vec<u64>, deleted: &[usize], stated: Predicate) -> Tile {
        let values = keys.iter().map(|&key| key as i64 * 10).collect();
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(keys)),
            Box::new(Tile::Scalar(ColumnValue::Ints(values))),
            stated,
            deleted.iter().copied().collect::<BitSet>(),
        )
    }

    fn keys(keys: &[u64]) -> Predicate {
        Predicate::union_all(
            keys.iter()
                .map(|&key| Predicate::point(Value::UInt(key)))
                .collect(),
        )
    }

    fn domain(keys: Predicate) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(keys))
    }

    fn none() -> TileGuard {
        domain(Predicate::False)
    }

    /// A record of a scalar `n` and a collection `xs`.
    fn record(n: Option<i64>, xs: Tile) -> Tile {
        Tile::record(HashMap::from([
            (
                SmolStr::new("n"),
                Tile::Scalar(ColumnValue::Ints(n.into_iter().collect())),
            ),
            (SmolStr::new("xs"), xs),
        ]))
    }

    fn record_guard(n: bool, xs: TileGuard) -> TileGuard {
        TileGuard::Record(HashMap::from([
            (SmolStr::new("n"), TileGuard::Scalar(TileGuard::leaf(n))),
            (SmolStr::new("xs"), xs),
        ]))
    }

    /// Replacing keys keeps a deleted key the region leaves alone and one the part carries, and
    /// takes every statement from the statements given.
    #[test]
    fn replacing_keys_keeps_their_deleted_marks_and_takes_the_statements() {
        let mut cache = ints(vec![3, 1, 2, 0], &[1], Predicate::False);
        let live = ints(vec![3, 1, 2, 4, 5], &[1, 4], keys(&[0, 4]));
        let part = live.select_part(&domain(keys(&[2, 4, 5])));
        cache.replace_part(&domain(keys(&[0, 2])), part, &live.statements());
        assert_eq!(cache.in_key_order(), live.in_key_order());
        let Tile::DataFunction {
            domain,
            deleted,
            keys_follow_beneath,
            ..
        } = cache.in_key_order()
        else {
            unreachable!("a collection stays one")
        };
        assert_eq!(
            *domain,
            Tile::Scalar(ColumnValue::UInts(vec![1, 2, 3, 4, 5]))
        );
        assert_eq!(deleted, [0, 4].into_iter().collect::<BitSet>());
        assert_eq!(keys_follow_beneath, KeysFollow::Unstated);
    }

    /// Selecting a region and putting it back where it was dropped answers the value, whatever
    /// the region; selecting nothing keeps the statements and no key.
    #[test]
    fn a_part_put_back_in_its_place_answers_the_value() {
        let value = record(Some(7), ints(vec![2, 0, 1], &[2], keys(&[0])));
        for region in [
            record_guard(false, domain(keys(&[0, 1]))),
            record_guard(true, none()),
            record_guard(true, domain(Predicate::True)),
            record_guard(false, none()),
        ] {
            let mut rebuilt = value.clone();
            rebuilt.replace_part(&region, value.select_part(&region), &value.statements());
            assert_eq!(rebuilt.in_key_order(), value.in_key_order(), "{region:?}");
        }
        let Tile::Record { fields, .. } = value.statements() else {
            unreachable!("a record's statements are a record")
        };
        assert_eq!(fields["n"], Tile::Scalar(ColumnValue::Ints(Vec::new())));
        assert_eq!(fields["xs"], ints(Vec::new(), &[], keys(&[0])));
    }

    /// A record's part changes the fields its region names and leaves the others as they are,
    /// with the statements of every field taken from the later state.
    #[test]
    fn a_record_part_replaces_only_the_fields_it_names() {
        let mut cache = record(None, ints(vec![0, 1], &[], Predicate::False));
        let live = record(Some(5), ints(vec![0, 1, 2], &[], keys(&[0, 1])));
        let region = record_guard(true, domain(keys(&[2])));
        cache.replace_part(&region, live.select_part(&region), &live.statements());
        assert_eq!(cache.in_key_order(), live.in_key_order());
        // Key 1 is dropped and not carried, so it leaves the cache; `n` is left alone.
        let removed = record_guard(false, domain(keys(&[1])));
        let gone = record(Some(5), ints(vec![0, 2], &[], keys(&[0, 1])));
        cache.replace_part(
            &removed,
            gone.select_part(&none_of_record()),
            &gone.statements(),
        );
        assert_eq!(cache.in_key_order(), gone.in_key_order());
    }

    fn none_of_record() -> TileGuard {
        record_guard(false, none())
    }

    /// A collection of collections is cut by outermost key: the part under a key is its whole
    /// group, inner statements included.
    #[test]
    fn a_nested_collection_is_cut_by_outermost_key() {
        let value = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::Scalar(ColumnValue::UInts(vec![5, 6, 7])),
                Box::new(Tile::Scalar(ColumnValue::Ints(vec![1, 2, 3]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let part = value.select_part(&domain(keys(&[1])));
        let Tile::DataFunction { codomain, .. } = &part else {
            unreachable!("a collection's part is a collection")
        };
        assert_eq!(codomain.rows(), 1, "key 1's group is one row");
        assert_eq!(
            **codomain,
            Tile::grouped(
                vec![0],
                Tile::Scalar(ColumnValue::UInts(vec![7])),
                Box::new(Tile::Scalar(ColumnValue::Ints(vec![3]))),
                Predicate::False,
                BitSet::new(),
            )
        );
        let mut rebuilt = value.clone();
        rebuilt.replace_part(&domain(keys(&[1])), part, &value.statements());
        assert_eq!(rebuilt.in_key_order(), value.in_key_order());
    }

    fn tag(name: &str) -> FieldKey {
        FieldKey::Name(name.into())
    }

    fn variant(rows: Vec<usize>, keys: Vec<u64>) -> Tile {
        Tile::Union(TagMap::from_arms(vec![
            (
                tag("some"),
                UnionArm {
                    tile: match rows.is_empty() {
                        true => ints(Vec::new(), &[], Predicate::False).select_rows(&[]),
                        false => ints(keys, &[], Predicate::False),
                    },
                    rows,
                },
            ),
            (
                tag("none"),
                UnionArm {
                    rows: Vec::new(),
                    tile: Tile::Scalar(ColumnValue::Units(0)),
                },
            ),
        ]))
    }

    fn variant_guard(some: TileGuard) -> TileGuard {
        TileGuard::Union(TagMap::from_arms(vec![
            (tag("some"), some),
            (tag("none"), TileGuard::Scalar(Predicate::False)),
        ]))
    }

    /// A variant's part is cut arm by arm. An arm whose tag arrived since the earlier state is
    /// taken from the part, rows and all.
    #[test]
    fn a_variant_part_is_cut_arm_by_arm() {
        let mut cache = variant(Vec::new(), Vec::new());
        let live = variant(vec![0], vec![4, 5]);
        let region = variant_guard(domain(keys(&[4, 5])));
        cache.replace_part(&region, live.select_part(&region), &live.statements());
        assert_eq!(cache, live, "the tag arrives with its keys");
        let later = variant(vec![0], vec![4, 5, 6]);
        let region = variant_guard(domain(keys(&[6])));
        let part = later.select_part(&region);
        let Tile::Union(arms) = &part else {
            unreachable!("a variant's part is a variant")
        };
        let some = &arms.get(&tag("some")).expect("the arm").tile;
        assert_eq!(*some, ints(vec![6], &[], Predicate::False));
        cache.replace_part(&region, part, &later.statements());
        assert_eq!(cache, later);
    }

    /// An arm with no rows, as a root release of the arm leaves it, holds no key: a region naming
    /// keys under it cuts nothing, and a part of it puts back the arm as it is.
    #[test]
    fn an_arm_with_no_rows_cuts_nothing() {
        let mut released = variant(vec![0], vec![4, 5]);
        released.remove_guarded(variant_guard(domain(Predicate::True)));
        let Tile::Union(arms) = &released else {
            unreachable!("a variant stays one")
        };
        assert!(arms.get(&tag("some")).expect("the arm").rows.is_empty());
        let region = variant_guard(domain(keys(&[4, 5])));
        let part = released.select_part(&region);
        assert_eq!(
            part,
            released.statements(),
            "an arm with no rows holds no key"
        );
        let mut cache = variant(Vec::new(), Vec::new());
        cache.replace_part(&region, part, &released.statements());
        assert_eq!(cache, released);
    }

    /// A tag that arrives with no key under it is named by no region, and the statements carry
    /// the row it holds.
    #[test]
    fn a_tag_arriving_with_no_key_round_trips() {
        let mut cache = variant(Vec::new(), Vec::new());
        let live = variant(vec![0], Vec::new());
        let nothing = variant_guard(none());
        cache.replace_part(&nothing, live.select_part(&nothing), &live.statements());
        assert_eq!(cache, live);
    }

    /// A variant's tile can hold fewer arms than its tiling. The arms after a replace are the
    /// part's: an arm only the cache holds goes, and one only the part holds comes.
    #[test]
    fn a_variant_takes_its_arms_from_the_part() {
        let only =
            |name: &str, arm: UnionArm| Tile::Union(TagMap::from_arms(vec![(tag(name), arm)]));
        let none_arm = || UnionArm {
            rows: vec![0],
            tile: Tile::Scalar(ColumnValue::Units(1)),
        };
        // The tag moved from `none` to `some`: the release of `none` and the arrival of key 4
        // under `some` are the region, as a memo's recorded changes name them.
        let mut cache = only("none", none_arm());
        let live = only(
            "some",
            UnionArm {
                rows: vec![0],
                tile: ints(vec![4], &[], Predicate::False),
            },
        );
        let region = TileGuard::Union(TagMap::from_arms(vec![
            (tag("some"), domain(keys(&[4]))),
            (tag("none"), TileGuard::Scalar(Predicate::True)),
        ]));
        assert!(!region.is_universal());
        cache.replace_part(&region, live.select_part(&region), &live.statements());
        assert_eq!(cache, live);
        // An arm only the cache holds, carrying no row, goes with a region that names nothing.
        let mut both = Tile::Union(TagMap::from_arms(vec![
            (
                tag("some"),
                UnionArm {
                    rows: Vec::new(),
                    tile: ints(Vec::new(), &[], Predicate::False).select_rows(&[]),
                },
            ),
            (tag("none"), none_arm()),
        ]));
        let none = only("none", none_arm());
        let nothing = variant_guard(domain(Predicate::False));
        assert!(!nothing.is_universal());
        both.replace_part(&nothing, none.select_part(&nothing), &none.statements());
        assert_eq!(both, none);
    }

    /// A region naming paths beneath a key has no exact cut.
    #[test]
    #[should_panic(expected = "no exact cut")]
    fn a_region_beneath_a_key_has_no_cut() {
        let value = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(ints(vec![5, 6], &[], Predicate::False)),
            Predicate::False,
            BitSet::new(),
        );
        value.select_part(&TileGuard::Function(FunctionGuard::Codomain(Box::new(
            domain(keys(&[5])),
        ))));
    }
}
