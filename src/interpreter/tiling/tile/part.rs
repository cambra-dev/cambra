//! The part of a root collection that a guard of its outermost keys names, taken out and put
//! back: what a checkpoint part holds of a memo's collection cache
//! (`crate::interpreter::tile_operators::fanout`, `MemoProducer`) or of a rekey's output
//! (`crate::interpreter::tile_operators::rekey_sorted`).
//!
//! A root collection stands over one row, or over no row, and a collection over no row holds no
//! key. So each key of a root collection is one row of its codomain, and the part under a key is
//! that row whole.
//!
//! Both operations keep a key's group, its values and its deleted mark together, and leave every
//! level's statement as the value has it. A level's statement is one predicate over all of the
//! level's paths, and no subset of the keys holds it. No other region shape has an exact cut here,
//! and both operations panic on one: a guard naming paths beneath a key, or a qualified key.
use super::*;

impl Tile {
    /// The part of this root collection that `region` names: the keys `region` admits, deleted
    /// keys included, each with its group and its deleted mark. An empty `region` answers the
    /// [`statements`](Self::statements).
    ///
    /// # Panics
    ///
    /// Where this value is no root collection, or `region` has no exact cut (the module
    /// documentation).
    pub(crate) fn select_part(&self, region: &TileGuard) -> Tile {
        if region.is_empty() {
            return self.statements();
        }
        if region.is_universal() {
            return self.clone();
        }
        match region {
            TileGuard::Function(FunctionGuard::Domain(keys)) => {
                select_keys(self, &keys_in(self, keys))
            }
            region => panic!("no exact cut of {self:?} to the part {region:?}"),
        }
    }

    /// Drop the keys `dropped` names, put `part` in their place, and take every statement from
    /// `statements`. `part` is [`select_part`](Self::select_part) of a later state of this
    /// collection at a region inside `dropped`, and `statements` is that state's
    /// [`statements`](Self::statements). The kept keys stay in their order, and the keys of `part`
    /// follow them. Where `dropped` names every key, `part` is taken as it is, statements
    /// included.
    ///
    /// # Panics
    ///
    /// Where this value is no root collection, `dropped` has no exact cut, or `part` holds a key
    /// this value keeps.
    pub(crate) fn replace_part(&mut self, dropped: &TileGuard, part: Tile, statements: &Tile) {
        if dropped.is_universal() {
            *self = part;
            return;
        }
        if !dropped.is_empty() {
            let TileGuard::Function(FunctionGuard::Domain(keys)) = dropped else {
                panic!("no exact cut of {self:?} to drop the part {dropped:?}")
            };
            let gone = keys_in(self, keys);
            if !gone.is_empty() {
                let mut keep = vec![true; root_domain(self).len()];
                gone.into_iter().for_each(|at| keep[at] = false);
                self.retain_keys(&keep);
            }
        }
        debug_assert!(
            keys_in(self, &Predicate::from_column_value(root_domain(&part))).is_empty(),
            "the keys of a part are the ones the dropped region took out"
        );
        if !root_domain(&part).is_empty() {
            self.append_keys(part, true);
        }
        self.take_statements_from(statements);
    }

    /// The rows of this collection under the outermost key `key`, with no level stating anything:
    /// what a checkpoint holds as that key's part. Every level's statements are in the
    /// [`statements`](Self::statements), and a statement under one key can change with an append
    /// under another, so a part holds rows alone.
    pub(crate) fn row_under(&self, key: Value) -> Tile {
        let mut row = self.select_part(&TileGuard::Function(FunctionGuard::Domain(
            Predicate::point(key),
        )));
        row.compact();
        row.map_level_predicates(&mut |_, _| Predicate::False);
        if let Tile::DataFunction {
            keys_follow_beneath,
            ..
        } = &mut row
        {
            *keys_follow_beneath = KeysFollow::Unstated;
        }
        row
    }

    /// The rows of this collection under the outermost key `key`, each level beneath stating only
    /// the paths under `key`, and the root level stating nothing: a key's part for a breaker that
    /// keeps no statement beneath its root elsewhere, and whose statements under a key change only
    /// with that key's rows.
    pub(crate) fn row_stated_under(&self, key: Value) -> Tile {
        let mut row = self.select_part(&TileGuard::Function(FunctionGuard::Domain(
            Predicate::point(key.clone()),
        )));
        row.compact();
        if let Tile::DataFunction {
            domain_predicate,
            keys_follow_beneath,
            codomain,
            ..
        } = &mut row
        {
            *domain_predicate = Predicate::False;
            *keys_follow_beneath = KeysFollow::Unstated;
            let path = [key];
            codomain.map_level_predicates(&mut |depth, statement| {
                statement.within(&path, depth).beneath(&path, depth)
            });
        }
        row
    }

    /// This root collection with no key: every level's statement and what its keys follow.
    ///
    /// # Panics
    ///
    /// Where this value is no collection.
    pub(crate) fn statements(&self) -> Tile {
        let Tile::DataFunction {
            row_starts,
            domain,
            codomain,
            domain_predicate,
            keys_follow_beneath,
            ..
        } = self
        else {
            panic!("the statements of a root collection, not of {self:?}")
        };
        Tile::DataFunction {
            row_starts: vec![0; row_starts.len()],
            domain: Box::new(domain.select_indices(std::iter::empty(), 0)),
            codomain: Box::new(codomain.select_rows(&[])),
            domain_predicate: domain_predicate.clone(),
            deleted: BitSet::new(),
            keys_follow_beneath: *keys_follow_beneath,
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

/// The keys of `collection`, a root collection, that `keys` admits, by index, deleted keys
/// included.
///
/// # Panics
///
/// Where `collection` is no root collection, or `keys` names an enclosing path.
fn keys_in(collection: &Tile, keys: &Predicate) -> Vec<usize> {
    let domain = root_domain(collection);
    assert!(
        !keys.qualifies(),
        "a part of a root collection names outermost keys, not {keys:?}"
    );
    match keys.as_bool() {
        Some(true) => (0..domain.len()).collect(),
        Some(false) => Vec::new(),
        None => (0..domain.len())
            .filter(|&at| keys.contains(&domain.index_at(at)))
            .collect(),
    }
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
    use bit_set::BitSet;

    use super::super::KeysFollow;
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
        let value = ints(vec![2, 0, 1], &[2], keys(&[0]));
        for region in [domain(keys(&[0, 1])), none(), domain(Predicate::True)] {
            let mut rebuilt = value.clone();
            rebuilt.replace_part(&region, value.select_part(&region), &value.statements());
            assert_eq!(rebuilt.in_key_order(), value.in_key_order(), "{region:?}");
        }
        assert_eq!(value.statements(), ints(Vec::new(), &[], keys(&[0])));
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
