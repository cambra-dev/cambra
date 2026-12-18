//! The per-key rows and shared statements of a root collection memo.
//!
//! A root collection stands over one row, or over no row, and a collection over no row holds no
//! key. So each key of a root collection is one row of its codomain, and the part under a key is
//! that row whole.
//!
//! Taking a part out keeps a key's group, its values and its deleted mark together, and leaves
//! each level's statement intact. A memo restores the statements whole ([`Tile::from_parts`]).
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
    #[cfg(test)]
    pub(crate) fn select_part(&self, region: &TileGuard) -> Tile {
        if region.is_empty() {
            return self.statements();
        }
        if region.is_universal() {
            return self.clone();
        }
        match region {
            TileGuard::Function(FunctionGuard::Domain(keys)) => {
                select_keys(self, &keys_in(self, keys), true)
            }
            region => panic!("no exact cut of {self:?} to the part {region:?}"),
        }
    }

    /// Check that `statements` and `parts`, decoded from a checkpoint, fit
    /// [`Tile::from_parts`]: `statements` is a root collection holding no key, and each part is a root
    /// collection holding exactly the key it was recorded under, live. A record that does not fit
    /// answers why, so a start over it is refused rather than panicking at the install.
    pub(crate) fn check_parts(
        tiling: &Tiling,
        statements: &Tile,
        parts: &[(Value, Tile)],
    ) -> Result<(), String> {
        if !statements.check_from(tiling) || !validate_tile(statements) {
            return Err("the collection statements do not fit the output tiling".to_owned());
        }
        match root_domain_of(statements) {
            Some(keys) if keys.is_empty() => {}
            _ => return Err("the statements of a collection's parts hold a key".to_owned()),
        }
        if !parts.is_empty()
            && matches!(statements,Tile::DataFunction{row_starts,..} if row_starts.is_empty())
        {
            return Err("a collection without a root row cannot have live parts".into());
        }
        let mut scalar_present = None;
        let mut seen = HashSet::with_capacity(parts.len());
        for (key, part) in parts {
            if !seen.insert(key) {
                return Err(format!("two collection parts name key {key:?}"));
            }
            if !part.check_from(tiling) || !validate_tile(part) {
                return Err(format!(
                    "the part under {key:?} does not fit the output tiling"
                ));
            }
            if let Tile::DataFunction { codomain, .. } = part
                && let Tile::Scalar(_) = &**codomain
            {
                let present = !codomain.is_empty();
                if scalar_present
                    .replace(present)
                    .is_some_and(|prior| prior != present)
                {
                    return Err("a scalar column must cover every key or none".into());
                }
            }
            let Some(keys) = root_domain_of(part) else {
                return Err(format!("the part under {key:?} is no root collection"));
            };
            if keys.len() != 1 || live_key_at(part, 0).as_ref() != Some(key) {
                return Err(format!(
                    "the part under {key:?} holds another key than {key:?}"
                ));
            }
        }
        Ok(())
    }

    /// The root collection whose statements are `statements`'s and whose keys are those of `parts`,
    /// in order. Each part is a part of one state of a root collection, as [`row_at`](Self::row_at)
    /// gives it, and no two parts hold one key, so each part's keys are appended with no scan of
    /// the keys before them, and the statements are taken once.
    ///
    /// # Panics
    ///
    /// Where `statements` or a part is no root collection, or `statements` holds a key.
    pub(crate) fn from_parts(statements: &Tile, parts: impl IntoIterator<Item = Tile>) -> Tile {
        assert!(
            root_domain(statements).is_empty(),
            "the statements of a root collection hold no key: {statements:?}"
        );
        let mut whole = statements.clone();
        #[cfg(debug_assertions)]
        let mut seen = HashSet::new();
        for part in parts {
            let keys = root_domain(&part);
            #[cfg(debug_assertions)]
            for at in 0..keys.len() {
                let key = keys.index_at(at);
                debug_assert!(seen.insert(key.clone()), "two parts hold the key {key:?}");
            }
            if !keys.is_empty() {
                whole.append_keys(part, true);
            }
        }
        whole.take_statements_from(statements);
        whole
    }

    /// The rows of this collection under the outermost key `key`, with no level stating anything:
    /// what a checkpoint holds as that key's part. Every level's statements are in the
    /// [`statements`](Self::statements), and a statement under one key can change with an append
    /// under another, so a part holds rows alone.
    #[cfg(test)]
    pub(crate) fn row_under(&self, key: Value) -> Tile {
        rows_alone(self.select_part(&TileGuard::Function(FunctionGuard::Domain(
            Predicate::point(key),
        ))))
    }

    /// `row_under` the key at index `at` of this root collection's domain, a
    /// live key. The caller has already located the outer key. Packed fields may still need a row mapping.
    ///
    /// # Panics
    ///
    /// Where this value is no root collection, or `at` is no index of its domain.
    pub(crate) fn row_at(&self, at: usize) -> Tile {
        debug_assert!(
            live_key_at(self, at).is_some(),
            "{at} indexes a live key of {self:?}"
        );
        rows_alone(select_keys(self, &[at], false))
    }

    /// Gather a checkpoint batch in one pass over packed fields and union
    /// slots. The detached tile owns its rows before the cache lock is dropped.
    pub(crate) fn checkpoint_rows(&self, indices: &[usize]) -> Tile {
        rows_alone(select_keys(self, indices, false))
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

/// `part`, a part of a root collection, without its deleted keys and with no level stating
/// anything (`Tile::row_under`).
fn rows_alone(mut part: Tile) -> Tile {
    part.compact();
    part.map_level_predicates(&mut |_, _| Predicate::False);
    if let Tile::DataFunction {
        keys_follow_beneath,
        ..
    } = &mut part
    {
        *keys_follow_beneath = KeysFollow::Unstated;
    }
    part
}

/// The keys of `collection`, a root collection, that `keys` admits, by index, deleted keys
/// included.
///
/// # Panics
///
/// Where `collection` is no root collection, or `keys` names an enclosing path.
#[cfg(test)]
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
fn select_keys(collection: &Tile, keys: &[usize], keep_statement: bool) -> Tile {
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
        domain_predicate: if keep_statement {
            domain_predicate.clone()
        } else {
            Predicate::False
        },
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

/// The domain of `tile` where it is a root collection, which stands over at most one row.
fn root_domain_of(tile: &Tile) -> Option<&Tile> {
    let Tile::DataFunction {
        row_starts, domain, ..
    } = tile
    else {
        return None;
    };
    (row_starts.len() <= 1 && (!row_starts.is_empty() || domain.is_empty())).then_some(&**domain)
}

/// The live key at index `at` of `collection`'s domain, a root collection, read at that index
/// alone. `None` where `at` is no index of the domain or names a deleted key.
fn live_key_at(collection: &Tile, at: usize) -> Option<Value> {
    let Tile::DataFunction { deleted, .. } = collection else {
        return None;
    };
    let domain = root_domain(collection);
    (at < domain.len() && !deleted.contains(at)).then(|| domain.index_at(at))
}

#[cfg(test)]
mod tests {
    use bit_set::BitSet;

    use crate::interpreter::{ColumnValue, FunctionGuard, Predicate, Tile, TileGuard, Value};

    fn ints(keys: Vec<u64>, deleted: &[usize], stated: Predicate) -> Tile {
        let values = keys.iter().map(|&key| key as i64 * 10).collect();
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(keys)),
            Box::new(Tile::Scalar(ColumnValue::ints(values))),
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

    #[test]
    fn an_empty_root_cannot_install_a_live_part() {
        use crate::interpreter::{BaseType, Extent, Tiling};
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let mut header = ints(vec![], &[], Predicate::False);
        let Tile::DataFunction { row_starts, .. } = &mut header else {
            unreachable!()
        };
        row_starts.clear();
        let row = ints(vec![1], &[], Predicate::False);
        assert!(
            Tile::check_parts(&tiling, &header, &[(Value::UInt(1), row)]).is_err(),
            "an empty root cannot receive a live row"
        );
    }

    /// The parts of a collection's live keys, put together over its statements, answer the
    /// collection without its deleted keys.
    #[test]
    fn the_parts_of_every_live_key_answer_the_collection() {
        let value = ints(vec![3, 1, 2, 4, 5], &[1, 4], keys(&[0, 4]));
        let rebuilt = Tile::from_parts(
            &value.statements(),
            value
                .live_keys()
                .expect("a collection")
                .map(|(at, _)| value.row_at(at)),
        );
        let mut live = value.clone();
        live.compact();
        assert_eq!(rebuilt.in_key_order(), live.in_key_order());
    }

    /// The row at a live key's index is the row under that key.
    #[test]
    fn the_row_at_a_live_index_is_the_row_under_its_key() {
        let value = ints(vec![2, 0, 1], &[1], keys(&[0, 2]));
        for (at, key) in value.live_keys().expect("a collection") {
            assert_eq!(value.row_at(at), value.row_under(key.clone()), "{key:?}");
        }
    }

    /// Selecting nothing keeps the statements and no key.
    #[test]
    fn selecting_nothing_keeps_the_statements() {
        let value = ints(vec![2, 0, 1], &[2], keys(&[0]));
        assert_eq!(value.select_part(&none()), value.statements());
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
                Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2, 3]))),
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
                Box::new(Tile::Scalar(ColumnValue::ints(vec![3]))),
                Predicate::False,
                BitSet::new(),
            )
        );
        let rebuilt = Tile::from_parts(&value.statements(), [value.row_at(0), value.row_at(1)]);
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
