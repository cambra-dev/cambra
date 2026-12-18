//! Test spellings of regions and tilings that take each domain from the keys a test writes.
//!
//! A region is canonical against its domain's range ([`KeyRange`](super::KeyRange)), and
//! production code names the domain. A test that writes `Predicate::point(Value::UInt(3))` means
//! a key of a `UInt` domain, so these spellings take the domain each key's variant is held as
//! ([`key_domain`]). A tiling read off a tile ([`Tiling::held_by`]) takes each level's domain
//! from its key column the same way.

use std::collections::HashMap;

use intervalsets::{Bounding, IntervalSet, MaybeEmpty};

use crate::ccl::{BaseType, FieldKey, TagMap};
use crate::interpreter::commit_operator::commit_clock_domain;
use crate::interpreter::{
    ColumnValue, Extent, KeyRange, Predicate, Projection, Tile, TileGuard, Tiling, Value,
    domain_prefix,
};

/// The domain a test's key `v` is a key of: the base domain of its variant, a record of its
/// fields' domains, a union of its one arm, or a collection of its bindings' keys and values.
///
/// # Panics
///
/// For a computable function, which is no key.
pub(crate) fn key_domain(v: &Value) -> Extent {
    match v {
        Value::Unit => Extent::Base(BaseType::Unit),
        Value::Int(_) => Extent::Base(BaseType::Int),
        Value::UInt(_) => Extent::Base(BaseType::UInt),
        Value::String(_) => Extent::Base(BaseType::String),
        Value::Bool(_) => Extent::Base(BaseType::Bool),
        Value::Record(fields) => Extent::Record(
            fields
                .iter()
                .map(|(name, field)| (name.clone(), key_domain(field)))
                .collect(),
        ),
        Value::Union { tag, inner } => {
            Extent::Union(TagMap::from_arms(vec![(tag.clone(), key_domain(inner))]))
        }
        Value::Function(bindings) => {
            let (domain, codomain) = match bindings.first() {
                Some(binding) => (key_domain(&binding.input), key_domain(&binding.output)),
                None => (Extent::Base(BaseType::Unit), Extent::Base(BaseType::Unit)),
            };
            Extent::Function {
                domain: Box::new(domain),
                codomain: Box::new(codomain),
            }
        }
        Value::ComputableFunction(_) => panic!("a computable function is no key: {v:?}"),
    }
}

/// The domain of the keys a column of a test's tile holds, by [`key_domain`]: a union names
/// every tag the column holds.
fn column_domain(column: &Tile) -> Extent {
    match column {
        Tile::Scalar(ColumnValue::Units(_)) => Extent::Base(BaseType::Unit),
        Tile::Scalar(ColumnValue::Ints(_)) => Extent::Base(BaseType::Int),
        Tile::Scalar(ColumnValue::UInts(_)) => Extent::Base(BaseType::UInt),
        Tile::Scalar(ColumnValue::Strings(_)) => Extent::Base(BaseType::String),
        Tile::Scalar(ColumnValue::Bools(_)) => Extent::Base(BaseType::Bool),
        Tile::Scalar(ColumnValue::Variants(values)) => {
            let mut arms: Vec<(FieldKey, Extent)> = Vec::new();
            for value in values {
                let Value::Union { tag, inner } = value else {
                    return key_domain(value);
                };
                if !arms.iter().any(|(held, _)| held == tag) {
                    arms.push((tag.clone(), key_domain(inner)));
                }
            }
            Extent::Union(TagMap::from_arms(arms))
        }
        Tile::Record { fields, .. } => Extent::Record(
            fields
                .iter()
                .map(|(name, field)| (name.clone(), column_domain(field)))
                .collect(),
        ),
        Tile::Union(arms) => Extent::Union(arms.map(|_, arm| column_domain(&arm.tile))),
        Tile::DataFunction {
            domain, codomain, ..
        } => Extent::Function {
            domain: Box::new(column_domain(domain)),
            codomain: Box::new(Tiling::held_by(codomain).extent()),
        },
        Tile::Aggregation { .. } | Tile::Store { .. } => {
            panic!("a key column holds values, not {column:?}")
        }
    }
}

impl Predicate {
    /// [`point_in`](Self::point_in) over the domain `v` is held as ([`key_domain`]).
    pub(crate) fn point(v: Value) -> Predicate {
        let domain = key_domain(&v);
        Predicate::point_in(v, &domain)
    }

    /// [`at_or_below_in`](Self::at_or_below_in) over the domain `v` is held as.
    pub(crate) fn at_or_below(v: Value) -> Predicate {
        let domain = key_domain(&v);
        Predicate::at_or_below_in(v, &domain)
    }

    /// [`below_in`](Self::below_in) over the domain `v` is held as.
    pub(crate) fn below(v: Value) -> Predicate {
        let domain = key_domain(&v);
        Predicate::below_in(v, &domain)
    }

    /// [`exactly_in`](Self::exactly_in) through the domains `path`'s keys are held as.
    pub(crate) fn exactly(path: &[Value]) -> Predicate {
        let levels = held_levels(path);
        Predicate::exactly_in(path, &levels.iter().collect::<Vec<_>>())
    }

    /// [`from_column_value_in`](Self::from_column_value_in) over the domain `cv` holds keys of.
    pub(crate) fn from_column_value(cv: &Tile) -> Predicate {
        Predicate::from_column_value_in(cv, &column_domain(cv))
    }

    /// [`intervals`](Self::intervals) over the range its first bound is held as. A set with no
    /// bound is empty or holds every value, which is `False` or `True` over every range.
    pub(crate) fn intervals_held(set: IntervalSet<Value>) -> Predicate {
        let bound = set
            .intervals()
            .iter()
            .flat_map(|run| [run.lval(), run.rval()])
            .flatten()
            .next();
        match bound {
            Some(bound) => {
                let range = KeyRange::of(&key_domain(bound));
                Predicate::intervals(set, range)
            }
            None if set.is_empty() => Predicate::False,
            None => Predicate::True,
        }
    }

    /// [`beneath`](Self::beneath) the row `row` through the domains its keys are held as.
    pub(crate) fn beneath_held(&self, row: &[Value], depth: usize) -> Predicate {
        let levels = held_levels(row);
        self.beneath(row, &levels.iter().collect::<Vec<_>>(), depth)
    }
}

/// The domains the keys of `path` are held as, outermost first ([`key_domain`]).
pub(crate) fn held_levels(path: &[Value]) -> Vec<Extent> {
    path.iter().map(key_domain).collect()
}

/// [`domain_prefix`] through the domains `path`'s keys are held as.
pub(crate) fn domain_prefix_held(path: Vec<Value>) -> TileGuard {
    let levels = held_levels(&path);
    domain_prefix(path, &levels.iter().collect::<Vec<_>>())
}

impl Projection {
    /// [`of_path`](Self::of_path) through the domains `path`'s keys are held as.
    pub(crate) fn of_path_held(path: &[Value]) -> Projection {
        let levels = held_levels(path);
        Projection::of_path(path, &levels.iter().collect::<Vec<_>>())
    }
}

impl Tile {
    /// [`append_level`](Self::append_level) over the tiling `self` is held as
    /// ([`Tiling::held_by`]).
    pub(crate) fn append_level_held(self, level: impl FnOnce(Tile) -> Tile) -> Tile {
        let tiling = Tiling::held_by(&self);
        self.append_level(level, &tiling)
    }
}

impl Tiling {
    /// The tiling of a test's `tile`, with each level's domain read off its key column
    /// ([`key_domain`]). A store's domain is the commit clock, and its codomain holds each key's
    /// values as its changelog holds them.
    pub(crate) fn held_by(tile: &Tile) -> Tiling {
        match tile {
            Tile::Scalar(_) => Tiling::Scalar(column_domain(tile)),
            Tile::Record { fields, .. } => Tiling::Record(
                fields
                    .iter()
                    .map(|(name, field)| (name.clone(), Tiling::held_by(field)))
                    .collect::<HashMap<_, _>>(),
            ),
            Tile::Union(arms) => Tiling::Union(arms.map(|_, arm| Tiling::held_by(&arm.tile))),
            Tile::DataFunction {
                domain, codomain, ..
            } => Tiling::DataFunction {
                domain: column_domain(domain),
                codomain: Box::new(Tiling::held_by(codomain)),
            },
            Tile::Aggregation {
                kind, accumulator, ..
            } => Tiling::Aggregation {
                kind: *kind,
                accumulator: Box::new(Tiling::held_by(accumulator)),
            },
            Tile::Store { state, .. } => {
                let Tile::Record { fields, .. } = &**state else {
                    panic!("a store's state is a record of changelogs: {state:?}")
                };
                Tiling::Store {
                    domain: commit_clock_domain(),
                    codomain: Box::new(Tiling::Record(
                        fields
                            .iter()
                            .map(|(key, changelog)| {
                                let Tile::DataFunction { codomain, .. } = changelog else {
                                    panic!("a store key's changelog is a collection: {changelog:?}")
                                };
                                (key.clone(), Tiling::held_by(codomain))
                            })
                            .collect::<HashMap<_, _>>(),
                    )),
                }
            }
        }
    }
}
