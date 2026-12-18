//! The [`Tiling`] type: the static shape descriptor for what a
//! [`TileOperator`](crate::interpreter::tile_operators::TileOperator) produces.

use smol_str::SmolStr;
use std::{collections::HashMap, fmt};

use bit_set::BitSet;

use super::curry_level::CurryLevel;
use crate::{
    ccl::{AggregateKind, FieldKey, TagMap},
    interpreter::{
        ColumnValue, Extent, FunctionGuard, Predicate, Tile, TileGuard, transform_hashmap_values,
        tuple_field,
    },
    util::fmt_record,
};

/// Every [`TileOperator`](crate::interpreter::tile_operators::TileOperator) has a tiling that
/// describes what kind of [`Tile`] it produces.
#[derive(Debug, Clone, PartialEq)]
pub enum Tiling {
    /// A single value, which may or may not be known.
    Scalar(Extent),
    /// A record of tilings.
    Record(HashMap<SmolStr, Tiling>),
    /// A variant whose payload holds a collection: one tiling per tag, each over the rows
    /// carrying it — the static shape of a [`Tile::Union`].
    Union(TagMap<Tiling>),
    /// A collection level: the static shape of a
    /// [`Tile::DataFunction`](crate::interpreter::tiling::Tile).
    DataFunction {
        /// The key extent this level introduces.
        domain: Extent,
        /// The values, over those keys — an [`Tiling::Aggregation`] is what a fold leaves
        /// here.
        codomain: Box<Tiling>,
    },
    /// Result of an aggregation
    Aggregation {
        kind: AggregateKind,
        /// The shape the fold leaves, which for `Sole` is the element's own.
        accumulator: Box<Tiling>,
    },
    /// A transactional store — the static shape of a [`Tile::Store`]: a step
    /// function from the commit-time domain to a per-key state record. Its
    /// extent is `Fun(domain, codomain)`, identical to a `DataFunction`; the
    /// distinction is the runtime step semantics (see [`Tile::Store`]).
    Store {
        /// The commit-time domain (`Txn`).
        domain: Extent,
        /// The per-key state record `{key: value}` the store maps each commit
        /// time to. One field per mutable variable and reply tap, each with that
        /// key's own value extent, where one shared extent could only name their
        /// union. Each field's tiling is the scalar value returned by a fold.
        /// [`Self::store_state`] gives its changelog's cell tiling.
        codomain: Box<Tiling>,
    },
}

impl Tiling {
    /// The layout of materialized cells. Collections inside a cell remain boxed values.
    pub fn cells(extent: Extent) -> Self {
        match extent {
            Extent::Record(fields) => Self::Record(
                fields
                    .into_iter()
                    .map(|(name, extent)| (name, Self::cells(extent)))
                    .collect(),
            ),
            Extent::Union(arms) => Self::Union(arms.map(|_, e| Self::cells(e.clone()))),
            extent => Self::Scalar(extent),
        }
    }

    /// The tiling a value of `extent` takes: a collection as a `DataFunction`, a record
    /// holding one as a record of its fields' tilings, a variant holding one as a union of its
    /// arms' tilings, and anything else as a `Scalar` column,
    /// which is what a consumer reading one row at a time reads. The inverse of
    /// [`Self::extent`] for these shapes.
    ///
    /// See `src/interpreter/design-operators.md`, "A collection inside a value stays a tile".
    pub fn from_extent(extent: &Extent) -> Tiling {
        match extent {
            Extent::Function { domain, codomain } => {
                Tiling::data_function((**domain).clone(), Tiling::from_extent(codomain))
            }
            Extent::Record(fields) => Tiling::Record(
                fields
                    .iter()
                    .map(|(name, e)| (name.clone(), Tiling::from_extent(e)))
                    .collect(),
            ),
            Extent::Union(arms) => Tiling::Union(arms.map(|_, e| Tiling::from_extent(e))),
            _ => Tiling::cells(extent.clone()),
        }
    }

    pub fn extent(&self) -> Extent {
        match self {
            Tiling::Scalar(e) => e.clone(),
            Tiling::Record(m) => Extent::Record(transform_hashmap_values(m, Tiling::extent)),
            Tiling::Union(arms) => Extent::Union(arms.map(|_, t| t.extent())),
            Tiling::Store { domain, codomain } => Extent::Function {
                domain: Box::new(domain.clone()),
                codomain: Box::new(codomain.extent()),
            },
            // One level per collection, and the nesting is the tiling's own.
            Tiling::DataFunction { domain, codomain } => Extent::Function {
                domain: Box::new(domain.clone()),
                codomain: Box::new(codomain.extent()),
            },
            Tiling::Aggregation { accumulator, .. } => accumulator.extent(),
        }
    }

    /// This tiling's empty tile at **no rows**, which is what a partial fold seeds with:
    /// its accumulator carries presence in its row count, so an empty one must have none.
    ///
    /// [`empty_tile`](Self::empty_tile) is the same tile at one row.
    pub fn empty_at_no_rows(&self) -> Tile {
        self.empty_at_rows(0)
    }

    pub fn universal_guard(&self) -> TileGuard {
        match self {
            Tiling::Scalar(..) => TileGuard::Scalar(Predicate::True),
            Tiling::Record(m) => {
                TileGuard::Record(transform_hashmap_values(m, |t| t.universal_guard()))
            }
            Tiling::Union(arms) => TileGuard::Union(arms.map(|_, t| t.universal_guard())),
            Tiling::DataFunction { .. } | Tiling::Store { .. } => {
                TileGuard::Function(FunctionGuard::Domain(Predicate::True))
            }
            Tiling::Aggregation { .. } => TileGuard::Aggregation(Predicate::True),
        }
    }

    pub fn empty_guard(&self) -> TileGuard {
        match self {
            Tiling::Scalar(..) => TileGuard::Scalar(Predicate::False),
            Tiling::Record(m) => {
                TileGuard::Record(transform_hashmap_values(m, |t| t.empty_guard()))
            }
            Tiling::Union(arms) => TileGuard::Union(arms.map(|_, t| t.empty_guard())),
            Tiling::DataFunction { .. } | Tiling::Store { .. } => {
                TileGuard::Function(FunctionGuard::Domain(Predicate::False))
            }
            Tiling::Aggregation { .. } => TileGuard::Aggregation(Predicate::False),
        }
    }

    /// The tiling of a [`Tile::Store`]'s `state`: the codomain record with each field
    /// turned into that key's changelog. A collection-valued key's change can
    /// hold a replacement or entry edits. [`Tile::check_from`] validates this shape.
    ///
    /// Panics on any tiling but a [`Tiling::Store`].
    pub fn store_state(&self) -> Tiling {
        let Tiling::Store { domain, codomain } = self else {
            panic!("store_state: not a store tiling: {self}")
        };
        let Tiling::Record(keys) = &**codomain else {
            panic!("a store's codomain is a per-key record; got {codomain}")
        };
        Tiling::Record(transform_hashmap_values(keys, |value| {
            Tiling::DataFunction {
                domain: domain.clone(),
                codomain: Box::new(match value {
                    Tiling::Scalar(extent) => Tiling::cells(
                        crate::interpreter::store_change::StoreChange::extent(extent),
                    ),
                    other => other.clone(),
                }),
            }
        }))
    }

    pub fn codomain(&self) -> Option<Tiling> {
        match self {
            Tiling::Scalar(Extent::Function { codomain, .. }) => {
                Some(Tiling::cells(*codomain.clone()))
            }
            Tiling::Store { codomain, .. } => Some(*codomain.clone()),
            Tiling::DataFunction { codomain, .. } => Some(*codomain.clone()),
            _ => None,
        }
    }

    /// The extent of this tiling's keys, where it is a collection: a data function, a store, or
    /// a function held as a scalar. [`domain_extent`](Self::domain_extent) is the owned form.
    pub fn domain(&self) -> Option<&Extent> {
        match self {
            Tiling::Scalar(Extent::Function { domain, .. }) => Some(domain),
            Tiling::Store { domain, .. } | Tiling::DataFunction { domain, .. } => Some(domain),
            _ => None,
        }
    }

    /// Return the domain extent if the the tiling represents a function.  This returns Some
    /// for Scalar(Function), Function, and Store.
    pub fn domain_extent(&self) -> Option<Extent> {
        match self {
            Tiling::Scalar(Extent::Function { domain, .. }) => Some(*domain.clone()),
            Tiling::Store { domain, .. } => Some(domain.clone()),
            Tiling::DataFunction { domain, .. } => Some(domain.clone()),
            _ => None,
        }
    }

    /// Gets the domain and codomain extents if the tiling represents a function, otherwise None.
    pub fn split_function_extent(&self) -> Option<(Extent, Extent)> {
        match self {
            Tiling::Scalar(Extent::Function { domain, codomain }) => {
                Some((*domain.clone(), *codomain.clone()))
            }
            Tiling::Store { domain, codomain } => Some((domain.clone(), codomain.extent())),
            // Split this collection off the front; what is left is its values' extent,
            // which for a deeper tiling is itself a collection.
            Tiling::DataFunction { domain, codomain } => Some((domain.clone(), codomain.extent())),
            _ => None,
        }
    }

    /// This tiling's empty tile, standing at one row and **calling nothing complete**.
    ///
    /// The predicate is the load-bearing half. Every collection level is built at
    /// `Predicate::False`, which says no key of its domain has been delivered — right for a
    /// producer that has not run yet, and wrong for a level that delivered its keys and had
    /// them released. Those two tiles are both empty and differ only here, so a consumer
    /// that reads a row as a whole is told "still filling" by both.
    ///
    /// Returning this from a shape mismatch buries that claim: a tile that fails to
    /// destructure is a broken contract, and answering "nothing is complete" turns it into
    /// a wrong answer somewhere downstream. Assert the shape instead.
    pub fn empty_tile(&self) -> Tile {
        self.empty_at_rows(1)
    }

    /// The empty tile of this tiling, vectorized over `rows` rows of the level above.
    ///
    /// A collection's run is empty at every row, so whatever sits under it stands at no rows
    /// at all — which is what makes the chain well formed rather than each level restating
    /// one row it does not have.
    ///
    /// Every collection level is `Predicate::False`: nothing here has been delivered.
    pub(crate) fn empty_at_rows(&self, rows: usize) -> Tile {
        match self {
            Tiling::Scalar(e) => Tile::from_values(Vec::new(), e),
            Tiling::Record(m) => {
                Tile::record(transform_hashmap_values(m, |t| t.empty_at_rows(rows)))
            }
            // Nothing has arrived, so no row carries a tag yet.
            Tiling::Union(arms) => Tile::Union(arms.map(|_, t| crate::interpreter::UnionArm {
                rows: Vec::new(),
                tile: t.empty_at_rows(0),
            })),
            Tiling::DataFunction { domain, codomain } => Tile::grouped(
                vec![0; rows],
                Tile::from_values(Vec::new(), domain),
                Box::new(codomain.empty_at_rows(0)),
                Predicate::False,
                BitSet::new(),
            ),
            Tiling::Aggregation { kind, accumulator } => Tile::Aggregation {
                kind: *kind,
                terminal: Vec::new(),
                accumulator: Box::new(accumulator.empty_at_no_rows()),
            },
            // An empty store: every key's changelog empty, frontier undecided, live,
            // and no key closed — a writer that has not been pulled yet may still
            // write any of them. The key space is the record's, so it is present from
            // the start even though nothing has been written.
            // Vectorized like every other tile: a flat store stands at one row, and a
            // nested store's collection of them at one per enclosing row.
            Tiling::Store { domain, codomain } => Tile::Store {
                state: Box::new(self.store_state().empty_at_rows(rows)),
                seed: Box::new(codomain.empty_at_rows(rows)),
                decided: Box::new(Tile::grouped(
                    vec![0; rows],
                    Tile::from_values(Vec::new(), domain),
                    Box::new(Tile::Scalar(ColumnValue::Units(0))),
                    Predicate::False,
                    BitSet::new(),
                )),
                frontier: Box::new(super::store_frontier_rows(
                    std::iter::repeat_n(None, rows),
                    domain,
                    Predicate::False,
                )),
                closures: crate::interpreter::StoreClosures::uniform(false),
                attempts: Vec::new(),
            },
        }
    }

    /// Whether a tile of this tiling fits in one column: a `Scalar`, or a `Record` of such
    /// tilings at any depth, which `scalar_tile_to_column_value` turns into one column of records.
    pub fn is_scalar(&self) -> bool {
        match self {
            Tiling::Scalar(..) => true,
            Tiling::Record(m) => m.values().all(Tiling::is_scalar),
            Tiling::Union(arms) => arms.values().all(Tiling::is_scalar),
            _ => false,
        }
    }

    pub fn has_domain(&self) -> bool {
        self.domain_extent().is_some()
    }

    /// Whether this tiling is a collection **level**, the test an operator makes when it
    /// walks a chain of them.
    ///
    /// Narrower than [`Self::has_domain`], which a materialized function cell and a store
    /// also answer: only this variant has its keys in a column and a tiling under them.
    pub fn is_data_function(&self) -> bool {
        matches!(self, Tiling::DataFunction { .. })
    }

    /// Whether this layout requires materialized values at its leaves. An
    /// aggregate arm can carry its accumulator before the final value exists.
    pub(crate) fn is_cell_layout(&self) -> bool {
        match self {
            Self::Scalar(_) => true,
            Self::Record(fields) => fields.values().all(Self::is_cell_layout),
            Self::Union(arms) => arms.values().all(Self::is_cell_layout),
            _ => false,
        }
    }

    /// Whether a level sits here, or inside a record here — the static counterpart of
    /// [`Tile::holds_a_level`](crate::interpreter::Tile::holds_a_level), which carries the rule.
    /// It is also the test an operator makes before materializing a value into a column,
    /// which has nowhere to put a level.
    ///
    /// [`Extent::holds_a_collection`] asks the other question, whether the value type contains
    /// a collection at all, which a column of maps answers yes and this one no.
    pub fn holds_a_level(&self) -> bool {
        match self {
            Tiling::DataFunction { .. } => true,
            Tiling::Record(fields) => fields.values().any(Tiling::holds_a_level),
            Tiling::Union(arms) => arms.values().any(Tiling::holds_a_level),
            Tiling::Scalar(_) | Tiling::Aggregation { .. } | Tiling::Store { .. } => false,
        }
    }

    /// The tiling of the record field `name`.
    ///
    /// # Panics
    ///
    /// Where this is no record tiling with that field.
    pub(crate) fn field(&self, name: &str) -> &Tiling {
        match self {
            Tiling::Record(fields) => fields
                .get(name)
                .unwrap_or_else(|| panic!("{self} has no field `{name}`")),
            other => panic!("{other} is no record tiling, so it has no field `{name}`"),
        }
    }

    /// The tiling of the union arm `tag`.
    ///
    /// # Panics
    ///
    /// Where this is no union tiling with that arm.
    pub(crate) fn arm(&self, tag: &FieldKey) -> &Tiling {
        match self {
            Tiling::Union(arms) => arms
                .get(tag)
                .unwrap_or_else(|| panic!("{self} has no arm `{tag}`")),
            other => panic!("{other} is no union tiling, so it has no arm `{tag}`"),
        }
    }

    /// The key extent and the values' tiling of a collection level.
    ///
    /// # Panics
    ///
    /// Where this is no [`Tiling::DataFunction`].
    pub(crate) fn level(&self) -> (&Extent, &Tiling) {
        match self {
            Tiling::DataFunction { domain, codomain } => (domain, codomain),
            other => panic!("{other} is no collection level"),
        }
    }

    /// The key extent of each collection level, outermost first: the domains of the chain
    /// [`values_at`](Self::values_at) steps through, then a store's positions where the chain
    /// ends in a store. A path of `𝑛` keys from this tiling's root runs through the first `𝑛`
    /// ([`Predicate::exactly_in`]).
    pub fn level_domains(&self) -> Vec<&Extent> {
        let mut domains = Vec::new();
        let mut node = self;
        loop {
            match node {
                Tiling::DataFunction { domain, codomain } => {
                    domains.push(domain);
                    node = codomain;
                }
                Tiling::Store { domain, .. } => {
                    domains.push(domain);
                    return domains;
                }
                _ => return domains,
            }
        }
    }

    /// The tiling at `level`, which is `self` at [`CurryLevel::OUTERMOST`] — the static
    /// counterpart of [`Tile::values_at`].
    pub fn values_at(&self, level: CurryLevel) -> &Tiling {
        match (level.index(), self) {
            (0, _) => self,
            (_, Tiling::DataFunction { codomain, .. }) => codomain.values_at(level.in_codomain()),
            (_, other) => panic!("no {level} in {other}"),
        }
    }

    /// The tiling sitting under this chain, the static counterpart of
    /// [`Tile::deepest_values`], which carries the rule. A tiling that is not a collection
    /// is its own deepest values, a record included.
    pub fn deepest_values(&self) -> &Tiling {
        match self {
            Tiling::DataFunction { codomain, .. } => codomain.deepest_values(),
            other => other,
        }
    }

    /// How many collection levels this tiling carries before its values — the number of
    /// `⤇` in the curried data function `K₀ ⤇ … ⤇ V`.
    pub fn levels(&self) -> usize {
        match self {
            Tiling::DataFunction { codomain, .. } => 1 + codomain.levels(),
            _ => 0,
        }
    }

    /// Return the tiling produced by mapping `output_extent` over this tiling's
    /// domain (if any).
    ///
    /// If `self` has no domain (i.e. is scalar), returns `Tiling::Scalar(output_extent)`.
    /// If `self` is a function, returns a one-level function with the same domain but
    /// `Tiling::Scalar(output_extent)` as the codomain.
    pub fn map_output(&self, output_extent: Extent) -> Tiling {
        match self.domain_extent() {
            None => Tiling::cells(output_extent),
            Some(domain) => Tiling::data_function(domain, Tiling::cells(output_extent)),
        }
    }

    /// The collection `domain ⤇ codomain`.
    pub fn data_function(domain: Extent, codomain: Tiling) -> Tiling {
        Tiling::DataFunction {
            domain,
            codomain: Box::new(codomain),
        }
    }

    /// This collection tiling with a level appended below its innermost one — the shape
    /// [`Tile::append_level`] gives the tiles.
    ///
    /// A collection is the base case, so an operator that appends a level tiles one deeper
    /// than its input at whatever depth it arrives, and is closed under its own output.
    pub fn append_level(&self, domain: Extent, codomain: Tiling) -> Tiling {
        match self {
            Tiling::DataFunction {
                domain: outer,
                codomain: inner,
            } if inner.is_data_function() => Tiling::DataFunction {
                domain: outer.clone(),
                codomain: Box::new(inner.append_level(domain, codomain)),
            },
            // The innermost collection: the new level takes the place of its values.
            Tiling::DataFunction { domain: outer, .. } => Tiling::DataFunction {
                domain: outer.clone(),
                codomain: Box::new(Tiling::DataFunction {
                    domain,
                    codomain: Box::new(codomain),
                }),
            },
            other => panic!("append_level expects a collection tiling, got {other}"),
        }
    }

    /// Helper to create a tuple tiling, i.e. a Record tiling where all fields are from `tuple_field`
    pub fn tuple(tilings: &[Tiling]) -> Tiling {
        Tiling::Record(
            tilings
                .iter()
                .enumerate()
                .map(|(i, t)| (tuple_field(i), t.clone()))
                .collect(),
        )
    }
}

impl fmt::Display for Tiling {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Tiling::Scalar(e) => write!(f, "{e:?}"),
            Tiling::Record(fields) => fmt_record(f, fields),
            Tiling::Union(arms) => {
                write!(f, "{{")?;
                for (i, (tag, arm)) in arms.iter().enumerate() {
                    let sep = if i == 0 { "" } else { " | " };
                    write!(f, "{sep}`{tag}{{{arm}}}")?;
                }
                write!(f, "}}")
            }
            Tiling::Store { domain, codomain } => write!(f, "Store({domain:?} → {codomain})"),
            // One `→` per level rather than a nested `Fn(…)` each, which is how a curried
            // function reads.
            Tiling::DataFunction { domain, codomain } => {
                write!(f, "Fn({domain:?} → ")?;
                let mut node = codomain.as_ref();
                while let Tiling::DataFunction { domain, codomain } = node {
                    write!(f, "{domain:?} → ")?;
                    node = codomain;
                }
                write!(f, "{node})")
            }
            Tiling::Aggregation { kind, accumulator } => {
                write!(f, "agg({kind:?}, {accumulator})")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::AggregateKind;
    use crate::interpreter::{Extent, tiling::tests::*};

    // ── Tiling::extent ────────────────────────────────────────────────────────

    #[test]
    fn tiling_extent_scalar() {
        assert_eq!(Tiling::Scalar(int()).extent(), int());
    }

    #[test]
    fn tiling_extent_one_level() {
        let t = scalar_function(int(), bool_ext());
        assert_eq!(
            t.extent(),
            Extent::Function {
                domain: Box::new(int()),
                codomain: Box::new(bool_ext()),
            }
        );
    }

    #[test]
    fn tiling_extent_lookup_function() {
        let t = two_level(range(4), int(), int());
        assert_eq!(
            t.extent(),
            Extent::Function {
                domain: Box::new(range(4)),
                codomain: Box::new(Extent::Function {
                    domain: Box::new(int()),
                    codomain: Box::new(int()),
                }),
            }
        );
    }

    #[test]
    fn tiling_extent_aggregation() {
        let t = Tiling::Aggregation {
            kind: AggregateKind::Sum,
            accumulator: Box::new(Tiling::cells(int())),
        };
        assert_eq!(t.extent(), int());
    }

    // ── Tiling::universal_guard / empty_guard ─────────────────────────────────

    #[test]
    fn universal_guard_scalar() {
        assert!(Tiling::Scalar(int()).universal_guard().is_universal());
    }

    #[test]
    fn empty_guard_scalar() {
        assert!(Tiling::Scalar(int()).empty_guard().is_empty());
    }

    #[test]
    fn universal_guard_lookup_function() {
        assert!(
            two_level(int(), int(), bool_ext())
                .universal_guard()
                .is_universal()
        );
    }

    #[test]
    fn empty_guard_lookup_function() {
        assert!(two_level(int(), int(), bool_ext()).empty_guard().is_empty());
    }

    #[test]
    fn universal_guard_aggregation() {
        let t = Tiling::Aggregation {
            kind: AggregateKind::Sum,
            accumulator: Box::new(Tiling::cells(int())),
        };
        assert!(t.universal_guard().is_universal());
    }

    #[test]
    fn empty_guard_aggregation() {
        let t = Tiling::Aggregation {
            kind: AggregateKind::Sum,
            accumulator: Box::new(Tiling::cells(int())),
        };
        assert!(t.empty_guard().is_empty());
    }

    #[test]
    fn universal_guard_one_level() {
        let g = scalar_function(int(), bool_ext()).universal_guard();
        assert!(g.is_universal());
        assert!(!g.is_empty());
    }

    #[test]
    fn empty_guard_one_level() {
        let g = scalar_function(int(), bool_ext()).empty_guard();
        assert!(g.is_empty());
        assert!(!g.is_universal());
    }

    #[test]
    fn universal_guard_record_all_universal() {
        let t = record_tiling(&[("x", Tiling::cells(int())), ("y", Tiling::cells(int()))]);
        assert!(t.universal_guard().is_universal());
    }

    // ── Tiling::codomain ──────────────────────────────────────────────────────

    #[test]
    fn codomain_one_level() {
        let t = scalar_function(int(), bool_ext());
        assert_eq!(t.codomain(), Some(Tiling::Scalar(bool_ext())));
    }

    #[test]
    fn codomain_scalar_function_extent() {
        let t = Tiling::cells(Extent::Function {
            domain: Box::new(int()),
            codomain: Box::new(bool_ext()),
        });
        assert_eq!(t.codomain(), Some(Tiling::Scalar(bool_ext())));
    }

    #[test]
    fn codomain_scalar_non_function_is_none() {
        assert_eq!(Tiling::Scalar(int()).codomain(), None);
    }

    /// The codomain is what sits one level in, which for a chain is the collection below
    /// rather than the value at the bottom — applying a key yields the rest of the chain.
    #[test]
    fn codomain_of_two_levels_is_the_level_below_it() {
        assert_eq!(
            two_level(int(), bool_ext(), int()).codomain(),
            Some(Tiling::data_function(bool_ext(), Tiling::Scalar(int())))
        );
    }

    // ── Tiling::domain_extent ─────────────────────────────────────────────────

    #[test]
    fn domain_extent_one_level() {
        assert_eq!(
            scalar_function(int(), bool_ext()).domain_extent(),
            Some(int())
        );
    }

    #[test]
    fn domain_extent_lookup_function() {
        assert_eq!(
            two_level(range(4), int(), bool_ext()).domain_extent(),
            Some(range(4))
        );
    }

    #[test]
    fn domain_extent_scalar_function() {
        let t = Tiling::cells(Extent::Function {
            domain: Box::new(int()),
            codomain: Box::new(bool_ext()),
        });
        assert_eq!(t.domain_extent(), Some(int()));
    }

    #[test]
    fn domain_extent_plain_scalar_is_none() {
        assert_eq!(Tiling::Scalar(int()).domain_extent(), None);
    }

    // ── Tiling::split_function_extent ─────────────────────────────────────────

    #[test]
    fn split_function_extent_one_level() {
        assert_eq!(
            scalar_function(int(), bool_ext()).split_function_extent(),
            Some((int(), bool_ext()))
        );
    }

    /// Splitting takes one level off the front, so a deeper tiling's codomain is the
    /// collection that is left.
    #[test]
    fn split_function_extent_two_level_leaves_a_collection() {
        assert_eq!(
            two_level(int(), bool_ext(), int()).split_function_extent(),
            Some((
                int(),
                Extent::Function {
                    domain: Box::new(bool_ext()),
                    codomain: Box::new(int()),
                }
            ))
        );
    }

    #[test]
    fn split_function_extent_scalar_function() {
        let t = Tiling::cells(Extent::Function {
            domain: Box::new(int()),
            codomain: Box::new(bool_ext()),
        });
        assert_eq!(t.split_function_extent(), Some((int(), bool_ext())));
    }

    #[test]
    fn split_function_extent_non_function_is_none() {
        assert_eq!(Tiling::Scalar(int()).split_function_extent(), None);
    }

    // ── Tiling::is_scalar / has_domain ──────────────────────────────────────

    #[test]
    fn is_scalar_plain_scalar() {
        assert!(Tiling::Scalar(int()).is_scalar());
    }

    #[test]
    fn is_scalar_record_of_scalars() {
        let t = record_tiling(&[
            ("a", Tiling::cells(int())),
            ("b", Tiling::cells(bool_ext())),
        ]);
        assert!(t.is_scalar());
    }

    #[test]
    fn is_scalar_record_with_non_scalar_field() {
        let t = record_tiling(&[("a", scalar_function(int(), bool_ext()))]);
        assert!(!t.is_scalar());
    }

    #[test]
    fn is_scalar_one_level_is_false() {
        assert!(!scalar_function(int(), bool_ext()).is_scalar());
    }

    #[test]
    fn is_data_function_one_level() {
        assert!(scalar_function(int(), bool_ext()).has_domain());
    }

    #[test]
    fn is_data_function_lookup() {
        assert!(two_level(int(), bool_ext(), int()).has_domain());
    }

    #[test]
    fn is_data_function_scalar_is_false() {
        assert!(!Tiling::Scalar(int()).has_domain());
    }

    // ── Tiling::map_output ────────────────────────────────────────────────────

    #[test]
    fn map_output_from_scalar_gives_scalar() {
        let result = Tiling::cells(int()).map_output(bool_ext());
        assert_eq!(result, Tiling::Scalar(bool_ext()));
    }

    #[test]
    fn map_output_from_one_level_preserves_domain() {
        let t = scalar_function(int(), bool_ext());
        let result = t.map_output(range(3));
        assert_eq!(
            result,
            Tiling::data_function(int(), Tiling::Scalar(range(3)))
        );
    }

    // ── Tiling::empty_tile ────────────────────────────────────────────────────

    #[test]
    fn empty_tile_scalar_is_empty() {
        let tiling = Tiling::cells(int());
        let tile = tiling.empty_tile();
        assert!(tile.is_empty());
        assert!(!tile.is_terminal(&tiling));
    }

    #[test]
    fn empty_tile_one_level_is_empty() {
        let tiling = scalar_function(int(), bool_ext());
        let tile = tiling.empty_tile();
        assert!(tile.is_empty());
        assert!(!tile.is_terminal(&tiling));
    }

    #[test]
    fn empty_tile_lookup_function_is_empty() {
        let tiling = two_level(int(), bool_ext(), int());
        let tile = tiling.empty_tile();
        assert!(tile.is_empty());
        assert!(!tile.is_terminal(&tiling));
    }

    // ── Tiling Display ────────────────────────────────────────────────────────

    #[test]
    fn display_scalar() {
        assert_eq!(Tiling::Scalar(int()).to_string(), "Int");
    }

    #[test]
    fn display_one_level() {
        let s = scalar_function(int(), bool_ext()).to_string();
        assert!(s.contains("→"), "expected arrow in '{s}'");
    }

    #[test]
    fn display_two_levels() {
        // The whole rendering, not a substring: a substring test passes with an
        // unbalanced delimiter.
        let s = two_level(range(4), int(), bool_ext()).to_string();
        assert_eq!(s, "Fn(0..4 → Int → Bool)");
    }

    #[test]
    fn display_aggregation() {
        let s = Tiling::Aggregation {
            kind: AggregateKind::Sum,
            accumulator: Box::new(Tiling::cells(int())),
        }
        .to_string();
        assert!(s.starts_with("agg("), "expected 'agg(' in '{s}'");
    }

    // ── Tiling::append_level ──────────────────────────────────────────────────

    #[test]
    fn append_level_reads_a_one_level_collection_as_the_base_case() {
        let deeper =
            scalar_function(int(), bool_ext()).append_level(range(4), Tiling::cells(bool_ext()));
        assert_eq!(deeper, two_level(int(), range(4), bool_ext()));
    }

    #[test]
    fn append_level_is_closed_under_its_own_output() {
        let deeper =
            two_level(int(), range(4), bool_ext()).append_level(int(), Tiling::cells(int()));
        assert_eq!(
            deeper,
            Tiling::data_function(
                int(),
                Tiling::data_function(
                    range(4),
                    Tiling::data_function(int(), Tiling::Scalar(int()))
                )
            ),
            "the new level is innermost"
        );
    }
}
