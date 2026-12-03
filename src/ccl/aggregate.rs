//! Aggregation kinds, the lists of them aggregation operators fold by, and their
//! interpreter-facing fold semantics.

use std::sync::Arc;

use smol_str::SmolStr;

use crate::ccl::BaseType;
use crate::interpreter::{ColumnValue, Extent, Tile, Tiling};

/// Types of aggregations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum AggregateKind {
    Sum,
    Max,
    Min,
    /// The terminal aggregate: consume a collection of any element type and
    /// yield the single `unit` value. Its accumulator is `unit` (identity
    /// `unit`, merge `unit ⊕ unit = unit`), so it collapses a group of any
    /// multiplicity to one `unit`. The `set` constructor uses it to reduce each
    /// key's group — which holds ≥ 1 duplicate elements — to the single `unit`
    /// payload of `Set(K) = Map(K, unit)`, deduplicating in the process.
    /// Consuming the group is *also* what abstracts its key-dependence — the sum is
    /// consumed there (design/collections.md).
    Drain,
    /// The singleton aggregate: a group's one element, a group holding more
    /// rejected. The accumulator law is `Option(𝐴)`'s — identity `none`, and
    /// merging two `some` values faults, two elements under one key being the
    /// duplicate a map literal forbids.
    ///
    /// Presence is out-of-band: `none` is the empty accumulator column and
    /// `some` a column of length one. Any element is a valid value, so there is
    /// no in-band identity to seed with as `Sum` seeds with `0` and `Max` with
    /// `MIN`, and column length is what makes a duplicate detectable.
    Sole,
}

/// The folds an aggregation operator applies to a collection: one or more components, each
/// folding by its own [`AggregateKind`].
///
/// A component with a field folds that field of each element, a record, into the same field of
/// a record accumulator. A component with no field folds the elements themselves into a plain
/// accumulator, and is its list's only component: a lone `sum` folds its values as they are.
/// Planning writes several aggregations of one collection as one `Builtin::Aggregates` of
/// fielded components (`src/ccl/design/optimization.md`, "Aggregations of one collection fold
/// as one"). Every other aggregation is one component with no field
/// ([`From<AggregateKind>`](#impl-From<AggregateKind>-for-Aggregates)).
///
/// The fields are distinct and sorted by name. A partial kind (`Sole`) is only ever a list's one
/// component with no field: a fault in one field would fail the fold of every other field. A
/// component with a `keep` field folds only the elements whose `keep` field holds.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Aggregates(Arc<[AggregateComponent]>);

/// One fold of [`Aggregates`]: the field it folds, or `None` for the elements themselves, the
/// kind it folds by and, where it has one, the `Bool` field of each element that says whether
/// the element is folded.
#[derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct AggregateComponent {
    pub field: Option<SmolStr>,
    pub kind: AggregateKind,
    pub keep: Option<SmolStr>,
}

impl AggregateKind {
    /// Whether folding a group can **fault** — the accumulator's merge is partial.
    ///
    /// Every other law here is per-variant and read off a `match` arm; this one was
    /// implicit in [`accumulate`](Self::accumulate)'s `Sole` arm, where a consumer asking
    /// "can this aggregate fail on user data" had nothing to read. It decides the presence
    /// convention as well: a total fold seeds an in-band identity of the element type, and
    /// a partial one has none, so its accumulator carries presence in its length
    /// ([`initial_accumulator`](Self::initial_accumulator) asserts the two agree).
    ///
    /// A fault today stops the process, which is a gap in the engine rather than in this
    /// law (`src/ccl/design/collections.md`, "A duplicate key is a process fault today").
    pub fn is_partial(&self) -> bool {
        match self {
            AggregateKind::Sum | AggregateKind::Max | AggregateKind::Min | AggregateKind::Drain => {
                false
            }
            // `Option(𝐴)`'s partial monoid: merging two `some` values has no result.
            AggregateKind::Sole => true,
        }
    }

    /// The shape a fold leaves where the values it folded stood.
    ///
    /// `Sole` yields **an element of the group**, so a collection-valued element keeps its
    /// levels rather than collapsing to a boxed cell. Every other fold reduces to a value,
    /// so it leaves a scalar.
    pub fn output_tiling(&self, input: &Tiling) -> Option<Tiling> {
        match self {
            AggregateKind::Sole => Some(input.clone()),
            _ => self.output_extent(&input.extent()).map(Tiling::cells),
        }
    }

    pub fn output_extent(&self, input_extent: &Extent) -> Option<Extent> {
        match (self, input_extent) {
            (AggregateKind::Sum, Extent::Base(BaseType::Int)) => Some(Extent::Base(BaseType::Int)),
            (AggregateKind::Max, Extent::Base(b)) => Some(Extent::Base(b.clone())),
            (AggregateKind::Min, Extent::Base(b)) => Some(Extent::Base(b.clone())),
            // A nominal value's extreme, in the order its declaration writes, which its tag
            // names (`crate::ccl::nominal::payload_order`).
            (AggregateKind::Max | AggregateKind::Min, e @ Extent::Union(_)) => Some(e.clone()),
            // A tuple's extreme is lexicographic, seeded by each position's.
            (AggregateKind::Max | AggregateKind::Min, e @ Extent::Record(fields))
                if fields
                    .values()
                    .all(|f| self.output_extent(f).as_ref() == Some(f)) =>
            {
                Some(e.clone())
            }
            // `Drain` folds any element type to `unit`.
            (AggregateKind::Drain, _) => Some(Extent::Base(BaseType::Unit)),
            // `Sole` yields an element of the group, so the extent is unchanged.
            (AggregateKind::Sole, e) => Some(e.clone()),
            _ => None,
        }
    }

    /// Returns the identity element for this aggregation over the given accumulator extent.
    ///
    /// Used to seed the [`Tile::Aggregation`](crate::interpreter::tiling::Tile::Aggregation)
    /// accumulator before the first batch of values arrives.
    pub fn initial_accumulator(&self, accumulator: &Tiling) -> Tile {
        let seed = self.seed(accumulator);
        // **Presence is in-band exactly when the fold has an identity at the element type.**
        // Such an aggregate seeds it, so its accumulator is a column of one; a partial one has
        // none by its law, and its length carries presence. A partial aggregate seeding a
        // value, which makes its own empty group indistinguishable from a group of one, is
        // caught here. `Max` and `Min` at a type with no least or greatest value have no
        // identity either. Until they return `Option(T)` (`docs/chl-spec.md`, "7.1
        // Aggregates"), their first element seeds them, and their extreme of an empty
        // collection is not defined.
        assert!(
            !(self.is_partial() && !seed.is_empty()),
            "a partial aggregate seeds no value: {self:?}"
        );
        assert!(
            !seed.is_empty() || self.is_partial() || self.identity(&accumulator.extent()).is_none(),
            "an aggregate with an identity seeds it: {self:?}"
        );
        seed
    }

    fn seed(&self, accumulator: &Tiling) -> Tile {
        // A partial fold seeds no value, so its accumulator is that shape at no rows —
        // whatever the shape is. A total one seeds one value of the element type, which is
        // always a column.
        if self.is_partial() {
            return accumulator.empty_at_no_rows();
        }
        let extent = accumulator.extent();
        // Interim, until `max` and `min` return `Option(T)` (`docs/chl-spec.md`, "7.1
        // Aggregates"): an extreme with no identity at the element type starts from no
        // value, and its first element seeds it ([`accumulate`](Self::accumulate)).

        self.identity(&extent)
            .unwrap_or_else(|| Tile::from_values(Vec::new(), &extent))
    }

    /// The identity of this fold at `accumulator_extent`, the value its accumulator starts
    /// from, where there is one. `Min` over `String` has none, since no string is greatest, and
    /// neither has an extreme over a tuple holding one. Until `max` and `min` return
    /// `Option(T)` (`docs/chl-spec.md`, "7.1 Aggregates"), such an extreme is seeded by its
    /// first element instead.
    fn identity(&self, accumulator_extent: &Extent) -> Option<Tile> {
        Some(match (self, accumulator_extent) {
            (AggregateKind::Sum, Extent::Base(BaseType::Int)) => {
                Tile::Scalar(ColumnValue::Ints(vec![0]))
            }
            (AggregateKind::Max, Extent::Base(BaseType::Int)) => {
                Tile::Scalar(ColumnValue::Ints(vec![i64::MIN]))
            }
            (AggregateKind::Min, Extent::Base(BaseType::Int)) => {
                Tile::Scalar(ColumnValue::Ints(vec![i64::MAX]))
            }
            (AggregateKind::Max, Extent::Base(BaseType::UInt)) => {
                Tile::Scalar(ColumnValue::UInts(vec![0]))
            }
            (AggregateKind::Min, Extent::Base(BaseType::UInt)) => {
                Tile::Scalar(ColumnValue::UInts(vec![u64::MAX]))
            }
            (AggregateKind::Max, Extent::Base(BaseType::String)) => {
                Tile::Scalar(ColumnValue::Strings(vec![SmolStr::default()]))
            }
            (AggregateKind::Max, Extent::Base(BaseType::Bool)) => {
                Tile::Scalar(ColumnValue::Bools(vec![false; 1]))
            }
            (AggregateKind::Min, Extent::Base(BaseType::Bool)) => {
                Tile::Scalar(ColumnValue::Bools(vec![true; 1]))
            }
            // A tuple's identity is each position's, lexicographically least for `Max` and
            // greatest for `Min`.
            (AggregateKind::Max | AggregateKind::Min, Extent::Record(fields)) => Tile::record(
                fields
                    .iter()
                    .map(|(name, f)| Some((name.clone(), self.identity(f)?)))
                    .collect::<Option<_>>()?,
            ),
            // The single `unit` a drained group collapses to; further elements
            // fold in as no-ops (see `accumulate`).
            (AggregateKind::Drain, Extent::Base(BaseType::Unit)) => {
                Tile::Scalar(ColumnValue::Units(1))
            }
            (AggregateKind::Min, Extent::Base(BaseType::String)) => return None,
            // A nominal value's extreme has none either: its declaration bounds nothing.
            (AggregateKind::Max | AggregateKind::Min, Extent::Union(_)) => return None,
            _ => panic!("No identity for {self:?} over {accumulator_extent:?}"),
        })
    }

    /// Fold rows `start..end` of `values` into `accumulator` in place.
    ///
    /// Both are tiles because a fold may yield an element rather than reduce to a value:
    /// `Sole`'s accumulator carries whatever shape the element has, levels included.
    pub fn accumulate(&self, accumulator: &mut Tile, values: &Tile, start: usize, end: usize) {
        // `Sole` selects rather than reduces, so it is stated over tiles; every other fold
        // reduces a column and is stated over columns.
        if let AggregateKind::Sole = self {
            let incoming = end - start;
            // At most one element survives. Exceeding that means two elements share one
            // key, which is the duplicate a map literal forbids — enforced here rather than
            // at compile time because only the key *values* decide it
            // (`src/ccl/design/collections.md`, "Constructor lowering: runtime `groupby`
            // now, constant-folding later").
            let held = accumulator.rows();
            assert!(
                held + incoming <= 1,
                "sole: {} elements under one key; a map literal's keys are distinct",
                held + incoming
            );
            if incoming > 0 {
                accumulator.merge_rows(values.select_rows(&(start..end).collect::<Vec<_>>()));
            }
            return;
        }
        // A fold over no rows leaves the accumulator as it is, held value or none.
        if start == end {
            return;
        }
        let mut start = start;
        // Interim, until `max` and `min` return `Option(T)`: an extreme with no identity
        // starts from no value, and the first element is the one held.
        if accumulator.is_empty() && !matches!(values, Tile::Union(_) | Tile::Record { .. }) {
            *accumulator = values.select_indices(std::iter::once(start), 1);
            start += 1;
        }
        match (self, accumulator, values) {
            // Workers fold disjoint packages into one accumulator in any order. A wrapping add
            // makes the sum independent of that order and the same in every build profile, as a
            // release build's `+` already is.
            (
                AggregateKind::Sum,
                Tile::Scalar(ColumnValue::Ints(acc)),
                Tile::Scalar(ColumnValue::Ints(vs)),
            ) => {
                acc[0] = vs[start..end]
                    .iter()
                    .fold(acc[0], |sum, value| sum.wrapping_add(*value))
            }
            (
                AggregateKind::Max,
                Tile::Scalar(ColumnValue::Ints(acc)),
                Tile::Scalar(ColumnValue::Ints(vs)),
            ) => {
                accumulate_max(acc, &vs[start..end]);
            }
            (
                AggregateKind::Max,
                Tile::Scalar(ColumnValue::UInts(acc)),
                Tile::Scalar(ColumnValue::UInts(vs)),
            ) => {
                accumulate_max(acc, &vs[start..end]);
            }
            (
                AggregateKind::Max,
                Tile::Scalar(ColumnValue::Strings(acc)),
                Tile::Scalar(ColumnValue::Strings(vs)),
            ) => {
                accumulate_max(acc, &vs[start..end]);
            }
            // `False < True`, so the maximum is whether any element is `True`.
            (
                AggregateKind::Max,
                Tile::Scalar(ColumnValue::Bools(acc)),
                Tile::Scalar(ColumnValue::Bools(vs)),
            ) => {
                if (start..end).any(|i| vs[i]) {
                    acc[0] = true;
                }
            }
            (
                AggregateKind::Min,
                Tile::Scalar(ColumnValue::Ints(acc)),
                Tile::Scalar(ColumnValue::Ints(vs)),
            ) => {
                accumulate_min(acc, &vs[start..end]);
            }
            (
                AggregateKind::Min,
                Tile::Scalar(ColumnValue::UInts(acc)),
                Tile::Scalar(ColumnValue::UInts(vs)),
            ) => {
                accumulate_min(acc, &vs[start..end]);
            }
            (
                AggregateKind::Min,
                Tile::Scalar(ColumnValue::Strings(acc)),
                Tile::Scalar(ColumnValue::Strings(vs)),
            ) => {
                accumulate_min(acc, &vs[start..end]);
            }
            // `False < True`, so the minimum is whether every element is `True`.
            (
                AggregateKind::Min,
                Tile::Scalar(ColumnValue::Bools(acc)),
                Tile::Scalar(ColumnValue::Bools(vs)),
            ) => {
                if (start..end).any(|i| !vs[i]) {
                    acc[0] = false;
                }
            }
            // A tuple's extreme, lexicographically, and a nominal value's, in its declaration's
            // order: the row the batch holds beyond the one held, if any, by the values' own
            // comparison.
            (
                kind @ (AggregateKind::Max | AggregateKind::Min),
                acc @ (Tile::Record { .. } | Tile::Union(_)),
                vs @ (Tile::Record { .. } | Tile::Union(_)),
            ) => {
                let beyond = if *kind == AggregateKind::Max {
                    std::cmp::Ordering::Greater
                } else {
                    std::cmp::Ordering::Less
                };
                if let Some(i) = vs.extreme_row(start..end, acc, beyond) {
                    *acc = vs.select_indices(std::iter::once(i), 1);
                }
            }
            // `Drain`: the accumulator already holds the single `unit` the group
            // collapses to; folding in more elements is a no-op (any positive
            // multiplicity yields one `unit`). The values column is ignored.
            (AggregateKind::Drain, Tile::Scalar(ColumnValue::Units(_)), _) => {}
            _ => panic!("Invalid accumulate"),
        };
    }

    /// Whether `accumulator` holds this fold's value. A fold with an identity holds one from
    /// its seed. An extreme with no identity holds none before its first element, and `sole`
    /// holds none before its one element.
    fn holds_value(&self, accumulator: &Tile) -> bool {
        accumulator.rows() > 0
    }

    /// Stop at the fold of a complete, empty collection where the fold has no identity, which
    /// has no value: an extreme, or `sole`. Interim, as `//` by zero stops: `max` and `min` are
    /// to return `Option::none` there (`docs/chl-spec.md`, "7.1 Aggregates").
    pub fn no_value_of_nothing(&self) -> ! {
        let name = match self {
            AggregateKind::Max => "max",
            AggregateKind::Min => "min",
            AggregateKind::Sole => "sole",
            other => {
                unreachable!("{other:?} has an identity, so it has a value at no elements")
            }
        };
        panic!("`{name}` of an empty collection has no value")
    }

    /// Convert accumulator state into output state.
    /// Currently, we only have aggregates where the extracted state is equal to the accumulators.
    pub fn extract(&self, accumulator: Tile) -> Tile {
        // `Sole` yields the element it held, whatever shape that is.
        if let AggregateKind::Sole = self {
            return accumulator;
        }
        match (self, &accumulator) {
            (AggregateKind::Sum, Tile::Scalar(ColumnValue::Ints(_)))
            | (AggregateKind::Max, Tile::Scalar(ColumnValue::Ints(_)))
            | (AggregateKind::Max, Tile::Scalar(ColumnValue::UInts(_)))
            | (AggregateKind::Max, Tile::Scalar(ColumnValue::Strings(_)))
            | (AggregateKind::Max, Tile::Scalar(ColumnValue::Bools(_)))
            | (AggregateKind::Min, Tile::Scalar(ColumnValue::Ints(_)))
            | (AggregateKind::Min, Tile::Scalar(ColumnValue::UInts(_)))
            | (AggregateKind::Min, Tile::Scalar(ColumnValue::Strings(_)))
            | (AggregateKind::Min, Tile::Scalar(ColumnValue::Bools(_)))
            | (AggregateKind::Max | AggregateKind::Min, Tile::Record { .. })
            | (AggregateKind::Max | AggregateKind::Min, Tile::Union(_))
            | (AggregateKind::Drain, Tile::Scalar(ColumnValue::Units(_))) => accumulator,
            _ => panic!("Invalid accumulate"),
        }
    }
}

/// Prints a component with no field as its kind, `Sum`, and fielded components with their keep
/// fields as `{n: Sum, top: Max if top?}`.
impl std::fmt::Debug for Aggregates {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(kind) = self.whole() {
            return kind.fmt(f);
        }
        let components: Vec<String> = self
            .0
            .iter()
            .zip(self.fields())
            .map(|(c, (field, kind))| match &c.keep {
                Some(keep) => format!("{field}: {kind:?} if {keep}"),
                None => format!("{field}: {kind:?}"),
            })
            .collect();
        write!(f, "{{{}}}", components.join(", "))
    }
}

/// The single aggregation `kind`: one component with no field.
impl From<AggregateKind> for Aggregates {
    fn from(kind: AggregateKind) -> Self {
        Aggregates(Arc::new([AggregateComponent {
            field: None,
            kind,
            keep: None,
        }]))
    }
}

impl Aggregates {
    /// The fielded folds `components`, sorted by field name. A single aggregation, with no
    /// field, is built [`from`](From) its kind.
    pub fn new(mut components: Vec<AggregateComponent>) -> Self {
        components.sort_by(|a, b| a.field.cmp(&b.field));
        assert!(
            !components.is_empty(),
            "an aggregation folds at least one field"
        );
        assert!(
            components.iter().all(|c| c.field.is_some()),
            "a component with no field is built from its kind alone: {components:?}"
        );
        // A partial fold of a field has no accumulator path of its own: `MapAggregate` tracks a
        // `Sole` element only for a list that is `Sole` whole.
        assert!(
            components.iter().all(|c| !c.kind.is_partial()),
            "a fielded component is a total fold: {components:?}"
        );
        debug_assert!(
            components.windows(2).all(|w| w[0].field != w[1].field),
            "an aggregation's fields are distinct: {components:?}"
        );
        debug_assert!(
            components
                .iter()
                .all(|c| c.keep.as_ref().is_none_or(|keep| components
                    .iter()
                    .all(|other| other.field.as_ref() != Some(keep)))),
            "a keep field is no component's field: {components:?}"
        );
        Aggregates(components.into())
    }

    pub fn components(&self) -> &[AggregateComponent] {
        &self.0
    }

    /// The kind of the one component with no field, which folds the elements themselves.
    fn whole(&self) -> Option<AggregateKind> {
        match &*self.0 {
            [
                AggregateComponent {
                    field: None, kind, ..
                },
            ] => Some(*kind),
            _ => None,
        }
    }

    /// Each fielded component's field and kind. A list is fielded wherever it is not
    /// [`whole`](Self::whole).
    fn fields(&self) -> impl Iterator<Item = (&SmolStr, AggregateKind)> {
        self.0.iter().map(|c| {
            let field = c
                .field
                .as_ref()
                .expect("a list that is not whole folds fields");
            (field, c.kind)
        })
    }

    /// Whether folding a group can fault ([`AggregateKind::is_partial`]): whether a component
    /// is partial.
    pub fn is_partial(&self) -> bool {
        self.0.iter().any(|c| c.kind.is_partial())
    }

    /// The shape the fold leaves where the values it folded stood
    /// ([`AggregateKind::output_tiling`]): a fielded list leaves a record of each component's.
    /// `None` where a fielded list's `input` is not a record holding each component's field and
    /// each keep field as `Bool` cells, or a component cannot fold what it folds.
    pub fn output_tiling(&self, input: &Tiling) -> Option<Tiling> {
        if let Some(kind) = self.whole() {
            return kind.output_tiling(input);
        }
        let Tiling::Record(fields) = input else {
            return None;
        };
        let mut out = std::collections::HashMap::new();
        for (c, (field, kind)) in self.0.iter().zip(self.fields()) {
            if let Some(keep) = &c.keep
                && *fields.get(keep)? != Tiling::cells(Extent::Base(BaseType::Bool))
            {
                return None;
            }
            out.insert(field.clone(), kind.output_tiling(fields.get(field)?)?);
        }
        Some(Tiling::Record(out))
    }

    /// The accumulator before the first element ([`AggregateKind::initial_accumulator`]), each
    /// field seeded by its own component in a fielded list.
    pub fn initial_accumulator(&self, accumulator: &Tiling) -> Tile {
        if let Some(kind) = self.whole() {
            return kind.initial_accumulator(accumulator);
        }
        let Tiling::Record(fields) = accumulator else {
            panic!("a fielded aggregation folds into a record, got {accumulator}")
        };
        Tile::record(
            self.fields()
                .map(|(field, kind)| (field.clone(), kind.initial_accumulator(&fields[field])))
                .collect(),
        )
    }

    /// Fold rows `start..end` of `values` into `accumulator` in place
    /// ([`AggregateKind::accumulate`]), each field of the elements into the accumulator's field
    /// of the same name in a fielded list.
    pub fn accumulate(&self, accumulator: &mut Tile, values: &Tile, start: usize, end: usize) {
        if let Some(kind) = self.whole() {
            return kind.accumulate(accumulator, values, start, end);
        }
        // A fold over no rows leaves the accumulator as it is.
        if start == end {
            return;
        }
        let (Tile::Record { fields: acc, .. }, Tile::Record { fields: vs, absent }) =
            (accumulator, values)
        else {
            panic!("a fielded aggregation folds records into a record")
        };
        debug_assert!(
            absent.values().all(|rows| rows.is_empty()),
            "an aggregation's elements have every field: {absent:?}"
        );
        for (c, (field, kind)) in self.0.iter().zip(self.fields()) {
            let acc = acc.get_mut(field).expect("the accumulator has every field");
            let Some(keep) = &c.keep else {
                kind.accumulate(acc, &vs[field], start, end);
                continue;
            };
            let Tile::Scalar(ColumnValue::Bools(kept)) = &vs[keep] else {
                panic!("a keep field is a column of `Bool`s, got {:?}", vs[keep])
            };
            // A run with every row kept folds in place; otherwise its kept rows are gathered.
            if kept[start..end].iter().all(|&k| k) {
                kind.accumulate(acc, &vs[field], start, end);
                continue;
            }
            let rows: Vec<usize> = (start..end).filter(|&row| kept[row]).collect();
            if !rows.is_empty() {
                kind.accumulate(acc, &vs[field].select_rows(&rows), 0, rows.len());
            }
        }
    }

    /// Fold `other`, an accumulator of a later contribution to the same whole fold, into
    /// `accumulator`, field by field in a fielded list. A field of `other` that holds no value
    /// contributes nothing, and a field of `accumulator` that holds none takes `other`'s.
    ///
    /// Merging does not go through [`accumulate`](Self::accumulate). A record's row count is
    /// its widest field's, so a field holding no value beside a seeded one would read as a row,
    /// and `accumulate` reads a kept component's keep field, which no accumulator holds.
    pub fn merge(&self, accumulator: &mut Tile, other: Tile) {
        if let Some(kind) = self.whole() {
            return merge_value(kind, accumulator, other);
        }
        let (
            Tile::Record { fields: acc, .. },
            Tile::Record {
                fields: mut incoming,
                ..
            },
        ) = (accumulator, other)
        else {
            panic!("a fielded aggregation's accumulators are records")
        };
        for (field, kind) in self.fields() {
            let theirs = incoming
                .remove(field)
                .expect("the accumulator has every field");
            let ours = acc.get_mut(field).expect("the accumulator has every field");
            merge_value(kind, ours, theirs);
        }
    }

    /// Whether `accumulator` holds the fold's value ([`AggregateKind::holds_value`]): whether
    /// every field holds one in a fielded list. A record's row count is its widest field's, so
    /// a record accumulator is not read by its rows.
    pub fn holds_value(&self, accumulator: &Tile) -> bool {
        if let Some(kind) = self.whole() {
            return kind.holds_value(accumulator);
        }
        let Tile::Record { fields, .. } = accumulator else {
            unreachable!("a fielded aggregation's accumulator is a record, got {accumulator:?}")
        };
        self.fields()
            .all(|(field, kind)| kind.holds_value(&fields[field]))
    }

    /// Whether `accumulator` holds no value yet, which is how an extreme with no identity
    /// stands before its first element, and the whole list while any component does. Interim,
    /// until `max` and `min` return `Option(T)` (`docs/chl-spec.md`, "7.1 Aggregates"). A
    /// partial fold's empty accumulator is a value, its identity.
    pub fn awaits_first_element(&self, accumulator: &Tile) -> bool {
        !self.is_partial() && !self.holds_value(accumulator)
    }

    /// Stop at the fold of a complete, empty collection where the fold has no value
    /// ([`AggregateKind::no_value_of_nothing`]), naming the first component that holds none.
    pub fn no_value_of_nothing(&self, accumulator: &Tile) -> ! {
        if let Some(kind) = self.whole() {
            kind.no_value_of_nothing()
        }
        let Tile::Record { fields, .. } = accumulator else {
            unreachable!("a fielded aggregation's accumulator is a record, got {accumulator:?}")
        };
        self.fields()
            .find(|(field, kind)| !kind.holds_value(&fields[*field]))
            .expect("an aggregation with no value has a component with none")
            .1
            .no_value_of_nothing()
    }

    /// Convert accumulator state into output state ([`AggregateKind::extract`]), field by
    /// field in a fielded list.
    pub fn extract(&self, accumulator: Tile) -> Tile {
        if let Some(kind) = self.whole() {
            return kind.extract(accumulator);
        }
        let Tile::Record { mut fields, absent } = accumulator else {
            panic!("a fielded aggregation's accumulator is a record")
        };
        for (field, kind) in self.fields() {
            let value = fields
                .remove(field)
                .expect("the accumulator has every field");
            fields.insert(field.clone(), kind.extract(value));
        }
        Tile::Record { fields, absent }
    }
}

/// Fold `theirs`, one value of `kind` or none, into `ours`: nothing where `theirs` holds no
/// value, and `theirs` itself where `ours` holds none.
fn merge_value(kind: AggregateKind, ours: &mut Tile, theirs: Tile) {
    if !kind.holds_value(&theirs) {
        return;
    }
    debug_assert!(
        ours.rows() <= 1 && theirs.rows() <= 1,
        "a whole aggregation holds one value or none: {ours:?}, {theirs:?}"
    );
    if kind.holds_value(ours) {
        kind.accumulate(ours, &theirs, 0, theirs.rows());
    } else {
        *ours = theirs;
    }
}

fn accumulate_max<T: Ord + Clone>(acc: &mut [T], values: &[T]) {
    if let Some(max) = values.iter().max()
        && max > &acc[0]
    {
        acc[0].clone_from(max);
    }
}

fn accumulate_min<T: Ord + Clone>(acc: &mut [T], values: &[T]) {
    if let Some(min) = values.iter().min()
        && min < &acc[0]
    {
        acc[0].clone_from(min);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ints(v: &[i64]) -> Tile {
        Tile::Scalar(ColumnValue::Ints(v.to_vec()))
    }

    fn strings(v: &[&str]) -> Tile {
        Tile::Scalar(ColumnValue::Strings(
            v.iter().map(|s| (*s).into()).collect(),
        ))
    }

    fn component(field: &str, kind: AggregateKind, keep: Option<&str>) -> AggregateComponent {
        AggregateComponent {
            field: Some(field.into()),
            kind,
            keep: keep.map(SmolStr::from),
        }
    }

    fn bools(v: &[bool]) -> Tile {
        Tile::Scalar(ColumnValue::Bools(v.to_vec()))
    }

    fn record(fields: Vec<(&str, Tile)>) -> Tile {
        Tile::record(fields.into_iter().map(|(n, t)| (n.into(), t)).collect())
    }

    /// Each field folds by its own law, across batches, from its own identity.
    #[test]
    fn an_aggregation_folds_each_field_by_its_own_kind() {
        let kind = Aggregates::new(vec![
            component("top", AggregateKind::Max, None),
            component("n", AggregateKind::Sum, None),
        ]);
        let elements = Tiling::Record(
            [
                ("top".into(), Tiling::cells(Extent::Base(BaseType::Int))),
                ("n".into(), Tiling::cells(Extent::Base(BaseType::Int))),
            ]
            .into(),
        );
        let accumulator = kind
            .output_tiling(&elements)
            .expect("an aggregation of int folds");
        let mut acc = kind.initial_accumulator(&accumulator);
        assert!(!kind.awaits_first_element(&acc));
        kind.accumulate(
            &mut acc,
            &record(vec![("top", ints(&[3, 9, 4])), ("n", ints(&[1, 1, 1]))]),
            0,
            2,
        );
        kind.accumulate(
            &mut acc,
            &record(vec![("top", ints(&[7])), ("n", ints(&[1]))]),
            0,
            1,
        );
        assert_eq!(
            kind.extract(acc),
            record(vec![("top", ints(&[9])), ("n", ints(&[3]))])
        );
    }

    /// A component with no identity, `min` over `String`, holds the aggregation's value back until
    /// its first element arrives.
    #[test]
    fn an_aggregation_awaits_its_extreme_without_an_identity() {
        let kind = Aggregates::new(vec![
            component("least", AggregateKind::Min, None),
            component("n", AggregateKind::Sum, None),
        ]);
        let elements = Tiling::Record(
            [
                (
                    "least".into(),
                    Tiling::cells(Extent::Base(BaseType::String)),
                ),
                ("n".into(), Tiling::cells(Extent::Base(BaseType::Int))),
            ]
            .into(),
        );
        let accumulator = kind
            .output_tiling(&elements)
            .expect("an aggregation of string and int folds");
        let mut acc = kind.initial_accumulator(&accumulator);
        assert!(kind.awaits_first_element(&acc));
        kind.accumulate(
            &mut acc,
            &record(vec![("least", strings(&["b", "a"])), ("n", ints(&[1, 1]))]),
            0,
            2,
        );
        assert!(!kind.awaits_first_element(&acc));
        assert_eq!(
            kind.extract(acc),
            record(vec![("least", strings(&["a"])), ("n", ints(&[2]))])
        );
    }

    /// A contribution whose extreme holds no value yet merges without reading that field as a
    /// row. An accumulator whose extreme holds none takes the contribution's. A kept component's
    /// keep field, which no accumulator holds, is not read.
    #[test]
    fn merging_skips_a_field_holding_no_value() {
        let aggregates = Aggregates::new(vec![
            component("least", AggregateKind::Min, None),
            component("n", AggregateKind::Sum, Some("n?")),
        ]);
        let mut acc = record(vec![("least", strings(&["b"])), ("n", ints(&[1]))]);
        aggregates.merge(
            &mut acc,
            record(vec![("least", strings(&[])), ("n", ints(&[2]))]),
        );
        assert_eq!(
            acc,
            record(vec![("least", strings(&["b"])), ("n", ints(&[3]))])
        );
        let mut empty = record(vec![("least", strings(&[])), ("n", ints(&[0]))]);
        aggregates.merge(&mut empty, acc);
        assert_eq!(
            empty,
            record(vec![("least", strings(&["b"])), ("n", ints(&[3]))])
        );
    }

    /// `sole`'s accumulator merges as `Option` does: a value beside none is that value, and two
    /// values are two elements under one key.
    #[test]
    fn merging_sole_keeps_one_value() {
        let aggregates = Aggregates::from(AggregateKind::Sole);
        let mut acc = ints(&[]);
        aggregates.merge(&mut acc, ints(&[4]));
        assert_eq!(acc, ints(&[4]));
        aggregates.merge(&mut acc, ints(&[]));
        assert_eq!(acc, ints(&[4]));
    }

    /// Two values of `sole` under one key fault.
    #[test]
    #[should_panic]
    fn merging_two_sole_values_faults() {
        let aggregates = Aggregates::from(AggregateKind::Sole);
        let mut acc = ints(&[4]);
        aggregates.merge(&mut acc, ints(&[5]));
    }

    /// A partial fold is no fielded component.
    #[test]
    #[should_panic(expected = "a fielded component is a total fold")]
    fn a_fielded_sole_is_refused() {
        Aggregates::new(vec![component("one", AggregateKind::Sole, None)]);
    }

    /// A single aggregation folds its values as they are, into a plain accumulator.
    #[test]
    fn a_single_aggregation_folds_values_whole() {
        let aggregates = Aggregates::from(AggregateKind::Max);
        let accumulator = aggregates
            .output_tiling(&Tiling::cells(Extent::Base(BaseType::Int)))
            .expect("max folds ints");
        assert_eq!(accumulator, Tiling::cells(Extent::Base(BaseType::Int)));
        let mut acc = aggregates.initial_accumulator(&accumulator);
        aggregates.accumulate(&mut acc, &ints(&[3, 9, 4]), 0, 3);
        assert_eq!(aggregates.extract(acc), ints(&[9]));
    }

    /// A single extreme with no identity takes a contribution's value where it holds none, and
    /// keeps its own where the contribution holds none.
    #[test]
    fn merging_a_single_extreme_skips_no_value() {
        let aggregates = Aggregates::from(AggregateKind::Min);
        let mut acc = strings(&[]);
        aggregates.merge(&mut acc, strings(&["b"]));
        assert_eq!(acc, strings(&["b"]));
        aggregates.merge(&mut acc, strings(&[]));
        assert_eq!(acc, strings(&["b"]));
        aggregates.merge(&mut acc, strings(&["a"]));
        assert_eq!(acc, strings(&["a"]));
    }

    /// A component with a keep field folds only the rows whose keep field holds, beside a
    /// component that folds every row.
    #[test]
    fn a_kept_component_folds_only_its_kept_rows() {
        let kind = Aggregates::new(vec![
            component("all", AggregateKind::Sum, None),
            component("big", AggregateKind::Sum, Some("big?")),
        ]);
        let elements = Tiling::Record(
            [
                ("all".into(), Tiling::cells(Extent::Base(BaseType::Int))),
                ("big".into(), Tiling::cells(Extent::Base(BaseType::Int))),
                ("big?".into(), Tiling::cells(Extent::Base(BaseType::Bool))),
            ]
            .into(),
        );
        let accumulator = kind
            .output_tiling(&elements)
            .expect("an aggregation of int folds");
        let mut acc = kind.initial_accumulator(&accumulator);
        let rows = record(vec![
            ("all", ints(&[1, 2, 3, 4])),
            ("big", ints(&[1, 2, 3, 4])),
            ("big?", bools(&[false, false, true, true])),
        ]);
        kind.accumulate(&mut acc, &rows, 0, 2);
        kind.accumulate(&mut acc, &rows, 2, 4);
        assert_eq!(
            kind.extract(acc),
            record(vec![("all", ints(&[10])), ("big", ints(&[7]))])
        );
    }

    /// A kept extreme with no identity awaits its first kept element: a batch that keeps no row
    /// leaves it without a value, and the next kept row seeds it.
    #[test]
    fn a_kept_extreme_awaits_its_first_kept_element() {
        let kind = Aggregates::new(vec![component("least", AggregateKind::Min, Some("least?"))]);
        let elements = Tiling::Record(
            [
                (
                    "least".into(),
                    Tiling::cells(Extent::Base(BaseType::String)),
                ),
                ("least?".into(), Tiling::cells(Extent::Base(BaseType::Bool))),
            ]
            .into(),
        );
        let accumulator = kind
            .output_tiling(&elements)
            .expect("an aggregation of folds");
        let mut acc = kind.initial_accumulator(&accumulator);
        let rows = record(vec![
            ("least", strings(&["a", "c", "b"])),
            ("least?", bools(&[false, true, true])),
        ]);
        kind.accumulate(&mut acc, &rows, 0, 1);
        assert!(kind.awaits_first_element(&acc));
        kind.accumulate(&mut acc, &rows, 1, 3);
        assert!(!kind.awaits_first_element(&acc));
        assert_eq!(kind.extract(acc), record(vec![("least", strings(&["b"]))]));
    }

    /// A keep field that is not a column of `Bool`s is no input an aggregation folds.
    #[test]
    fn a_keep_field_is_a_bool_column() {
        let kind = Aggregates::new(vec![component("n", AggregateKind::Sum, Some("n?"))]);
        let int = || Tiling::cells(Extent::Base(BaseType::Int));
        let elements = Tiling::Record([("n".into(), int()), ("n?".into(), int())].into());
        assert!(kind.output_tiling(&elements).is_none());
        let missing = Tiling::Record([("n".into(), int())].into());
        assert!(kind.output_tiling(&missing).is_none());
    }
}
