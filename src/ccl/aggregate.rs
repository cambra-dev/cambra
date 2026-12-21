//! Aggregation kinds and their interpreter-facing fold semantics.

use smol_str::SmolStr;

use crate::ccl::BaseType;
use crate::interpreter::{ColumnValue, Extent, Tile, Tiling, Value};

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
            // carries (`crate::ccl::Label::payload_order`).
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
    /// from, where there is one. `Max` and `Min` over `Int` have none, since `Int` is unbounded.
    /// `Min` over `String` has none, since no string is greatest, and
    /// neither has an extreme over a tuple holding one. Until `max` and `min` return
    /// `Option(T)` (`docs/chl-spec.md`, "7.1 Aggregates"), such an extreme is seeded by its
    /// first element instead.
    fn identity(&self, accumulator_extent: &Extent) -> Option<Tile> {
        Some(match (self, accumulator_extent) {
            (AggregateKind::Sum, Extent::Base(BaseType::Int)) => {
                Tile::Scalar(ColumnValue::ints(vec![0]))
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
            // `Int` is unbounded, so no `Int` is least or greatest.
            (AggregateKind::Max | AggregateKind::Min, Extent::Base(BaseType::Int)) => return None,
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
        match (self, &mut *accumulator, values) {
            (
                AggregateKind::Sum,
                Tile::Scalar(ColumnValue::Ints(acc)),
                Tile::Scalar(ColumnValue::Ints(values)),
            ) => acc.sum_range_into(values, start..end),
            (
                kind @ (AggregateKind::Max | AggregateKind::Min),
                Tile::Scalar(ColumnValue::Ints(acc)),
                Tile::Scalar(ColumnValue::Ints(values)),
            ) => acc.extreme_range_into(values, start..end, *kind == AggregateKind::Max),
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

    /// Folds borrowed values from one complete collection into the group's accumulator.
    pub(crate) fn accumulate_values<'a>(
        &self,
        accumulator: &mut Tile,
        mut values: impl Iterator<Item = &'a Value>,
        output: &Tiling,
    ) {
        match (self, &mut *accumulator) {
            (Self::Sum, Tile::Scalar(ColumnValue::Ints(acc))) => {
                return acc.sum_values_into(values.map(Value::as_int));
            }
            (Self::Drain, _) => return,
            (Self::Min | Self::Max, Tile::Scalar(_)) => {
                let extreme = values.reduce(|a, b| {
                    let order = a
                        .partial_cmp(b)
                        .expect("an extreme compares values of one ordered type");
                    if (order.is_lt() && *self == Self::Max)
                        || (order.is_gt() && *self == Self::Min)
                    {
                        b
                    } else {
                        a
                    }
                });
                if let Some(value) = extreme {
                    let tile = Tile::from_values(vec![value.clone()], &output.extent());
                    self.accumulate(accumulator, &tile, 0, 1);
                }
                return;
            }
            _ => {}
        }
        // Structured extremes use the column kernel's tuple and nominal ordering.
        let extent = output.extent();
        loop {
            let batch: Vec<_> = values.by_ref().take(256).cloned().collect();
            if batch.is_empty() {
                break;
            }
            let n = batch.len();
            self.accumulate(accumulator, &Tile::from_values(batch, &extent), 0, n);
        }
    }

    /// Whether `accumulator` holds no value yet, which is how an extreme with no identity
    /// stands before its first element. Interim, until `max` and `min` return `Option(T)`
    /// (`docs/chl-spec.md`, "7.1 Aggregates"). A partial fold's empty accumulator is a value,
    /// its identity.
    pub fn awaits_first_element(&self, accumulator: &Tile) -> bool {
        !self.is_partial() && accumulator.rows() == 0
    }

    /// Stop at the fold of a complete, empty collection where the fold has no identity, which
    /// has no value: an extreme, or `sole`. Interim, as `//` by zero stops: `max` and `min` are
    /// to return `Option::none` there (`docs/chl-spec.md`, "7.1 Aggregates").
    pub fn no_value_of_nothing(&self) -> ! {
        let name = match self {
            AggregateKind::Max => "max",
            AggregateKind::Min => "min",
            AggregateKind::Sole => "sole",
            other => unreachable!("{other:?} has an identity, so it has a value at no elements"),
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
            (
                AggregateKind::Sum | AggregateKind::Max | AggregateKind::Min,
                Tile::Scalar(ColumnValue::Ints(_)),
            )
            | (AggregateKind::Max, Tile::Scalar(ColumnValue::Strings(_)))
            | (AggregateKind::Max, Tile::Scalar(ColumnValue::Bools(_)))
            | (AggregateKind::Min, Tile::Scalar(ColumnValue::Strings(_)))
            | (AggregateKind::Min, Tile::Scalar(ColumnValue::Bools(_)))
            | (AggregateKind::Max | AggregateKind::Min, Tile::Record { .. })
            | (AggregateKind::Max | AggregateKind::Min, Tile::Union(_))
            | (AggregateKind::Drain, Tile::Scalar(ColumnValue::Units(_))) => accumulator,
            _ => panic!("Invalid accumulate"),
        }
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
    use crate::int::Int;

    fn ints(values: &[i64]) -> Tile {
        Tile::Scalar(ColumnValue::ints(values.to_vec()))
    }

    #[test]
    fn borrowed_integers_fold_into_an_existing_exact_sum() {
        let big = Int::from(1_u64 << 63);
        let values = [Value::Int(big.clone()), Value::Int(Int::small(7))];
        let mut acc = ints(&[i64::MIN]);
        let output = Tiling::Scalar(Extent::Base(BaseType::Int));
        AggregateKind::Sum.accumulate_values(&mut acc, values.iter(), &output);
        assert_eq!(acc, ints(&[7]));
        AggregateKind::Sum.accumulate_values(&mut acc, values.iter(), &output);
        assert_eq!(
            acc,
            Tile::Scalar(ColumnValue::from_int_values(vec![big + Int::small(14)]))
        );
    }

    /// A sum leaving `i64` makes the accumulator an exact integer column, and further batches of
    /// machine integers fold into it exactly, whatever their order.
    #[test]
    fn a_sum_past_i64_is_exact() {
        let past_max = Int::from(1_u64 << 63);
        let mut acc = ints(&[0]);
        AggregateKind::Sum.accumulate(&mut acc, &ints(&[i64::MAX, 1]), 0, 2);
        assert!(
            matches!(&acc, Tile::Scalar(ColumnValue::Ints(v)) if v.as_small().is_none() && v.iter().eq([past_max.clone()])),
            "{acc:?}"
        );
        AggregateKind::Sum.accumulate(&mut acc, &ints(&[i64::MIN, 5]), 0, 1);
        assert_eq!(acc, ints(&[0]));
        let mut acc = ints(&[i64::MIN]);
        AggregateKind::Sum.accumulate(
            &mut acc,
            &Tile::Scalar(ColumnValue::from_int_values(vec![past_max.clone()])),
            0,
            1,
        );
        assert!(
            matches!(&acc, Tile::Scalar(ColumnValue::Ints(v)) if v.as_small() == Some(&[0])),
            "{acc:?}"
        );
        assert_eq!(AggregateKind::Sum.extract(acc), ints(&[0]));
    }

    /// An extreme over an exact integer column compares by value with the machine integers held.
    #[test]
    fn an_extreme_reads_both_int_forms() {
        let past_max = Int::from(1_u64 << 63);
        let big = Tile::Scalar(ColumnValue::from_int_values(vec![
            Int::small(-4),
            past_max.clone(),
        ]));
        let mut max = ints(&[i64::MAX]);
        AggregateKind::Max.accumulate(&mut max, &big, 0, 2);
        assert_eq!(
            max,
            Tile::Scalar(ColumnValue::from_int_values(vec![past_max.clone()]))
        );
        let mut min = ints(&[3]);
        AggregateKind::Min.accumulate(&mut min, &big, 0, 2);
        assert_eq!(min, ints(&[-4]));
        AggregateKind::Min.accumulate(&mut min, &ints(&[-9]), 0, 1);
        assert_eq!(min, ints(&[-9]));
    }
}
