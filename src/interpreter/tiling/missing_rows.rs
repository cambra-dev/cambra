//! [`MissingRows`]: the record rows at which a field holds no cell, and the translation between a
//! record's rows and the field's own.

use std::borrow::Cow;

use bit_set::BitSet;

/// The record rows at which a field of a [`Tile::Record`](super::Tile::Record) holds no cell.
///
/// The field holds its cells packed: in record-row order with these rows skipped, so its own row
/// `𝑖` is the `𝑖`-th record row outside the set. Every translation between the record's rows and
/// the field's goes through this type. A field with no entry holds a cell at every record row;
/// the free functions here take `Option<&MissingRows>` for that reason.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct MissingRows(BitSet);

impl MissingRows {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    /// Whether the field holds no cell at record row `row`.
    pub(crate) fn contains(&self, row: usize) -> bool {
        self.0.contains(row)
    }

    /// How many record rows the field holds no cell at.
    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The record rows the field holds no cell at, ascending.
    pub(crate) fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        self.0.iter()
    }

    /// Record that the field holds no cell at `row`. Returns whether it held one before.
    pub(crate) fn insert(&mut self, row: usize) -> bool {
        self.0.insert(row)
    }

    /// The field's own row holding its cell at record row `row`, or `None` where it holds none.
    pub(crate) fn slot(&self, row: usize) -> Option<usize> {
        (!self.contains(row)).then(|| row - self.iter().take_while(|&r| r < row).count())
    }

    /// For each of the record's `rows` rows, the field's own row holding its cell there.
    pub(crate) fn positions(&self, rows: usize) -> Vec<Option<usize>> {
        let mut next = 0;
        (0..rows)
            .map(|row| {
                (!self.contains(row)).then(|| {
                    next += 1;
                    next - 1
                })
            })
            .collect()
    }

    /// The record rows a field holding `held` cells stands over.
    pub(crate) fn record_rows(&self, held: usize) -> usize {
        held + self.len()
    }

    /// Of `per_row`, which holds a value at each record row, the values at the rows the field
    /// holds cells at, in order: what the field holds at each of its own rows.
    pub(crate) fn pack<T: Clone>(&self, per_row: &[T]) -> Vec<T> {
        per_row
            .iter()
            .enumerate()
            .filter(|(row, _)| !self.contains(*row))
            .map(|(_, held)| held.clone())
            .collect()
    }
}

impl FromIterator<usize> for MissingRows {
    fn from_iter<I: IntoIterator<Item = usize>>(rows: I) -> Self {
        Self(rows.into_iter().collect())
    }
}

impl Extend<usize> for MissingRows {
    fn extend<I: IntoIterator<Item = usize>>(&mut self, rows: I) {
        self.0.extend(rows);
    }
}

/// The field's own row holding its cell at record row `row`. With no `missing`, every record
/// row holds one.
pub(crate) fn field_slot(missing: Option<&MissingRows>, row: usize) -> Option<usize> {
    missing.map_or(Some(row), |missing| missing.slot(row))
}

/// [`MissingRows::pack`], borrowing `per_row` where the field holds a cell at every record row.
pub(crate) fn pack<'p, T: Clone>(per_row: &'p [T], missing: Option<&MissingRows>) -> Cow<'p, [T]> {
    match missing {
        None => Cow::Borrowed(per_row),
        Some(missing) => Cow::Owned(missing.pack(per_row)),
    }
}

/// [`MissingRows::positions`] for a field that may have no entry.
pub(crate) fn field_positions(missing: Option<&MissingRows>, rows: usize) -> Vec<Option<usize>> {
    missing.map_or_else(
        || (0..rows).map(Some).collect(),
        |missing| missing.positions(rows),
    )
}

/// [`MissingRows::record_rows`] for a field that may have no entry.
pub(crate) fn field_record_rows(missing: Option<&MissingRows>, held: usize) -> usize {
    missing.map_or(held, |missing| missing.record_rows(held))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Record rows 0..5, the field holding no cell at 1 and 3: its own rows 0, 1, 2 hold the
    /// cells of record rows 0, 2, 4.
    fn gaps() -> MissingRows {
        MissingRows::from_iter([1, 3])
    }

    #[test]
    fn slot_skips_missing_rows() {
        let slots: Vec<_> = (0..5).map(|row| gaps().slot(row)).collect();
        assert_eq!(slots, [Some(0), None, Some(1), None, Some(2)]);
    }

    #[test]
    fn positions_agree_with_slot() {
        let missing = gaps();
        let each: Vec<_> = (0..5).map(|row| missing.slot(row)).collect();
        assert_eq!(missing.positions(5), each);
    }

    #[test]
    fn pack_keeps_the_rows_holding_cells() {
        assert_eq!(gaps().pack(&["a", "b", "c", "d", "e"]), ["a", "c", "e"]);
    }

    #[test]
    fn pack_then_slot_round_trips() {
        let per_row = [10, 11, 12, 13, 14];
        let missing = gaps();
        let packed = missing.pack(&per_row);
        for (row, value) in per_row.iter().enumerate() {
            assert_eq!(
                missing.slot(row).map(|slot| &packed[slot]),
                (!missing.contains(row)).then_some(value)
            );
        }
    }

    #[test]
    fn record_rows_counts_missing_rows() {
        assert_eq!(gaps().record_rows(3), 5);
        assert_eq!(field_record_rows(None, 3), 3);
    }

    #[test]
    fn no_entry_borrows_and_holds_every_row() {
        let per_row = [1, 2, 3];
        assert!(matches!(pack(&per_row, None), Cow::Borrowed(_)));
        assert_eq!(field_slot(None, 2), Some(2));
    }
}
