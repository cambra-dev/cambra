//! A borrowed column whose positions still name rows of its original tile.

use crate::interpreter::Tile;
use smol_str::SmolStr;
use std::{borrow::Cow, cmp::Ordering};

pub(crate) struct TileRows<'a> {
    root: &'a Tile,
    pub(crate) column: &'a Tile,
    len: usize,
    // At packed slot i, which row of the root tile owns the cell? None is 0..len.
    positions: Option<Cow<'a, [usize]>>,
}

impl<'a> TileRows<'a> {
    pub(crate) fn new(tile: &'a Tile) -> Self {
        Self {
            root: tile,
            column: tile,
            len: tile.rows(),
            positions: None,
        }
    }

    fn parent(&self, slot: usize) -> usize {
        self.positions.as_ref().map_or(slot, |rows| rows[slot])
    }

    /// The (root row, packed slot) pairs in ascending root-row order.
    pub(crate) fn entries(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        (0..self.len).map(|slot| (self.parent(slot), slot))
    }

    pub(crate) fn has_value_at(&self, parent: usize) -> bool {
        let slot = match &self.positions {
            None => parent,
            Some(rows) => match rows[..self.len].binary_search(&parent) {
                Ok(slot) => slot,
                Err(_) => return false,
            },
        };
        slot < self.len && self.column.has_value_at(slot)
    }

    pub(crate) fn field(self, name: &SmolStr) -> Option<Self> {
        let (column, absent) = self.column.record_field(name)?;
        let len = column.rows();
        let positions = match absent {
            Some(missing) if !missing.is_empty() => Some(Cow::Owned(
                self.entries()
                    .filter_map(|(row, slot)| (!missing.contains(slot)).then_some(row))
                    .take(len)
                    .collect(),
            )),
            _ => self.positions,
        };
        Some(Self {
            root: self.root,
            column,
            len,
            positions,
        })
    }

    /// Intersect two projections without comparing values or allocating another index.
    /// Each result names the root row and the two slots the kernel can read there.
    pub(crate) fn common<'b>(
        &'b self,
        other: &'b Self,
    ) -> impl Iterator<Item = (usize, usize, usize)> + 'b {
        assert!(
            std::ptr::eq(self.root, other.root),
            "common rows need a shared root tile"
        );
        let mut left = self.entries().peekable();
        let mut right = other.entries().peekable();
        std::iter::from_fn(move || {
            loop {
                let &(a, i) = left.peek()?;
                let &(b, j) = right.peek()?;
                match a.cmp(&b) {
                    Ordering::Less => {
                        left.next();
                    }
                    Ordering::Greater => {
                        right.next();
                    }
                    Ordering::Equal => {
                        left.next();
                        right.next();
                        return Some((a, i, j));
                    }
                }
            }
        })
    }
}

impl Tile {
    /// Can this row be materialized as one value? A level contributes its group
    /// and a terminal aggregate contributes its result. The enclosing operator
    /// separately checks what the producer has stated complete.
    pub(crate) fn has_materializable_row(&self, row: usize) -> bool {
        match self {
            Tile::Record { fields, .. } => {
                !fields.is_empty()
                    && fields.keys().all(|name| {
                        self.field_row(row, name)
                            .is_some_and(|(child, slot)| child.has_materializable_row(slot))
                    })
            }
            Tile::Union(_) => self
                .union_arm_at(row)
                .is_some_and(|(_, arm, slot)| arm.tile.has_materializable_row(slot)),
            Tile::DataFunction {
                row_starts,
                domain,
                codomain,
                deleted,
                ..
            } => {
                if row >= row_starts.len() {
                    return false;
                }
                let (from, to) = self.row_run(row);
                (from..to).all(|i| {
                    deleted.contains(i)
                        || (domain.has_value_at(i) && codomain.has_materializable_row(i))
                })
            }
            Tile::Aggregation { terminal, .. } => terminal.get(row) == Some(&true),
            Tile::Store { .. } => false,
            Tile::Scalar(_) => self.has_value_at(row),
        }
    }

    fn record_field(&self, name: &SmolStr) -> Option<(&Tile, Option<&bit_set::BitSet>)> {
        let Tile::Record { fields, absent } = self else {
            return None;
        };
        Some((fields.get(name)?, absent.get(name)))
    }

    /// The same record field map as a projected column, for a single point read.
    pub(crate) fn field_row(&self, row: usize, name: &SmolStr) -> Option<(&Tile, usize)> {
        let (column, missing) = self.record_field(name)?;
        let slot = super::field_slot(missing, row)?;
        (slot < column.rows()).then_some((column, slot))
    }
}
