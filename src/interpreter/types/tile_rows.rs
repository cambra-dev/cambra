//! A borrowed column whose positions still name rows of its original tile.

use crate::{
    ccl::FieldKey,
    interpreter::{Tile, Tiling},
};
use smol_str::SmolStr;
use std::{borrow::Cow, cmp::Ordering};

pub(crate) struct TileRows<'a> {
    root: &'a Tile,
    pub(crate) column: &'a Tile,
    len: usize,
    // At packed slot i, which row of the root tile owns the cell? None is 0..len.
    positions: Option<Cow<'a, [usize]>>,
}

/// The payload rows an arm actually holds and the layout its union declares.
pub(crate) struct ArmRows<'a, 't> {
    pub(crate) payload: TileRows<'a>,
    pub(crate) layout: &'t Tiling,
}

impl<'a> TileRows<'a> {
    pub(crate) fn new(tile: &'a Tile) -> Self {
        Self {
            root: tile,
            column: tile,
            len: tile.rows(),
            positions: None,
        }
        .unpack()
    }

    fn unpack(self) -> Self {
        match self.column {
            Tile::Sparse { absent, cells } => self.packed(cells, Some(absent)),
            _ => self,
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

    /// Mark the logical rows where every input path of a scalar expression has a value.
    pub(crate) fn select_readable_paths<'p>(
        input: &'a Tile,
        paths: impl IntoIterator<Item = &'p super::FieldPath>,
        keep: &mut [bool],
    ) {
        let views: Option<Vec<_>> = paths
            .into_iter()
            .map(|path| {
                path.iter()
                    .try_fold(Self::new(input), |rows, name| rows.field(name))
            })
            .collect();
        for (row, selected) in keep.iter_mut().enumerate() {
            *selected = views
                .as_ref()
                .is_some_and(|reads| reads.iter().all(|v| v.has_value_at(row)));
        }
    }

    /// The original row positions where this view can supply a whole value.
    /// A dense view borrows the entire existing batch without a mask.
    pub(crate) fn whole_value_selection(
        &self,
        readable: fn(&Tile, usize) -> bool,
    ) -> Option<Vec<bool>> {
        if self.positions.is_none()
            && self.len == self.root.rows()
            && self.column.is_complete_column()
        {
            return None;
        }
        let mut keep = vec![false; self.root.rows()];
        for (row, slot) in self.entries() {
            keep[row] = readable(self.column, slot);
        }
        keep.contains(&false).then_some(keep)
    }

    pub(crate) fn field(self, name: &SmolStr) -> Option<Self> {
        let (column, absent) = self.column.record_field(name)?;
        Some(self.packed(column, absent))
    }

    fn packed(self, column: &'a Tile, absent: Option<&bit_set::BitSet>) -> Self {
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
        Self {
            root: self.root,
            column,
            len,
            positions,
        }
        .unpack()
    }

    pub(crate) fn arm<'t>(self, tag: &FieldKey, union: &'t Tiling) -> Option<ArmRows<'a, 't>> {
        let (Tile::Union(arms), Tiling::Union(layouts)) = (self.column, union) else {
            return None;
        };
        let arm = arms.get(tag)?;
        let layout = layouts.get(tag)?;
        let positions = match &self.positions {
            None => Cow::Borrowed(arm.rows()),
            Some(_) => Cow::Owned(arm.rows().iter().map(|&slot| self.parent(slot)).collect()),
        };
        Some(ArmRows {
            payload: Self {
                root: self.root,
                column: arm.values(),
                len: arm.rows().len(),
                positions: Some(positions),
            }
            .unpack(),
            layout,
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
            Tile::Sparse { absent, cells } => super::field_slot(Some(absent), row)
                .is_some_and(|slot| cells.has_materializable_row(slot)),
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ccl::TagMap,
        interpreter::{BaseType, Extent, UnionArm, Value},
    };

    #[test]
    fn an_arm_field_keeps_its_root_rows_through_both_sparse_mappings() {
        let sale = FieldKey::Name("Sale".into());
        let empty = FieldKey::Name("Empty".into());
        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let product = Tiling::Record([("sku".into(), int.clone()), ("qty".into(), int)].into());
        let layout = Tiling::Union(TagMap::from_arms(vec![
            (sale.clone(), product.clone()),
            (empty.clone(), Tiling::cells(Extent::Base(BaseType::Unit))),
        ]));
        // event is absent on root row 1. Its Sale arm occupies union rows 0 and 2,
        // hence root rows 0 and 3. Only the second Sale still holds its quantity.
        let sales = Tile::Record {
            fields: [
                ("sku".into(), Tile::from_ints(vec![7, 9])),
                ("qty".into(), Tile::from_ints(vec![4])),
            ]
            .into(),
            absent: [("qty".into(), [0].into_iter().collect())].into(),
        };
        let union = Tile::Union(TagMap::from_arms(vec![
            (sale.clone(), UnionArm::new(vec![0, 2], sales)),
            (empty, UnionArm::new(vec![1], Tile::single(Value::Unit))),
        ]));
        let root = Tile::Record {
            fields: [
                ("event".into(), union),
                ("id".into(), Tile::from_ints(vec![10, 11, 12, 13])),
            ]
            .into(),
            absent: [("event".into(), [1].into_iter().collect())].into(),
        };
        let selected = TileRows::new(&root)
            .field(&"event".into())
            .unwrap()
            .arm(&sale, &layout)
            .unwrap();
        assert_eq!(selected.layout, &product);
        assert_eq!(
            selected.payload.entries().collect::<Vec<_>>(),
            [(0, 0), (3, 1)]
        );
        assert!(!selected.payload.has_value_at(0));
        let qty = selected.payload.field(&"qty".into()).unwrap();
        let id = TileRows::new(&root).field(&"id".into()).unwrap();
        assert_eq!(qty.common(&id).collect::<Vec<_>>(), [(3, 0, 3)]);
        assert_eq!(qty.column.value_at(0), Some(Value::Int(4)));
    }
}
