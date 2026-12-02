//! A complete record tile held where a caller requires one column.
use std::borrow::Borrow;
use std::collections::HashMap;
use std::hash::Hash;
use std::ops::Index;

use smol_str::SmolStr;

use super::ColumnValue;
use crate::interpreter::Tile;

/// A `Tile::Record` whose immediate fields occupy scalar slots. A nested record
/// occupies such a slot as another record tile. This lets a kernel follow a field
/// path as borrowed columns and lets a collection use the record as a key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompleteRecordTile(Box<Tile>);

impl CompleteRecordTile {
    pub(crate) fn from_columns(columns: HashMap<SmolStr, ColumnValue>) -> Self {
        Self(Box::new(Tile::record(
            columns
                .into_iter()
                .map(|(k, v)| (k, Tile::Scalar(v)))
                .collect(),
        )))
    }

    pub(crate) fn pack(mut tile: Tile) -> Option<Self> {
        let Tile::Record { fields, absent } = &mut tile else {
            return None;
        };
        crate::interpreter::tile_operators::assert_no_absent_cells(absent);
        for field in fields.values_mut() {
            if let Tile::Record { .. } = field {
                let child = std::mem::replace(field, Tile::Scalar(ColumnValue::Units(0)));
                *field = Tile::Scalar(ColumnValue::RecordTile(Self::pack(child)?));
            }
            if !matches!(field, Tile::Scalar(_)) {
                return None;
            }
        }
        Some(Self(Box::new(tile)))
    }

    pub(crate) fn into_tile(self) -> Tile {
        *self.0
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = (&SmolStr, &mut ColumnValue)> {
        self.fields_mut()
            .iter_mut()
            .map(|(k, v)| (k, column_mut(v)))
    }
    pub fn insert(&mut self, k: SmolStr, value: ColumnValue) {
        self.fields_mut().insert(k, Tile::Scalar(value));
    }
    pub fn get_or_insert_with(
        &mut self,
        k: SmolStr,
        make: impl FnOnce() -> ColumnValue,
    ) -> &mut ColumnValue {
        column_mut(
            self.fields_mut()
                .entry(k)
                .or_insert_with(|| Tile::Scalar(make())),
        )
    }
    fn fields(&self) -> &HashMap<SmolStr, Tile> {
        let Tile::Record { fields, .. } = &*self.0 else {
            unreachable!()
        };
        fields
    }

    fn fields_mut(&mut self) -> &mut HashMap<SmolStr, Tile> {
        let Tile::Record { fields, .. } = &mut *self.0 else {
            unreachable!()
        };
        fields
    }

    pub fn len(&self) -> usize {
        self.fields().len()
    }
    pub fn is_empty(&self) -> bool {
        self.fields().is_empty()
    }
    pub fn keys(&self) -> impl Iterator<Item = &SmolStr> {
        self.fields().keys()
    }
    pub fn iter(&self) -> impl Iterator<Item = (&SmolStr, &ColumnValue)> + Clone {
        self.fields().iter().map(|(k, v)| (k, column(v)))
    }
    pub fn values(&self) -> impl Iterator<Item = &ColumnValue> {
        self.fields().values().map(column)
    }
    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut ColumnValue> {
        self.fields_mut().values_mut().map(column_mut)
    }
    pub fn get<Q: ?Sized + Eq + Hash>(&self, k: &Q) -> Option<&ColumnValue>
    where
        SmolStr: Borrow<Q>,
    {
        self.fields().get(k).map(column)
    }
    pub fn get_mut<Q: ?Sized + Eq + Hash>(&mut self, k: &Q) -> Option<&mut ColumnValue>
    where
        SmolStr: Borrow<Q>,
    {
        self.fields_mut().get_mut(k).map(column_mut)
    }
    pub fn contains_key<Q: ?Sized + Eq + Hash>(&self, k: &Q) -> bool
    where
        SmolStr: Borrow<Q>,
    {
        self.fields().contains_key(k)
    }
    pub fn remove<Q: ?Sized + Eq + Hash>(&mut self, k: &Q) -> Option<ColumnValue>
    where
        SmolStr: Borrow<Q>,
    {
        self.fields_mut().remove(k).map(into_column)
    }
    pub fn retain(&mut self, mut f: impl FnMut(&SmolStr, &mut ColumnValue) -> bool) {
        self.fields_mut().retain(|k, v| f(k, column_mut(v)));
    }
    pub fn into_fields(self) -> impl Iterator<Item = (SmolStr, ColumnValue)> {
        let Tile::Record { fields, .. } = *self.0 else {
            unreachable!()
        };
        fields.into_iter().map(|(k, v)| (k, into_column(v)))
    }
}

impl Default for CompleteRecordTile {
    fn default() -> Self {
        Self::from_columns(HashMap::new())
    }
}

impl<Q: ?Sized + Eq + Hash> Index<&Q> for CompleteRecordTile
where
    SmolStr: Borrow<Q>,
{
    type Output = ColumnValue;
    fn index(&self, k: &Q) -> &Self::Output {
        column(&self.fields()[k])
    }
}

fn column(tile: &Tile) -> &ColumnValue {
    let Tile::Scalar(v) = tile else {
        unreachable!()
    };
    v
}
fn column_mut(tile: &mut Tile) -> &mut ColumnValue {
    let Tile::Scalar(v) = tile else {
        unreachable!()
    };
    v
}
fn into_column(tile: Tile) -> ColumnValue {
    let Tile::Scalar(v) = tile else {
        unreachable!()
    };
    v
}
