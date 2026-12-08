//! Columnar storage for vectorized execution: [`Tile`] and the
//! [`FuncBinding`] pairs that make up function-valued columns.

use super::IntColumn;
use crate::int::Int;
use std::collections::HashMap;
use std::iter;
use std::mem::take;
use std::ops::Range;
use std::sync::PoisonError;

use smol_str::SmolStr;

use super::value::{Crossing, list_index};
use super::{BaseType, Extent, RowIndex, Value, row_index, uint_of_row};
use crate::ccl::{FieldKey, TagMap};
use crate::interpreter::Tile;

/// Returns whether the given FuncBindings represent a logical list.
pub fn bindings_are_list(bindings: &[FuncBinding]) -> bool {
    bindings
        .iter()
        .enumerate()
        .all(|(i, b)| b.input == Value::uint_from_row(i))
}

/// A function binding represents a single input-output pair for a function
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct FuncBinding {
    pub input: Value,
    pub output: Value,
}

/// Retain elements of `v` where the corresponding `mask` bit is true,
/// preserving the relative order of kept elements.
///
/// Order-stable: walks `v` with a write cursor, swapping each kept element
/// into the next write slot.  A faster two-pointer swap-with-end algorithm
/// would not preserve order, which is incompatible with how mutation-loop
/// outputs land in a `Tile::DataFunction` with a `Union`-domain: the
/// `Union` variants in `Tile::retain` use a stable `select_indices`
/// filter (their order has to match the stably-filtered `tags`), so the
/// codomain — retained via this function — must also stay in source order
/// to keep domain/codomain entries aligned position-by-position.
pub(crate) fn retain_vec<T>(v: &mut Vec<T>, mask: &[bool]) {
    debug_assert_eq!(
        mask.len(),
        v.len(),
        "retain_vec: mask length must match vector length"
    );
    let mut write = 0usize;
    for (read, &keep) in mask.iter().enumerate() {
        if keep {
            if write != read {
                v.swap(write, read);
            }
            write += 1;
        }
    }
    v.truncate(write);
}

/// Columnar data for vectorized execution.
/// Each variant holds a typed batch of values produced during interpretation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ColumnValue {
    Units(usize),
    Ints(IntColumn),
    UInts(Vec<u64>),
    Strings(Vec<SmolStr>),
    Bools(Vec<bool>),
    Variants(Vec<Value>),
}

use crate::interpreter::UnionArm;

impl UnionArm {
    /// An arm occupying `rows` with `values` as their payloads.
    pub fn new(rows: Vec<usize>, values: Tile) -> Self {
        debug_assert_eq!(
            rows.len(),
            values.len(),
            "UnionArm: rows must be parallel to values"
        );
        debug_assert!(
            rows.windows(2).all(|w| w[0] < w[1]),
            "UnionArm: rows must be strictly ascending"
        );
        UnionArm { rows, tile: values }
    }

    /// An arm carrying no rows, shaped for `extent`.
    ///
    /// Empty and absent arms are interchangeable, so this exists only to keep a
    /// column built from an extent total over that extent's tags.
    pub fn empty_for(extent: &Extent) -> Self {
        UnionArm {
            rows: Vec::new(),
            tile: Tile::from_values(Vec::new(), extent),
        }
    }

    /// An empty arm carrying the same payload *shape* as this one.
    ///
    /// The shape has to be preserved even when the rows are not, because a later
    /// payload `append` is a like-for-like column concatenation.
    pub fn empty_like(&self) -> Self {
        UnionArm {
            rows: Vec::new(),
            tile: self.tile.empty_like(),
        }
    }

    /// The rows this arm carries, ascending.
    pub fn rows(&self) -> &[usize] {
        &self.rows
    }

    /// This arm's payload column, dense in `rows` order.
    pub fn values(&self) -> &Tile {
        &self.tile
    }

    /// The payload slot holding row `row`, or `None` when this arm does not carry it.
    ///
    /// The whole point of storing `rows`: because it is ascending, this is a binary
    /// search rather than the scan a bare per-tag payload vector would force.
    pub fn slot_of(&self, row: usize) -> Option<usize> {
        self.rows.binary_search(&row).ok()
    }

    /// This arm's `(row, payload slot)` pairs, ascending by row.
    ///
    /// Iterating an arm *is* iterating a slice of the partition; the enumeration
    /// index is the slot by the parallel-ascending invariant.
    pub fn row_slots(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.rows
            .iter()
            .copied()
            .enumerate()
            .map(|(slot, row)| (row, slot))
    }

    /// Rebuild this arm at new row positions, gathering the payloads they read.
    ///
    /// The shared tail of every arm rebuild (`Tile::select_indices`,
    /// `Tile::retain`): `rows[i]`'s payload is `slots[i]`, so the row filter
    /// and the payload gather are one step, and the parallel-ascending invariant is
    /// re-established here rather than at each call site.
    fn gather(&self, rows: Vec<usize>, slots: Vec<usize>) -> Self {
        let values = self.tile.select_indices(slots.iter().copied(), slots.len());
        UnionArm::new(rows, values)
    }

    /// Append `other`'s rows, shifted past this arm's column by `offset`.
    ///
    /// The arm-level half of a union-column concatenation: `offset` is the *whole*
    /// left column's length (not this arm's), because rows are numbered across the
    /// partition, not within an arm.
    fn extend_shifted(&mut self, other: UnionArm, offset: usize) {
        assert!(
            other
                .rows
                .first()
                .is_none_or(|&r| { self.rows.last().is_none_or(|&last| r + offset > last) }),
            "UnionArm::extend_shifted: shifted rows must stay ascending"
        );
        let want = self.rows.len() + other.rows.len();
        self.rows.extend(other.rows.iter().map(|r| r + offset));
        self.tile.append_column(other.tile);
        assert_eq!(
            self.tile.len(),
            want,
            "UnionArm::extend_shifted: one payload per row"
        );
    }

    /// Append ascending rows beyond the last carried row, with one payload per row.
    /// The caller keeps the enclosing union a partition.
    pub fn extend_rows(
        &mut self,
        rows: impl IntoIterator<Item = usize>,
        extend: impl FnOnce(&mut Tile),
    ) {
        let carried = self.rows.len();
        self.rows.extend(rows);
        assert!(
            self.rows[carried.saturating_sub(1)..].is_sorted_by(|a, b| a < b),
            "UnionArm::extend_rows: appended rows must stay ascending"
        );
        extend(&mut self.tile);
        assert_eq!(
            self.tile.len(),
            self.rows.len(),
            "UnionArm::extend_rows: one payload per appended row"
        );
    }

    /// Number of rows this arm carries.
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    /// Whether this arm carries no rows.
    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }
}

impl ColumnValue {
    pub fn ints(values: Vec<i64>) -> Self {
        Self::Ints(IntColumn::small(values))
    }

    pub fn from_int_values(values: Vec<Int>) -> Self {
        Self::Ints(IntColumn::from_values(values))
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn len(&self) -> usize {
        match self {
            Self::Ints(v) => v.len(),
            Self::UInts(v) => v.len(),
            Self::Units(n) => *n,
            Self::Bools(v) => v.len(),
            Self::Strings(v) => v.len(),
            Self::Variants(v) => v.len(),
        }
    }
}

pub(super) fn field_slot(missing: Option<&bit_set::BitSet>, row: usize) -> Option<usize> {
    match missing {
        Some(mask) if mask.contains(row) => None,
        Some(mask) => Some(row - mask.iter().take_while(|&i| i < row).count()),
        None => Some(row),
    }
}

pub(super) fn union_row(arms: &TagMap<UnionArm>, row: usize) -> Option<(&FieldKey, &Tile, usize)> {
    arms.iter()
        .find_map(|(tag, arm)| arm.slot_of(row).map(|slot| (tag, &arm.tile, slot)))
}

impl Tile {
    pub fn len(&self) -> usize {
        self.rows()
    }

    /// Drop surplus record fields at a typed boundary, including inside union payloads.
    /// The rows and their order stay the same.
    pub(crate) fn retain_declared_fields(&mut self, extent: &Extent) {
        match (&mut *self, extent) {
            (
                Tile::Record {
                    fields: values,
                    absent,
                },
                Extent::Record(fields),
            ) => {
                absent.retain(|name, _| fields.contains_key(name));
                values.retain(|name, value| {
                    if let Some(field) = fields.get(name) {
                        value.retain_declared_fields(field);
                        true
                    } else {
                        false
                    }
                });
            }
            (
                Tile::DataFunction { codomain, .. },
                Extent::Function {
                    codomain: value, ..
                },
            ) => {
                codomain.retain_declared_fields(value);
            }
            (Tile::Scalar(ColumnValue::Variants(values)), Extent::Function { .. }) => {
                for value in values {
                    value.retain_declared_fields(extent);
                }
            }
            (Tile::Union(arms), Extent::Union(fields)) => {
                for (tag, arm) in arms.iter_mut() {
                    if let Some(payload) = fields.get(tag) {
                        arm.tile.retain_declared_fields(payload);
                    }
                }
            }
            (Tile::Scalar(ColumnValue::Variants(values)), Extent::Record(_) | Extent::Union(_)) => {
                *self = Self::from_values(take(values), extent);
            }
            (column, Extent::Restricted { base, .. }) => column.retain_declared_fields(base),
            _ => {}
        }
    }

    /// Whether a whole value is available, without allocating that value.
    pub(crate) fn has_value_at(&self, row: usize) -> bool {
        match self {
            Tile::Record { fields, .. } => {
                !fields.is_empty()
                    && fields.keys().all(|field| {
                        self.field_row(row, field)
                            .is_some_and(|(column, slot)| column.has_value_at(slot))
                    })
            }
            Tile::Union(arms) => {
                union_row(arms, row).is_some_and(|(_, payload, slot)| payload.has_value_at(slot))
            }
            Tile::Scalar(column) => row < column.len(),
            _ => false,
        }
    }

    /// Materialize one complete value. A released field affects only its own row.
    pub(crate) fn value_at(&self, i: usize) -> Option<Value> {
        match self {
            Tile::Scalar(ColumnValue::Units(n)) => (i < *n).then_some(Value::Unit),
            Tile::Scalar(ColumnValue::Bools(v)) => v.get(i).copied().map(Value::Bool),
            Tile::Scalar(ColumnValue::Ints(v)) => v.get(i).map(Value::Int),
            Tile::Scalar(ColumnValue::UInts(v)) => v.get(i).copied().map(Value::UInt),
            Tile::Scalar(ColumnValue::Strings(v)) => v.get(i).cloned().map(Value::String),
            Tile::Scalar(ColumnValue::Variants(v)) => v.get(i).cloned(),
            Tile::Record { fields, .. } if !fields.is_empty() => {
                let row = fields
                    .keys()
                    .map(|name| {
                        let (values, slot) = self.field_row(i, name)?;
                        Some((name.clone(), values.value_at(slot)?))
                    })
                    .collect::<Option<_>>()?;
                Some(Value::Record(row))
            }
            Tile::Union(arms) => {
                let (tag, payload, slot) = union_row(arms, i)?;
                Some(Value::Union {
                    tag: tag.clone(),
                    inner: Box::new(payload.value_at(slot)?),
                })
            }
            _ => None,
        }
    }

    pub fn index_at(&self, i: usize) -> Value {
        self.value_at(i)
            .unwrap_or_else(|| panic!("expected a complete value at row {i}"))
    }

    /// Repeat a single-element `Tile` to the given length.
    pub fn repeat(&self, n: usize) -> Tile {
        assert_eq!(self.len(), 1, "repeat requires single-element Tile");
        match self {
            Tile::Scalar(ColumnValue::Units(_)) => Tile::Scalar(ColumnValue::Units(n)),
            Tile::Scalar(ColumnValue::Bools(v)) => Tile::Scalar(ColumnValue::Bools(vec![v[0]; n])),
            Tile::Scalar(ColumnValue::Ints(v)) => {
                let mut out = IntColumn::default();
                out.extend_view(super::IntView::repeated(&v.view().get(0), n));
                Tile::Scalar(ColumnValue::Ints(out))
            }
            Tile::Scalar(ColumnValue::UInts(v)) => Tile::Scalar(ColumnValue::UInts(vec![v[0]; n])),
            Tile::Scalar(ColumnValue::Strings(v)) => {
                Tile::Scalar(ColumnValue::Strings(vec![v[0].clone(); n]))
            }
            Tile::Scalar(ColumnValue::Variants(v)) => {
                Tile::Scalar(ColumnValue::Variants(vec![v[0].clone(); n]))
            }
            Tile::Record { .. } => self.select_rows(&vec![0; n]),
            // A single-element `Union` carries its one value in `variants[tag]`
            // (the other variant columns are empty). Broadcasting it (e.g.
            // `MapResultToConst` lifting a constant `` `abort(unit) `` over a stream)
            // repeats that arm's payload `n` times and its `tag` in `tags`; the
            // empty arms stay empty, preserving the `Tile::Union` invariant
            // (`variants[j].len()` equals the count of `j`s in `tags`).
            Tile::Union(arms) => {
                // `len() == 1`, so exactly one arm is inhabited; it becomes every
                // row and the empty arms stay empty.
                Tile::Union(arms.map(|_, arm| {
                    if arm.is_empty() {
                        arm.clone()
                    } else {
                        UnionArm::new((0..n).collect(), arm.values().repeat(n))
                    }
                }))
            }
            _ => self.select_rows(&vec![0; n]),
        }
    }

    /// The rows in `range`, copied into a column of their own.
    pub fn slice(&self, range: Range<usize>) -> Tile {
        match self {
            Tile::Scalar(ColumnValue::Ints(v)) => {
                let mut out = IntColumn::default();
                out.extend_view(v.view().range(range));
                Tile::Scalar(ColumnValue::Ints(out))
            }
            Tile::Scalar(ColumnValue::UInts(v)) => {
                Tile::Scalar(ColumnValue::UInts(v[range].to_vec()))
            }
            Tile::Scalar(ColumnValue::Strings(v)) => {
                Tile::Scalar(ColumnValue::Strings(v[range].to_vec()))
            }
            Tile::Scalar(ColumnValue::Bools(v)) => {
                Tile::Scalar(ColumnValue::Bools(v[range].to_vec()))
            }
            Tile::Record { .. } => self.select_rows(&range.collect::<Vec<_>>()),
            Tile::Scalar(ColumnValue::Units(_)) => Tile::Scalar(ColumnValue::Units(range.len())),
            // An arm's rows are ascending, so those in `range` are one run of its slots.
            Tile::Union(arms) => Tile::Union(arms.map(|_, arm| {
                let rows = arm.rows();
                let run = rows.partition_point(|&r| r < range.start)
                    ..rows.partition_point(|&r| r < range.end);
                let shifted = rows[run.clone()].iter().map(|r| r - range.start).collect();
                UnionArm::new(shifted, arm.values().slice(run))
            })),
            _ => {
                let len = range.len();
                self.select_indices(range, len)
            }
        }
    }

    /// Append the rows of `other`, a column of the same shape, without consuming it.
    pub fn extend_from(&mut self, other: &Tile) {
        match (self, other) {
            (Tile::Scalar(ColumnValue::Ints(s)), Tile::Scalar(ColumnValue::Ints(o))) => {
                s.extend_view(o.view())
            }
            (Tile::Scalar(ColumnValue::UInts(s)), Tile::Scalar(ColumnValue::UInts(o))) => {
                s.extend_from_slice(o)
            }
            (Tile::Scalar(ColumnValue::Strings(s)), Tile::Scalar(ColumnValue::Strings(o))) => {
                s.extend_from_slice(o)
            }
            (Tile::Scalar(ColumnValue::Bools(s)), Tile::Scalar(ColumnValue::Bools(o))) => {
                s.extend_from_slice(o)
            }
            (s, o) => s.append_column(o.clone()),
        }
    }

    /// Make room for `additional` more rows, so that appending them does not reallocate.
    ///
    /// A hint: a union grows its arms independently.
    pub fn reserve(&mut self, additional: usize) {
        match self {
            Tile::Scalar(ColumnValue::Ints(v)) => v.reserve(additional),
            Tile::Scalar(ColumnValue::UInts(v)) => v.reserve_exact(additional),
            Tile::Scalar(ColumnValue::Strings(v)) => v.reserve_exact(additional),
            Tile::Scalar(ColumnValue::Variants(v)) => v.reserve_exact(additional),
            Tile::Scalar(ColumnValue::Bools(v)) => v.reserve_exact(additional),
            Tile::Record { fields: r, .. } => r.values_mut().for_each(|v| v.reserve(additional)),
            Tile::Scalar(ColumnValue::Units(_)) | Tile::Union(_) => {}
            _ => {}
        }
    }

    /// Convert a Vec<Value> into typed Tile.
    pub fn from_values(values: Vec<Value>, extent: &Extent) -> Tile {
        match extent {
            Extent::Base(BaseType::Unit) => Tile::Scalar(ColumnValue::Units(values.len())),
            Extent::Base(BaseType::Bool) => Tile::Scalar(ColumnValue::Bools(
                values.iter().map(Value::as_bool).collect(),
            )),
            Extent::Base(BaseType::Int) => Tile::Scalar(ColumnValue::from_int_values(
                values.iter().map(|v| v.as_int().clone()).collect(),
            )),
            Extent::UInt | Extent::UIntRange(..) => Tile::Scalar(ColumnValue::UInts(
                values.iter().map(Value::as_uint).collect(),
            )),
            Extent::Base(BaseType::String) => Tile::Scalar(ColumnValue::Strings(
                values.iter().map(|v| v.as_string().clone()).collect(),
            )),
            Extent::Record(m) => {
                // Pivot the list of Records into a Record of ColumnValues
                let keys: Vec<SmolStr> = m.keys().cloned().collect();
                let fields = keys
                    .into_iter()
                    .map(|key| {
                        let field_values = values
                            .iter()
                            .map(|v| match v {
                                Value::Record(r) => r[&key].clone(),
                                _ => panic!("Expected Record in from_values, got {v:?}"),
                            })
                            .collect();
                        (
                            key.clone(),
                            Tile::from_values(
                                field_values,
                                extent
                                    .record_fields()
                                    .and_then(|fields| fields.get(&key))
                                    .unwrap_or_else(|| {
                                        panic!("Record extent missing field '{key}'")
                                    }),
                            ),
                        )
                    })
                    .collect();
                Tile::record(fields)
            }
            Extent::DataSourceDomain(d) => Tile::from_values(
                values,
                &d.read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .element_extent(),
            ),
            Extent::Union(sub_extents) => {
                // Bucket each row by its tag, keeping the row index alongside the
                // payload so the arm records the partition directly.
                let mut per_tag: HashMap<FieldKey, (Vec<usize>, Vec<Value>)> = HashMap::new();
                for (row, v) in values.into_iter().enumerate() {
                    let Value::Union { tag, inner } = v else {
                        panic!("Expected Value::Union in from_values for Union extent, got {v:?}");
                    };
                    debug_assert!(
                        sub_extents.get(&tag).is_some(),
                        "from_values: value carries tag `{tag}` absent from its Union extent"
                    );
                    let bucket = per_tag.entry(tag).or_default();
                    bucket.0.push(row);
                    bucket.1.push(*inner);
                }
                // Total over the extent's tags: a tag with no rows becomes an empty
                // arm rather than an absent one, so an extent-built column always
                // has the shape its extent describes.
                let cv = Tile::Union(sub_extents.map(|tag, ext| match per_tag.remove(tag) {
                    Some((rows, payloads)) => UnionArm::new(rows, Tile::from_values(payloads, ext)),
                    None => UnionArm::empty_for(ext),
                }));
                cv.debug_assert_union_invariants();
                cv
            }
            _ => Tile::Scalar(ColumnValue::Variants(values)),
        }
    }

    /// Select elements at the given indices.
    pub fn select_indices(&self, indices: impl Iterator<Item = usize>, indices_len: usize) -> Tile {
        match self {
            Tile::Scalar(ColumnValue::Units(_)) => Tile::Scalar(ColumnValue::Units(indices_len)),
            Tile::Scalar(ColumnValue::Bools(v)) => {
                Tile::Scalar(ColumnValue::Bools(indices.map(|i| v[i]).collect()))
            }
            Tile::Scalar(ColumnValue::Ints(v)) => {
                let mut out = IntColumn::default();
                out.reserve(indices_len);
                out.gather(v.view(), indices);
                Tile::Scalar(ColumnValue::Ints(out))
            }
            Tile::Scalar(ColumnValue::UInts(v)) => {
                Tile::Scalar(ColumnValue::UInts(indices.map(|i| v[i]).collect()))
            }
            Tile::Scalar(ColumnValue::Strings(v)) => Tile::Scalar(ColumnValue::Strings(
                indices.map(|i| v[i].clone()).collect(),
            )),
            Tile::Scalar(ColumnValue::Variants(v)) => Tile::Scalar(ColumnValue::Variants(
                indices.map(|i| v[i].clone()).collect(),
            )),
            Tile::Record { .. } => self.select_rows(&indices.collect::<Vec<_>>()),
            Tile::Union(arms) => {
                // `sel[j]` is the original row landing at new row `j`. For each arm,
                // keep the selected rows that belong to it; the arm's own `rows`
                // position gives the payload slot directly, so there is no
                // row→slot correspondence to reconstruct.
                let sel: Vec<usize> = indices.collect();
                let out = Tile::Union(arms.map(|_, arm| {
                    let mut rows = Vec::new();
                    let mut slots = Vec::new();
                    for (new_row, &orig) in sel.iter().enumerate() {
                        if let Some(slot) = arm.slot_of(orig) {
                            rows.push(new_row);
                            slots.push(slot);
                        }
                    }
                    arm.gather(rows, slots)
                }));
                out.debug_assert_union_invariants();
                out
            }
            _ => self.select_rows(&indices.collect::<Vec<_>>()),
        }
    }

    /// Return `true` if this column's element type is consistent with `extent`.
    ///
    /// This is a structural check — it verifies that the `Tile` variant
    /// matches what `from_values(..., extent)` would have produced for the same
    /// data. `DataSourceDomain` extents are resolved to their element extent
    /// before comparison.
    pub fn is_compatible_with_extent(&self, extent: &Extent) -> bool {
        extent.check_element(|element| match (self, element) {
            (Tile::Scalar(ColumnValue::Units(_)), Extent::Base(BaseType::Unit)) => true,
            (Tile::Scalar(ColumnValue::Bools(_)), Extent::Base(BaseType::Bool)) => true,
            (Tile::Scalar(ColumnValue::Ints(_)), Extent::Base(BaseType::Int)) => true,
            (Tile::Scalar(ColumnValue::UInts(_)), Extent::UInt | Extent::UIntRange(..)) => true,
            (Tile::Scalar(ColumnValue::Strings(_)), Extent::Base(BaseType::String)) => true,
            (Tile::Record { fields, .. }, Extent::Record(ext_fields)) => {
                fields.len() == ext_fields.len()
                    && fields.iter().all(|(k, cv)| {
                        ext_fields
                            .get(k)
                            .is_some_and(|e| cv.is_compatible_with_extent(e))
                    })
            }
            // Width subtyping: the column's tags must be a *subset* of the
            // extent's, not equal to them. A producer of fewer tags is a subtype,
            // so a column legitimately carries fewer arms than its extent declares.
            (Tile::Union(arms), Extent::Union(ext_arms)) => arms.iter().all(|(k, arm)| {
                ext_arms
                    .get(k)
                    .is_some_and(|e| arm.values().is_compatible_with_extent(e))
            }),
            // Variants is the fallback used for Union, unknown, etc.
            (Tile::Scalar(ColumnValue::Variants(_)), _) => true,
            _ => false,
        })
    }

    /// Return `true` if this column is a single scalar value that can broadcast.
    /// Note: it's a bit unsafe that we are just using length for this, as it
    /// could mask bugs where a vector column of length 1 could be treated as a
    /// scalar.
    /// TODO: consider adding an explicit Scalar variant to Tile to avoid this ambiguity.
    pub fn is_scalar(&self) -> bool {
        self.len() == 1
    }

    /// Get the single value if this column contains exactly one element.
    pub fn as_single(&self) -> Option<Value> {
        (self.rows() == 1).then(|| self.value_at(0)).flatten()
    }

    /// Create a `Tile` from a single `Value`, wrapping it in a 1-element column.
    pub fn single(value: Value) -> Self {
        match value {
            // `Unit` has a dedicated dense column (`Units(n)`), which is the
            // canonical representation `from_values`/`empty_tile` produce for a
            // `Unit` extent. Falling through to the `Variants` catch-all would
            // make a singleton `Unit` column collide (`append`/`merge`
            // "mismatched variants") with an extent-canonical `Units` column —
            // e.g. a `` `abort(unit) `` (`Unit` payload) variant value fanned through a
            // `Memo`. Keep the representation canonical here.
            Value::Unit => Tile::Scalar(ColumnValue::Units(1)),
            Value::Bool(b) => Tile::Scalar(ColumnValue::Bools(vec![b; 1])),
            Value::Int(i) => Tile::Scalar(ColumnValue::from_int_values(vec![i])),
            Value::UInt(i) => Tile::Scalar(ColumnValue::UInts(vec![i])),
            Value::String(s) => Tile::Scalar(ColumnValue::Strings(vec![s])),
            Value::Record(fields) => Tile::record(
                fields
                    .into_iter()
                    .map(|(k, v)| (k, Tile::single(v)))
                    .collect(),
            ),
            Value::Union { tag, inner } => Tile::Union(TagMap::from_arms(vec![(
                tag,
                UnionArm::new(vec![0], Tile::single(*inner)),
            )])),
            _ => Tile::Scalar(ColumnValue::Variants(vec![value])),
        }
    }

    /// Drain this column into an owned iterator of [`Value`]s, one per row.
    ///
    /// After the call, `self` is left in a valid but empty state.
    /// Note: this is quite expensive and should be used as a last resort.
    pub fn drain_to_value_iter(&mut self) -> Box<dyn Iterator<Item = Value>> {
        match self {
            Tile::Scalar(ColumnValue::Units(n)) => {
                let count = *n;
                *n = 0;
                Box::new(iter::repeat_n(Value::Unit, count))
            }
            Tile::Scalar(ColumnValue::Bools(v)) => {
                // `mem::take` moves the elements out so the iterator can be 'static.
                Box::new(take(v).into_iter().map(Value::Bool))
            }
            Tile::Scalar(ColumnValue::Ints(v)) => Box::new(take(v).into_values().map(Value::Int)),
            Tile::Scalar(ColumnValue::UInts(v)) => Box::new(take(v).into_iter().map(Value::UInt)),
            Tile::Scalar(ColumnValue::Strings(v)) => {
                Box::new(take(v).into_iter().map(Value::String))
            }
            Tile::Scalar(ColumnValue::Variants(v)) => Box::new(take(v).into_iter()),
            Tile::Record { .. } => {
                assert!(
                    self.is_complete_column() || (0..self.rows()).all(|row| self.has_value_at(row)),
                    "draining a record requires every row to be complete"
                );
                let empty = self.empty_like();
                let record = std::mem::replace(self, empty);
                Box::new((0..record.rows()).map(move |row| record.index_at(row)))
            }
            Tile::Union(arms) => {
                // Flatten the partition back to row order: each arm contributes
                // (row, value) pairs, and sorting by row restores the sequence.
                let arms = take(arms);
                let mut rows: Vec<(usize, Value)> = Vec::new();
                for (tag, arm) in arms {
                    for (row, slot) in arm.row_slots() {
                        rows.push((
                            row,
                            Value::Union {
                                tag: tag.clone(),
                                inner: Box::new(arm.values().index_at(slot)),
                            },
                        ));
                    }
                }
                rows.sort_by_key(|(row, _)| *row);
                Box::new(rows.into_iter().map(|(_, v)| v))
            }
            _ => panic!("only materialized cells can be drained into values"),
        }
    }

    /// Append values to an integer column, promoting its storage when a value exceeds `i64`.
    pub fn extend_ints(&mut self, values: impl IntoIterator<Item = Int>) {
        match self {
            Tile::Scalar(ColumnValue::Ints(v)) => v.extend(values),
            other => panic!("expected an integer column, got {other:?}"),
        }
    }

    /// Create a `Tile` from a `Vec<i64>`.
    pub fn from_ints(values: Vec<i64>) -> Self {
        Tile::Scalar(ColumnValue::ints(values))
    }

    /// Create a `Tile` from a `Vec<u64>`.
    pub fn from_uints(values: Vec<u64>) -> Self {
        Tile::Scalar(ColumnValue::UInts(values))
    }

    /// Create a `UInts` column carrying the numbers of `rows` (see [`Value::uint_from_row`]).
    pub fn uints_from_rows(rows: impl IntoIterator<Item = RowIndex>) -> Self {
        Tile::Scalar(ColumnValue::UInts(
            rows.into_iter().map(uint_of_row).collect(),
        ))
    }

    /// Compute the cartesian product of a map of named column values.
    ///
    /// Returns a [`Tile::Record`] where each field is expanded so that the fields
    /// together enumerate every combination of rows across all input columns. The total
    /// row count is the product of all input column lengths.
    ///
    /// # Example
    /// Given `{"a": [1, 2], "b": [3, 4]}`, returns
    /// `Records {"a": [1, 1, 2, 2], "b": [3, 4, 3, 4]}`.
    pub fn cartesian_product(data: HashMap<SmolStr, Tile>) -> Tile {
        if data.is_empty() {
            return Tile::record(HashMap::new());
        }
        // The columns in the order their rows enumerate: a tuple's by position, the order its
        // values compare in, so the rows come out ascending; a record's by name.
        let keys: Vec<SmolStr> = super::fields_in_order(data.keys())
            .into_iter()
            .cloned()
            .collect();
        let lengths: Vec<usize> = keys.iter().map(|k| data[k].len()).collect();
        let total: usize = lengths.iter().product();
        let expanded = keys
            .iter()
            .enumerate()
            .map(|(j, key)| {
                // stride: how many output rows share the same index into this column
                // before it advances — the product of all subsequent column lengths.
                let stride: usize = lengths[j + 1..].iter().product();
                let indices = (0..total).map(|i| (i / stride) % lengths[j]);
                (key.clone(), data[key].select_indices(indices, total))
            })
            .collect();
        Tile::record(expanded)
    }

    /// Construct a `Tile` containing the given string values.
    pub fn strings(values: &[&str]) -> Tile {
        Tile::Scalar(ColumnValue::Strings(
            values.iter().map(|s| (*s).into()).collect(),
        ))
    }

    /// Build an **anonymous positional** union column from a row-order tag list
    /// plus the per-arm payload columns: arm `j` is keyed [`FieldKey::Index`]`(j)`.
    ///
    /// The shape `a ++ b` and the union-of-restricts fan-out produce, where a tag
    /// *is* its position. Takes the row-order tag list and derives each arm's
    /// `rows` from it, so callers describing a union row-by-row do not have to
    /// compute the partition themselves.
    pub fn positional_union(tags: &[usize], variants: Vec<Tile>) -> Tile {
        let keys = (0..variants.len()).map(FieldKey::Index).collect();
        Tile::tagged_union(keys, tags, variants)
    }

    /// [`Self::positional_union`] with arm `j` keyed `keys[j]`: the shape a feed's channel
    /// produces, each arm keyed by its site's tag.
    pub fn tagged_union(keys: Vec<FieldKey>, tags: &[usize], variants: Vec<Tile>) -> Tile {
        assert_eq!(keys.len(), variants.len(), "one key per arm");
        let arms = keys
            .into_iter()
            .zip(variants)
            .enumerate()
            .map(|(j, (key, values))| {
                let rows: Vec<usize> = tags
                    .iter()
                    .enumerate()
                    .filter(|(_, t)| **t == j)
                    .map(|(row, _)| row)
                    .collect();
                (key, UnionArm::new(rows, values))
            })
            .collect();
        let cv = Tile::Union(TagMap::from_arms(arms));
        cv.debug_assert_union_invariants();
        cv
    }

    /// An empty column of the same shape as `self`.
    ///
    /// Needed where a column has to be created to match another's representation
    /// without an [`Extent`] in hand — appending a tag the receiver lacks.
    pub fn empty_like(&self) -> Tile {
        match self {
            Tile::Scalar(ColumnValue::Units(_)) => Tile::Scalar(ColumnValue::Units(0)),
            Tile::Scalar(ColumnValue::Ints(_)) => Tile::Scalar(ColumnValue::ints(Vec::new())),
            Tile::Scalar(ColumnValue::UInts(_)) => Tile::Scalar(ColumnValue::UInts(Vec::new())),
            Tile::Scalar(ColumnValue::Strings(_)) => Tile::Scalar(ColumnValue::Strings(Vec::new())),
            Tile::Scalar(ColumnValue::Bools(_)) => Tile::Scalar(ColumnValue::Bools(Vec::new())),
            Tile::Scalar(ColumnValue::Variants(_)) => {
                Tile::Scalar(ColumnValue::Variants(Vec::new()))
            }
            Tile::Record { .. } => self.select_rows(&[]),
            Tile::Union(arms) => Tile::Union(arms.map(|_, arm| arm.empty_like())),
            _ => self.select_rows(&[]),
        }
    }

    /// Remove every row, keeping the buffers of the columns that hold their rows in one.
    pub fn clear(&mut self) {
        match self {
            Tile::Scalar(ColumnValue::Units(n)) => *n = 0,
            Tile::Scalar(ColumnValue::Ints(v)) => v.clear(),
            Tile::Scalar(ColumnValue::UInts(v)) => v.clear(),
            Tile::Scalar(ColumnValue::Strings(v)) => v.clear(),
            Tile::Scalar(ColumnValue::Bools(v)) => v.clear(),
            Tile::Scalar(ColumnValue::Variants(v)) => v.clear(),
            Tile::Record { .. } => *self = self.select_rows(&[]),
            Tile::Union(_) => {
                *self = self.empty_like();
            }
            _ => *self = self.select_rows(&[]),
        }
    }

    /// Assert the [`Tile::Union`] partition invariants in debug builds.
    ///
    /// The arms' `rows` must be disjoint and together cover `0..len` exactly.
    /// Rebuilds such as `select_indices` and `retain`, and completed scalar
    /// program results, check the exact partition. `append` shifts an existing
    /// partition past the destination and checks only row count at column level.
    pub fn debug_assert_union_invariants(&self) {
        #[cfg(debug_assertions)]
        if let Tile::Union(arms) = self {
            let mut all: Vec<usize> = arms.values().flat_map(|a| a.rows().to_vec()).collect();
            all.sort_unstable();
            debug_assert!(
                all.iter().enumerate().all(|(i, &r)| i == r),
                "union arms must partition 0..len exactly, got rows {all:?}"
            );
            for (tag, arm) in arms.iter() {
                debug_assert_eq!(
                    arm.rows().len(),
                    arm.values().len(),
                    "union arm `{tag}` rows must be parallel to values"
                );
            }
        }
    }

    /// Validate every union in a completed scalar result, including fields and payloads.
    pub(crate) fn debug_assert_nested_union_invariants(&self) {
        #[cfg(debug_assertions)]
        match self {
            Tile::Union(arms) => {
                self.debug_assert_union_invariants();
                for arm in arms.values() {
                    arm.values().debug_assert_nested_union_invariants();
                }
            }
            Tile::Record { fields, .. } => {
                for column in fields.values() {
                    column.debug_assert_nested_union_invariants();
                }
            }
            _ => {}
        }
    }

    /// Insert a run at an enclosing row's end, keeping the following rows in order.
    pub(crate) fn insert_column(&mut self, at: usize, incoming: Tile) {
        let len = self.len();
        if at == len {
            self.append_column(incoming);
            return;
        }
        let added = incoming.len();
        self.append_column(incoming);
        // The common primitive columns can move the affected suffix in place. Composite
        // columns use their existing gather to keep tags and child columns aligned.
        match self {
            Tile::Scalar(ColumnValue::Units(_)) => {}
            Tile::Scalar(ColumnValue::Bools(v)) => v[at..].rotate_right(added),
            Tile::Scalar(ColumnValue::Ints(v)) => v.rotate_suffix(at, added),
            Tile::Scalar(ColumnValue::UInts(v)) => v[at..].rotate_right(added),
            Tile::Scalar(ColumnValue::Strings(v)) => v[at..].rotate_right(added),
            Tile::Scalar(ColumnValue::Variants(v)) => v[at..].rotate_right(added),
            _ => {
                *self =
                    self.select_indices((0..at).chain(len..len + added).chain(at..len), len + added)
            }
        }
    }

    pub fn append_column(&mut self, other: Tile) {
        match (self, other) {
            (Tile::Scalar(ColumnValue::Units(s)), Tile::Scalar(ColumnValue::Units(o))) => *s += o,
            (Tile::Scalar(ColumnValue::Ints(s)), Tile::Scalar(ColumnValue::Ints(o))) => s.append(o),
            (Tile::Scalar(ColumnValue::UInts(s)), Tile::Scalar(ColumnValue::UInts(mut o))) => {
                s.append(&mut o)
            }
            (Tile::Scalar(ColumnValue::Bools(s)), Tile::Scalar(ColumnValue::Bools(mut o))) => {
                s.append(&mut o)
            }
            (Tile::Scalar(ColumnValue::Strings(s)), Tile::Scalar(ColumnValue::Strings(mut o))) => {
                s.append(&mut o)
            }
            (
                Tile::Scalar(ColumnValue::Variants(s)),
                Tile::Scalar(ColumnValue::Variants(mut o)),
            ) => s.append(&mut o),
            (this @ Tile::Record { .. }, other @ Tile::Record { .. }) => this.merge_rows(other),
            (Tile::Union(sa), Tile::Union(oa)) => {
                // Concatenation shifts `other`'s rows past `self`'s, and the result
                // carries the *union* of the two tag sets: appending a column that
                // uses a tag this one lacks grows the arm set rather than failing,
                // which is what makes concatenation total over width-subtypes.
                let offset: usize = sa.values().map(UnionArm::len).sum();
                let appended: usize = oa.values().map(UnionArm::len).sum();
                for (tag, other_arm) in oa {
                    // A tag `self` lacks starts as an empty arm shaped like the
                    // incoming one, so the payload append stays a like-for-like
                    // concatenation.
                    let empty = other_arm.empty_like();
                    sa.get_or_insert_with(tag, || empty)
                        .extend_shifted(other_arm, offset);
                }
                // Each side partitions its own rows, and `other`'s are shifted past every row of
                // `self`, so the count is what a partition of `0..offset + appended` holds.
                // Sorting every row here instead would make a column built by repeated appends
                // quadratic in debug builds.
                debug_assert_eq!(
                    sa.values().map(UnionArm::len).sum::<usize>(),
                    offset + appended,
                    "Union append: preserve the combined row count"
                );
            }
            (s, o) => panic!("Mismatched Tile variants in append: {s:?} and {o:?}"),
        }
    }

    /// Retain only elements where `mask[i]` is true, in-place.
    ///
    /// Preserves the relative order of the kept elements.
    pub fn retain(&mut self, mask: &[bool]) {
        assert_eq!(
            mask.len(),
            self.len(),
            "mask length must match column length"
        );
        match self {
            Tile::Scalar(ColumnValue::Units(_)) => {
                *self = Tile::Scalar(ColumnValue::Units(
                    mask.iter().filter(|&&keep| keep).count(),
                ));
            }
            Tile::Scalar(ColumnValue::Ints(v)) => v.retain(mask),
            Tile::Scalar(ColumnValue::UInts(v)) => retain_vec(v, mask),
            Tile::Scalar(ColumnValue::Strings(v)) => retain_vec(v, mask),
            Tile::Scalar(ColumnValue::Variants(v)) => retain_vec(v, mask),
            Tile::Scalar(ColumnValue::Bools(v)) => retain_vec(v, mask),
            Tile::Record { .. } => self.retain_rows(mask),
            Tile::Union(arms) => {
                // Renumber the surviving rows densely, then per arm keep the rows
                // that survive and remap them. Each arm's `rows` position is the
                // payload slot, so no per-variant mask has to be built.
                let mut new_row = vec![usize::MAX; mask.len()];
                let mut next = 0usize;
                for (i, &keep) in mask.iter().enumerate() {
                    if keep {
                        new_row[i] = next;
                        next += 1;
                    }
                }
                *arms = arms.map(|_, arm| {
                    let mut rows = Vec::new();
                    let mut slots = Vec::new();
                    for (row, slot) in arm.row_slots() {
                        if mask[row] {
                            rows.push(new_row[row]);
                            slots.push(slot);
                        }
                    }
                    arm.gather(rows, slots)
                });
            }
            _ => self.retain_rows(mask),
        }
    }

    /// Map each element of `self` through a lookup table defined by parallel
    /// `(map_keys, map_values)` columns.
    ///
    /// Builds a `HashMap<key_type, position>` from `map_keys`, then uses
    /// [`Tile::select_indices`] to extract the corresponding `map_values`
    /// entries.  Dispatching the value-type through `select_indices` means only
    /// the key type needs an explicit match arm here.
    ///
    /// Drains `self` as a side effect (the column is left empty after the call).
    pub fn transform_by_map(&mut self, map_keys: Tile, map_values: Tile) -> Tile {
        let indices: Vec<usize> = match (self, map_keys) {
            (Tile::Scalar(ColumnValue::UInts(v)), Tile::Scalar(ColumnValue::UInts(mk))) => {
                let pos: HashMap<u64, usize> =
                    mk.into_iter().enumerate().map(|(i, k)| (k, i)).collect();
                take(v).into_iter().map(|k| pos[&k]).collect()
            }
            (Tile::Scalar(ColumnValue::Ints(v)), Tile::Scalar(ColumnValue::Ints(mk))) => {
                let keys = take(v);
                if let (Some(keys), Some(mk)) = (keys.as_small(), mk.as_small()) {
                    let pos: HashMap<_, _> = mk.iter().enumerate().map(|(i, k)| (k, i)).collect();
                    keys.iter().map(|k| pos[k]).collect()
                } else {
                    let pos: HashMap<_, _> =
                        mk.into_values().enumerate().map(|(i, k)| (k, i)).collect();
                    keys.into_values().map(|k| pos[&k]).collect()
                }
            }
            (Tile::Scalar(ColumnValue::Strings(v)), Tile::Scalar(ColumnValue::Strings(mk))) => {
                let pos: HashMap<SmolStr, usize> =
                    mk.into_iter().enumerate().map(|(i, k)| (k, i)).collect();
                take(v).into_iter().map(|k| pos[&k]).collect()
            }
            (Tile::Scalar(ColumnValue::Bools(v)), Tile::Scalar(ColumnValue::Bools(mk))) => {
                let pos: HashMap<bool, usize> =
                    mk.into_iter().enumerate().map(|(i, k)| (k, i)).collect();
                take(v).into_iter().map(|k| pos[&k]).collect()
            }
            (Tile::Scalar(ColumnValue::Variants(v)), Tile::Scalar(ColumnValue::Variants(mk))) => {
                let pos: HashMap<Value, usize> =
                    mk.into_iter().enumerate().map(|(i, k)| (k, i)).collect();
                take(v).into_iter().map(|k| pos[&k]).collect()
            }
            // A tuple key, such as a join's pair, is a record row, and a key of a `++`
            // collection is an arm's tag with that arm's index; each is matched as one value.
            (keys @ Tile::Record { .. }, mk @ Tile::Record { .. })
            | (keys @ Tile::Union(_), mk @ Tile::Union(_)) => {
                let pos: HashMap<Value, usize> =
                    (0..mk.len()).map(|i| (mk.index_at(i), i)).collect();
                let indices = (0..keys.len()).map(|i| pos[&keys.index_at(i)]).collect();
                *keys = match keys {
                    Tile::Record { .. } => Tile::record(HashMap::new()),
                    _ => Tile::Union(Default::default()),
                };
                indices
            }
            (s, mk) => panic!(
                "transform_by_map: key type mismatch or unsupported: {:?} vs {:?}",
                s, mk
            ),
        };
        let n = indices.len();
        map_values.select_indices(indices.into_iter(), n)
    }

    /// Map each element of `self` (which must be [`ColumnValue::UInts`] used as
    /// zero-based indices) through `map`, returning the selected entries.
    ///
    /// Delegates entirely to [`Tile::select_indices`], so `map` may be
    /// any `Tile` variant.  Drains `self` as a side effect.
    pub fn transform_by_list(&mut self, map: Tile) -> Tile {
        let Tile::Scalar(ColumnValue::UInts(v)) = self else {
            panic!("transform_by_list: input must be UInts, got {self:?}")
        };
        let indices = take(v);
        let n = indices.len();
        map.select_indices(indices.into_iter().map(row_index), n)
    }

    /// These values as keys of `key_extent`: each list index they hold becomes the `UInt` that
    /// keys it (`src/interpreter/design-operators.md`, "List indices as keys and as values").
    /// Keys, whose list indices are `UInt`s already, are returned as they are.
    pub fn values_as_keys(self, key_extent: &Extent) -> Tile {
        self.cross(key_extent, Crossing::ToKeys)
    }

    /// These keys of `key_extent` read as values: each list index they hold becomes the `Int`
    /// it equals. Values, whose list indices are `Int`s already, are returned as they are.
    pub fn keys_as_values(self, key_extent: &Extent) -> Tile {
        self.cross(key_extent, Crossing::ToValues)
    }

    fn cross(self, key_extent: &Extent, crossing: Crossing) -> Tile {
        if !key_extent.holds_list_indices() {
            return self;
        }
        match (self, key_extent) {
            (tile, Extent::Restricted { base, .. }) => tile.cross(base, crossing),
            (Tile::Scalar(ColumnValue::Ints(ints)), Extent::UIntRange(_))
                if crossing == Crossing::ToKeys =>
            {
                Tile::Scalar(ColumnValue::UInts(
                    ints.iter().map(|i| list_index(&i)).collect(),
                ))
            }
            (Tile::Scalar(ColumnValue::UInts(uints)), Extent::UIntRange(_))
                if crossing == Crossing::ToValues =>
            {
                Tile::Scalar(ColumnValue::Ints(IntColumn::from_values(
                    uints.into_iter().map(Int::from).collect(),
                )))
            }
            (Tile::Scalar(ColumnValue::Variants(values)), _) => {
                Tile::Scalar(ColumnValue::Variants(
                    values
                        .into_iter()
                        .map(|value| match crossing {
                            Crossing::ToKeys => value.into_key_of(key_extent),
                            Crossing::ToValues => value.into_value_of_key(key_extent),
                        })
                        .collect(),
                ))
            }
            (Tile::Record { fields, absent }, Extent::Record(extents)) => Tile::Record {
                fields: fields
                    .into_iter()
                    .map(|(name, field)| {
                        let field = match extents.get(&name) {
                            Some(extent) => field.cross(extent, crossing),
                            None => field,
                        };
                        (name, field)
                    })
                    .collect(),
                absent,
            },
            (Tile::Union(mut arms), Extent::Union(extents)) => {
                for (tag, arm) in arms.iter_mut() {
                    if let Some(extent) = extents.get(tag) {
                        let payloads =
                            std::mem::replace(&mut arm.tile, Tile::Scalar(ColumnValue::Units(0)));
                        arm.tile = payloads.cross(extent, crossing);
                    }
                }
                Tile::Union(arms)
            }
            (tile, _) => tile,
        }
    }

    /// Returns the booleans if this Tile is a `Bools` column.
    pub fn as_bools(&self) -> Option<&[bool]> {
        if let Tile::Scalar(ColumnValue::Bools(b)) = self {
            Some(b)
        } else {
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    /// A column of list indices crosses as a whole: `Int`s to the `UInt`s that key them and
    /// back, a record's field and a variant arm's payloads with it, and a column of variant
    /// values value by value. Keys already held as keys, and a column off a range, are returned
    /// as they are.
    #[test]
    fn a_column_of_list_indices_crosses_between_values_and_keys() {
        let indices = Extent::all_indices();
        let ints = Extent::Base(BaseType::Int);
        let values = Tile::from_ints(vec![0, 2]);
        let keys = Tile::from_uints(vec![0, 2]);
        assert_eq!(values.clone().values_as_keys(&indices), keys);
        assert_eq!(keys.clone().keys_as_values(&indices), values);
        assert_eq!(keys.clone().values_as_keys(&indices), keys);
        assert_eq!(values.clone().values_as_keys(&ints), values);

        let pair = Extent::Record(HashMap::from([
            ("i".into(), indices.clone()),
            ("n".into(), ints),
        ]));
        let record = |i: Tile| Tile::Record {
            fields: [("i".into(), i), ("n".into(), Tile::from_ints(vec![-1, -2]))].into(),
            absent: HashMap::new(),
        };
        assert_eq!(
            record(values.clone()).values_as_keys(&pair),
            record(keys.clone())
        );

        let at = FieldKey::Name("at".into());
        let arms = Extent::Union(TagMap::from_arms(vec![(at.clone(), indices)]));
        let union = |tile| {
            Tile::Union(TagMap::from_arms(vec![(
                at.clone(),
                UnionArm::new(vec![0, 1], tile),
            )]))
        };
        assert_eq!(union(keys).keys_as_values(&arms), union(values));

        let variants = |inner: Value| {
            Tile::Scalar(ColumnValue::Variants(vec![Value::Union {
                tag: at.clone(),
                inner: Box::new(inner),
            }]))
        };
        let Tile::Scalar(ColumnValue::Variants(crossed)) =
            variants(Value::int(1)).values_as_keys(&arms)
        else {
            panic!("a variant column crosses to a variant column");
        };
        assert!(
            matches!(&crossed[0], Value::Union { inner, .. } if matches!(**inner, Value::UInt(1)))
        );
    }

    /// A column used as keys was proved inside the collection's domain, so a negative index in it
    /// is a compiler bug ([`list_index`]).
    #[test]
    #[should_panic(expected = "a list index is in `0..`, and -1 is not")]
    fn a_negative_value_in_a_column_is_no_list_index() {
        Tile::from_ints(vec![-1]).values_as_keys(&Extent::all_indices());
    }

    #[test]
    fn a_whole_union_read_requires_only_its_own_rows_payload() {
        let sale = FieldKey::Name("Sale".into());
        let empty = FieldKey::Name("Empty".into());
        let payload = Tile::Record {
            fields: [
                ("sku".into(), Tile::from_ints(vec![11, 12])),
                ("qty".into(), Tile::from_ints(vec![8])),
            ]
            .into(),
            absent: [("qty".into(), [0].into_iter().collect())].into(),
        };
        let sales = Tile::Union(TagMap::from_arms(vec![
            (sale.clone(), UnionArm::new(vec![0, 2], payload)),
            (
                empty.clone(),
                UnionArm::new(vec![1], Tile::single(Value::Unit)),
            ),
        ]));
        assert_eq!(sales.value_at(0), None);
        assert_eq!(
            sales.value_at(1),
            Some(Value::Union {
                tag: empty,
                inner: Box::new(Value::Unit)
            })
        );
        assert_eq!(
            sales.value_at(2),
            Some(Value::Union {
                tag: sale,
                inner: Box::new(Value::Record(
                    [
                        ("sku".into(), Value::int(12)),
                        ("qty".into(), Value::int(8))
                    ]
                    .into()
                ))
            })
        );
    }

    /// A slice of a union column keeps each arm's rows in the range, renumbered from its start,
    /// with their payloads, and an arm with no row in it is empty: rows `2..5` of six rows that
    /// alternate between `a` (`Int` payloads) and `b` (`Unit`), and of a column whose `c` arm holds
    /// only row 0.
    #[test]
    fn draining_incomplete_rows_rejects_the_record_before_consuming_it() {
        let mut tile = Tile::Record {
            fields: [
                ("a".into(), Tile::from_ints(vec![20])),
                ("b".into(), Tile::from_ints(vec![3])),
            ]
            .into(),
            absent: [
                ("a".into(), [0].into_iter().collect()),
                ("b".into(), [1].into_iter().collect()),
            ]
            .into(),
        };
        assert_eq!((tile.value_at(0), tile.value_at(1)), (None, None));
        let before = tile.clone();
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| drop(
                tile.drain_to_value_iter()
            )))
            .is_err()
        );
        assert_eq!(tile, before);
    }

    #[test]
    fn both_record_appends_shift_absence_past_existing_rows() {
        let first = Tile::record(
            [
                ("a".into(), Tile::from_ints(vec![1])),
                ("b".into(), Tile::from_ints(vec![10])),
            ]
            .into(),
        );
        let next = Tile::Record {
            fields: [
                ("a".into(), Tile::from_ints(vec![2, 3])),
                ("b".into(), Tile::from_ints(vec![30])),
            ]
            .into(),
            absent: [("b".into(), [0].into_iter().collect())].into(),
        };
        let mut borrowed = first.clone();
        borrowed.extend_from(&next);
        let mut owned = first.clone();
        owned.append_column(next.clone());
        assert_eq!(owned, borrowed);
        assert_eq!(borrowed.value_at(0), first.value_at(0));
        assert_eq!(borrowed.value_at(1), None);
        assert_eq!(borrowed.value_at(2), next.value_at(1));
    }

    #[test]
    fn a_union_slice_keeps_each_arms_rows_in_range() {
        let tag = |t: &str| FieldKey::Name(t.into());
        let column = Tile::Union(TagMap::from_arms(vec![
            (
                tag("a"),
                UnionArm::new(
                    vec![0, 2, 4],
                    Tile::Scalar(ColumnValue::ints(vec![10, 12, 14])),
                ),
            ),
            (
                tag("b"),
                UnionArm::new(vec![1, 3, 5], Tile::Scalar(ColumnValue::Units(3))),
            ),
            (
                tag("c"),
                UnionArm::new(Vec::new(), Tile::Scalar(ColumnValue::ints(Vec::new()))),
            ),
        ]));
        let Tile::Union(arms) = column.slice(2..5) else {
            panic!("a slice of a union column is a union column")
        };
        let a = arms.get(&tag("a")).expect("the a arm");
        assert_eq!(a.rows(), [0, 2]);
        assert_eq!(a.values(), &Tile::Scalar(ColumnValue::ints(vec![12, 14])));
        let b = arms.get(&tag("b")).expect("the b arm");
        assert_eq!(b.rows(), [1]);
        assert_eq!(b.values(), &Tile::Scalar(ColumnValue::Units(1)));
        assert!(arms.get(&tag("c")).expect("the c arm").is_empty());
        let edge = Tile::Union(TagMap::from_arms(vec![(
            tag("c"),
            UnionArm::new(vec![0], Tile::Scalar(ColumnValue::ints(vec![7]))),
        )]));
        let Tile::Union(arms) = edge.slice(1..1) else {
            panic!("a slice of a union column is a union column")
        };
        assert!(arms.get(&tag("c")).expect("the c arm").is_empty());
    }

    #[test]
    fn single_unit_is_canonical_units_column() {
        // A singleton `Unit` value must build the dense `Units(1)` column that
        // `from_values`/`empty_tile` produce for a `Unit` extent — not a
        // `Variants([Unit])` singleton, which would collide ("mismatched
        // variants") in `append`/`merge` against an extent-canonical `Units`
        // column (e.g. a `` `abort(unit) `` Unit-payload variant fanned through a
        // `Memo`).
        assert_eq!(
            Tile::single(Value::Unit),
            Tile::Scalar(ColumnValue::Units(1))
        );
    }

    /// Broadcasting a **singleton union** over a stream — what happens when a
    /// value-`Case` arm constructs a variant that is constant in the element
    /// (``else: acc := `abort(unit)``), so op-conversion lifts it with `const` and
    /// repeats it to the fed stream's length.
    ///
    /// The inhabited arm takes every row; the arms that did not occur stay
    /// *present and empty*, which is what keeps the broadcast column total over
    /// the union's tags and therefore mergeable with a sibling arm's column.
    #[test]
    fn repeat_broadcasts_the_inhabited_arm_and_keeps_the_others_empty() {
        let commit = FieldKey::Name("commit".into());
        let abort = FieldKey::Name("abort".into());
        // A one-row `` `abort(unit) `` column under a two-arm union.
        let one = Tile::Union(TagMap::from_arms(vec![
            (
                commit.clone(),
                UnionArm::new(vec![], Tile::Scalar(ColumnValue::ints(vec![]))),
            ),
            (
                abort.clone(),
                UnionArm::new(vec![0], Tile::Scalar(ColumnValue::Units(1))),
            ),
        ]));
        assert_eq!(one.len(), 1);

        let broadcast = one.repeat(3);
        broadcast.debug_assert_union_invariants();
        assert_eq!(broadcast.len(), 3);

        let Tile::Union(arms) = &broadcast else {
            panic!("expected a Union column, got {broadcast:?}");
        };
        let abort_arm = arms.get(&abort).expect("the abort arm is present");
        assert_eq!(abort_arm.rows(), &[0, 1, 2]);
        assert_eq!(abort_arm.values(), &Tile::Scalar(ColumnValue::Units(3)));
        let commit_arm = arms.get(&commit).expect("the commit arm is still present");
        assert!(
            commit_arm.rows().is_empty(),
            "an arm that did not occur stays empty rather than being dropped — a \
             dropped arm is a narrower column, which a downstream merge cannot pair"
        );
        assert_eq!(
            commit_arm.values(),
            &Tile::Scalar(ColumnValue::ints(vec![]))
        );

        // Every row really does read back as the broadcast value.
        for row in 0..3 {
            assert_eq!(
                broadcast.index_at(row),
                Value::Union {
                    tag: abort.clone(),
                    inner: Box::new(Value::Unit),
                }
            );
        }
    }

    /// A four-row ``{`commit{Int} | `abort}`` column: rows 0 and 2 carry
    /// `` `commit(10) `` / `` `commit(30) ``, rows 1 and 3 carry `` `abort ``.
    fn mixed_union_column() -> Tile {
        Tile::Union(TagMap::from_arms(vec![
            (
                FieldKey::Name("abort".into()),
                UnionArm::new(vec![1, 3], Tile::Scalar(ColumnValue::Units(2))),
            ),
            (
                FieldKey::Name("commit".into()),
                UnionArm::new(vec![0, 2], Tile::Scalar(ColumnValue::ints(vec![10, 30]))),
            ),
        ]))
    }

    /// Filtering a union column **renumbers** the surviving rows densely while
    /// keeping each one paired with its own payload — the `gather` step both
    /// [`Tile::select_indices`] and [`Tile::retain`] share.
    ///
    /// Renumbering is the part that is easy to get wrong and silent when wrong:
    /// an arm that kept its *original* row numbers still looks well-formed
    /// per-arm, but the arms together no longer cover `0..len`, so every
    /// subsequent `index_at` reads the wrong row or none at all. Selecting out
    /// of order (row 2 before row 1) also pins that a payload follows its row
    /// rather than its slot.
    #[test]
    fn filtering_a_union_renumbers_rows_and_keeps_payloads_with_them() {
        let commit = FieldKey::Name("commit".into());
        let abort = FieldKey::Name("abort".into());

        // Select original rows [2, 1] — commit(30) then abort — in that order.
        let selected = mixed_union_column().select_indices([2, 1].into_iter(), 2);
        selected.debug_assert_union_invariants();
        assert_eq!(
            selected.index_at(0),
            Value::Union {
                tag: commit.clone(),
                inner: Box::new(Value::int(30))
            }
        );
        assert_eq!(
            selected.index_at(1),
            Value::Union {
                tag: abort.clone(),
                inner: Box::new(Value::Unit)
            }
        );

        // `retain` reaches the same place from a mask: drop rows 0 and 3,
        // leaving abort (was row 1) at 0 and commit(30) (was row 2) at 1.
        let mut retained = mixed_union_column();
        retained.retain(&(0..4).map(|i| i == 1 || i == 2).collect::<Vec<bool>>());
        retained.debug_assert_union_invariants();
        assert_eq!(retained.len(), 2);
        assert_eq!(
            retained.index_at(0),
            Value::Union {
                tag: abort,
                inner: Box::new(Value::Unit)
            }
        );
        assert_eq!(
            retained.index_at(1),
            Value::Union {
                tag: commit,
                inner: Box::new(Value::int(30))
            }
        );
    }

    #[test]
    fn test_cartesian_product_no_filter() {
        // {"a": [1,2], "b": [3,4]}, no filter → full 2×2 product.
        // Keys sorted: ["a","b"].  Strides: a=2, b=1.
        // Row 0: a[0]=1, b[0]=3 | Row 1: a[0]=1, b[1]=4
        // Row 2: a[1]=2, b[0]=3 | Row 3: a[1]=2, b[1]=4
        let data = HashMap::from([
            ("a".into(), Tile::Scalar(ColumnValue::ints(vec![1, 2]))),
            ("b".into(), Tile::Scalar(ColumnValue::ints(vec![3, 4]))),
        ]);
        let result = Tile::cartesian_product(data);
        assert_eq!(
            result,
            Tile::record(HashMap::from([
                (
                    "a".into(),
                    Tile::Scalar(ColumnValue::ints(vec![1, 1, 2, 2]))
                ),
                (
                    "b".into(),
                    Tile::Scalar(ColumnValue::ints(vec![3, 4, 3, 4]))
                ),
            ]))
        );
    }

    #[test]
    fn test_cartesian_product_empty_map() {
        let result = Tile::cartesian_product(HashMap::new());
        assert_eq!(result, Tile::record(HashMap::new()));
    }

    // --- retain_vec tests ---

    #[test]
    fn test_retain_vec_keep_some() {
        // mask: keep indices 0 and 2, drop index 1.
        let mut v = vec![10, 20, 30];
        let mut mask = vec![false; 3];
        mask[0] = true;
        mask[2] = true;
        retain_vec(&mut v, &mask);
        assert_eq!(v, vec![10, 30]);
    }

    #[test]
    fn test_retain_vec_keep_all() {
        let mut v = vec![1, 2, 3];
        let mask = vec![true; 3];
        retain_vec(&mut v, &mask);
        assert_eq!(v, vec![1, 2, 3]);
    }

    #[test]
    fn test_retain_vec_keeps_source_order() {
        // A kept element after a dropped one moves left past it, so a swap-with-end
        // algorithm would return `[40, 20]` here.
        let mut v = vec![10, 20, 30, 40];
        retain_vec(&mut v, &[false, true, false, true]);
        assert_eq!(v, vec![20, 40]);
    }

    #[test]
    fn test_retain_bools_preserves_order() {
        // Mask `[F, T, T]` once returned `[v2, v1]`.
        let mut col = Tile::Scalar(ColumnValue::Bools(vec![true, false, true]));
        col.retain(&[false, true, true]);
        assert_eq!(col, Tile::Scalar(ColumnValue::Bools(vec![false, true])));
        let mut col = Tile::Scalar(ColumnValue::Bools(vec![
            true, false, false, true, false, true,
        ]));
        col.retain(&[true, false, true, false, true, true]);
        assert_eq!(
            col,
            Tile::Scalar(ColumnValue::Bools(vec![true, false, false, true]))
        );
    }

    #[test]
    fn test_retain_vec_keep_none() {
        let mut v = vec![1, 2, 3];
        let mask = vec![false; 3];
        retain_vec(&mut v, &mask);
        assert!(v.is_empty());
    }

    // --- Tile::Union retain tests ---

    /// Helper: build a `Tile::Union` from parallel tag/value slices.
    ///
    /// `rows` is `(tag, value)` in source order.  Values for a given tag must
    /// be `Value::Int`; each variant column is `Tile::Ints`.
    /// Build an `Index`-keyed union column from `(tag, value)` rows in row order.
    fn make_union_cv(rows: &[(usize, i64)], n_variants: usize) -> Tile {
        let arms = (0..n_variants)
            .map(|t| {
                let mut arm_rows = Vec::new();
                let mut values = Vec::new();
                for (row, (tag, v)) in rows.iter().enumerate() {
                    if *tag == t {
                        arm_rows.push(row);
                        values.push(*v);
                    }
                }
                (
                    FieldKey::Index(t),
                    UnionArm::new(arm_rows, Tile::Scalar(ColumnValue::ints(values))),
                )
            })
            .collect();
        let cv = Tile::Union(TagMap::from_arms(arms));
        cv.debug_assert_union_invariants();
        cv
    }

    /// The `(tag, value)` rows of an `Index`-keyed union column, in row order.
    fn union_rows(cv: &Tile) -> Vec<(usize, i64)> {
        let Tile::Union(arms) = cv else {
            panic!("expected Union, got {cv:?}");
        };
        let mut out: Vec<(usize, usize, i64)> = Vec::new();
        for (tag, arm) in arms.iter() {
            let FieldKey::Index(t) = tag else {
                panic!("expected an Index-keyed arm");
            };
            let Tile::Scalar(ColumnValue::Ints(vs)) = arm.values() else {
                panic!("expected Ints payloads");
            };
            for (row, slot) in arm.row_slots() {
                out.push((row, *t, vs.as_small().unwrap()[slot]));
            }
        }
        out.sort_by_key(|(row, _, _)| *row);
        out.into_iter().map(|(_, t, v)| (t, v)).collect()
    }

    fn mask(bits: &[bool]) -> Vec<bool> {
        let mut bv = vec![false; bits.len()];
        for (i, &b) in bits.iter().enumerate() {
            bv[i] = b;
        }
        bv
    }

    /// Keeping all rows leaves the column unchanged.
    #[test]
    fn retain_union_keep_all() {
        // rows: tag0→1, tag1→10, tag0→2, tag1→20
        let mut cv = make_union_cv(&[(0, 1), (1, 10), (0, 2), (1, 20)], 2);
        cv.retain(&mask(&[true, true, true, true]));
        assert_eq!(cv, make_union_cv(&[(0, 1), (1, 10), (0, 2), (1, 20)], 2));
    }

    /// Dropping all rows yields empty tags and empty variant columns.
    #[test]
    fn retain_union_drop_all() {
        let mut cv = make_union_cv(&[(0, 1), (1, 10), (0, 2)], 2);
        cv.retain(&mask(&[false, false, false]));
        assert_eq!(cv.len(), 0);
        assert!(union_rows(&cv).is_empty());
    }

    /// Dropping a row from one variant removes only that variant's value,
    /// leaving the other variant's values untouched.
    #[test]
    fn retain_union_drop_one_from_each_variant() {
        // Source order: tag0→1, tag1→10, tag0→2, tag1→20
        // Keep rows 0 and 3 (tag0→1, tag1→20); drop rows 1 and 2.
        let mut cv = make_union_cv(&[(0, 1), (1, 10), (0, 2), (1, 20)], 2);
        cv.retain(&mask(&[true, false, false, true]));
        assert_eq!(union_rows(&cv), vec![(0, 1), (1, 20)]);
    }

    /// Keeping only rows from one variant empties the other variant's column.
    #[test]
    fn retain_union_keep_only_one_variant() {
        // Source order: tag0→1, tag1→10, tag0→2
        // Keep only the two tag-0 rows.
        let mut cv = make_union_cv(&[(0, 1), (1, 10), (0, 2)], 2);
        cv.retain(&mask(&[true, false, true]));
        assert_eq!(union_rows(&cv), vec![(0, 1), (0, 2)]);
        // The other arm survives as an empty arm, not as an absent one.
        let Tile::Union(arms) = &cv else {
            panic!("expected Union");
        };
        assert!(
            arms.get(&FieldKey::Index(1))
                .is_some_and(UnionArm::is_empty)
        );
    }

    /// Retaining consecutive rows from the middle preserves source order within each variant.
    #[test]
    fn retain_union_preserves_variant_order() {
        // Source order: tag0→10, tag0→20, tag1→100, tag0→30, tag1→200
        // Keep rows 1,2,3 (tag0→20, tag1→100, tag0→30); drop first and last.
        let mut cv = make_union_cv(&[(0, 10), (0, 20), (1, 100), (0, 30), (1, 200)], 2);
        cv.retain(&mask(&[false, true, true, true, false]));
        assert_eq!(union_rows(&cv), vec![(0, 20), (1, 100), (0, 30)]);
    }

    /// Appending two interleaved `commit(Int) | abort(Unit)` union columns
    /// concatenates tags and each per-variant column in order — the fold two
    /// writers' interleaved decision streams merge through. This is the
    /// `Tile::Union` machinery a `commit | abort` variant decision
    /// reuses in the commit-`Store` codomain. Variant 0 =
    /// `commit` (carries an Int write), variant 1 = `abort` (a unit).
    #[test]
    fn append_union_interleaved_commit_abort() {
        let commit = FieldKey::Name("commit".into());
        let abort = FieldKey::Name("abort".into());
        // Writer A's stream: commit(1), abort, commit(2).
        let mut a = Tile::Union(TagMap::from_arms(vec![
            (
                commit.clone(),
                UnionArm::new(vec![0, 2], Tile::Scalar(ColumnValue::ints(vec![1, 2]))),
            ),
            (
                abort.clone(),
                UnionArm::new(vec![1], Tile::Scalar(ColumnValue::Units(1))),
            ),
        ]));
        // Writer B's stream: abort, commit(3).
        let b = Tile::Union(TagMap::from_arms(vec![
            (
                commit.clone(),
                UnionArm::new(vec![1], Tile::Scalar(ColumnValue::ints(vec![3]))),
            ),
            (
                abort.clone(),
                UnionArm::new(vec![0], Tile::Scalar(ColumnValue::Units(1))),
            ),
        ]));
        a.append_column(b);
        a.debug_assert_union_invariants();
        let Tile::Union(arms) = &a else {
            panic!("expected Union");
        };
        // `other`'s rows shift past `self`'s, so each arm holds the rows it owns
        // across the whole concatenation.
        assert_eq!(arms.get(&commit).unwrap().rows(), [0, 2, 4]);
        assert_eq!(arms.get(&abort).unwrap().rows(), [1, 3]);
        assert_eq!(
            *arms.get(&commit).unwrap().values(),
            Tile::Scalar(ColumnValue::ints(vec![1, 2, 3]))
        );
        assert_eq!(
            *arms.get(&abort).unwrap().values(),
            Tile::Scalar(ColumnValue::Units(2))
        );
        // Row-wise read-back: a row's arm gives its tag, and its position within
        // that arm's `rows` gives the payload slot directly.
        assert_eq!(
            a.index_at(0),
            Value::Union {
                tag: commit.clone(),
                inner: Box::new(Value::int(1))
            }
        );
        assert_eq!(
            a.index_at(3),
            Value::Union {
                tag: abort.clone(),
                inner: Box::new(Value::Unit)
            }
        );
        assert_eq!(
            a.index_at(4),
            Value::Union {
                tag: commit.clone(),
                inner: Box::new(Value::int(3))
            }
        );
    }

    /// Appending a column that carries a tag the receiver lacks **grows** the arm
    /// set rather than failing. That is what makes concatenation total over
    /// width-subtypes: the two operands need not agree on their tag sets.
    #[test]
    fn append_union_grows_the_tag_set() {
        let a_tag = FieldKey::Name("a".into());
        let b_tag = FieldKey::Name("b".into());
        let mut a = Tile::Union(TagMap::from_arms(vec![(
            a_tag.clone(),
            UnionArm::new(vec![0], Tile::Scalar(ColumnValue::ints(vec![1]))),
        )]));
        let b = Tile::Union(TagMap::from_arms(vec![(
            b_tag.clone(),
            UnionArm::new(vec![0], Tile::Scalar(ColumnValue::ints(vec![2]))),
        )]));
        a.append_column(b);
        a.debug_assert_union_invariants();
        assert_eq!(a.len(), 2);
        assert_eq!(
            a.index_at(1),
            Value::Union {
                tag: b_tag,
                inner: Box::new(Value::int(2))
            }
        );
    }

    /// `slot_of` is the row→payload correspondence the arm exists to store: a row
    /// the arm carries resolves to the slot holding *that row's* payload, and a row
    /// it does not carry resolves to nothing.
    ///
    /// This is what makes element access a binary search rather than a scan, so it
    /// is worth pinning rather than reading through `index_at` alone.
    #[test]
    fn union_arm_slot_of_maps_rows_to_payload_slots() {
        // rows: tag0→1, tag1→10, tag0→2, tag1→20
        let cv = make_union_cv(&[(0, 1), (1, 10), (0, 2), (1, 20)], 2);
        let Tile::Union(arms) = &cv else {
            panic!("expected Union");
        };
        let a0 = arms.get(&FieldKey::Index(0)).expect("arm 0");
        assert_eq!(a0.rows(), [0, 2]);
        // Row 2 is arm 0's *second* payload, not its second row of the whole column.
        assert_eq!(a0.slot_of(2), Some(1));
        assert_eq!(a0.values().index_at(1), Value::int(2));
        // Rows belonging to the other arm are absent here, not misresolved.
        assert_eq!(a0.slot_of(1), None);
        assert_eq!(a0.slot_of(3), None);
        // And no arm carries a row past the partition.
        assert!(arms.values().all(|a| a.slot_of(4).is_none()));
    }

    /// An empty arm keeps its payload *shape*, which is what lets a later append be
    /// a like-for-like column concatenation rather than a mismatched-variant panic.
    #[test]
    fn union_arm_empty_like_keeps_payload_shape() {
        let arm = UnionArm::new(vec![0], Tile::Scalar(ColumnValue::ints(vec![7])));
        let empty = arm.empty_like();
        assert!(empty.is_empty());
        assert_eq!(*empty.values(), Tile::Scalar(ColumnValue::ints(Vec::new())));
        // The shape matching is the point: appending into it must not panic.
        let mut acc = empty.values().clone();
        acc.append_column(Tile::Scalar(ColumnValue::ints(vec![7])));
        assert_eq!(acc, Tile::Scalar(ColumnValue::ints(vec![7])));
    }

    #[test]
    fn integer_map_transform_hashes_keys_by_value_across_representations() {
        let big = Int::from(1_u64 << 63);
        let mut small_keys = Tile::from_ints(vec![7, 7]);
        let mixed_keys = Tile::Scalar(ColumnValue::from_int_values(vec![
            big.clone(),
            Int::from(7),
        ]));
        assert_eq!(
            small_keys.transform_by_map(mixed_keys, Tile::from_ints(vec![100, 20])),
            Tile::from_ints(vec![20, 20]),
        );
        assert!(small_keys.is_empty());

        let mut exact_keys = Tile::Scalar(ColumnValue::from_int_values(vec![Int::from(7), big]));
        exact_keys.retain(&[true, false]);
        assert_eq!(
            exact_keys.transform_by_map(Tile::from_ints(vec![7]), Tile::from_ints(vec![20])),
            Tile::from_ints(vec![20]),
        );
    }

    /// Equal integer columns can use different storage.
    #[test]
    fn an_int_column_equals_its_exact_form() {
        let small = Tile::from_ints(vec![1, -2, i64::MAX]);
        let mut big = small.clone();
        big.extend_ints([Int::from(1_u64 << 63)]);
        big.retain(&[true, true, true, false]);
        assert!(matches!(&big, Tile::Scalar(ColumnValue::Ints(v)) if v.as_small().is_none()));
        assert_eq!(small, big);
        assert_eq!(big, small);
        assert_ne!(small, Tile::from_ints(vec![1, -2, i64::MIN]));
        let mut longer = big.clone();
        longer.extend_ints([Int::ZERO]);
        assert_ne!(small, longer);
    }

    /// `extend_ints` keeps machine integers while they fit, and converts the column to exact storage
    /// at the first that does not; appending an exact integer column converts the column appended
    /// to.
    #[test]
    fn int_columns_turn_exact_at_the_first_integer_outside_i64() {
        let past_max = Int::from(1_u64 << 63);
        let mut column = Tile::from_ints(vec![]);
        column.extend_ints([Int::small(4), Int::small(5)]);
        assert!(
            matches!(&column, Tile::Scalar(ColumnValue::Ints(v)) if v.as_small() == Some(&[4, 5]))
        );
        column.extend_ints([past_max.clone(), Int::small(6)]);
        let want = vec![
            Int::small(4),
            Int::small(5),
            past_max.clone(),
            Int::small(6),
        ];
        assert!(
            matches!(&column, Tile::Scalar(ColumnValue::Ints(v)) if v.as_small().is_none() && v.iter().eq(want))
        );
        let mut appended = Tile::from_ints(vec![1]);
        appended.append_column(Tile::Scalar(ColumnValue::from_int_values(vec![
            past_max.clone(),
        ])));
        assert!(
            matches!(&appended, Tile::Scalar(ColumnValue::Ints(v)) if v.as_small().is_none() && v.iter().eq([Int::ONE, past_max.clone()])),
            "{appended:?}"
        );
        assert_eq!(appended.index_at(1), Value::Int(past_max));
        assert_eq!(
            Tile::Scalar(ColumnValue::from_int_values(vec![Int::small(3)])),
            Tile::from_ints(vec![3])
        );
    }
}
