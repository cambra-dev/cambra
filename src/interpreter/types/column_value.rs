//! Columnar storage for vectorized execution: [`ColumnValue`] and the
//! [`FuncBinding`] pairs that make up function-valued columns.

use std::collections::HashMap;
use std::iter;
use std::mem::take;
use std::ops::Range;
use std::sync::PoisonError;

use smol_str::SmolStr;

use super::{BaseType, Extent, RowIndex, Value, row_index, uint_of_row};
use crate::ccl::{FieldKey, TagMap};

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
/// `Union` variants in `ColumnValue::retain` use a stable `select_indices`
/// filter (their order has to match the stably-filtered `tags`), so the
/// codomain — retained via this function — must also stay in source order
/// to keep domain/codomain entries aligned position-by-position.
fn retain_vec<T>(v: &mut Vec<T>, mask: &[bool]) {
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
    Ints(Vec<i64>),
    UInts(Vec<u64>),
    Strings(Vec<SmolStr>),
    Bools(Vec<bool>),
    Variants(Vec<Value>),
    FunctionBindings {
        inputs: Box<ColumnValue>,
        outputs: Box<ColumnValue>,
    },
    RecordTile(super::CompleteRecordTile),
    /// A tagged union column: a partition of the row space into tag-keyed arms.
    ///
    /// Each [`UnionArm`] records *which* rows carry its tag and their payloads, so
    /// the column is **self-describing**: nothing about it is relative to a static
    /// type. That is what makes variant width subtyping free here — a producer of
    /// fewer tags simply has fewer arms, and a consumer projecting a tag this
    /// column does not carry gets an absent arm, which is correct because that tag
    /// cannot occur. See [`TagMap`] for why keying on the tag rather than a
    /// position is load-bearing.
    ///
    /// Invariants (checked by [`ColumnValue::debug_assert_union_invariants`]):
    /// the arms' `rows` sets are disjoint and together cover `0..len`; each arm's
    /// `rows` is ascending and parallel to its `values`.
    Union(TagMap<UnionArm>),
}

/// One arm of a [`ColumnValue::Union`]: the rows carrying a tag, and their payloads.
///
/// Storing `rows` explicitly is what distinguishes this from a bare per-tag column
/// vector. A union column is a *partition of the row space*, and the row→payload
/// correspondence is the whole content of that partition; leaving it implicit
/// forces every consumer that needs a payload slot to rebuild it by scanning
/// (which made element access linear, and so iteration quadratic).
///
/// An arm is also exactly what `variant_project` yields: a tag-restricted
/// sub-collection that keeps its domain keys, which the fan-out relies on so the
/// outer element and the projected payload co-iterate by key under `zip`.
///
/// The fields are private: "ascending, and parallel to `values`" is what makes a
/// row's position in `rows` *be* its payload slot, and every read below depends on
/// it. Exposing the two vectors would make that a convention each caller has to
/// honour; going through the constructors and [`slot_of`](Self::slot_of) makes it a
/// property of the type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnionArm {
    /// Ascending row positions this arm occupies; parallel to `values`.
    rows: Vec<usize>,
    /// This arm's payloads, dense, in `rows` order.
    values: ColumnValue,
}

impl UnionArm {
    /// An arm occupying `rows` with `values` as their payloads.
    pub fn new(rows: Vec<usize>, values: ColumnValue) -> Self {
        debug_assert_eq!(
            rows.len(),
            values.len(),
            "UnionArm: rows must be parallel to values"
        );
        debug_assert!(
            rows.windows(2).all(|w| w[0] < w[1]),
            "UnionArm: rows must be strictly ascending"
        );
        UnionArm { rows, values }
    }

    /// An arm carrying no rows, shaped for `extent`.
    ///
    /// Empty and absent arms are interchangeable, so this exists only to keep a
    /// column built from an extent total over that extent's tags.
    pub fn empty_for(extent: &Extent) -> Self {
        UnionArm {
            rows: Vec::new(),
            values: ColumnValue::from_values(Vec::new(), extent),
        }
    }

    /// An empty arm carrying the same payload *shape* as this one.
    ///
    /// The shape has to be preserved even when the rows are not, because a later
    /// payload `append` is a like-for-like column concatenation.
    pub fn empty_like(&self) -> Self {
        UnionArm {
            rows: Vec::new(),
            values: self.values.empty_like(),
        }
    }

    /// The rows this arm carries, ascending.
    pub fn rows(&self) -> &[usize] {
        &self.rows
    }

    /// This arm's payload column, dense in `rows` order.
    pub fn values(&self) -> &ColumnValue {
        &self.values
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
    /// The shared tail of every arm rebuild (`ColumnValue::select_indices`,
    /// `ColumnValue::retain`): `rows[i]`'s payload is `slots[i]`, so the row filter
    /// and the payload gather are one step, and the parallel-ascending invariant is
    /// re-established here rather than at each call site.
    fn gather(&self, rows: Vec<usize>, slots: Vec<usize>) -> Self {
        let values = self
            .values
            .select_indices(slots.iter().copied(), slots.len());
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
        self.values.append(other.values);
        assert_eq!(
            self.values.len(),
            want,
            "UnionArm::extend_shifted: one payload per row"
        );
    }

    /// Append the rows `rows`, each past every row this arm carries, with the payloads that
    /// `extend` appends to this arm's payload column, one per row. The caller keeps the enclosing
    /// union a partition: no other arm of it carries a row in `rows`.
    pub fn extend_rows(&mut self, rows: Range<usize>, extend: impl FnOnce(&mut ColumnValue)) {
        assert!(
            self.rows.last().is_none_or(|&last| rows.start > last),
            "UnionArm::extend_rows: appended rows must stay ascending"
        );
        let want = self.values.len() + rows.len();
        self.rows.extend(rows);
        extend(&mut self.values);
        assert_eq!(
            self.values.len(),
            want,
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

/// Narrow one materialized row without copying its retained field values.
fn retain_value_fields(value: &mut Value, extent: &Extent) {
    match (value, extent) {
        (Value::Record(row), Extent::Record(fields)) => {
            row.retain(|name, value| match fields.get(name) {
                Some(field) => {
                    retain_value_fields(value, field);
                    true
                }
                None => false,
            });
        }
        (Value::Union { tag, inner }, Extent::Union(arms)) => {
            retain_value_fields(inner, arms.get(tag).expect("the row's tag is declared"));
        }
        (value, Extent::Restricted { base, .. }) => retain_value_fields(value, base),
        _ => {}
    }
}

fn union_row(arms: &TagMap<UnionArm>, row: usize) -> (&FieldKey, &ColumnValue, usize) {
    arms.iter()
        .find_map(|(tag, arm)| arm.slot_of(row).map(|slot| (tag, arm.values(), slot)))
        .unwrap_or_else(|| panic!("union column has no arm carrying row {row}"))
}

impl ColumnValue {
    /// A complete record used as a single column (for example a collection key).
    pub fn record(fields: HashMap<SmolStr, ColumnValue>) -> Self {
        Self::RecordTile(super::CompleteRecordTile::from_columns(fields))
    }

    /// Drop surplus record fields at a typed boundary, including inside union payloads.
    /// The rows and their order stay the same.
    pub(crate) fn retain_declared_fields(&mut self, extent: &Extent) {
        self.project_fields(extent, false);
    }

    /// A scalar tile can retain its row-oriented records. A join, by contrast,
    /// needs one column representation to append arms from different producers.
    pub(crate) fn retain_scalar_tile_fields(&mut self, extent: &Extent) {
        self.project_fields(extent, true);
    }

    fn project_fields(&mut self, extent: &Extent, keep_record_rows: bool) {
        match (&mut *self, extent) {
            (ColumnValue::RecordTile(values), Extent::Record(fields)) => {
                values.retain(|name, value| {
                    if let Some(field) = fields.get(name) {
                        value.project_fields(field, keep_record_rows);
                        true
                    } else {
                        false
                    }
                });
            }
            (ColumnValue::Union(arms), Extent::Union(fields)) => {
                for (tag, arm) in arms.iter_mut() {
                    if let Some(payload) = fields.get(tag) {
                        arm.values.project_fields(payload, keep_record_rows);
                    }
                }
            }
            (ColumnValue::Variants(rows), Extent::Record(fields)) if keep_record_rows => {
                // Well-typed rows contain every declared field. If the field values are
                // leaves, a row of the declared width has nothing to project.
                let flat = fields
                    .values()
                    .all(|field| matches!(field, Extent::Base(_) | Extent::UIntRange(_)));
                for row in rows {
                    if flat && matches!(row, Value::Record(record) if record.len() == fields.len())
                    {
                        continue;
                    }
                    retain_value_fields(row, extent);
                }
            }
            (ColumnValue::Variants(values), Extent::Record(_) | Extent::Union(_)) => {
                *self = Self::from_values(take(values), extent);
            }
            (column, Extent::Restricted { base, .. }) => {
                column.project_fields(base, keep_record_rows)
            }
            _ => {}
        }
    }

    /// Construct a `FunctionBindings` variant from inputs and outputs.
    pub fn function_bindings(inputs: ColumnValue, outputs: ColumnValue) -> ColumnValue {
        Self::FunctionBindings {
            inputs: Box::new(inputs),
            outputs: Box::new(outputs),
        }
    }

    /// Compare two rows in place, including the fields of a tuple and the active payload
    /// of a tagged value. The latter can specify its own declaration order.
    pub(crate) fn compare_rows(
        &self,
        row: usize,
        other: &Self,
        other_row: usize,
    ) -> Option<std::cmp::Ordering> {
        use std::cmp::Ordering;
        match (self, other) {
            (Self::Units(_), Self::Units(_)) => Some(Ordering::Equal),
            (Self::Bools(a), Self::Bools(b)) => a[row].partial_cmp(&b[other_row]),
            (Self::Ints(a), Self::Ints(b)) => a[row].partial_cmp(&b[other_row]),
            (Self::UInts(a), Self::UInts(b)) => a[row].partial_cmp(&b[other_row]),
            (Self::Strings(a), Self::Strings(b)) => a[row].partial_cmp(&b[other_row]),
            (Self::Variants(a), Self::Variants(b)) => a[row].partial_cmp(&b[other_row]),
            (Self::RecordTile(a), Self::RecordTile(b)) => {
                if a.len() != b.len() || a.keys().any(|k| !b.contains_key(k)) {
                    return None;
                }
                for k in super::fields_in_order(a.keys()) {
                    let order = a[k].compare_rows(row, &b[k], other_row)?;
                    if order != Ordering::Equal {
                        return Some(order);
                    }
                }
                Some(Ordering::Equal)
            }
            (Self::Union(a), Self::Union(b)) => {
                let (tag, values, slot) = union_row(a, row);
                let (other_tag, other_values, other_slot) = union_row(b, other_row);
                match tag.partial_cmp(other_tag)? {
                    Ordering::Equal => match tag {
                        FieldKey::Name(label) if let Some(decl) = label.decl() => {
                            let order = crate::ccl::nominal::payload_order(decl, label.name())?;
                            Some(order.compare_column_rows(values, slot, other_values, other_slot))
                        }
                        _ => values.compare_rows(slot, other_values, other_slot),
                    },
                    order => Some(order),
                }
            }
            // Boxed and typed columns may describe the same values.
            _ => self.index_at(row).partial_cmp(&other.index_at(other_row)),
        }
    }

    /// Get a value at a specific index.
    pub fn index_at(&self, i: usize) -> Value {
        match self {
            ColumnValue::Units(_) => Value::Unit,
            ColumnValue::Bools(v) => Value::Bool(v[i]),
            ColumnValue::Ints(v) => Value::Int(v[i]),
            ColumnValue::UInts(v) => Value::UInt(v[i]),
            ColumnValue::Strings(v) => Value::String(v[i].clone()),
            ColumnValue::Variants(v) => v[i].clone(),
            ColumnValue::FunctionBindings { inputs, outputs } => {
                Value::Function(vec![FuncBinding {
                    input: inputs.index_at(i),
                    output: outputs.index_at(i),
                }])
            }
            ColumnValue::RecordTile(r) => {
                Value::Record(r.iter().map(|(k, v)| (k.clone(), v.index_at(i))).collect())
            }
            ColumnValue::Union(arms) => {
                // The arms partition the rows, so exactly one carries `i`, and its
                // `rows` position *is* the payload slot — no scan to rebuild it.
                let (tag, values, slot) = union_row(arms, i);
                Value::Union {
                    tag: tag.clone(),
                    inner: Box::new(values.index_at(slot)),
                }
            }
        }
    }

    /// Repeat a single-element `ColumnValue` to the given length.
    pub fn repeat(&self, n: usize) -> ColumnValue {
        assert_eq!(self.len(), 1, "repeat requires single-element ColumnValue");
        match self {
            ColumnValue::Units(_) => ColumnValue::Units(n),
            ColumnValue::Bools(v) => ColumnValue::Bools(vec![v[0]; n]),
            ColumnValue::Ints(v) => ColumnValue::Ints(vec![v[0]; n]),
            ColumnValue::UInts(v) => ColumnValue::UInts(vec![v[0]; n]),
            ColumnValue::Strings(v) => ColumnValue::Strings(vec![v[0].clone(); n]),
            ColumnValue::Variants(v) => ColumnValue::Variants(vec![v[0].clone(); n]),
            ColumnValue::RecordTile(r) => {
                ColumnValue::record(r.iter().map(|(k, v)| (k.clone(), v.repeat(n))).collect())
            }
            // A single-element `Union` carries its one value in `variants[tag]`
            // (the other variant columns are empty). Broadcasting it (e.g.
            // `MapResultToConst` lifting a constant `` `abort(unit) `` over a stream)
            // repeats that arm's payload `n` times and its `tag` in `tags`; the
            // empty arms stay empty, preserving the `ColumnValue::Union` invariant
            // (`variants[j].len()` equals the count of `j`s in `tags`).
            ColumnValue::Union(arms) => {
                // `len() == 1`, so exactly one arm is inhabited; it becomes every
                // row and the empty arms stay empty.
                ColumnValue::Union(arms.map(|_, arm| {
                    if arm.is_empty() {
                        arm.clone()
                    } else {
                        UnionArm::new((0..n).collect(), arm.values().repeat(n))
                    }
                }))
            }
            _ => panic!("Cannot repeat composite ColumnValue"),
        }
    }

    /// The rows in `range`, copied into a column of their own.
    pub fn slice(&self, range: Range<usize>) -> ColumnValue {
        match self {
            ColumnValue::Ints(v) => ColumnValue::Ints(v[range].to_vec()),
            ColumnValue::UInts(v) => ColumnValue::UInts(v[range].to_vec()),
            ColumnValue::Strings(v) => ColumnValue::Strings(v[range].to_vec()),
            ColumnValue::Bools(v) => ColumnValue::Bools(v[range].to_vec()),
            ColumnValue::RecordTile(r) => ColumnValue::record(
                r.iter()
                    .map(|(k, v)| (k.clone(), v.slice(range.clone())))
                    .collect(),
            ),
            ColumnValue::Units(_) => ColumnValue::Units(range.len()),
            // An arm's rows are ascending, so those in `range` are one run of its slots.
            ColumnValue::Union(arms) => ColumnValue::Union(arms.map(|_, arm| {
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
    pub fn extend_from(&mut self, other: &ColumnValue) {
        match (self, other) {
            (ColumnValue::Ints(s), ColumnValue::Ints(o)) => s.extend_from_slice(o),
            (ColumnValue::UInts(s), ColumnValue::UInts(o)) => s.extend_from_slice(o),
            (ColumnValue::Strings(s), ColumnValue::Strings(o)) => s.extend_from_slice(o),
            (ColumnValue::Bools(s), ColumnValue::Bools(o)) => s.extend_from_slice(o),
            (ColumnValue::RecordTile(s), ColumnValue::RecordTile(o)) => {
                for (k, v) in o.iter() {
                    s.get_mut(k)
                        .unwrap_or_else(|| panic!("Missing field {k} in extend_from"))
                        .extend_from(v);
                }
            }
            (s, o) => s.append(o.clone()),
        }
    }

    /// Make room for `additional` more rows, so that appending them does not reallocate.
    ///
    /// A hint: the columns that hold their rows outside one buffer (`FunctionBindings`,
    /// `Union`) keep their own growth.
    pub fn reserve(&mut self, additional: usize) {
        match self {
            ColumnValue::Ints(v) => v.reserve_exact(additional),
            ColumnValue::UInts(v) => v.reserve_exact(additional),
            ColumnValue::Strings(v) => v.reserve_exact(additional),
            ColumnValue::Variants(v) => v.reserve_exact(additional),
            ColumnValue::Bools(v) => v.reserve_exact(additional),
            ColumnValue::RecordTile(r) => r.values_mut().for_each(|v| v.reserve(additional)),
            ColumnValue::Units(_)
            | ColumnValue::FunctionBindings { .. }
            | ColumnValue::Union(_) => {}
        }
    }

    /// Convert a Vec<Value> into typed ColumnValue.
    pub fn from_values(values: Vec<Value>, extent: &Extent) -> ColumnValue {
        match extent {
            Extent::Base(BaseType::Unit) => ColumnValue::Units(values.len()),
            Extent::Base(BaseType::Bool) => {
                ColumnValue::Bools(values.iter().map(Value::as_bool).collect())
            }
            Extent::Base(BaseType::Int) => {
                ColumnValue::Ints(values.iter().map(Value::as_int).collect())
            }
            Extent::Base(BaseType::UInt) | Extent::UIntRange(..) => {
                ColumnValue::UInts(values.iter().map(Value::as_uint).collect())
            }
            Extent::Base(BaseType::String) => {
                ColumnValue::Strings(values.iter().map(|v| v.as_string().clone()).collect())
            }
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
                            ColumnValue::from_values(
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
                ColumnValue::record(fields)
            }
            Extent::DataSourceDomain(d) => ColumnValue::from_values(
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
                let cv =
                    ColumnValue::Union(sub_extents.map(|tag, ext| match per_tag.remove(tag) {
                        Some((rows, payloads)) => {
                            UnionArm::new(rows, ColumnValue::from_values(payloads, ext))
                        }
                        None => UnionArm::empty_for(ext),
                    }));
                cv.debug_assert_union_invariants();
                cv
            }
            _ => ColumnValue::Variants(values),
        }
    }

    /// Select elements at the given indices.
    pub fn select_indices(
        &self,
        indices: impl Iterator<Item = usize>,
        indices_len: usize,
    ) -> ColumnValue {
        match self {
            ColumnValue::Units(_) => ColumnValue::Units(indices_len),
            ColumnValue::Bools(v) => ColumnValue::Bools(indices.map(|i| v[i]).collect()),
            ColumnValue::Ints(v) => ColumnValue::Ints(indices.map(|i| v[i]).collect()),
            ColumnValue::UInts(v) => ColumnValue::UInts(indices.map(|i| v[i]).collect()),
            ColumnValue::Strings(v) => {
                ColumnValue::Strings(indices.map(|i| v[i].clone()).collect())
            }
            ColumnValue::Variants(v) => {
                ColumnValue::Variants(indices.map(|i| v[i].clone()).collect())
            }
            ColumnValue::FunctionBindings { inputs, outputs } => {
                let i: Vec<_> = indices.collect();
                ColumnValue::function_bindings(
                    inputs.select_indices(i.iter().cloned(), i.len()),
                    outputs.select_indices(i.iter().cloned(), i.len()),
                )
            }
            ColumnValue::RecordTile(r) => {
                let i: Vec<_> = indices.collect();
                ColumnValue::record(
                    r.iter()
                        .map(|(k, v)| (k.clone(), v.select_indices(i.iter().cloned(), indices_len)))
                        .collect(),
                )
            }
            ColumnValue::Union(arms) => {
                // `sel[j]` is the original row landing at new row `j`. For each arm,
                // keep the selected rows that belong to it; the arm's own `rows`
                // position gives the payload slot directly, so there is no
                // row→slot correspondence to reconstruct.
                let sel: Vec<usize> = indices.collect();
                let out = ColumnValue::Union(arms.map(|_, arm| {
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
        }
    }

    /// Return the number of elements in this column.
    pub fn len(&self) -> usize {
        match &self {
            ColumnValue::Units(len) => *len,
            ColumnValue::Bools(v) => v.len(),
            ColumnValue::Ints(v) => v.len(),
            ColumnValue::UInts(v) => v.len(),
            ColumnValue::Strings(v) => v.len(),
            ColumnValue::Variants(v) => v.len(),
            ColumnValue::RecordTile(m) => {
                let result = m.values().next().expect("Empty Record").len();
                debug_assert!(
                    m.values().all(|cv| cv.len() == result),
                    "Inconsistent column lengths in Record",
                );
                result
            }
            ColumnValue::FunctionBindings { inputs, .. } => inputs.len(),
            // The arms partition the rows, so the row count is their total.
            ColumnValue::Union(arms) => arms.values().map(UnionArm::len).sum(),
        }
    }

    /// Return `true` if this column contains no elements.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Return `true` if this column's element type is consistent with `extent`.
    ///
    /// This is a structural check — it verifies that the `ColumnValue` variant
    /// matches what `from_values(..., extent)` would have produced for the same
    /// data. `DataSourceDomain` extents are resolved to their element extent
    /// before comparison.
    pub fn is_compatible_with_extent(&self, extent: &Extent) -> bool {
        let extent = match extent {
            Extent::DataSourceDomain(source) => source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .element_extent(),
            Extent::Restricted { base, .. } => *base.clone(),
            other => other.clone(),
        };
        match (self, extent) {
            (ColumnValue::Units(_), Extent::Base(BaseType::Unit)) => true,
            (ColumnValue::Bools(_), Extent::Base(BaseType::Bool)) => true,
            (ColumnValue::Ints(_), Extent::Base(BaseType::Int)) => true,
            (ColumnValue::UInts(_), Extent::Base(BaseType::UInt)) => true,
            (ColumnValue::UInts(_), Extent::UIntRange(..)) => true,
            (ColumnValue::Strings(_), Extent::Base(BaseType::String)) => true,
            (ColumnValue::RecordTile(fields), Extent::Record(ext_fields)) => {
                fields.len() == ext_fields.len()
                    && fields.iter().all(|(k, cv)| {
                        ext_fields
                            .get(k)
                            .is_some_and(|e| cv.is_compatible_with_extent(e))
                    })
            }
            (ColumnValue::FunctionBindings { .. }, Extent::Function { .. }) => true,
            // Width subtyping: the column's tags must be a *subset* of the
            // extent's, not equal to them. A producer of fewer tags is a subtype,
            // so a column legitimately carries fewer arms than its extent declares.
            (ColumnValue::Union(arms), Extent::Union(ext_arms)) => arms.iter().all(|(k, arm)| {
                ext_arms
                    .get(k)
                    .is_some_and(|e| arm.values().is_compatible_with_extent(e))
            }),
            // Variants is the fallback used for Union, unknown, etc.
            (ColumnValue::Variants(_), _) => true,
            _ => false,
        }
    }

    /// Return `true` if this column is a single scalar value that can broadcast.
    /// Note: it's a bit unsafe that we are just using length for this, as it
    /// could mask bugs where a vector column of length 1 could be treated as a
    /// scalar.
    /// TODO: consider adding an explicit Scalar variant to ColumnValue to avoid this ambiguity.
    pub fn is_scalar(&self) -> bool {
        self.len() == 1
    }

    /// Get the single value if this column contains exactly one element.
    pub fn as_single(&self) -> Option<Value> {
        if self.len() == 1 {
            match self {
                ColumnValue::Units(len) => {
                    if *len == 1 {
                        Some(Value::Unit)
                    } else {
                        None
                    }
                }
                ColumnValue::Bools(v) => Some(Value::Bool(v[0])),
                ColumnValue::Ints(v) => Some(Value::Int(v[0])),
                ColumnValue::UInts(v) => Some(Value::UInt(v[0])),
                ColumnValue::Strings(v) => Some(Value::String(v[0].clone())),
                ColumnValue::Variants(v) => Some(v[0].clone()),
                ColumnValue::FunctionBindings { inputs, outputs } => {
                    Some(Value::Function(vec![FuncBinding {
                        input: inputs.as_single().expect("Not single").clone(),
                        output: outputs.as_single().expect("Not single").clone(),
                    }]))
                }
                ColumnValue::RecordTile(r) => Some(Value::Record(
                    r.iter()
                        .map(|e| (e.0.clone(), e.1.as_single().expect("Not single").clone()))
                        .collect(),
                )),
                ColumnValue::Union(arms) => {
                    // `len() == 1`, so exactly one arm is inhabited.
                    let (tag, arm) = arms.iter().find(|(_, arm)| !arm.is_empty())?;
                    Some(Value::Union {
                        tag: tag.clone(),
                        inner: Box::new(arm.values().as_single()?),
                    })
                }
            }
        } else {
            None
        }
    }

    /// Create a `ColumnValue` from a single `Value`, wrapping it in a 1-element column.
    pub fn single(value: Value) -> Self {
        match value {
            // `Unit` has a dedicated dense column (`Units(n)`), which is the
            // canonical representation `from_values`/`empty_tile` produce for a
            // `Unit` extent. Falling through to the `Variants` catch-all would
            // make a singleton `Unit` column collide (`append`/`merge`
            // "mismatched variants") with an extent-canonical `Units` column —
            // e.g. a `` `abort(unit) `` (`Unit` payload) variant value fanned through a
            // `Memo`. Keep the representation canonical here.
            Value::Unit => ColumnValue::Units(1),
            Value::Bool(b) => ColumnValue::Bools(vec![b; 1]),
            Value::Int(i) => ColumnValue::Ints(vec![i]),
            Value::UInt(i) => ColumnValue::UInts(vec![i]),
            Value::String(s) => ColumnValue::Strings(vec![s]),
            Value::Record(fields) => ColumnValue::record(
                fields
                    .into_iter()
                    .map(|(k, v)| (k, ColumnValue::single(v)))
                    .collect(),
            ),
            _ => ColumnValue::Variants(vec![value]),
        }
    }

    /// Drain this column into an owned iterator of [`Value`]s, one per row.
    ///
    /// After the call, `self` is left in a valid but empty state.
    /// Note: this is quite expensive and should be used as a last resort.
    pub fn drain_to_value_iter(&mut self) -> Box<dyn Iterator<Item = Value>> {
        match self {
            ColumnValue::Units(n) => {
                let count = *n;
                *n = 0;
                Box::new(iter::repeat_n(Value::Unit, count))
            }
            ColumnValue::Bools(v) => {
                // `mem::take` moves the elements out so the iterator can be 'static.
                Box::new(take(v).into_iter().map(Value::Bool))
            }
            ColumnValue::Ints(v) => Box::new(take(v).into_iter().map(Value::Int)),
            ColumnValue::UInts(v) => Box::new(take(v).into_iter().map(Value::UInt)),
            ColumnValue::Strings(v) => Box::new(take(v).into_iter().map(Value::String)),
            ColumnValue::Variants(v) => Box::new(take(v).into_iter()),
            ColumnValue::FunctionBindings { inputs, outputs } => Box::new(
                inputs
                    .drain_to_value_iter()
                    .zip(outputs.drain_to_value_iter())
                    .map(|(input, output)| Value::Function(vec![FuncBinding { input, output }])),
            ),
            ColumnValue::RecordTile(m) => {
                let m = take(m);
                let n = m.values().next().map(|v| v.len()).unwrap_or(0);
                Box::new((0..n).map(move |i| {
                    Value::Record(m.iter().map(|(k, v)| (k.clone(), v.index_at(i))).collect())
                }))
            }
            ColumnValue::Union(arms) => {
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
        }
    }

    /// Create a `ColumnValue` from a `Vec<i64>`.
    pub fn from_ints(values: Vec<i64>) -> Self {
        ColumnValue::Ints(values)
    }

    /// Create a `ColumnValue` from a `Vec<u64>`.
    pub fn from_uints(values: Vec<u64>) -> Self {
        ColumnValue::UInts(values)
    }

    /// Create a `UInts` column carrying the numbers of `rows` (see [`Value::uint_from_row`]).
    pub fn uints_from_rows(rows: impl IntoIterator<Item = RowIndex>) -> Self {
        ColumnValue::UInts(rows.into_iter().map(uint_of_row).collect())
    }

    /// Compute the cartesian product of a map of named column values.
    ///
    /// Returns a [`ColumnValue::Records`] where each field is expanded so that the fields
    /// together enumerate every combination of rows across all input columns. The total
    /// row count is the product of all input column lengths.
    ///
    /// # Example
    /// Given `{"a": [1, 2], "b": [3, 4]}`, returns
    /// `Records {"a": [1, 1, 2, 2], "b": [3, 4, 3, 4]}`.
    pub fn cartesian_product(data: HashMap<SmolStr, ColumnValue>) -> ColumnValue {
        if data.is_empty() {
            return ColumnValue::record(HashMap::new());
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
        ColumnValue::record(expanded)
    }

    /// Construct a `ColumnValue` containing the given string values.
    pub fn strings(values: &[&str]) -> ColumnValue {
        ColumnValue::Strings(values.iter().map(|s| (*s).into()).collect())
    }

    /// Build an **anonymous positional** union column from a row-order tag list
    /// plus the per-arm payload columns: arm `j` is keyed [`FieldKey::Index`]`(j)`.
    ///
    /// The shape `a ++ b` and the union-of-restricts fan-out produce, where a tag
    /// *is* its position. Takes the row-order tag list and derives each arm's
    /// `rows` from it, so callers describing a union row-by-row do not have to
    /// compute the partition themselves.
    pub fn positional_union(tags: &[usize], variants: Vec<ColumnValue>) -> ColumnValue {
        let keys = (0..variants.len()).map(FieldKey::Index).collect();
        ColumnValue::tagged_union(keys, tags, variants)
    }

    /// [`Self::positional_union`] with arm `j` keyed `keys[j]`: the shape a feed's channel
    /// produces, each arm keyed by its site's tag.
    pub fn tagged_union(
        keys: Vec<FieldKey>,
        tags: &[usize],
        variants: Vec<ColumnValue>,
    ) -> ColumnValue {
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
        let cv = ColumnValue::Union(TagMap::from_arms(arms));
        cv.debug_assert_union_invariants();
        cv
    }

    /// An empty column of the same shape as `self`.
    ///
    /// Needed where a column has to be created to match another's representation
    /// without an [`Extent`] in hand — appending a tag the receiver lacks.
    pub fn empty_like(&self) -> ColumnValue {
        match self {
            ColumnValue::Units(_) => ColumnValue::Units(0),
            ColumnValue::Ints(_) => ColumnValue::Ints(Vec::new()),
            ColumnValue::UInts(_) => ColumnValue::UInts(Vec::new()),
            ColumnValue::Strings(_) => ColumnValue::Strings(Vec::new()),
            ColumnValue::Bools(_) => ColumnValue::Bools(Vec::new()),
            ColumnValue::Variants(_) => ColumnValue::Variants(Vec::new()),
            ColumnValue::FunctionBindings { inputs, outputs } => {
                ColumnValue::function_bindings(inputs.empty_like(), outputs.empty_like())
            }
            ColumnValue::RecordTile(r) => {
                ColumnValue::record(r.iter().map(|(k, v)| (k.clone(), v.empty_like())).collect())
            }
            ColumnValue::Union(arms) => ColumnValue::Union(arms.map(|_, arm| arm.empty_like())),
        }
    }

    /// Remove every row, keeping the buffers of the columns that hold their rows in one.
    pub fn clear(&mut self) {
        match self {
            ColumnValue::Units(n) => *n = 0,
            ColumnValue::Ints(v) => v.clear(),
            ColumnValue::UInts(v) => v.clear(),
            ColumnValue::Strings(v) => v.clear(),
            ColumnValue::Bools(v) => v.clear(),
            ColumnValue::Variants(v) => v.clear(),
            ColumnValue::RecordTile(r) => r.values_mut().for_each(ColumnValue::clear),
            ColumnValue::FunctionBindings { .. } | ColumnValue::Union(_) => {
                *self = self.empty_like();
            }
        }
    }

    /// Assert the [`ColumnValue::Union`] partition invariants in debug builds.
    ///
    /// The arms' `rows` must be disjoint and together cover `0..len` exactly.
    /// Rebuilds such as `select_indices` and `retain`, and completed scalar
    /// program results, check the exact partition. `append` shifts an existing
    /// partition past the destination and checks only row count at column level.
    pub fn debug_assert_union_invariants(&self) {
        #[cfg(debug_assertions)]
        if let ColumnValue::Union(arms) = self {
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
            ColumnValue::Union(arms) => {
                self.debug_assert_union_invariants();
                for arm in arms.values() {
                    arm.values().debug_assert_nested_union_invariants();
                }
            }
            ColumnValue::RecordTile(fields) => {
                for column in fields.values() {
                    column.debug_assert_nested_union_invariants();
                }
            }
            _ => {}
        }
    }

    /// Insert a run at an enclosing row's end, keeping the following rows in order.
    pub(crate) fn insert_column(&mut self, at: usize, incoming: ColumnValue) {
        let len = self.len();
        if at == len {
            self.append(incoming);
            return;
        }
        let added = incoming.len();
        self.append(incoming);
        // The common primitive columns can move the affected suffix in place. Composite
        // columns use their existing gather to keep tags and child columns aligned.
        match self {
            Self::Units(_) => {}
            Self::Bools(v) => v[at..].rotate_right(added),
            Self::Ints(v) => v[at..].rotate_right(added),
            Self::UInts(v) => v[at..].rotate_right(added),
            Self::Strings(v) => v[at..].rotate_right(added),
            Self::Variants(v) => v[at..].rotate_right(added),
            _ => {
                *self =
                    self.select_indices((0..at).chain(len..len + added).chain(at..len), len + added)
            }
        }
    }

    pub fn append(&mut self, other: ColumnValue) {
        match (self, other) {
            (ColumnValue::Units(s), ColumnValue::Units(o)) => *s += o,
            (ColumnValue::Ints(s), ColumnValue::Ints(mut o)) => s.append(&mut o),
            (ColumnValue::UInts(s), ColumnValue::UInts(mut o)) => s.append(&mut o),
            (ColumnValue::Bools(s), ColumnValue::Bools(mut o)) => s.append(&mut o),
            (ColumnValue::Strings(s), ColumnValue::Strings(mut o)) => s.append(&mut o),
            (ColumnValue::Variants(s), ColumnValue::Variants(mut o)) => s.append(&mut o),
            (
                ColumnValue::FunctionBindings {
                    inputs: si,
                    outputs: so,
                },
                ColumnValue::FunctionBindings {
                    inputs: oi,
                    outputs: oo,
                },
            ) => {
                si.append(*oi);
                so.append(*oo);
            }
            (ColumnValue::RecordTile(s), ColumnValue::RecordTile(o)) => {
                for (k, v) in o.into_fields() {
                    s.get_mut(&k)
                        .unwrap_or_else(|| panic!("Missing field {k} in append"))
                        .append(v);
                }
            }
            (ColumnValue::Union(sa), ColumnValue::Union(oa)) => {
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
            (s, o) => panic!("Mismatched ColumnValue variants in append: {s:?} and {o:?}"),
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
            ColumnValue::Units(_) => {
                *self = ColumnValue::Units(mask.iter().filter(|&&keep| keep).count());
            }
            ColumnValue::Ints(v) => retain_vec(v, mask),
            ColumnValue::UInts(v) => retain_vec(v, mask),
            ColumnValue::Strings(v) => retain_vec(v, mask),
            ColumnValue::Variants(v) => retain_vec(v, mask),
            ColumnValue::Bools(v) => retain_vec(v, mask),
            ColumnValue::FunctionBindings { inputs, outputs } => {
                inputs.retain(mask);
                outputs.retain(mask);
            }
            ColumnValue::RecordTile(r) => {
                for v in r.values_mut() {
                    v.retain(mask);
                }
            }
            ColumnValue::Union(arms) => {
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
        }
    }

    /// Map each element of `self` through a lookup table defined by parallel
    /// `(map_keys, map_values)` columns.
    ///
    /// Builds a `HashMap<key_type, position>` from `map_keys`, then uses
    /// [`ColumnValue::select_indices`] to extract the corresponding `map_values`
    /// entries.  Dispatching the value-type through `select_indices` means only
    /// the key type needs an explicit match arm here.
    ///
    /// Drains `self` as a side effect (the column is left empty after the call).
    pub fn transform_by_map(
        &mut self,
        map_keys: ColumnValue,
        map_values: ColumnValue,
    ) -> ColumnValue {
        let indices: Vec<usize> = match (self, map_keys) {
            (ColumnValue::UInts(v), ColumnValue::UInts(mk)) => {
                let pos: HashMap<u64, usize> =
                    mk.into_iter().enumerate().map(|(i, k)| (k, i)).collect();
                take(v).into_iter().map(|k| pos[&k]).collect()
            }
            (ColumnValue::Ints(v), ColumnValue::Ints(mk)) => {
                let pos: HashMap<i64, usize> =
                    mk.into_iter().enumerate().map(|(i, k)| (k, i)).collect();
                take(v).into_iter().map(|k| pos[&k]).collect()
            }
            (ColumnValue::Strings(v), ColumnValue::Strings(mk)) => {
                let pos: HashMap<SmolStr, usize> =
                    mk.into_iter().enumerate().map(|(i, k)| (k, i)).collect();
                take(v).into_iter().map(|k| pos[&k]).collect()
            }
            (ColumnValue::Bools(v), ColumnValue::Bools(mk)) => {
                let pos: HashMap<bool, usize> =
                    mk.into_iter().enumerate().map(|(i, k)| (k, i)).collect();
                take(v).into_iter().map(|k| pos[&k]).collect()
            }
            (ColumnValue::Variants(v), ColumnValue::Variants(mk)) => {
                let pos: HashMap<Value, usize> =
                    mk.into_iter().enumerate().map(|(i, k)| (k, i)).collect();
                take(v).into_iter().map(|k| pos[&k]).collect()
            }
            // A tuple key, such as a join's pair, is a record row, and a key of a `++`
            // collection is an arm's tag with that arm's index; each is matched as one value.
            (keys @ ColumnValue::RecordTile(_), mk @ ColumnValue::RecordTile(_))
            | (keys @ ColumnValue::Union(_), mk @ ColumnValue::Union(_)) => {
                let pos: HashMap<Value, usize> =
                    (0..mk.len()).map(|i| (mk.index_at(i), i)).collect();
                let indices = (0..keys.len()).map(|i| pos[&keys.index_at(i)]).collect();
                *keys = match keys {
                    ColumnValue::RecordTile(_) => ColumnValue::record(HashMap::new()),
                    _ => ColumnValue::Union(Default::default()),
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
    /// Delegates entirely to [`ColumnValue::select_indices`], so `map` may be
    /// any `ColumnValue` variant.  Drains `self` as a side effect.
    pub fn transform_by_list(&mut self, map: ColumnValue) -> ColumnValue {
        let ColumnValue::UInts(v) = self else {
            panic!("transform_by_list: input must be UInts, got {self:?}")
        };
        let indices = take(v);
        let n = indices.len();
        map.select_indices(indices.into_iter().map(row_index), n)
    }

    /// Returns the booleans if this ColumnValue is a `Bools` column.
    pub fn as_bools(&self) -> Option<&[bool]> {
        if let ColumnValue::Bools(b) = self {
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

    /// A slice of a union column keeps each arm's rows in the range, renumbered from its start,
    /// with their payloads, and an arm with no row in it is empty: rows `2..5` of six rows that
    /// alternate between `a` (`Int` payloads) and `b` (`Unit`), and of a column whose `c` arm holds
    /// only row 0.
    #[test]
    fn a_union_slice_keeps_each_arms_rows_in_range() {
        let tag = |t: &str| FieldKey::Name(t.into());
        let column = ColumnValue::Union(TagMap::from_arms(vec![
            (
                tag("a"),
                UnionArm::new(vec![0, 2, 4], ColumnValue::Ints(vec![10, 12, 14])),
            ),
            (
                tag("b"),
                UnionArm::new(vec![1, 3, 5], ColumnValue::Units(3)),
            ),
            (
                tag("c"),
                UnionArm::new(Vec::new(), ColumnValue::Ints(Vec::new())),
            ),
        ]));
        let ColumnValue::Union(arms) = column.slice(2..5) else {
            panic!("a slice of a union column is a union column")
        };
        let a = arms.get(&tag("a")).expect("the a arm");
        assert_eq!(a.rows(), [0, 2]);
        assert_eq!(a.values(), &ColumnValue::Ints(vec![12, 14]));
        let b = arms.get(&tag("b")).expect("the b arm");
        assert_eq!(b.rows(), [1]);
        assert_eq!(b.values(), &ColumnValue::Units(1));
        assert!(arms.get(&tag("c")).expect("the c arm").is_empty());
        let edge = ColumnValue::Union(TagMap::from_arms(vec![(
            tag("c"),
            UnionArm::new(vec![0], ColumnValue::Ints(vec![7])),
        )]));
        let ColumnValue::Union(arms) = edge.slice(1..1) else {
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
        assert_eq!(ColumnValue::single(Value::Unit), ColumnValue::Units(1));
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
        let one = ColumnValue::Union(TagMap::from_arms(vec![
            (
                commit.clone(),
                UnionArm::new(vec![], ColumnValue::Ints(vec![])),
            ),
            (abort.clone(), UnionArm::new(vec![0], ColumnValue::Units(1))),
        ]));
        assert_eq!(one.len(), 1);

        let broadcast = one.repeat(3);
        broadcast.debug_assert_union_invariants();
        assert_eq!(broadcast.len(), 3);

        let ColumnValue::Union(arms) = &broadcast else {
            panic!("expected a Union column, got {broadcast:?}");
        };
        let abort_arm = arms.get(&abort).expect("the abort arm is present");
        assert_eq!(abort_arm.rows(), &[0, 1, 2]);
        assert_eq!(abort_arm.values(), &ColumnValue::Units(3));
        let commit_arm = arms.get(&commit).expect("the commit arm is still present");
        assert!(
            commit_arm.rows().is_empty(),
            "an arm that did not occur stays empty rather than being dropped — a \
             dropped arm is a narrower column, which a downstream merge cannot pair"
        );
        assert_eq!(commit_arm.values(), &ColumnValue::Ints(vec![]));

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
    fn mixed_union_column() -> ColumnValue {
        ColumnValue::Union(TagMap::from_arms(vec![
            (
                FieldKey::Name("abort".into()),
                UnionArm::new(vec![1, 3], ColumnValue::Units(2)),
            ),
            (
                FieldKey::Name("commit".into()),
                UnionArm::new(vec![0, 2], ColumnValue::Ints(vec![10, 30])),
            ),
        ]))
    }

    /// Filtering a union column **renumbers** the surviving rows densely while
    /// keeping each one paired with its own payload — the `gather` step both
    /// [`ColumnValue::select_indices`] and [`ColumnValue::retain`] share.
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
                inner: Box::new(Value::Int(30))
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
                inner: Box::new(Value::Int(30))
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
            ("a".into(), ColumnValue::Ints(vec![1, 2])),
            ("b".into(), ColumnValue::Ints(vec![3, 4])),
        ]);
        let result = ColumnValue::cartesian_product(data);
        assert_eq!(
            result,
            ColumnValue::record(HashMap::from([
                ("a".into(), ColumnValue::Ints(vec![1, 1, 2, 2])),
                ("b".into(), ColumnValue::Ints(vec![3, 4, 3, 4])),
            ]))
        );
    }

    #[test]
    fn test_cartesian_product_empty_map() {
        let result = ColumnValue::cartesian_product(HashMap::new());
        assert_eq!(result, ColumnValue::record(HashMap::new()));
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
        let mut col = ColumnValue::Bools(vec![true, false, true]);
        col.retain(&[false, true, true]);
        assert_eq!(col, ColumnValue::Bools(vec![false, true]));
        let mut col = ColumnValue::Bools(vec![true, false, false, true, false, true]);
        col.retain(&[true, false, true, false, true, true]);
        assert_eq!(col, ColumnValue::Bools(vec![true, false, false, true]));
    }

    #[test]
    fn test_retain_vec_keep_none() {
        let mut v = vec![1, 2, 3];
        let mask = vec![false; 3];
        retain_vec(&mut v, &mask);
        assert!(v.is_empty());
    }

    // --- ColumnValue::Union retain tests ---

    /// Helper: build a `ColumnValue::Union` from parallel tag/value slices.
    ///
    /// `rows` is `(tag, value)` in source order.  Values for a given tag must
    /// be `Value::Int`; each variant column is `ColumnValue::Ints`.
    /// Build an `Index`-keyed union column from `(tag, value)` rows in row order.
    fn make_union_cv(rows: &[(usize, i64)], n_variants: usize) -> ColumnValue {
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
                    UnionArm::new(arm_rows, ColumnValue::Ints(values)),
                )
            })
            .collect();
        let cv = ColumnValue::Union(TagMap::from_arms(arms));
        cv.debug_assert_union_invariants();
        cv
    }

    /// The `(tag, value)` rows of an `Index`-keyed union column, in row order.
    fn union_rows(cv: &ColumnValue) -> Vec<(usize, i64)> {
        let ColumnValue::Union(arms) = cv else {
            panic!("expected Union, got {cv:?}");
        };
        let mut out: Vec<(usize, usize, i64)> = Vec::new();
        for (tag, arm) in arms.iter() {
            let FieldKey::Index(t) = tag else {
                panic!("expected an Index-keyed arm");
            };
            let ColumnValue::Ints(vs) = arm.values() else {
                panic!("expected Ints payloads");
            };
            for (row, slot) in arm.row_slots() {
                out.push((row, *t, vs[slot]));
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
        let ColumnValue::Union(arms) = &cv else {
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
    /// `ColumnValue::Union` machinery a `commit | abort` variant decision
    /// reuses in the commit-`Store` codomain. Variant 0 =
    /// `commit` (carries an Int write), variant 1 = `abort` (a unit).
    #[test]
    fn append_union_interleaved_commit_abort() {
        let commit = FieldKey::Name("commit".into());
        let abort = FieldKey::Name("abort".into());
        // Writer A's stream: commit(1), abort, commit(2).
        let mut a = ColumnValue::Union(TagMap::from_arms(vec![
            (
                commit.clone(),
                UnionArm::new(vec![0, 2], ColumnValue::Ints(vec![1, 2])),
            ),
            (abort.clone(), UnionArm::new(vec![1], ColumnValue::Units(1))),
        ]));
        // Writer B's stream: abort, commit(3).
        let b = ColumnValue::Union(TagMap::from_arms(vec![
            (
                commit.clone(),
                UnionArm::new(vec![1], ColumnValue::Ints(vec![3])),
            ),
            (abort.clone(), UnionArm::new(vec![0], ColumnValue::Units(1))),
        ]));
        a.append(b);
        a.debug_assert_union_invariants();
        let ColumnValue::Union(arms) = &a else {
            panic!("expected Union");
        };
        // `other`'s rows shift past `self`'s, so each arm holds the rows it owns
        // across the whole concatenation.
        assert_eq!(arms.get(&commit).unwrap().rows(), [0, 2, 4]);
        assert_eq!(arms.get(&abort).unwrap().rows(), [1, 3]);
        assert_eq!(
            *arms.get(&commit).unwrap().values(),
            ColumnValue::Ints(vec![1, 2, 3])
        );
        assert_eq!(*arms.get(&abort).unwrap().values(), ColumnValue::Units(2));
        // Row-wise read-back: a row's arm gives its tag, and its position within
        // that arm's `rows` gives the payload slot directly.
        assert_eq!(
            a.index_at(0),
            Value::Union {
                tag: commit.clone(),
                inner: Box::new(Value::Int(1))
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
                inner: Box::new(Value::Int(3))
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
        let mut a = ColumnValue::Union(TagMap::from_arms(vec![(
            a_tag.clone(),
            UnionArm::new(vec![0], ColumnValue::Ints(vec![1])),
        )]));
        let b = ColumnValue::Union(TagMap::from_arms(vec![(
            b_tag.clone(),
            UnionArm::new(vec![0], ColumnValue::Ints(vec![2])),
        )]));
        a.append(b);
        a.debug_assert_union_invariants();
        assert_eq!(a.len(), 2);
        assert_eq!(
            a.index_at(1),
            Value::Union {
                tag: b_tag,
                inner: Box::new(Value::Int(2))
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
        let ColumnValue::Union(arms) = &cv else {
            panic!("expected Union");
        };
        let a0 = arms.get(&FieldKey::Index(0)).expect("arm 0");
        assert_eq!(a0.rows(), [0, 2]);
        // Row 2 is arm 0's *second* payload, not its second row of the whole column.
        assert_eq!(a0.slot_of(2), Some(1));
        assert_eq!(a0.values().index_at(1), Value::Int(2));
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
        let arm = UnionArm::new(vec![0], ColumnValue::Ints(vec![7]));
        let empty = arm.empty_like();
        assert!(empty.is_empty());
        assert_eq!(*empty.values(), ColumnValue::Ints(Vec::new()));
        // The shape matching is the point: appending into it must not panic.
        let mut acc = empty.values().clone();
        acc.append(ColumnValue::Ints(vec![7]));
        assert_eq!(acc, ColumnValue::Ints(vec![7]));
    }
}
