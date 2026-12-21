//! Scalar values produced during interpretation: [`Value`] and the
//! [`FunctionDef`] descriptor for built-in computable functions.

use std::{cmp::Ordering, collections::HashMap, hash::Hash};

use intervalsets::Side;
use intervalsets::numeric::Domain;
use smol_str::SmolStr;

use crate::ccl::FieldKey;
use crate::int::Int;
use crate::interpreter::{
    BinOpKind, Extent, Tile, UnaryOpKind, apply_binop_column, apply_unaryop_column, tuple_field,
};
use crate::pretty_graph::fmt_binop;
use crate::util::fmt_record;

use super::{ColumnValue, FuncBinding, RowIndex, StoreRow, bindings_are_list, uint_of_row};
use crate::interpreter::tile_operators::{materialize_collections, open_collections};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum FunctionDef {
    BinOp(BinOpKind),
    /// A fused chain of element-wise operations over one column
    /// ([`crate::interpreter::operator_conversion`] builds it from a `zip` of pointwise arms).
    Scalar(crate::interpreter::ScalarProgram),
    /// Unary arithmetic or boolean operation applied element-wise to a single column.
    UnaryOp(UnaryOpKind),
    /// A std primitive applied element-wise to its argument: the column itself for one parameter,
    /// and the record column of the arguments' tuple for several
    /// ([`crate::interpreter::apply_primitive_column`]).
    Primitive(crate::primitive::Primitive),
    RecordField(SmolStr),
    /// `insert(m, k, v)` — the collection with one key's value replaced, inserting the key
    /// where it was absent. Applied to a `Records` column of the tupled argument
    /// ([`crate::ccl::Builtin::Insert`]), pointwise: one map in, one map out.
    Insert,
    /// `remove(m, k)` — the collection without one key's entry, unchanged where the key was
    /// absent. Applied to a `Records` column of the tupled `(collection, key)` argument
    /// ([`crate::ccl::Builtin::Remove`]), as [`Self::Insert`] is.
    Remove,
}

/// A record's field names in the order its values compare and its rows enumerate: a tuple's,
/// `_0`, `_1`, …, by position, and named fields by name, an internal order (a record with
/// named fields has none in the language). Two names that spell one position, such as `_1` and
/// `_01`, order by name.
///
/// The order depends only on the set of names. Callers pass a `HashMap`'s keys, and two maps with
/// the same keys can iterate them in different orders, so a tie left to the input order would
/// flatten two equal records differently.
pub fn fields_in_order<'a>(names: impl IntoIterator<Item = &'a SmolStr>) -> Vec<&'a SmolStr> {
    let mut names: Vec<&SmolStr> = names.into_iter().collect();
    let position = |k: &SmolStr| k.strip_prefix('_').and_then(|i| i.parse::<usize>().ok());
    if names.iter().all(|k| position(k).is_some()) {
        names.sort_by_key(|k| (position(k), *k));
    } else {
        names.sort();
    }
    names
}

/// The order a declared nominal type's payload compares in: a record its declaration writes by
/// its fields in the order they are listed, a tuple by position, and anything else by
/// [`Value`]'s own comparison (`docs/chl-spec.md`, "Equality and order"). A record value carries
/// no field order of its own, so the constructor's tag carries the declaration's
/// ([`crate::ccl::Label::payload_order`]).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ValueOrder {
    /// By [`Value`]'s own comparison.
    Natural,
    /// A product's fields, compared in this order, each by its own order.
    Fields(Vec<(SmolStr, ValueOrder)>),
}

impl ValueOrder {
    /// `a` against `b`, two payloads of the constructor this order was recorded for.
    pub fn compare(&self, a: &Value, b: &Value) -> Ordering {
        match (self, a, b) {
            (ValueOrder::Natural, a, b) => a.partial_cmp(b).unwrap_or_else(|| {
                panic!("two values of one orderable type compare, but `{a}` and `{b}` do not")
            }),
            (ValueOrder::Fields(fields), Value::Record(x), Value::Record(y)) => {
                for (name, order) in fields {
                    let missing = || panic!("an ordered product has its field `{name}`");
                    match order.compare(
                        x.get(name).unwrap_or_else(missing),
                        y.get(name).unwrap_or_else(missing),
                    ) {
                        Ordering::Equal => continue,
                        unequal => return unequal,
                    }
                }
                Ordering::Equal
            }
            (order, a, b) => panic!("{order:?} does not order `{a}` against `{b}`"),
        }
    }
}

impl FunctionDef {
    /// Project at the function's declared domain before a kernel reads columnar operands.
    /// A field projection on row-oriented records needs only the selected field.
    pub(crate) fn apply_at(&self, input: Tile, argument_extent: &Extent) -> Tile {
        self.apply_selected_at(self.select_input(input), argument_extent)
    }

    /// The caller has already aligned every operand with its output key.
    pub(crate) fn apply_selected_at(&self, input: Tile, argument_extent: &Extent) -> Tile {
        match (self, input) {
            (Self::RecordField(name), Tile::Scalar(ColumnValue::Variants(rows))) => {
                let field = &argument_extent.record_fields().expect("a record argument")[name];
                let values = rows
                    .into_iter()
                    .map(|row| {
                        let Value::Record(mut record) = row else {
                            panic!("expected a record row")
                        };
                        record.remove(name).expect("the projected field exists")
                    })
                    .collect();
                Tile::from_values(values, field)
            }
            (_, mut input) => {
                input.retain_declared_fields(argument_extent);
                self.apply_selected(input)
            }
        }
    }

    /// Rows on which this kernel can read all of its operands. Dense
    /// columns take the borrowed fast path without building a selection.
    pub(crate) fn input_selection(&self, input: &Tile) -> Option<Vec<bool>> {
        if input.is_complete_column() {
            return None;
        }
        let mut keep = vec![false; input.rows()];
        let field = |name: &SmolStr| super::TileRows::new(input).field(name);
        match self {
            Self::RecordField(name) => {
                let Some(field) = field(name) else {
                    return Some(keep);
                };
                for (row, _) in field.entries() {
                    keep[row] = true;
                }
            }
            Self::BinOp(_) => {
                let (Some(left), Some(right)) = (field(&tuple_field(0)), field(&tuple_field(1)))
                else {
                    return Some(keep);
                };
                for (row, i, j) in left.common(&right) {
                    keep[row] = left.column.has_value_at(i) && right.column.has_value_at(j);
                }
            }
            Self::Scalar(program) => {
                super::TileRows::select_readable_paths(input, program.input_paths(), &mut keep);
            }
            Self::UnaryOp(_) => {
                for (row, present) in keep.iter_mut().enumerate() {
                    *present = input.has_value_at(row);
                }
            }
            Self::Primitive(p) => {
                for (row, present) in keep.iter_mut().enumerate() {
                    *present = if p.arity() == 1 {
                        input.has_value_at(row)
                    } else {
                        (0..p.arity()).all(|i| {
                            input
                                .field_row(row, &tuple_field(i))
                                .is_some_and(|(column, slot)| column.has_value_at(slot))
                        })
                    };
                }
            }
            Self::Insert | Self::Remove => {
                let operands: &[SmolStr] = if matches!(self, Self::Insert) {
                    &[tuple_field(0), tuple_field(1), tuple_field(2)]
                } else {
                    &[tuple_field(0), tuple_field(1)]
                };
                for (row, present) in keep.iter_mut().enumerate() {
                    *present = operands.iter().enumerate().all(|(i, field)| {
                        input.field_row(row, field).is_some_and(|(column, slot)| {
                            // An opened collection contributes its group, even when empty.
                            (i == 0 && column.is_data_function())
                                || column.has_materializable_row(slot)
                        })
                    });
                }
            }
        }
        keep.contains(&false).then_some(keep)
    }

    fn select_input(&self, mut input: Tile) -> Tile {
        if let Some(keep) = self.input_selection(&input) {
            input.retain_rows(&keep);
        }
        input
    }

    pub fn apply(&self, input: Tile) -> Tile {
        self.apply_selected(self.select_input(input))
    }

    fn apply_selected(&self, input: Tile) -> Tile {
        match (self, input) {
            (FunctionDef::BinOp(op), Tile::Record { fields, .. }) => apply_binop_column(
                *op,
                fields.get(&tuple_field(0)).expect("Not a tuple"),
                &fields[&tuple_field(1)],
            ),
            (FunctionDef::Scalar(program), cv) => program.eval(&cv),
            (FunctionDef::UnaryOp(op), cv) => apply_unaryop_column(*op, &cv),
            (FunctionDef::Primitive(p), cv) => crate::interpreter::apply_primitive_column(*p, &cv),
            (FunctionDef::RecordField(f), Tile::Record { mut fields, .. }) => fields
                .remove(f)
                .unwrap_or_else(|| panic!("Missing field {f}")),
            (FunctionDef::Insert, Tile::Record { mut fields, .. }) => {
                let maps = fields
                    .remove(&tuple_field(0))
                    .expect("insert: no collection");
                let keys = fields.remove(&tuple_field(1)).expect("insert: no key");
                let values = fields.remove(&tuple_field(2)).expect("insert: no value");
                Tile::Scalar(ColumnValue::Variants(
                    (0..maps.len())
                        .map(|i| edit_map(&maps, i, keys.index_at(i), Some(values.index_at(i))))
                        .collect(),
                ))
            }
            (FunctionDef::Remove, Tile::Record { mut fields, .. }) => {
                let maps = fields
                    .remove(&tuple_field(0))
                    .expect("remove: no collection");
                let keys = fields.remove(&tuple_field(1)).expect("remove: no key");
                Tile::Scalar(ColumnValue::Variants(
                    (0..maps.len())
                        .map(|i| edit_map(&maps, i, keys.index_at(i), None))
                        .collect(),
                ))
            }
            _ => panic!("Invalid function application"),
        }
    }

    /// Apply this function to an argument **tile**, for an argument carrying a collection as
    /// a level — which a column has nowhere to put, so [`Self::apply`] cannot be handed one.
    /// `argument_extent` is the argument's extent, which types the written values.
    ///
    /// Only [`Self::Insert`] and [`Self::Remove`] have a level-shaped argument: a keyed
    /// write can receive its collection, key or value as a level. The result is a level
    /// in all three cases, so open a collection held as a column before applying the edit.
    pub fn apply_tile(&self, input: Tile, argument_extent: &Extent) -> Tile {
        let inserts = match self {
            FunctionDef::Insert => true,
            FunctionDef::Remove => false,
            _ => panic!("{self} takes a column argument; a level reaching it is a shape error"),
        };
        let Tile::Record { mut fields, absent } = input else {
            panic!("{self} takes the tupled `(collection, key, …)`, got {input:?}")
        };
        crate::interpreter::tile_operators::assert_no_absent_cells(&absent);
        let Some(
            collection_extent @ Extent::Function {
                codomain: value_extent,
                ..
            },
        ) = argument_extent
            .record_fields()
            .and_then(|f| f.get(&tuple_field(0)))
        else {
            panic!("{self}'s argument is `(collection, key, …)`, got {argument_extent}")
        };
        let collection = fields
            .remove(&tuple_field(0))
            .expect("insert: no collection");
        let collection = match collection {
            Tile::Scalar(_) => open_collections(&collection, collection_extent),
            level => level,
        };
        let Tile::DataFunction {
            domain,
            codomain,
            domain_predicate,
            deleted,
            ..
        } = &collection
        else {
            panic!("FunctionDef::apply_tile is for a collection operand that is a level")
        };
        // The key and value are one value per row, which a product spreads over a record of
        // columns. The key is read as one column, and the value is reopened into the shape
        // the collection's values take, at whatever depth that is.
        let new_keys =
            materialize_collections(fields.remove(&tuple_field(1)).expect("insert: no key"));
        let rows = collection.rows();
        assert_eq!(
            new_keys.len(),
            rows,
            "{self} writes one key in each row of the collection it is handed"
        );
        // A removal keeps every entry but the key's, and writes nothing new.
        if !inserts {
            let mut starts = Vec::with_capacity(rows);
            let mut kept = Vec::with_capacity(domain.len());
            for (r, (from, to)) in collection.row_runs().enumerate() {
                starts.push(kept.len());
                let key = new_keys.index_at(r);
                kept.extend(
                    (from..to).filter(|i| !deleted.contains(*i) && domain.index_at(*i) != key),
                );
            }
            return Tile::grouped(
                starts,
                domain.select_indices(kept.iter().copied(), kept.len()),
                Box::new(codomain.select_rows(&kept)),
                domain_predicate.clone(),
                bit_set::BitSet::new(),
            );
        }
        let new_values = open_collections(
            &materialize_collections(fields.remove(&tuple_field(2)).expect("insert: no value")),
            value_extent,
        );
        // Rebuild each row's group with its key written: replacing the binding where the row
        // already holds that key, appending it where it does not. A removed key is dropped
        // rather than carried, since the group a write lands in is the live one. Every entry
        // is gathered from the collection's entries followed by the written ones, so entry
        // `i < written` is the collection's and `written + r` is row `r`'s write.
        let written = domain.len();
        let mut starts = Vec::with_capacity(rows);
        let mut key_entries = Vec::with_capacity(written + rows);
        let mut value_entries = Vec::with_capacity(written + rows);
        for (r, (from, to)) in collection.row_runs().enumerate() {
            starts.push(key_entries.len());
            let key = new_keys.index_at(r);
            let mut hit = false;
            for i in (from..to).filter(|i| !deleted.contains(*i)) {
                let is_key = domain.index_at(i) == key;
                hit |= is_key;
                key_entries.push(i);
                value_entries.push(if is_key { written + r } else { i });
            }
            if !hit {
                key_entries.push(written + r);
                value_entries.push(written + r);
            }
        }
        let mut keys = domain.clone();
        keys.append_column(new_keys);
        let mut values = (**codomain).clone();
        values.merge_rows(new_values);
        Tile::grouped(
            starts,
            keys.select_indices(key_entries.iter().copied(), key_entries.len()),
            Box::new(values.select_rows(&value_entries)),
            domain_predicate.clone(),
            bit_set::BitSet::new(),
        )
    }
}

/// Preserve a shared map through a row's edits. Reading it with `index_at` would expand
/// the snapshot into every binding before the next lookup selects one.
fn edit_map(maps: &Tile, row: usize, key: Value, value: Option<Value>) -> Value {
    if let Some(StoreRow::Snapshot(root)) = maps.store_row(row) {
        return Value::Store(Box::new(StoreRow::Snapshot(root.edited(key, value))));
    }
    match value {
        Some(value) => insert_binding(maps.index_at(row), key, value),
        None => remove_binding(maps.index_at(row), &key),
    }
}

/// `m` with `key` bound to `value` — replacing an existing binding, appending a new one.
///
/// A map value is a [`Value::Function`] binding list, so a key is present at most once and
/// replacement is positional. A non-function `m` is a shape error the type system rules out.
pub(crate) fn insert_binding(m: Value, key: Value, value: Value) -> Value {
    let Value::Function(mut bindings) = m else {
        panic!("insert: the collection operand is not a function value, got {m:?}");
    };
    match bindings.iter_mut().find(|b| b.input == key) {
        Some(b) => b.output = value,
        None => bindings.push(FuncBinding {
            input: key,
            output: value,
        }),
    }
    Value::Function(bindings)
}

/// `m` without `key`'s binding, or `m` itself where `key` is absent.
pub(crate) fn remove_binding(m: Value, key: &Value) -> Value {
    let Value::Function(mut bindings) = m else {
        panic!("remove: the collection operand is not a function value, got {m:?}");
    };
    bindings.retain(|b| b.input != *key);
    Value::Function(bindings)
}

impl std::fmt::Display for FunctionDef {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            FunctionDef::UnaryOp(op) => write!(f, "UnaryOp({op:?})"),
            FunctionDef::Primitive(p) => write!(f, "{}", p.spelling()),
            FunctionDef::BinOp(op) => write!(f, "BinOp({})", fmt_binop(op)),
            FunctionDef::Scalar(program) => write!(f, "Scalar({program})"),
            FunctionDef::RecordField(field) => write!(f, ".{field}"),
            FunctionDef::Insert => write!(f, "insert"),
            FunctionDef::Remove => write!(f, "remove"),
        }
    }
}

/// The position of the list index `i`. Inference applies a range-domain collection only at values
/// it proved inside the range, so `i` is at least 0.
pub(crate) fn list_index(i: &Int) -> u64 {
    i.to_u64()
        .unwrap_or_else(|| panic!("a list index is in `0..`, and {i} is not"))
}

/// Values in CCL
#[derive(Clone)]
pub enum Value {
    Int(Int),
    UInt(u64),
    String(SmolStr),
    Bool(bool),
    Unit,
    /// A function value (collection of bindings)
    Function(Vec<FuncBinding>),
    /// A record value
    Record(HashMap<SmolStr, Value>),
    ComputableFunction(FunctionDef),
    /// A tagged union value: `tag` names which arm, `inner` is the payload.
    ///
    /// The tag is a [`FieldKey`], not a position, so a union value is
    /// **self-describing**: its meaning does not depend on a static type that is
    /// not attached to it. A positional tag makes equality, hashing and any
    /// serialization of a union value only meaningful within one static type,
    /// because the same position denotes different arms in a type and its
    /// width-supertype.
    Union {
        tag: FieldKey,
        inner: Box<Value>,
    },
    #[expect(
        private_interfaces,
        reason = "only the interpreter constructs store rows"
    )]
    Store(Box<StoreRow>),
}

impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Int(a), Self::Int(b)) => a == b,
            (Self::UInt(a), Self::UInt(b)) => a == b,
            (Self::String(a), Self::String(b)) => a == b,
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::Unit, Self::Unit) => true,
            (Self::Record(a), Self::Record(b)) => a == b,
            (Self::Union { tag: a, inner: x }, Self::Union { tag: b, inner: y }) => {
                a == b && x == y
            }
            (Self::ComputableFunction(a), Self::ComputableFunction(b)) => a == b,
            (Self::Store(a), Self::Store(b)) => a == b,
            (Self::Function(a), Self::Function(b)) => bindings_equal(a, b),
            _ => false,
        }
    }
}

impl Eq for Value {}

/// A binding table denotes a mapping, not the order its bindings arrived in.
fn bindings_equal(left: &[FuncBinding], right: &[FuncBinding]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    if left.iter().zip(right).all(|(a, b)| a == b) {
        return true;
    }
    let mut counts = HashMap::new();
    for binding in left {
        *counts.entry(binding).or_insert(0usize) += 1;
    }
    right.iter().all(|binding| {
        let Some(count) = counts.get_mut(binding) else {
            return false;
        };
        if *count == 0 {
            return false;
        }
        *count -= 1;
        true
    })
}

impl Hash for Value {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            Value::Store(row) => std::mem::discriminant(row.as_ref()).hash(state),
            Value::Int(i) => i.hash(state),
            Value::UInt(i) => i.hash(state),
            Value::String(s) => s.hash(state),
            Value::Bool(b) => b.hash(state),
            Value::Unit => {}
            Value::Function(bindings) => {
                // Hash bindings independently; their arrival order is not part of the value.
                let mut hashes = bindings
                    .iter()
                    .map(|binding| {
                        let mut hash = std::collections::hash_map::DefaultHasher::new();
                        binding.hash(&mut hash);
                        std::hash::Hasher::finish(&hash)
                    })
                    .collect::<Vec<_>>();
                hashes.sort_unstable();
                hashes.hash(state);
            }
            Value::Record(fields) => {
                fields.len().hash(state);
                let mut entries: Vec<_> = fields.iter().collect();
                entries.sort_by_key(|(k, _)| *k);
                for (k, v) in entries {
                    k.hash(state);
                    v.hash(state);
                }
            }
            Value::ComputableFunction(f) => f.hash(state),
            Value::Union { tag, inner } => {
                tag.hash(state);
                inner.hash(state);
            }
        }
    }
}

impl PartialOrd for Value {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        match self {
            Value::Int(i) => {
                if let Value::Int(o) = other {
                    i.partial_cmp(o)
                } else {
                    None
                }
            }
            Value::UInt(i) => {
                if let Value::UInt(o) = other {
                    i.partial_cmp(o)
                } else {
                    None
                }
            }
            Value::String(s) => {
                if let Value::String(o) = other {
                    s.partial_cmp(o)
                } else {
                    None
                }
            }
            Value::Bool(b) => {
                if let Value::Bool(o) = other {
                    b.partial_cmp(o)
                } else {
                    None
                }
            }
            Value::Unit => {
                if let Value::Unit = other {
                    Some(Ordering::Equal)
                } else {
                    None
                }
            }
            // A tuple orders lexicographically by position, which is its type's order
            // (`docs/chl-spec.md`, "Equality and order"). A record with named fields has no
            // order in the language; it orders by its sorted field names here, an internal
            // order for indexing that nothing a program observes reads.
            Value::Record(fields) => {
                let Value::Record(o_fields) = other else {
                    return None;
                };
                if fields.len() != o_fields.len()
                    || fields.keys().any(|k| !o_fields.contains_key(k))
                {
                    return None; // Records with different keys are not comparable
                }
                for k in fields_in_order(fields.keys()) {
                    match fields[k].partial_cmp(&o_fields[k])? {
                        Ordering::Equal => continue,
                        unequal => return Some(unequal),
                    }
                }
                Some(Ordering::Equal)
            }
            Value::Union { tag, inner } => {
                if let Value::Union {
                    tag: o_tag,
                    inner: o_inner,
                } = other
                {
                    // A declared nominal type's value compares its payload in the order its
                    // declaration writes, which its tag names (`docs/chl-spec.md`, "Equality
                    // and order"); any other sum's payload by its own order.
                    tag.partial_cmp(o_tag).and_then(|o| {
                        if !o.is_eq() {
                            return Some(o);
                        }
                        match tag {
                            FieldKey::Name(label) if let Some(order) = label.payload_order() => {
                                Some(order.compare(inner, o_inner))
                            }
                            _ => inner.partial_cmp(o_inner),
                        }
                    })
                } else {
                    None
                }
            }
            Value::Function(a) => match other {
                Value::Function(b) if self.has_position_order() && other.has_position_order() => {
                    Some(compare_bindings(a, b))
                }
                _ => None,
            },
            Value::Store(_) | Value::ComputableFunction(_) => None,
        }
    }
}

fn canonical_compare(a: &Value, b: &Value) -> Ordering {
    let rank = |v: &Value| match v {
        Value::Unit => 0,
        Value::Bool(_) => 1,
        Value::Int(_) => 2,
        Value::UInt(_) => 3,
        Value::String(_) => 4,
        Value::Record(_) => 5,
        Value::Union { .. } => 6,
        Value::Function(_) => 7,
        Value::Store(_) => unreachable!("internal store rows are not collection keys"),
        Value::ComputableFunction(_) => unreachable!("compute functions are not comparable keys"),
    };
    rank(a).cmp(&rank(b)).then_with(|| match (a, b) {
        (Value::Function(a), Value::Function(b)) => compare_bindings(a, b),
        (Value::Union { tag: a, inner: x }, Value::Union { tag: b, inner: y }) => {
            a.cmp(b).then_with(|| canonical_compare(x, y))
        }
        (Value::Record(a), Value::Record(b)) => {
            let ordered = |fields: &HashMap<SmolStr, Value>| {
                let mut keys = fields.keys().cloned().collect::<Vec<_>>();
                keys.sort();
                keys
            };
            let ak = ordered(a);
            let bk = ordered(b);
            ak.cmp(&bk).then_with(|| {
                ak.iter()
                    .find_map(|key| {
                        let order = canonical_compare(&a[key], &b[key]);
                        (!order.is_eq()).then_some(order)
                    })
                    .unwrap_or(Ordering::Equal)
            })
        }
        _ => a.partial_cmp(b).expect("equal base ranks compare"),
    })
}

/// The order of a table's bindings by their inputs. A materialized table is built in it
/// ([`materialize_collections`]).
pub(crate) fn input_order(a: &FuncBinding, b: &FuncBinding) -> Ordering {
    canonical_compare(&a.input, &b.input)
}

fn compare_bindings(left: &[FuncBinding], right: &[FuncBinding]) -> Ordering {
    let compare = |a: &FuncBinding, b: &FuncBinding| {
        input_order(a, b).then_with(|| canonical_compare(&a.output, &b.output))
    };
    // A materialized table holds one binding per input, in input order, so it is already in
    // this order and the sort below finds it in one pass.
    let mut left = left.iter().collect::<Vec<_>>();
    let mut right = right.iter().collect::<Vec<_>>();
    left.sort_unstable_by(|a, b| compare(a, b));
    right.sort_unstable_by(|a, b| compare(a, b));
    left.iter()
        .zip(&right)
        .find_map(|(a, b)| {
            let order = compare(a, b);
            (!order.is_eq()).then_some(order)
        })
        .unwrap_or_else(|| left.len().cmp(&right.len()))
}

/// A value standing at a **position** of some ordered domain: a commit-clock tick, or an
/// iteration position of a loop extent, a product's record or a concatenation's tagged key
/// included. A nested loop's point is a [`Path`] of positions, one per level, rather than
/// one position.
///
/// A domain's positions are values of one type, and [`Value`]'s comparison is total
/// within a type — lexicographic over a record's sorted fields, so a product's position
/// orders the way the product's own loop runs. This wrapper is that comparison as an [`Ord`], which is
/// what an ordered map keyed by position needs. Comparing positions of two different
/// domains panics, naming the store or stream whose domain is not one domain.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Position(Value);

impl Position {
    /// The position at `value`.
    pub fn new(value: Value) -> Self {
        Position(value)
    }

    /// The position's value, for the columns and predicates that carry it.
    pub fn value(&self) -> &Value {
        &self.0
    }

    /// The position's value, consuming it — what a predicate or column key takes by value.
    pub fn into_value(self) -> Value {
        self.0
    }
}

impl From<Value> for Position {
    fn from(v: Value) -> Self {
        Position(v)
    }
}

/// Two positions of one domain, compared.
///
/// Panics where they are not of one domain, naming both: an ordered map keyed by position
/// rests on the comparison being total, so a pair that does not compare is a store or
/// stream whose domain is two domains rather than one.
fn compare_positions(a: &Value, b: &Value) -> Ordering {
    a.partial_cmp(b).unwrap_or_else(|| {
        panic!(
            "positions of one domain compare, so `{a}` and `{b}` are not positions of \
             the same domain"
        )
    })
}

impl Ord for Position {
    fn cmp(&self, other: &Self) -> Ordering {
        compare_positions(&self.0, &other.0)
    }
}

impl PartialOrd for Position {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// The **path** to a position inside a nested store: one component per collection level
/// above the store, then the position within it.
///
/// A flat store's path is one component. A nested one adds its enclosing position, and an
/// induction store beneath a standing level adds that too — so depth lives in the path's length
/// and nowhere in the code that handles it.
///
/// A path, rather than an `(enclosing, inner)` [`Value`] record, because the nesting says
/// which store a position belongs to, so the position does not have to, and
/// a tile keyed or guarded by a path names it as levels rather than as a product domain.
///
/// Paths of one induction store have one component per level, so they are the same length and
/// order lexicographically, each component compared as a [`Position`] of its own level.
/// This is **drive order**, which is not the order a release guard reads a path in: a
/// guard names a region, one arm per level, and asks whether it covers the path
/// (`TileGuard::covers_path`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct Path(Vec<Value>);

impl Path {
    /// The position within the store this path reaches, and the rows leading to it.
    ///
    /// `None` for an empty path, which names no store and so no position.
    pub fn split_position(&self) -> Option<(&[Value], &Value)> {
        self.0.split_last().map(|(pos, rows)| (rows, pos))
    }

    /// This path with `component` appended — one level deeper.
    pub fn then(&self, component: Value) -> Path {
        let mut next = self.0.clone();
        next.push(component);
        Path(next)
    }
}

impl From<Vec<Value>> for Path {
    fn from(components: Vec<Value>) -> Self {
        Path(components)
    }
}

impl std::ops::Deref for Path {
    type Target = [Value];
    fn deref(&self) -> &[Value] {
        &self.0
    }
}

impl Ord for Path {
    fn cmp(&self, other: &Self) -> Ordering {
        for (a, b) in self.0.iter().zip(&other.0) {
            match compare_positions(a, b) {
                Ordering::Equal => continue,
                unequal => return unequal,
            }
        }
        self.0.len().cmp(&other.0.len())
    }
}

impl PartialOrd for Path {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl std::fmt::Display for Path {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let parts: Vec<String> = self.0.iter().map(Value::to_string).collect();
        write!(f, "{}", parts.join("/"))
    }
}

impl std::fmt::Display for Position {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

impl std::fmt::Display for Value {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Value::Store(row) => write!(f, "{row:?}"),
            Value::Int(i) => write!(f, "{i}"),
            Value::UInt(i) => write!(f, "u{i}"),
            Value::String(s) => write!(f, "\"{s}\""),
            Value::Bool(b) => write!(f, "{b}"),
            Value::Unit => write!(f, "()"),
            Value::Function(bindings) => {
                // A list's bindings, keyed by the indices 0..n, omit their keys.
                let is_list = bindings_are_list(bindings);
                let binding_strs: Vec<String> = bindings
                    .iter()
                    .map(|b| {
                        if is_list {
                            format!("{}", b.output)
                        } else {
                            format!("{}: {}", b.input, b.output)
                        }
                    })
                    .collect();
                write!(f, "Function [ {} ]", binding_strs.join(", "))
            }
            Value::Record(fields) => fmt_record(f, fields),
            Value::ComputableFunction(fun) => write!(f, "{fun}"),
            // A variant value is what a constructor produced, so it renders as
            // that constructor: `` `tag(payload) ``. The nullary one shows its
            // payload too (`` `abort(()) ``, `Unit`'s own rendering) — a value
            // always has one, unlike an arm's *type*, where storing nothing is
            // the whole content and the arm is written bare.
            Value::Union { tag, inner } => write!(f, "`{tag}({inner})"),
        }
    }
}

impl std::fmt::Debug for Value {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self}")
    }
}

impl Domain for Value {
    /// Finds the next smaller or larger element, or None if no such element exists
    /// (like <0 for usize, or anything for strings and floats).
    fn try_adjacent(&self, side: Side) -> Option<Self> {
        match (self, side) {
            (Value::Bool(false), Side::Left) => None,
            (Value::Bool(true), Side::Left) => Some(Value::from(false)),
            (Value::Bool(false), Side::Right) => Some(Value::from(true)),
            (Value::Bool(true), Side::Right) => None,
            // `Int` is unbounded, so every value has a neighbour on each side.
            (Value::Int(i), Side::Left) => Some(Value::Int(i - &Int::ONE)),
            (Value::Int(i), Side::Right) => Some(Value::Int(i + &Int::ONE)),
            (Value::UInt(i), Side::Left) => i.checked_sub(1).map(Value::from),
            (Value::UInt(i), Side::Right) => i.checked_add(1).map(Value::from),
            _ => None,
        }
    }
}

#[cfg(test)]
impl Value {
    /// An `Int` value from an `i64`, which a literal in a test is.
    pub(crate) fn int(v: i64) -> Self {
        Value::Int(Int::small(v))
    }
}

impl From<i64> for Value {
    fn from(v: i64) -> Self {
        Value::Int(Int::small(v))
    }
}

impl From<Int> for Value {
    fn from(v: Int) -> Self {
        Value::Int(v)
    }
}

impl From<u64> for Value {
    fn from(v: u64) -> Self {
        Value::UInt(v)
    }
}

impl From<SmolStr> for Value {
    fn from(v: SmolStr) -> Self {
        Value::String(v)
    }
}

impl From<bool> for Value {
    fn from(v: bool) -> Self {
        Value::Bool(v)
    }
}

impl Value {
    /// Whether a value supports the runtime's internal position order.
    /// This does not state the language's Orderable trait.
    pub(crate) fn has_position_order(&self) -> bool {
        match self {
            Self::Store(_) | Self::ComputableFunction(_) => false,
            Self::Function(bindings) => bindings
                .iter()
                .all(|b| b.input.has_position_order() && b.output.has_position_order()),
            Self::Record(fields) => fields.values().all(Value::has_position_order),
            Self::Union { inner, .. } => inner.has_position_order(),
            _ => true,
        }
    }

    /// Project value fields to the type at which the value is read.
    /// A collection's keys are not projected: they identify its positions.
    pub(crate) fn retain_declared_fields(&mut self, extent: &Extent) {
        match (self, extent) {
            (Self::Record(fields), Extent::Record(declared)) => {
                fields.retain(|name, value| {
                    if let Some(extent) = declared.get(name) {
                        value.retain_declared_fields(extent);
                        true
                    } else {
                        false
                    }
                });
            }
            (Self::Union { tag, inner }, Extent::Union(arms)) => {
                if let Some(extent) = arms.get(tag) {
                    inner.retain_declared_fields(extent);
                }
            }
            (Self::Function(bindings), Extent::Function { codomain, .. }) => {
                for binding in bindings {
                    binding.output.retain_declared_fields(codomain);
                }
            }
            (value, Extent::Restricted { base, .. }) => value.retain_declared_fields(base),
            _ => {}
        }
    }

    pub fn as_bool(&self) -> bool {
        match self {
            Value::Bool(b) => *b,
            _ => panic!("Not bool: {self:?}"),
        }
    }

    pub fn as_int(&self) -> &Int {
        match self {
            Value::Int(i) => i,
            _ => panic!("Not int: {self:?}"),
        }
    }

    /// The `UInt` carrying the same number as `row`. Lossless: `usize` is at most 64 bits on
    /// every supported host.
    pub fn uint_from_row(row: RowIndex) -> Self {
        Value::UInt(uint_of_row(row))
    }

    /// The list index `at`: an `Int`.
    pub fn index(at: u64) -> Self {
        Value::Int(Int::from(at))
    }

    /// The position of this list index.
    ///
    /// # Panics
    ///
    /// Where this is no `Int` in `0..` ([`list_index`]).
    pub fn as_position(&self) -> u64 {
        list_index(self.as_int())
    }

    /// The list index of `row`: a list's key at that row.
    pub fn index_from_row(row: RowIndex) -> Self {
        Value::index(uint_of_row(row))
    }

    /// Whether a collection whose keys have the extent `key_extent` can hold this value as a key.
    /// A list holds only the indices from 0, so a checked lookup at a negative `Int` answers
    /// `none` at once.
    pub fn is_key_of(&self, key_extent: &Extent) -> bool {
        match (self, key_extent) {
            (value, Extent::Restricted { base, .. }) => value.is_key_of(base),
            (Value::Int(at), Extent::UIntRange(_)) => !at.is_negative(),
            (Value::Record(fields), Extent::Record(extents)) => {
                fields.iter().all(|(name, field)| {
                    extents
                        .get(name)
                        .is_none_or(|extent| field.is_key_of(extent))
                })
            }
            (Value::Union { tag, inner }, Extent::Union(arms)) => {
                arms.get(tag).is_none_or(|extent| inner.is_key_of(extent))
            }
            _ => true,
        }
    }

    pub fn as_uint(&self) -> u64 {
        match self {
            Value::UInt(i) => *i,
            _ => panic!("Not uint: {self:?}"),
        }
    }

    pub fn as_string(&self) -> &SmolStr {
        match self {
            Value::String(s) => s,
            _ => panic!("Not string: {self:?}"),
        }
    }

    pub fn as_function(&self) -> &Vec<FuncBinding> {
        match self {
            Value::Function(v) => v,
            _ => panic!("Not function: {self:?}"),
        }
    }

    /// This value with every collection's bindings in key order, at every depth.
    ///
    /// A collection is a map from its keys, so the order of its bindings states nothing. A sink
    /// fed by several workers merges each morsel's answer in the order the morsels land, so a
    /// reader of the output takes it in key order. A collection whose keys do not compare with
    /// one another keeps its order ([`keys_compare`]).
    pub fn in_key_order(self) -> Value {
        match self {
            Value::Function(bindings) => {
                let mut bindings: Vec<FuncBinding> = bindings
                    .into_iter()
                    .map(|binding| FuncBinding {
                        input: binding.input,
                        output: binding.output.in_key_order(),
                    })
                    .collect();
                if keys_compare(&bindings) {
                    bindings.sort_by(|a, b| {
                        a.input
                            .partial_cmp(&b.input)
                            .expect("`keys_compare` checked that every key compares")
                    });
                }
                Value::Function(bindings)
            }
            Value::Record(fields) => Value::Record(
                fields
                    .into_iter()
                    .map(|(name, field)| (name, field.in_key_order()))
                    .collect(),
            ),
            Value::Union { tag, inner } => Value::Union {
                tag,
                inner: Box::new(inner.in_key_order()),
            },
            scalar => scalar,
        }
    }
}

/// Whether the keys of `bindings` compare with one another, so sorting by key is a total order.
///
/// [`Value`]'s comparison is undefined for compute functions and for unlike record shapes. The
/// check compares each key with the first, which is complete for keys of one type. Union keys are
/// the exception: two keys whose tags both differ from the first key's tag are compared by
/// payload, which the check does not read. Such keys still compare where each arm of the union
/// stores one type. A collection's keys are values of its key type, which meets that bound.
fn keys_compare(bindings: &[FuncBinding]) -> bool {
    let Some(first) = bindings.first() else {
        return true;
    };
    bindings.iter().all(|binding| {
        binding.input.has_position_order() && binding.input.partial_cmp(&first.input).is_some()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::BaseType;
    use std::collections::HashMap;

    /// No key of a range's domain is a negative `Int`, in a record's fields and a variant's
    /// payload too, and off a range every `Int` is a key.
    #[test]
    fn a_negative_int_is_no_list_index() {
        use crate::ccl::{FieldKey, TagMap};
        let indices = Extent::all_indices();
        let ints = Extent::Base(BaseType::Int);
        assert!(Value::int(2).is_key_of(&indices));
        assert!(!Value::int(-1).is_key_of(&indices));
        assert!(!Value::int(-1).is_key_of(&Extent::restricted(indices.clone())));
        assert!(Value::int(-1).is_key_of(&ints));

        let pair = Extent::Record(HashMap::from([
            ("i".into(), indices.clone()),
            ("n".into(), ints),
        ]));
        let record = |i: Value| {
            Value::Record(HashMap::from([
                ("i".into(), i),
                ("n".into(), Value::int(-1)),
            ]))
        };
        assert!(record(Value::int(1)).is_key_of(&pair));
        assert!(!record(Value::int(-1)).is_key_of(&pair));

        let at = FieldKey::Name("at".into());
        let arms = Extent::Union(TagMap::from_arms(vec![(at.clone(), indices)]));
        let variant = |inner| Value::Union {
            tag: at.clone(),
            inner: Box::new(inner),
        };
        assert!(variant(Value::int(3)).is_key_of(&arms));
        assert!(!variant(Value::int(-3)).is_key_of(&arms));
    }

    /// `_1` and `_01` spell one position, so name breaks the tie, and the result is the same in
    /// either input order. `_2` before `_10` shows that position still orders first.
    #[test]
    fn fields_in_order_breaks_a_position_tie_by_name() {
        let ordered = |names: [&str; 4]| -> Vec<String> {
            let names = names.map(SmolStr::new);
            fields_in_order(&names)
                .into_iter()
                .map(ToString::to_string)
                .collect()
        };
        let expected = ["_01", "_1", "_2", "_10"];
        assert_eq!(ordered(["_10", "_1", "_2", "_01"]), expected);
        assert_eq!(ordered(["_01", "_2", "_1", "_10"]), expected);
    }

    // --- Display tests ---

    #[test]
    fn test_value_display_primitives() {
        assert_eq!(Value::int(42).to_string(), "42");
        assert_eq!(Value::int(-7).to_string(), "-7");
        assert_eq!(Value::UInt(3).to_string(), "u3");
        assert_eq!(Value::String("hello".into()).to_string(), "\"hello\"");
        assert_eq!(Value::Bool(true).to_string(), "true");
        assert_eq!(Value::Bool(false).to_string(), "false");
        assert_eq!(Value::Unit.to_string(), "()");
    }

    /// A variant value renders as the constructor that produced it, so a value
    /// read out of a tile and the term that built it read the same. The nullary
    /// constructor still shows its payload — a *value* always has one.
    #[test]
    fn test_value_display_union_is_the_constructor() {
        assert_eq!(
            Value::Union {
                tag: FieldKey::Name("commit".into()),
                inner: Box::new(Value::int(7)),
            }
            .to_string(),
            "`commit(7)"
        );
        assert_eq!(
            Value::Union {
                tag: FieldKey::Name("abort".into()),
                inner: Box::new(Value::Unit),
            }
            .to_string(),
            "`abort(())"
        );
    }

    #[test]
    fn test_value_display_function_positional() {
        // A list's indices are omitted.
        let f = Value::Function(vec![
            FuncBinding {
                input: Value::index(0),
                output: Value::String("a".into()),
            },
            FuncBinding {
                input: Value::index(1),
                output: Value::String("b".into()),
            },
        ]);
        assert_eq!(f.to_string(), r#"Function [ "a", "b" ]"#);
    }

    #[test]
    fn test_value_display_function_non_positional() {
        // Keys that are not a list's indices are shown.
        let f = Value::Function(vec![
            FuncBinding {
                input: Value::String("x -> z".into()),
                output: Value::int(1),
            },
            FuncBinding {
                input: Value::String("y".into()),
                output: Value::int(2),
            },
        ]);
        assert_eq!(f.to_string(), r#"Function [ "x -> z": 1, "y": 2 ]"#);
    }

    #[test]
    fn test_value_display_function_gap_in_indices() {
        // Indices 0 and 2 leave a gap, so the keys are shown.
        let f = Value::Function(vec![
            FuncBinding {
                input: Value::index(0),
                output: Value::int(10),
            },
            FuncBinding {
                input: Value::index(2),
                output: Value::int(20),
            },
        ]);
        assert_eq!(f.to_string(), "Function [ 0: 10, 2: 20 ]");
    }

    fn collection(bindings: impl IntoIterator<Item = (Value, Value)>) -> Value {
        Value::Function(
            bindings
                .into_iter()
                .map(|(input, output)| FuncBinding { input, output })
                .collect(),
        )
    }

    /// Key order sorts each collection by its keys at every depth, a union's keys by tag and then
    /// payload, and data-function keys by their internal position order.
    #[test]
    fn key_order_sorts_every_collection_by_its_keys() {
        let arm = |tag: usize, key: u64| Value::Union {
            tag: FieldKey::Index(tag),
            inner: Box::new(Value::UInt(key)),
        };
        let nested = collection([
            (
                Value::index(1),
                collection([
                    (Value::index(1), Value::int(4)),
                    (Value::index(0), Value::int(3)),
                ]),
            ),
            (
                Value::index(0),
                collection([(Value::index(0), Value::int(2))]),
            ),
        ]);
        assert_eq!(
            nested.in_key_order().to_string(),
            "Function [ Function [ 2 ], Function [ 3, 4 ] ]"
        );
        let union = collection([
            (arm(1, 0), Value::int(7)),
            (arm(0, 1), Value::int(4)),
            (arm(0, 0), Value::int(2)),
        ]);
        assert_eq!(
            union.in_key_order().to_string(),
            "Function [ `0(u0): 2, `0(u1): 4, `1(u0): 7 ]"
        );
        let by_function = collection([
            (collection([(Value::UInt(0), Value::int(1))]), Value::int(1)),
            (collection([]), Value::int(0)),
        ]);
        assert_eq!(
            by_function.in_key_order().as_function()[0].input,
            collection([]),
        );
    }

    #[test]
    fn collection_equality_and_hash_ignore_binding_order() {
        let a = collection([
            (Value::UInt(0), Value::int(1)),
            (Value::UInt(1), Value::int(2)),
        ]);
        let b = collection([
            (Value::UInt(1), Value::int(2)),
            (Value::UInt(0), Value::int(1)),
        ]);
        assert_eq!(a, b);
        assert_eq!(a.partial_cmp(&b), Some(Ordering::Equal));
        let mut index = HashMap::new();
        index.insert(a.clone(), 42);
        assert_eq!(index.get(&b), Some(&42));
        assert!(crate::interpreter::Predicate::point(a.clone()).contains(&b));
        let nested_a = collection([(a, Value::Bool(true))]);
        let nested_b = collection([(b, Value::Bool(true))]);
        assert_eq!(nested_a, nested_b);
        assert_eq!(nested_a.partial_cmp(&nested_b), Some(Ordering::Equal));
    }

    #[test]
    fn test_value_display_record() {
        let mut fields = HashMap::new();
        fields.insert("x".into(), Value::int(1));
        let r = Value::Record(fields);
        assert_eq!(r.to_string(), "{x: 1}");
    }

    // --- insert over a level ---

    /// The extent of `insert`'s `(collection, key, value)` argument over `Map(String, value)`.
    fn insert_argument(value: Extent) -> Extent {
        Extent::Record(HashMap::from([
            (
                tuple_field(0),
                Extent::Function {
                    domain: Box::new(Extent::Base(BaseType::String)),
                    codomain: Box::new(value.clone()),
                },
            ),
            (tuple_field(1), Extent::Base(BaseType::String)),
            (tuple_field(2), value),
        ]))
    }

    /// A list level of `Int`s: one row per group in `groups`.
    fn int_lists(groups: &[&[i64]]) -> Tile {
        let mut starts = Vec::new();
        let mut positions = Vec::new();
        let mut elements = Vec::new();
        for group in groups {
            starts.push(positions.len());
            positions.extend(0..uint_of_row(group.len()));
            elements.extend(group.iter().copied());
        }
        Tile::grouped(
            starts,
            Tile::Scalar(ColumnValue::UInts(positions)),
            Box::new(Tile::Scalar(ColumnValue::ints(elements))),
            crate::interpreter::Predicate::True,
            bit_set::BitSet::new(),
        )
    }

    /// `insert` over a collection whose values are themselves a level, `Map(String,
    /// List(Int))`: the written list replaces the row's list at a held key and is appended at
    /// a new one, and the lists below stay a level rather than a column of maps.
    #[test]
    fn apply_tile_writes_a_collection_valued_key() {
        // Row 0 is `{a: [1, 2]}`, row 1 is `{a: [3]}`.
        let level = Tile::grouped(
            vec![0, 1],
            Tile::Scalar(ColumnValue::Strings(vec!["a".into(), "a".into()])),
            Box::new(int_lists(&[&[1, 2], &[3]])),
            crate::interpreter::Predicate::True,
            bit_set::BitSet::new(),
        );
        let argument = Tile::record(HashMap::from([
            (tuple_field(0), level),
            // Row 0 writes `a := [7]`, which it holds; row 1 writes `b := [8, 9]`, which it
            // does not.
            (
                tuple_field(1),
                Tile::Scalar(ColumnValue::Strings(vec!["a".into(), "b".into()])),
            ),
            (tuple_field(2), int_lists(&[&[7], &[8, 9]])),
        ]));
        let list = Extent::Function {
            domain: Box::new(Extent::UInt),
            codomain: Box::new(Extent::Base(BaseType::Int)),
        };
        let Tile::DataFunction {
            row_starts,
            domain,
            codomain,
            ..
        } = FunctionDef::Insert.apply_tile(argument, &insert_argument(list))
        else {
            panic!("insert over a level yields a level")
        };
        assert_eq!(row_starts, vec![0, 1]);
        assert_eq!(
            domain,
            Box::new(Tile::Scalar(ColumnValue::Strings(vec![
                "a".into(),
                "a".into(),
                "b".into()
            ])))
        );
        assert_eq!(*codomain, int_lists(&[&[7], &[3], &[8, 9]]));
    }

    /// `insert(m, k, v)` over a collection carried as a **level**: each row's group gets
    /// `k` written, replacing the binding the row already holds and appending it where the
    /// row lacks one. The two rows differ in both, which is what pins the per-row fold.
    #[test]
    fn apply_tile_writes_its_key_in_every_row() {
        let level = Tile::grouped(
            vec![0, 2],
            Tile::Scalar(ColumnValue::Strings(vec![
                "a".into(),
                "b".into(),
                "a".into(),
            ])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2, 3]))),
            crate::interpreter::Predicate::True,
            bit_set::BitSet::new(),
        );
        let argument = Tile::record(HashMap::from([
            (tuple_field(0), level),
            // Row 0 writes `b`, which it holds; row 1 writes `c`, which it does not.
            (
                tuple_field(1),
                Tile::Scalar(ColumnValue::Strings(vec!["b".into(), "c".into()])),
            ),
            (
                tuple_field(2),
                Tile::Scalar(ColumnValue::ints(vec![20, 30])),
            ),
        ]));
        let Tile::DataFunction {
            row_starts,
            domain,
            codomain,
            ..
        } = FunctionDef::Insert.apply_tile(argument, &insert_argument(Extent::Base(BaseType::Int)))
        else {
            panic!("insert over a level yields a level")
        };
        assert_eq!(row_starts, vec![0, 2]);
        assert_eq!(
            domain,
            Box::new(Tile::Scalar(ColumnValue::Strings(vec![
                "a".into(),
                "b".into(),
                "a".into(),
                "c".into()
            ])))
        );
        assert_eq!(
            *codomain,
            Tile::Scalar(ColumnValue::ints(vec![1, 20, 3, 30]))
        );
    }

    /// `remove(m, k)` over a collection carried as a level: each row's group loses `k`'s
    /// binding where it holds one and is unchanged where it does not.
    #[test]
    fn apply_tile_removes_its_key_in_every_row() {
        let level = Tile::grouped(
            vec![0, 2],
            Tile::Scalar(ColumnValue::Strings(vec![
                "a".into(),
                "b".into(),
                "a".into(),
            ])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2, 3]))),
            crate::interpreter::Predicate::True,
            bit_set::BitSet::new(),
        );
        let argument = Tile::record(HashMap::from([
            (tuple_field(0), level),
            // Row 0 removes `a`, which it holds; row 1 removes `c`, which it does not.
            (
                tuple_field(1),
                Tile::Scalar(ColumnValue::Strings(vec!["a".into(), "c".into()])),
            ),
        ]));
        let Tile::DataFunction {
            row_starts,
            domain,
            codomain,
            ..
        } = FunctionDef::Remove.apply_tile(argument, &insert_argument(Extent::Base(BaseType::Int)))
        else {
            panic!("remove over a level yields a level")
        };
        assert_eq!(row_starts, vec![0, 1]);
        assert_eq!(
            domain,
            Box::new(Tile::Scalar(ColumnValue::Strings(vec![
                "b".into(),
                "a".into()
            ])))
        );
        assert_eq!(*codomain, Tile::Scalar(ColumnValue::ints(vec![2, 3])));
    }

    #[test]
    fn a_shared_map_keeps_each_version_through_insert_and_remove() {
        let initial = StoreRow::Snapshot([(Value::int(1), Value::int(10))].into_iter().collect());
        let snapshot = StoreRow::tile([initial]);
        let key = Tile::Scalar(ColumnValue::ints(vec![1]));
        let written = FunctionDef::Insert.apply(Tile::record(HashMap::from([
            (tuple_field(0), snapshot.clone()),
            (tuple_field(1), key.clone()),
            (tuple_field(2), Tile::Scalar(ColumnValue::ints(vec![20]))),
        ])));
        let removed = FunctionDef::Remove.apply(Tile::record(HashMap::from([
            (tuple_field(0), written.clone()),
            (tuple_field(1), key),
        ])));
        for (tile, expected) in [(snapshot, Some(10)), (written, Some(20)), (removed, None)] {
            let Some(StoreRow::Snapshot(root)) = tile.store_row(0) else {
                panic!("each edit preserves a root");
            };
            assert_eq!(root.get(&Value::int(1)).cloned(), expected.map(Value::int));
        }
    }

    /// `remove` over a column of map values drops the key's binding from each.
    #[test]
    fn remove_binding_drops_a_present_key_and_keeps_an_absent_one() {
        let map = Value::Function(vec![
            FuncBinding {
                input: Value::int(1),
                output: Value::int(10),
            },
            FuncBinding {
                input: Value::int(2),
                output: Value::int(20),
            },
        ]);
        assert_eq!(
            remove_binding(map.clone(), &Value::int(1)),
            Value::Function(vec![FuncBinding {
                input: Value::int(2),
                output: Value::int(20),
            }])
        );
        assert_eq!(remove_binding(map.clone(), &Value::int(7)), map);
    }
}
