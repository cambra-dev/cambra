//! Scalar values produced during interpretation: [`Value`] and the
//! [`FunctionDef`] descriptor for built-in computable functions.

use crate::interpreter::types::canonical;
use std::{cmp::Ordering, collections::HashMap, hash::Hash};

use intervalsets::Side;
use intervalsets::numeric::Domain;
use smol_str::SmolStr;

use crate::ccl::FieldKey;
use crate::interpreter::{
    BinOpKind, Extent, Tile, UnaryOpKind, apply_binop_column, apply_unaryop_column, tuple_field,
};
use crate::pretty_graph::fmt_binop;
use crate::util::fmt_record;

use super::{ColumnValue, FuncBinding, RowIndex, bindings_are_list, uint_of_row};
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
    /// `map_patch(base, over, puts)` — `over`'s map where it is `` `fired `` and `base` where it
    /// is `` `idle ``, with every binding of `puts` inserted in order
    /// ([`crate::ccl::Builtin::MapPatch`]). Pointwise over the tupled argument, as
    /// [`Self::Insert`] is.
    MapPatch,
}

/// A record's field names in the order its values compare and its rows enumerate: a tuple's,
/// `_0`, `_1`, …, by position, and named fields by name, an internal order (a record with
/// named fields has none in the language).
pub fn fields_in_order<'a>(names: impl IntoIterator<Item = &'a SmolStr>) -> Vec<&'a SmolStr> {
    let mut names: Vec<&SmolStr> = names.into_iter().collect();
    let position = |k: &SmolStr| k.strip_prefix('_').and_then(|i| i.parse::<usize>().ok());
    if names.iter().all(|k| position(k).is_some()) {
        names.sort_by_key(|k| position(k));
    } else {
        names.sort();
    }
    names
}

/// The order a declared nominal type's payload compares in: a record its declaration writes by
/// its fields in the order they are listed, a tuple by position, and anything else by
/// [`Value`]'s own comparison (`docs/chl-spec.md`, "Equality and order"). A value carries no
/// field order of its own, so the declaration's is recorded under its id
/// ([`crate::ccl::nominal::payload_order`]).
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
                let Some(reads) = program.input_views(input) else {
                    return Some(keep);
                };
                for (row, present) in keep.iter_mut().enumerate() {
                    *present = reads.iter().all(|v| v.has_value_at(row));
                }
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
            Self::Insert | Self::MapPatch => {
                let operands = [tuple_field(0), tuple_field(1), tuple_field(2)];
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
                        .map(|i| {
                            insert_binding(maps.index_at(i), keys.index_at(i), values.index_at(i))
                        })
                        .collect(),
                ))
            }
            (FunctionDef::MapPatch, Tile::Record { mut fields, .. }) => {
                let mut operand = |i: usize| {
                    materialize_collections(
                        fields
                            .remove(&tuple_field(i))
                            .unwrap_or_else(|| panic!("map_patch: no operand {i}")),
                    )
                };
                let (bases, overs, puts) = (operand(0), operand(1), operand(2));
                Tile::Scalar(ColumnValue::Variants(
                    (0..bases.len())
                        .map(|i| map_patch(bases.index_at(i), overs.index_at(i), puts.index_at(i)))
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
    /// Only [`Self::Insert`] and [`Self::MapPatch`] take a level-shaped argument: a keyed
    /// write's collection operand reaches it opened when the store read that produced it was,
    /// and a written value may be a collection. The rest read columns, and a level arriving at
    /// one is a defect rather than a case to cover.
    pub fn apply_tile(&self, input: Tile, argument_extent: &Extent) -> Tile {
        if !matches!(self, FunctionDef::Insert | FunctionDef::MapPatch) {
            panic!("{self} takes a column argument; a level reaching it is a shape error")
        }
        let opened = matches!(
            &input,
            Tile::Record { fields, .. }
                if fields.get(&tuple_field(0)).is_some_and(Tile::is_data_function)
        );
        // A level among the operands makes the result a level, one group per row. `map_patch`
        // computes each row's map whole, from every operand read as a cell, and so does
        // `insert` into a map held as a cell, such as the puts of a map a transaction keeps a
        // delta of (`crate::ccl::map_delta`); each then reopens its result. The caller has
        // kept the rows whose operands it can read (`Self::input_selection`).
        if matches!(self, FunctionDef::MapPatch) || !opened {
            let Tile::Record { absent, .. } = &input else {
                panic!("{self} takes a tupled argument, got {input:?}")
            };
            crate::interpreter::tile_operators::assert_no_absent_cells(absent);
            let cells = self.apply_selected(materialize_collections(input));
            let Some(extent) = argument_extent
                .record_fields()
                .and_then(|f| f.get(&tuple_field(0)))
            else {
                panic!("{self}'s argument is a tuple led by a map, got {argument_extent}")
            };
            return open_collections(&cells, extent);
        }
        let Tile::Record { mut fields, absent } = input else {
            panic!("insert takes the tupled `(collection, key, value)`, got {input:?}")
        };
        crate::interpreter::tile_operators::assert_no_absent_cells(&absent);
        let Some(Extent::Function {
            codomain: value_extent,
            ..
        }) = argument_extent
            .record_fields()
            .and_then(|f| f.get(&tuple_field(0)))
        else {
            panic!("insert's argument is `(collection, key, value)`, got {argument_extent}")
        };
        let collection = fields
            .remove(&tuple_field(0))
            .expect("insert: no collection");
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
        let new_values = open_collections(
            &materialize_collections(fields.remove(&tuple_field(2)).expect("insert: no value")),
            value_extent,
        );
        let rows = collection.rows();
        assert_eq!(
            new_keys.len(),
            rows,
            "insert writes one key in each row of the collection it is handed"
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

/// `base`, or the map `over` holds where it is `` `fired ``, with each binding of `puts` written
/// into it in order ([`FunctionDef::MapPatch`]).
pub(crate) fn map_patch(base: Value, over: Value, puts: Value) -> Value {
    let Value::Union { tag, inner } = over else {
        panic!("map_patch: `over` is a tap, got {over:?}")
    };
    let start = match tag {
        FieldKey::Name(name) if name == crate::ccl::V_FIRED => *inner,
        _ => base,
    };
    let Value::Function(puts) = puts else {
        panic!("map_patch: the puts operand is not a function value, got {puts:?}");
    };
    put_bindings(start, &puts)
}

/// `m` with each of `puts` written into it: a key `m` holds keeps its position and takes the
/// value of its last put, and a new key appends at its first put with the value of its last.
pub(crate) fn put_bindings(m: Value, puts: &[FuncBinding]) -> Value {
    if puts.is_empty() {
        return m;
    }
    let Value::Function(mut bindings) = m else {
        panic!("put_bindings: the collection operand is not a function value, got {m:?}");
    };
    // The last put of each key, by key: the value that key ends with.
    let mut last: HashMap<&Value, &Value> = puts.iter().map(|p| (&p.input, &p.output)).collect();
    for binding in bindings.iter_mut() {
        if let Some(value) = last.remove(&binding.input) {
            binding.output = value.clone();
        }
    }
    // The keys `m` lacked append in the order of their first put.
    for put in puts {
        if let Some(value) = last.remove(&put.input) {
            bindings.push(FuncBinding {
                input: put.input.clone(),
                output: value.clone(),
            });
        }
    }
    Value::Function(bindings)
}

/// `m` with `key` bound to `value` — replacing an existing binding, appending a new one.
///
/// A map value is a [`Value::Function`] binding list, so a key is present at most once and
/// replacement is positional. A non-function `m` is a shape error the type system rules out.
fn insert_binding(m: Value, key: Value, value: Value) -> Value {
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

impl std::fmt::Display for FunctionDef {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            FunctionDef::UnaryOp(op) => write!(f, "UnaryOp({op:?})"),
            FunctionDef::Primitive(p) => write!(f, "{}", p.spelling()),
            FunctionDef::BinOp(op) => write!(f, "BinOp({})", fmt_binop(op)),
            FunctionDef::Scalar(program) => write!(f, "Scalar({program})"),
            FunctionDef::RecordField(field) => write!(f, ".{field}"),
            FunctionDef::Insert => write!(f, "insert"),
            FunctionDef::MapPatch => write!(f, "map_patch"),
        }
    }
}

/// The encoding of [`Value::ComputableFunction`]'s compiled function, which has none: both
/// directions fail. It stands in the variant's field rather than skipping the variant, because a
/// skipped variant shifts the indices of the variants after it on decoding and not on encoding.
mod no_encoding {
    use serde::{Deserializer, Serializer, de::Error as _, ser::Error as _};

    use super::FunctionDef;

    pub(super) fn serialize<S: Serializer>(_: &FunctionDef, _: S) -> Result<S::Ok, S::Error> {
        Err(S::Error::custom("a compiled function has no encoding"))
    }

    pub(super) fn deserialize<'de, D: Deserializer<'de>>(_: D) -> Result<FunctionDef, D::Error> {
        Err(D::Error::custom("a compiled function has no encoding"))
    }
}

/// Values in CCL
#[derive(Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Value {
    Int(i64),
    UInt(u64),
    String(SmolStr),
    Bool(bool),
    Unit,
    /// A function value (collection of bindings)
    Function(Vec<FuncBinding>),
    /// A record value
    Record(#[serde(serialize_with = "canonical::map_by_key")] HashMap<SmolStr, Value>),
    /// A compiled function, which has no encoding: a checkpoint holding one fails to encode
    /// ([`checkpoint::encode`](crate::interpreter::tile_operators::checkpoint::encode)).
    ComputableFunction(#[serde(with = "no_encoding")] FunctionDef),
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
}

impl Hash for Value {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            Value::Int(i) => i.hash(state),
            Value::UInt(i) => i.hash(state),
            Value::String(s) => s.hash(state),
            Value::Bool(b) => b.hash(state),
            Value::Unit => {}
            Value::Function(bindings) => bindings.hash(state),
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
                            FieldKey::Name(label) if let Some(decl) = label.decl() => {
                                crate::ccl::nominal::payload_order(decl, label.name())
                                    .map(|order| order.compare(inner, o_inner))
                            }
                            _ => inner.partial_cmp(o_inner),
                        }
                    })
                } else {
                    None
                }
            }
            _ => todo!("Ordering not implemented yet: {self:?}"),
        }
    }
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
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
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
#[derive(Clone, Debug, PartialEq, Eq, Hash, Default, serde::Serialize, serde::Deserialize)]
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
            Value::Int(i) => write!(f, "{i}"),
            Value::UInt(i) => write!(f, "u{i}"),
            Value::String(s) => write!(f, "\"{s}\""),
            Value::Bool(b) => write!(f, "{b}"),
            Value::Unit => write!(f, "()"),
            Value::Function(bindings) => {
                // If inputs are exactly u0..uN, omit them for readability.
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
            (Value::Int(i), Side::Left) => i.checked_sub(1).map(Value::from),
            (Value::Int(i), Side::Right) => i.checked_add(1).map(Value::from),
            (Value::UInt(i), Side::Left) => i.checked_sub(1).map(Value::from),
            (Value::UInt(i), Side::Right) => i.checked_add(1).map(Value::from),
            _ => None,
        }
    }
}

impl From<i64> for Value {
    fn from(v: i64) -> Self {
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
    pub fn as_bool(&self) -> bool {
        match self {
            Value::Bool(b) => *b,
            _ => panic!("Not bool: {self:?}"),
        }
    }

    pub fn as_int(&self) -> i64 {
        match self {
            Value::Int(i) => *i,
            _ => panic!("Not int: {self:?}"),
        }
    }

    /// The `UInt` carrying the same number as `row`. Lossless: `usize` is at most 64 bits on
    /// every supported host.
    pub fn uint_from_row(row: RowIndex) -> Self {
        Value::UInt(uint_of_row(row))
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
    /// fed by several workers merges each package's answer in the order the packages land, so a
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
/// [`Value`]'s comparison is defined for no function, and for records only of one field set. The
/// check compares each key with the first, which is complete for keys of one type. Union keys are
/// the exception: two keys whose tags both differ from the first key's tag are compared by
/// payload, which the check does not read. Such keys still compare where each arm of the union
/// stores one type. A collection's keys are values of its key type, which meets that bound.
fn keys_compare(bindings: &[FuncBinding]) -> bool {
    fn orderable(value: &Value) -> bool {
        match value {
            Value::Function(_) | Value::ComputableFunction(_) => false,
            Value::Record(fields) => fields.values().all(orderable),
            Value::Union { inner, .. } => orderable(inner),
            _ => true,
        }
    }
    let Some(first) = bindings.first() else {
        return true;
    };
    bindings.iter().all(|binding| {
        orderable(&binding.input) && binding.input.partial_cmp(&first.input).is_some()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::BaseType;
    use std::collections::HashMap;

    // --- Display tests ---

    #[test]
    fn test_value_display_primitives() {
        assert_eq!(Value::Int(42).to_string(), "42");
        assert_eq!(Value::Int(-7).to_string(), "-7");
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
                inner: Box::new(Value::Int(7)),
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
        // Inputs are u0, u1, u2 — should be omitted.
        let f = Value::Function(vec![
            FuncBinding {
                input: Value::UInt(0),
                output: Value::String("a".into()),
            },
            FuncBinding {
                input: Value::UInt(1),
                output: Value::String("b".into()),
            },
        ]);
        assert_eq!(f.to_string(), r#"Function [ "a", "b" ]"#);
    }

    #[test]
    fn test_value_display_function_non_positional() {
        // Inputs are not u0..uN — should be shown explicitly.
        let f = Value::Function(vec![
            FuncBinding {
                input: Value::String("x -> z".into()),
                output: Value::Int(1),
            },
            FuncBinding {
                input: Value::String("y".into()),
                output: Value::Int(2),
            },
        ]);
        assert_eq!(f.to_string(), r#"Function [ "x -> z": 1, "y": 2 ]"#);
    }

    #[test]
    fn test_value_display_function_gap_in_indices() {
        // u0, u2 — not contiguous, so inputs should be shown.
        let f = Value::Function(vec![
            FuncBinding {
                input: Value::UInt(0),
                output: Value::Int(10),
            },
            FuncBinding {
                input: Value::UInt(2),
                output: Value::Int(20),
            },
        ]);
        assert_eq!(f.to_string(), "Function [ u0: 10, u2: 20 ]");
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
    /// payload, and leaves a collection keyed by functions as it is.
    #[test]
    fn key_order_sorts_every_collection_by_its_keys() {
        let arm = |tag: usize, key: u64| Value::Union {
            tag: FieldKey::Index(tag),
            inner: Box::new(Value::UInt(key)),
        };
        let nested = collection([
            (
                Value::UInt(1),
                collection([
                    (Value::UInt(1), Value::Int(4)),
                    (Value::UInt(0), Value::Int(3)),
                ]),
            ),
            (
                Value::UInt(0),
                collection([(Value::UInt(0), Value::Int(2))]),
            ),
        ]);
        assert_eq!(
            nested.in_key_order().to_string(),
            "Function [ Function [ 2 ], Function [ 3, 4 ] ]"
        );
        let union = collection([
            (arm(1, 0), Value::Int(7)),
            (arm(0, 1), Value::Int(4)),
            (arm(0, 0), Value::Int(2)),
        ]);
        assert_eq!(
            union.in_key_order().to_string(),
            "Function [ `0(u0): 2, `0(u1): 4, `1(u0): 7 ]"
        );
        let by_function = collection([
            (collection([(Value::UInt(0), Value::Int(1))]), Value::Int(1)),
            (collection([]), Value::Int(0)),
        ]);
        assert_eq!(by_function.clone().in_key_order(), by_function);
    }

    #[test]
    fn test_value_display_record() {
        let mut fields = HashMap::new();
        fields.insert("x".into(), Value::Int(1));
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
            Box::new(Tile::Scalar(ColumnValue::Ints(elements))),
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
            domain: Box::new(Extent::Base(BaseType::UInt)),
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
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![1, 2, 3]))),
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
                Tile::Scalar(ColumnValue::Ints(vec![20, 30])),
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
            Tile::Scalar(ColumnValue::Ints(vec![1, 20, 3, 30]))
        );
    }
}
