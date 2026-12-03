//! Primitive operator: a std primitive ([`crate::primitive`]) applied to one column per parameter.
//!
//! A primitive of one parameter takes its argument's column. One of several takes the tuple of its
//! arguments, a record column whose fields `_0`, `_1`, … hold the parameters in order.
//!
//! Each primitive has its own loop, which maps the primitive's [`row`] function over its
//! operands' typed views and appends the results to a typed column. The primitive and the
//! columns' types are matched once per call, as a binary operation's are (`apply_binop_views`).
//! The unfused operator calls [`apply_primitive_views`] once on whole columns
//! ([`apply_primitive_column`]), and a scalar program calls it once per block.

use smol_str::SmolStr;

use crate::ccl::{FieldKey, Label, TagMap, V_NONE, V_SOME};
use crate::int::Int;
use crate::primitive::{Primitive, ResultType, ScalarType, row};
use crate::view::Iter;
use itertools::Either;

use super::{ColumnValue, ColumnView, Tile, UnionArm, tuple_field};

/// The empty column of `p`'s results: a column of its result's base type, or for an `Option` a
/// union of the arms `none`, holding `Unit`, and `some`, holding the base type.
pub fn primitive_result_column(p: Primitive) -> Tile {
    match p.signature().result {
        ResultType::Base(t) => base_column(t),
        ResultType::Option(t) => Tile::Union(TagMap::from_arms(vec![
            (
                FieldKey::Name(V_NONE),
                UnionArm::new(Vec::new(), Tile::Scalar(ColumnValue::Units(0))),
            ),
            (
                FieldKey::Name(V_SOME),
                UnionArm::new(Vec::new(), base_column(t)),
            ),
        ])),
    }
}

/// The empty column of the base type `t`.
fn base_column(t: ScalarType) -> Tile {
    match t {
        ScalarType::Int => Tile::Scalar(ColumnValue::Ints(Vec::new())),
        ScalarType::Bool => Tile::Scalar(ColumnValue::Bools(Vec::new())),
        ScalarType::String => Tile::Scalar(ColumnValue::Strings(Vec::new())),
    }
}

/// The values of an operand of type `String`. Lowering checks each declaration against its
/// primitive's signature, so an operand of another type is a compiler defect.
fn strings<'a>(operand: &ColumnView<'a>) -> Iter<'a, SmolStr> {
    match operand {
        ColumnView::Strings(values) => values.iter(),
        other => panic!("a `String` parameter reads a column of `String`, got {other:?}"),
    }
}

/// The values of an operand of type `Int`, as [`strings`] reads a `String` one: a machine
/// integer made an [`Int`] without allocating, or a `BigInts` column's value shared.
fn ints<'a>(operand: &ColumnView<'a>) -> impl Iterator<Item = Int> + 'a {
    match operand {
        ColumnView::Ints(values) => Either::Left(values.iter().map(|&n| Int::small(n))),
        ColumnView::BigInts(values) => Either::Right(values.iter().cloned()),
        other => panic!("an `Int` parameter reads a column of `Int`, got {other:?}"),
    }
}

/// The values of an operand of the saturating kind, each clamped to `i64`
/// ([`Int::saturating_i64`]): a machine integer is its own clamp.
fn saturating_ints<'a>(operand: &ColumnView<'a>) -> impl Iterator<Item = i64> + 'a {
    match operand {
        ColumnView::Ints(values) => Either::Left(values.iter().copied()),
        ColumnView::BigInts(values) => Either::Right(values.iter().map(Int::saturating_i64)),
        other => panic!("an `Int` parameter reads a column of `Int`, got {other:?}"),
    }
}

/// Append `values` to `out`, a column of `String`.
fn extend_strings(out: &mut Tile, values: impl IntoIterator<Item = SmolStr>) {
    match out {
        Tile::Scalar(ColumnValue::Strings(column)) => column.extend(values),
        other => panic!("a `String` result is appended to a column of `String`, got {other:?}"),
    }
}

/// Append `values` to `out`, a column of `Int`, which [`Tile::extend_ints`] keeps a column of
/// machine integers while they fit. A row function answers an `i64` or an [`Int`].
fn extend_ints<U: Into<Int>>(out: &mut Tile, values: impl IntoIterator<Item = U>) {
    out.extend_ints(values.into_iter().map(Into::into));
}

/// Append `values` to `out`, a column of `Bool`.
fn extend_bools(out: &mut Tile, values: impl IntoIterator<Item = bool>) {
    match out {
        Tile::Scalar(ColumnValue::Bools(column)) => column.extend(values),
        other => panic!("a `Bool` result is appended to a column of `Bool`, got {other:?}"),
    }
}

/// The arm `tag` of the union column `arms`, which [`primitive_result_column`] built with every
/// arm of the result's type.
fn arm(arms: &mut TagMap<UnionArm>, tag: Label) -> &mut UnionArm {
    let tag = FieldKey::Name(tag);
    arms.get_mut(&tag)
        .unwrap_or_else(|| panic!("an `Option` column has the arm {tag}"))
}

/// Append one row per value of `values` to `out`, a column of `Option` of a base type: `some`
/// holding the value where there is one, and `none` elsewhere. `extend` appends values to
/// `some`'s column, as [`extend_ints`] does for `Option(Int)`.
///
/// The new rows are numbered from `out`'s length, as appending to a union column numbers them. A
/// program's output holding earlier blocks numbers a block's rows by their input positions, and an
/// empty column numbers them from `0`.
fn extend_options<T>(
    out: &mut Tile,
    values: impl Iterator<Item = Option<T>>,
    extend: impl FnOnce(&mut Tile, Vec<T>),
) {
    let first = out.len();
    let Tile::Union(arms) = out else {
        panic!("an `Option` result is appended to a union column, got {out:?}")
    };
    let (mut present, mut values_present, mut absent) = (Vec::new(), Vec::new(), Vec::new());
    for (row, value) in (first..).zip(values) {
        match value {
            Some(value) => {
                present.push(row);
                values_present.push(value);
            }
            None => absent.push(row),
        }
    }
    arm(arms, V_SOME).extend_rows(present, |column| extend(column, values_present));
    let absences = absent.len();
    arm(arms, V_NONE).extend_rows(absent, |column| match column {
        Tile::Scalar(ColumnValue::Units(len)) => *len += absences,
        other => panic!("`none` holds a column of `Unit`, got {other:?}"),
    });
}

/// Apply `p` to `operands`, one view per parameter in order, appending one result per row to
/// `out`, a column of `p`'s result type ([`primitive_result_column`]).
///
/// Only co-present rows combine, as for a binary operation (`apply_binop_views`): the result has
/// one row per row of the operands' common prefix.
pub fn apply_primitive_views(p: Primitive, operands: &[ColumnView<'_>], out: &mut Tile) {
    macro_rules! input {
        (String, $arg:ident) => {
            strings($arg).map(SmolStr::as_str)
        };
        (Int, $arg:ident) => {
            ints($arg)
        };
        (SaturatingInt, $arg:ident) => {
            saturating_ints($arg)
        };
    }
    // An exact `Int` parameter's row function borrows the value.
    macro_rules! arg {
        (Int, $value:ident) => {
            &$value
        };
        ($kind:ident, $value:ident) => {
            $value
        };
    }
    macro_rules! extend {
        (String) => {
            extend_strings
        };
        (Int) => {
            extend_ints
        };
        (Bool) => {
            extend_bools
        };
    }
    macro_rules! append {
        (Base, $ty:ident, $values:expr) => {
            extend!($ty)(out, $values)
        };
        (Option, $ty:ident, $values:expr) => {
            extend_options(out, $values, |column, values| extend!($ty)(column, values))
        };
    }
    macro_rules! apply {
        ($func:ident, $a:ident: $at:ident) => {
            input!($at, $a).map(|a| row::$func(arg!($at, a)))
        };
        ($func:ident, $a:ident: $at:ident, $b:ident: $bt:ident) => {
            input!($at, $a)
                .zip(input!($bt, $b))
                .map(|(a, b)| row::$func(arg!($at, a), arg!($bt, b)))
        };
        ($func:ident, $a:ident: $at:ident, $b:ident: $bt:ident, $c:ident: $ct:ident) => {
            input!($at, $a)
                .zip(input!($bt, $b))
                .zip(input!($ct, $c))
                .map(|((a, b), c)| row::$func(arg!($at, a), arg!($bt, b), arg!($ct, c)))
        };
    }
    macro_rules! dispatch {
        ($($variant:ident, $module:literal, $name:literal, $func:ident($($arg:ident: $ty:ident),*) -> $kind:ident($result:ident);)*) => {
            match p {
                $(Primitive::$variant => {
                    let [$($arg),*] = operands else {
                        panic!("{p:?} expects {} operands, got {}", p.arity(), operands.len())
                    };
                    append!($kind, $result, apply!($func, $($arg: $ty),*));
                },)*
            }
        }
    }
    crate::primitive::primitives!(dispatch);
}

/// Apply `p` to the column of its argument, into a newly allocated column of its result type: the
/// argument itself for one parameter, and the record column of the tuple of the arguments for
/// several.
pub fn apply_primitive_column(p: Primitive, argument: &Tile) -> Tile {
    let columns: Vec<&Tile> = match (p.arity(), argument) {
        (1, column) => vec![column],
        (n, Tile::Record { fields, .. }) => (0..n)
            .map(|i| {
                fields
                    .get(&tuple_field(i))
                    .unwrap_or_else(|| panic!("{p:?}'s argument has no field `_{i}`"))
            })
            .collect(),
        (_, other) => panic!("{p:?} takes the tuple of its arguments, got {other:?}"),
    };
    let views: Vec<ColumnView<'_>> = columns
        .iter()
        .map(|column| {
            column
                .view()
                .unwrap_or_else(|| panic!("{p:?}'s argument {column:?} is a column of a base type"))
        })
        .collect();
    let mut out = primitive_result_column(p);
    apply_primitive_views(p, &views, &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::view::View;

    fn strings(values: &[&str]) -> Tile {
        Tile::Scalar(ColumnValue::Strings(
            values.iter().map(SmolStr::new).collect(),
        ))
    }

    /// The `Option(Int)` column holding `some` at the rows `present` with `payloads`, and `none`
    /// at the rows `absent`.
    fn options(present: Vec<usize>, payloads: Vec<i64>, absent: Vec<usize>) -> Tile {
        let absences = absent.len();
        Tile::Union(TagMap::from_arms(vec![
            (
                FieldKey::Name(V_NONE),
                UnionArm::new(absent, Tile::Scalar(ColumnValue::Units(absences))),
            ),
            (
                FieldKey::Name(V_SOME),
                UnionArm::new(present, Tile::Scalar(ColumnValue::Ints(payloads))),
            ),
        ]))
    }

    #[test]
    fn every_primitive_matches_its_registered_signature() {
        use crate::interpreter::Value;
        use crate::primitive::{ScalarResult, ScalarValue};
        let value = |s| match s {
            ScalarValue::Int(n) => Value::Int(n),
            ScalarValue::Bool(b) => Value::Bool(b),
            ScalarValue::String(s) => Value::String(s),
        };
        for &p in Primitive::ALL {
            let args = p
                .signature()
                .params
                .iter()
                .map(|t| match t {
                    ScalarType::Int => ScalarValue::Int(Int::small(2)),
                    ScalarType::Bool => ScalarValue::Bool(true),
                    ScalarType::String => ScalarValue::String("7".into()),
                })
                .collect::<Vec<_>>();
            let answer = match p.evaluate(&args).expect("registered primitive has a value") {
                ScalarResult::Base(v) => value(v),
                ScalarResult::Option(Some(v)) => Value::Union {
                    tag: FieldKey::Name(V_SOME),
                    inner: Box::new(value(v)),
                },
                ScalarResult::Option(None) => Value::Union {
                    tag: FieldKey::Name(V_NONE),
                    inner: Box::new(Value::Unit),
                },
            };
            let mut columns = args
                .into_iter()
                .map(|arg| Tile::single(value(arg)))
                .collect::<Vec<_>>();
            let argument = if columns.len() == 1 {
                columns.pop().unwrap()
            } else {
                Tile::record(
                    columns
                        .into_iter()
                        .enumerate()
                        .map(|(i, col)| (tuple_field(i), col))
                        .collect(),
                )
            };
            let result = apply_primitive_column(p, &argument);
            assert_eq!(result.empty_like(), primitive_result_column(p), "{p:?}");
            assert_eq!(result.index_at(0), answer, "{p:?}");
        }
    }

    /// One parameter reads the argument's column itself.
    #[test]
    fn one_parameter_reads_its_column() {
        let out = apply_primitive_column(Primitive::StringLen, &strings(&["", "ab", "héllo"]));
        assert_eq!(out, Tile::Scalar(ColumnValue::Ints(vec![0, 2, 5])));
    }

    /// Several parameters read the fields of the tuple's record column, by position.
    #[test]
    fn several_parameters_read_the_tuples_fields() {
        let argument = Tile::record(
            [
                (tuple_field(0), strings(&["a-b", "xx"])),
                (tuple_field(1), strings(&["-", "x"])),
                (tuple_field(2), strings(&["+", ""])),
            ]
            .into_iter()
            .collect(),
        );
        let out = apply_primitive_column(Primitive::StringReplace, &argument);
        assert_eq!(out, strings(&["a+b", ""]));
    }

    /// A constant operand holds one value for every row.
    #[test]
    fn a_constant_operand_repeats() {
        let words = ["apple", "banana", "avocado"].map(SmolStr::new);
        let prefix = SmolStr::new("a");
        let mut out = primitive_result_column(Primitive::StringStartsWith);
        apply_primitive_views(
            Primitive::StringStartsWith,
            &[
                ColumnView::Strings(View::Slice(&words)),
                ColumnView::Strings(View::repeated(&prefix, 3)),
            ],
            &mut out,
        );
        assert_eq!(
            out,
            Tile::Scalar(ColumnValue::Bools(vec![true, false, true]))
        );
    }

    /// An `Option` result is a union column: `some` at the rows that parse, holding their values,
    /// and `none` at the rest.
    #[test]
    fn an_option_is_a_union_column() {
        let out =
            apply_primitive_column(Primitive::StringParseInt, &strings(&["1", "x", " -2 ", ""]));
        assert_eq!(out, options(vec![0, 2], vec![1, -2], vec![1, 3]));
    }

    /// An `Option(String)` result holds its strings in `some`'s column.
    #[test]
    fn an_option_of_a_string_is_a_union_column() {
        let out = apply_primitive_column(
            Primitive::StringFromCodePoint,
            &Tile::Scalar(ColumnValue::Ints(vec![-1, 97, 0xd800, 0xe9])),
        );
        let expected = Tile::Union(TagMap::from_arms(vec![
            (
                FieldKey::Name(V_NONE),
                UnionArm::new(vec![0, 2], Tile::Scalar(ColumnValue::Units(2))),
            ),
            (
                FieldKey::Name(V_SOME),
                UnionArm::new(vec![1, 3], strings(&["a", "é"])),
            ),
        ]));
        assert_eq!(out, expected);
    }

    /// A second call numbers its rows after the first's, as a program's blocks append to its
    /// output.
    #[test]
    fn appended_rows_follow_the_column() {
        let (first, second) = (["7", "-"].map(SmolStr::new), ["?", "8"].map(SmolStr::new));
        let mut out = primitive_result_column(Primitive::StringParseInt);
        for block in [&first, &second] {
            apply_primitive_views(
                Primitive::StringParseInt,
                &[ColumnView::Strings(View::Slice(block))],
                &mut out,
            );
        }
        assert_eq!(out, options(vec![0, 3], vec![7, 8], vec![1, 2]));
    }
}
