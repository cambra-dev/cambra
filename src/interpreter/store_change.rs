//! A changelog entry replaces a value or updates selected fields and map entries.

use std::borrow::Cow;

use crate::ccl::{FieldKey, Label, TagMap};
use crate::interpreter::{BaseType, Extent, FuncBinding, Value, types::Change};

const REPLACE: Label = Label::fixed("__store_replace");
const ENTRIES: Label = Label::fixed("__store_entries");
const FIELDS: Label = Label::fixed("__store_fields");
const REMOVE: Label = Label::fixed("__store_remove");

impl Change {
    pub(super) fn bindings(bindings: Vec<(Value, Option<Value>)>) -> Self {
        Self::Entries(
            bindings
                .into_iter()
                .map(|(key, value)| (key, value.map_or(Self::Remove, Self::Replace)))
                .collect(),
        )
    }

    /// A lookup needs only the edits to its entry since its last replacement or removal.
    #[cfg(test)]
    pub(super) fn lookup<'a>(
        changes: impl Iterator<Item = &'a Self>,
        seed: Option<&Value>,
        key: &Value,
    ) -> Option<Value> {
        let mut pending = Vec::new();
        let mut base = seed;
        for change in changes {
            match change {
                Self::Replace(map) => {
                    base = map_entry(map, key);
                    break;
                }
                Self::Entries(edits) => match edits.get(key) {
                    None => continue,
                    Some(Self::Remove) => {
                        base = None;
                        break;
                    }
                    Some(edit) => {
                        pending.push(Cow::Borrowed(edit));
                        if matches!(edit, Self::Replace(_)) {
                            break;
                        }
                    }
                },
                _ => unreachable!("a map history contains replacements and entry edits"),
            }
        }
        Self::fold(pending.into_iter(), || base.cloned())
    }

    /// Read newest first up to the first replacement. Only its later edits
    /// contribute to the value.
    pub(super) fn fold<'a>(
        changes: impl Iterator<Item = Cow<'a, Self>>,
        seed: impl FnOnce() -> Option<Value>,
    ) -> Option<Value> {
        let mut pending = Vec::new();
        let mut replacement = None;
        for change in changes {
            match change {
                Cow::Owned(Self::Replace(value)) => {
                    replacement = Some(value);
                    break;
                }
                Cow::Borrowed(Self::Replace(value)) => {
                    replacement = Some(value.clone());
                    break;
                }
                change => pending.push(change),
            }
        }
        pending
            .into_iter()
            .rev()
            .fold(replacement.or_else(seed), |value, change| {
                Some(
                    change
                        .into_owned()
                        .apply(value)
                        .expect("a committed edit has a compatible base"),
                )
            })
    }

    /// Each edited field has zero or one change. A map entry can also be removed.
    pub(super) fn extent(value: &Extent) -> Extent {
        Self::edit_extent(value, false)
    }

    fn edit_extent(value: &Extent, entry: bool) -> Extent {
        let mut arms = vec![(FieldKey::Name(REPLACE), value.clone())];
        if entry {
            arms.push((FieldKey::Name(REMOVE), Extent::Base(BaseType::Unit)));
        }
        match value {
            Extent::Function { domain, codomain } => arms.push((
                FieldKey::Name(ENTRIES),
                Extent::Function {
                    domain: domain.clone(),
                    codomain: Box::new(Self::edit_extent(codomain, true)),
                },
            )),
            Extent::Record(fields) => arms.push((
                FieldKey::Name(FIELDS),
                Extent::Record(
                    fields
                        .iter()
                        .map(|(name, ty)| {
                            (
                                name.clone(),
                                Extent::Function {
                                    domain: Box::new(Extent::Base(BaseType::Unit)),
                                    codomain: Box::new(Self::extent(ty)),
                                },
                            )
                        })
                        .collect(),
                ),
            )),
            // The payload can have a tag spelled like any of our edit tags.
            Extent::Union(_) => {}
            _ if !entry => return value.clone(),
            _ => {}
        }
        Extent::Union(TagMap::from_arms(arms))
    }

    /// The inspector and generic value readers ask for one change at a time.
    /// Only fields affected by the change occur in the result.
    pub(crate) fn sparse_value(&self) -> Value {
        match self {
            Self::Replace(v @ (Value::Function(_) | Value::Record(_) | Value::Union { .. })) => {
                tagged(REPLACE, v.clone())
            }
            Self::Replace(v) => v.clone(),
            Self::Remove => tagged(REMOVE, Value::Unit),
            Self::Entries(entries) => tagged(
                ENTRIES,
                Value::Function(
                    entries
                        .iter()
                        .map(|(input, edit)| FuncBinding {
                            input: input.clone(),
                            output: edit.sparse_value(),
                        })
                        .collect(),
                ),
            ),
            Self::Fields(fields) => tagged(
                FIELDS,
                Value::Record(
                    fields
                        .iter()
                        .map(|(key, edit)| {
                            (
                                key.clone(),
                                Value::Function(vec![FuncBinding {
                                    input: Value::Unit,
                                    output: edit.sparse_value(),
                                }]),
                            )
                        })
                        .collect(),
                ),
            ),
        }
    }

    pub(super) fn to_tile(&self, value: &Extent) -> Value {
        self.encode_edit(value, false)
    }

    fn encode_edit(&self, value: &Extent, entry: bool) -> Value {
        match (self, value) {
            (Self::Replace(v), _)
                if entry
                    || matches!(
                        value,
                        Extent::Function { .. } | Extent::Record(_) | Extent::Union(_)
                    ) =>
            {
                tagged(REPLACE, v.clone())
            }
            (Self::Replace(v), _) => v.clone(),
            (Self::Remove, _) if entry => tagged(REMOVE, Value::Unit),
            (Self::Entries(edits), Extent::Function { codomain, .. }) => tagged(
                ENTRIES,
                Value::Function(
                    edits
                        .iter()
                        .map(|(key, edit)| FuncBinding {
                            input: key.clone(),
                            output: edit.encode_edit(codomain, true),
                        })
                        .collect(),
                ),
            ),
            (Self::Fields(edits), Extent::Record(fields)) => {
                assert!(
                    edits.keys().all(|key| fields.contains_key(key)),
                    "a field change names a field of the stored record"
                );
                tagged(
                    FIELDS,
                    Value::Record(
                        fields
                            .iter()
                            .map(|(key, ty)| {
                                let edit = edits.get(key).map(|child| FuncBinding {
                                    input: Value::Unit,
                                    output: child.to_tile(ty),
                                });
                                (key.clone(), Value::Function(edit.into_iter().collect()))
                            })
                            .collect(),
                    ),
                )
            }
            _ => unreachable!("a projected change matches its store slot"),
        }
    }

    pub(super) fn from_tile(value: Value) -> Self {
        let Value::Union {
            tag: FieldKey::Name(tag),
            inner,
        } = value
        else {
            return Self::Replace(value);
        };
        if tag == REPLACE {
            Self::Replace(*inner)
        } else if tag == REMOVE {
            Self::Remove
        } else if tag == ENTRIES {
            let Value::Function(rows) = *inner else {
                unreachable!("entry edits are keyed by map entry")
            };
            Self::Entries(
                rows.into_iter()
                    .map(|row| (row.input, Self::from_tile(row.output)))
                    .collect(),
            )
        } else if tag == FIELDS {
            let Value::Record(fields) = *inner else {
                unreachable!("field edits are keyed by field name")
            };
            Self::Fields(
                fields
                    .into_iter()
                    .filter_map(|(name, field)| {
                        let Value::Function(mut rows) = field else {
                            unreachable!("each field edit is optional")
                        };
                        assert!(rows.len() <= 1, "each field carries at most one edit");
                        Some((name, Self::from_tile(rows.pop()?.output)))
                    })
                    .collect(),
            )
        } else {
            Self::Replace(Value::Union {
                tag: FieldKey::Name(tag),
                inner,
            })
        }
    }

    pub(super) fn encoded(value: &Value) -> bool {
        matches!(value, Value::Union { tag: FieldKey::Name(tag), .. } if tag == REPLACE || tag == ENTRIES || tag == FIELDS)
    }
}

fn tagged(tag: Label, value: Value) -> Value {
    Value::Union {
        tag: FieldKey::Name(tag),
        inner: Box::new(value),
    }
}

#[cfg(any(test, debug_assertions))]
fn entry<'a>(bindings: &'a [FuncBinding], key: &Value) -> Option<&'a Value> {
    bindings
        .iter()
        .find(|binding| binding.input == *key)
        .map(|binding| &binding.output)
}

#[cfg(any(test, debug_assertions))]
pub(super) fn map_entry<'a>(map: &'a Value, key: &Value) -> Option<&'a Value> {
    match map {
        Value::Function(bindings) => entry(bindings, key),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::Tile;
    use std::collections::HashMap;

    #[test]
    fn user_tags_do_not_decode_as_changes() {
        for name in [
            "__store_replace",
            "__store_entries",
            "__store_fields",
            "__store_remove",
        ] {
            let tag = FieldKey::Name(Label::new(name));
            let ty = Extent::Union(TagMap::from_arms(vec![(
                tag.clone(),
                Extent::Base(BaseType::Unit),
            )]));
            let value = Value::Union {
                tag,
                inner: Box::new(Value::Unit),
            };
            let round_trip = |change: Change, ty: &Extent| {
                let column = Tile::from_values(vec![change.to_tile(ty)], &Change::extent(ty));
                Change::from_tile(column.index_at(0))
            };
            let replacement = round_trip(Change::Replace(value.clone()), &ty);
            assert_eq!(replacement.apply(None), Ok(value.clone()));
            let field = Change::Fields([("state".into(), Change::Replace(value.clone()))].into());
            let record = Extent::Record(HashMap::from([("state".into(), ty)]));
            let row = |v| Value::Record(HashMap::from([("state".into(), v)]));
            assert_eq!(
                round_trip(field, &record).apply(Some(row(Value::Unit))),
                Ok(row(value))
            );
        }
    }

    #[test]
    fn lookup_folds_only_the_selected_entry_since_its_last_replacement() {
        let k = Value::int(42);
        let put = |key, edit| Change::Entries([(Value::int(key), edit)].into());
        let row = |v| {
            Value::Record(HashMap::from([
                ("a".into(), Value::int(v)),
                ("b".into(), Value::int(v)),
            ]))
        };
        let patch = |field: &str, v| {
            put(
                42,
                Change::Fields([(field.into(), Change::Replace(Value::int(v)))].into()),
            )
        };
        let seed = Value::Function(vec![]);
        let log = [
            put(42, Change::Replace(row(0))),
            patch("a", 1),
            put(9, Change::Replace(row(2))),
            patch("b", 3),
            put(42, Change::Remove),
            put(42, Change::Replace(row(4))),
            patch("a", 5),
            Change::Replace(seed.clone()),
            put(42, Change::Replace(row(6))),
        ];
        for end in 0..=log.len() {
            let changes = log[..end].iter().rev();
            let map =
                Change::fold(changes.clone().map(Cow::Borrowed), || Some(seed.clone())).unwrap();
            assert_eq!(
                Change::lookup(changes, map_entry(&seed, &k), &k).as_ref(),
                map_entry(&map, &k)
            );
        }
    }
}
