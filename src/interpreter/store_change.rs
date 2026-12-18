//! A changelog entry replaces a value or updates selected fields and map entries.

use crate::ccl::{FieldKey, Label, TagMap};
use crate::interpreter::{BaseType, Extent, FuncBinding, Value, types::Change};

const REPLACE: Label = Label::fixed("__store_replace");
const ENTRIES: Label = Label::fixed("__store_entries");
const FIELDS: Label = Label::fixed("__store_fields");
const REMOVE: Label = Label::fixed("__store_remove");

impl Change {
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
}
