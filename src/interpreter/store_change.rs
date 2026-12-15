//! A changelog entry replaces a store value or updates selected map entries.

use std::borrow::Cow;

use crate::ccl::{FieldKey, Label, TagMap};
use crate::interpreter::{BaseType, Extent, FuncBinding, Value, types::insert_binding};

const REPLACE: Label = Label::fixed("__store_replace");
const ENTRIES: Label = Label::fixed("__store_entries");
const PUT: Label = Label::fixed("__store_put");
const REMOVE: Label = Label::fixed("__store_remove");

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
#[cfg_attr(test, derive(PartialEq))]
pub(super) enum StoreChange {
    Replace(Value),
    Entries(Vec<(Value, Option<Value>)>),
}

impl StoreChange {
    /// Record edits in the candidate's insertion order. The candidate can carry
    /// unmodified entries, including entries from another branch of a write.
    pub(super) fn between_entries(observed: &Value, proposed: Value, keys: &[Value]) -> Self {
        let (Value::Function(old), Value::Function(new)) = (observed, proposed) else {
            unreachable!("entry writes update a materialized map");
        };
        #[cfg(debug_assertions)]
        {
            let untouched = |bindings: &[FuncBinding]| {
                Value::Function(
                    bindings
                        .iter()
                        .filter(|b| !keys.contains(&b.input))
                        .cloned()
                        .collect(),
                )
                .in_key_order()
            };
            debug_assert_eq!(
                untouched(old),
                untouched(&new),
                "a planned entry write preserves every binding outside its entries"
            );
        }
        let mut changes = keys
            .iter()
            .filter(|key| entry(old, key).is_some() && entry(&new, key).is_none())
            .cloned()
            .map(|key| (key, None))
            .collect::<Vec<_>>();
        changes.extend(
            new.into_iter()
                .filter(|binding| {
                    keys.contains(&binding.input)
                        && entry(old, &binding.input) != Some(&binding.output)
                })
                .map(|binding| (binding.input, Some(binding.output))),
        );
        Self::Entries(changes)
    }

    /// The answer this change gives a lookup. An edit to another entry leaves
    /// the lookup to earlier changes.
    pub(super) fn entry(&self, key: &Value) -> Option<Option<&Value>> {
        match self {
            Self::Replace(value) => Some(map_entry(value, key)),
            Self::Entries(edits) => edits
                .iter()
                .find(|(changed, _)| changed == key)
                .map(|(_, value)| value.as_ref()),
        }
    }

    pub(super) fn apply(self, previous: Option<Value>) -> Value {
        match self {
            Self::Replace(value) => value,
            Self::Entries(edits) => {
                let Some(Value::Function(mut bindings)) = previous else {
                    unreachable!("entry edits follow a map seed or replacement");
                };
                if edits.iter().any(|(_, value)| value.is_none()) {
                    bindings.retain(|binding| {
                        !edits
                            .iter()
                            .any(|(key, value)| value.is_none() && *key == binding.input)
                    });
                }
                edits
                    .into_iter()
                    .fold(
                        Value::Function(bindings),
                        |value, (key, output)| match output {
                            Some(output) => insert_binding(value, key, output),
                            None => value,
                        },
                    )
            }
        }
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
                Some(change.into_owned().apply(value))
            })
    }

    /// A collection changelog can hold a replacement or a map of entry edits.
    /// Scalar changelogs carry their values directly.
    pub(super) fn extent(value: &Extent) -> Extent {
        let Extent::Function { domain, codomain } = value else {
            return value.clone();
        };
        let edit = Extent::Union(TagMap::from_arms(vec![
            (FieldKey::Name(PUT), (**codomain).clone()),
            (FieldKey::Name(REMOVE), Extent::Base(BaseType::Unit)),
        ]));
        Extent::Union(TagMap::from_arms(vec![
            (FieldKey::Name(REPLACE), value.clone()),
            (
                FieldKey::Name(ENTRIES),
                Extent::Function {
                    domain: domain.clone(),
                    codomain: Box::new(edit),
                },
            ),
        ]))
    }

    pub(super) fn to_tile(&self, value: &Extent) -> Value {
        match self {
            Self::Replace(value_at_tick) if matches!(value, Extent::Function { .. }) => {
                tagged(REPLACE, value_at_tick.clone())
            }
            Self::Replace(value) => value.clone(),
            Self::Entries(edits) => {
                debug_assert!(matches!(value, Extent::Function { .. }));
                let entries = edits
                    .iter()
                    .map(|(key, value)| FuncBinding {
                        input: key.clone(),
                        output: match value {
                            Some(value) => tagged(PUT, value.clone()),
                            None => tagged(REMOVE, Value::Unit),
                        },
                    })
                    .collect();
                tagged(ENTRIES, Value::Function(entries))
            }
        }
    }

    pub(super) fn from_tile(value: Value) -> Self {
        match value {
            Value::Union {
                tag: FieldKey::Name(tag),
                inner,
            } if tag == REPLACE => Self::Replace(*inner),
            Value::Union {
                tag: FieldKey::Name(tag),
                inner,
            } if tag == ENTRIES => {
                let Value::Function(bindings) = *inner else {
                    unreachable!("entry edits are keyed by map entry");
                };
                Self::Entries(
                    bindings
                        .into_iter()
                        .map(|binding| {
                            let Value::Union {
                                tag: FieldKey::Name(tag),
                                inner,
                            } = binding.output
                            else {
                                unreachable!("an entry edit holds a value or removes a binding");
                            };
                            debug_assert!(tag == PUT || tag == REMOVE);
                            (binding.input, (tag == PUT).then_some(*inner))
                        })
                        .collect(),
                )
            }
            value => Self::Replace(value),
        }
    }

    pub(super) fn encoded(value: &Value) -> bool {
        matches!(value, Value::Union { tag: FieldKey::Name(tag), .. } if tag == REPLACE || tag == ENTRIES)
    }
}

fn tagged(tag: Label, value: Value) -> Value {
    Value::Union {
        tag: FieldKey::Name(tag),
        inner: Box::new(value),
    }
}

fn entry<'a>(bindings: &'a [FuncBinding], key: &Value) -> Option<&'a Value> {
    bindings
        .iter()
        .find(|binding| binding.input == *key)
        .map(|binding| &binding.output)
}

pub(super) fn map_entry<'a>(map: &'a Value, key: &Value) -> Option<&'a Value> {
    match map {
        Value::Function(bindings) => entry(bindings, key),
        _ => None,
    }
}
