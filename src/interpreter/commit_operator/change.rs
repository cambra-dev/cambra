//! Transaction decision decoding.
use super::{Change, Value};

impl Change {
    /// Decode a projected root's ordered, individually guarded assignments.
    pub(crate) fn from_write(value: Value) -> Result<Option<Self>, &'static str> {
        let Value::Record(mut slots) = value else {
            return Err("expected ordered edit slots");
        };
        // Keep the last replacement separate until its following edits
        // are batched. Inserting k entries then scans the new base once.
        let mut replacement = None;
        let mut result: Option<Self> = None;
        for i in 0..slots.len() {
            let Value::Union {
                tag: crate::ccl::FieldKey::Name(tag),
                inner,
            } = slots
                .remove(&crate::interpreter::tuple_field(i))
                .ok_or("missing edit slot")?
            else {
                return Err("expected a conditional edit");
            };
            if tag == crate::ccl::V_IDLE && *inner == Value::Unit {
                continue;
            }
            if tag != crate::ccl::V_FIRED {
                return Err("unknown edit arm");
            }
            let Some(edit) = Self::from_edits(*inner)? else {
                continue;
            };
            if matches!(edit, Self::Replace(_)) {
                replacement = Some(edit);
                result = None;
                continue;
            }
            result = Some(match result {
                None => edit,
                Some(prefix) => prefix.compose(edit)?,
            });
        }
        match (replacement, result) {
            (Some(base), Some(suffix)) => base.compose(suffix).map(Some),
            (Some(change), None) | (None, Some(change)) => Ok(Some(change)),
            (None, None) => Ok(None),
        }
    }

    /// One slot's edits composed in order: an edit path, or a loop's collection of them, one
    /// per position the loop assigned at, in position order. A loop nested in a loop holds a
    /// collection per outer position. `None` for a loop that assigned nowhere.
    fn from_edits(value: Value) -> Result<Option<Self>, &'static str> {
        let Value::Function(mut positions) = value else {
            return Self::from_path(value).map(Some);
        };
        positions.sort_by(|a, b| {
            a.input
                .partial_cmp(&b.input)
                .expect("a loop's positions are ordered")
        });
        let mut result: Option<Self> = None;
        for position in positions {
            let Some(edit) = Self::from_edits(position.output)? else {
                continue;
            };
            result = Some(match result {
                None => edit,
                Some(prefix) => prefix.compose(edit)?,
            });
        }
        Ok(result)
    }

    fn from_path(value: Value) -> Result<Self, &'static str> {
        let Value::Record(mut parts) = value else {
            return Err("expected an edit path");
        };
        if parts.len() == 1 {
            if let Some(new) = parts.remove("replace") {
                return Ok(Self::Replace(new));
            }
            // An entry removal's leaf, under the index of the entry it removes.
            if parts.remove("remove").is_some() {
                return Ok(Self::Remove);
            }
            if let Some(Value::Record(field)) = parts.remove("field")
                && field.len() == 1
            {
                let (name, child) = field.into_iter().next().unwrap();
                return Ok(Self::Fields([(name, Self::from_path(child)?)].into()));
            }
        } else if parts.len() == 2
            && let (Some(key), Some(child)) = (parts.remove("index"), parts.remove("edit"))
        {
            return Ok(Self::Entries([(key, Self::from_path(child)?)].into()));
        }
        Err("malformed transaction edit path")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::FuncBinding;
    use std::collections::HashMap;

    fn fired(edit: Value) -> Value {
        Value::Union {
            tag: crate::ccl::FieldKey::Name(crate::ccl::V_FIRED),
            inner: Box::new(edit),
        }
    }

    fn at_index(key: i64, leaf: &str, value: Value) -> Value {
        Value::Record(HashMap::from([
            ("index".into(), Value::int(key)),
            (
                "edit".into(),
                Value::Record(HashMap::from([(leaf.into(), value)])),
            ),
        ]))
    }

    /// A loop's edits, one per position, decode to one per-entry change in position order, after
    /// the spine's edits before the loop. A key the loop writes twice keeps the later write, and
    /// a loop nested in the loop contributes its positions in order beneath its own.
    #[test]
    fn a_loop_slot_decodes_to_entry_edits_in_position_order() {
        let positions = |edits: Vec<(u64, Value)>| {
            Value::Function(
                edits
                    .into_iter()
                    .map(|(position, output)| FuncBinding {
                        input: Value::UInt(position),
                        output,
                    })
                    .collect(),
            )
        };
        // Listed out of order: the decoder orders a loop's edits by position.
        let looped = positions(vec![
            (1, at_index(5, "replace", Value::int(51))),
            (0, at_index(5, "replace", Value::int(50))),
            (
                2,
                positions(vec![
                    (1, at_index(3, "remove", Value::Unit)),
                    (0, at_index(6, "replace", Value::int(60))),
                ]),
            ),
        ]);
        let slots = Value::Record(HashMap::from([
            (
                crate::interpreter::tuple_field(0),
                fired(at_index(3, "replace", Value::int(30))),
            ),
            (crate::interpreter::tuple_field(1), fired(looped)),
        ]));
        let change = Change::from_write(slots).unwrap().unwrap();
        assert_eq!(
            change,
            Change::Entries(
                [
                    (Value::int(3), Change::Remove),
                    (Value::int(5), Change::Replace(Value::int(51))),
                    (Value::int(6), Change::Replace(Value::int(60))),
                ]
                .into()
            )
        );
        let Change::Entries(entries) = &change else {
            unreachable!()
        };
        assert_eq!(
            entries.keys().cloned().collect::<Vec<_>>(),
            [Value::int(3), Value::int(5), Value::int(6)],
            "entries keep the order the edits first name them in"
        );
    }

    /// A removal through a present entry, `m[1]!.remove(2)`, decodes to an entry edit of the
    /// outer map whose change is the inner removal, and applies to the inner map only.
    #[test]
    fn a_removal_through_an_entry_decodes_to_a_nested_entry_edit() {
        let inner = |pairs: &[(i64, i64)]| {
            Value::Function(
                pairs
                    .iter()
                    .map(|&(k, v)| FuncBinding {
                        input: Value::int(k),
                        output: Value::int(v),
                    })
                    .collect(),
            )
        };
        let nested = Value::Record(HashMap::from([
            ("index".into(), Value::int(1)),
            ("edit".into(), at_index(2, "remove", Value::Unit)),
        ]));
        let slots = Value::Record(HashMap::from([(
            crate::interpreter::tuple_field(0),
            fired(nested),
        )]));
        let change = Change::from_write(slots).unwrap().unwrap();
        assert_eq!(
            change,
            Change::Entries(
                [(
                    Value::int(1),
                    Change::Entries([(Value::int(2), Change::Remove)].into())
                )]
                .into()
            )
        );
        let base = Value::Function(vec![
            FuncBinding {
                input: Value::int(1),
                output: inner(&[(2, 20), (3, 30)]),
            },
            FuncBinding {
                input: Value::int(4),
                output: inner(&[(2, 20)]),
            },
        ]);
        assert_eq!(
            change.apply(Some(base)).unwrap(),
            Value::Function(vec![
                FuncBinding {
                    input: Value::int(1),
                    output: inner(&[(3, 30)]),
                },
                FuncBinding {
                    input: Value::int(4),
                    output: inner(&[(2, 20)]),
                },
            ])
        );
    }

    /// An entry removal decodes to a per-entry `Remove`, and a write after it in the same
    /// transaction replaces the entry it removed.
    #[test]
    fn a_removal_decodes_to_an_entry_edit_and_a_later_write_replaces_it() {
        let slots = |edits: Vec<Value>| {
            Value::Record(
                edits
                    .into_iter()
                    .enumerate()
                    .map(|(i, edit)| (crate::interpreter::tuple_field(i), fired(edit)))
                    .collect(),
            )
        };
        let removal = Change::from_write(slots(vec![at_index(3, "remove", Value::Unit)]))
            .unwrap()
            .unwrap();
        assert_eq!(
            removal,
            Change::Entries([(Value::int(3), Change::Remove)].into())
        );
        let reinsertion = Change::from_write(slots(vec![
            at_index(3, "remove", Value::Unit),
            at_index(3, "replace", Value::int(7)),
        ]))
        .unwrap()
        .unwrap();
        assert_eq!(
            reinsertion,
            Change::Entries([(Value::int(3), Change::Replace(Value::int(7)))].into())
        );
        let base = Value::Function(vec![
            FuncBinding {
                input: Value::int(3),
                output: Value::int(30),
            },
            FuncBinding {
                input: Value::int(4),
                output: Value::int(40),
            },
        ]);
        assert_eq!(
            removal.apply(Some(base)).unwrap(),
            Value::Function(vec![FuncBinding {
                input: Value::int(4),
                output: Value::int(40),
            }])
        );
    }
}
