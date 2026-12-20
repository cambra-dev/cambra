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
            let edit = Self::from_path(*inner)?;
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
