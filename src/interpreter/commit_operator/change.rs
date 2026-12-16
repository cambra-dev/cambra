//! A writer's ordered assignments, relative to a single storage key.
use crate::interpreter::{FuncBinding, Value};
use indexmap::IndexMap;
use smol_str::SmolStr;

pub(crate) enum Change {
    Replace(Value),
    Fields(IndexMap<SmolStr, Change>),
    Entries(IndexMap<Value, Change>),
}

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

    /// Apply to an owned base. Only a replacement can create an absent entry.
    pub(crate) fn apply(self, base: Option<Value>) -> Result<Value, &'static str> {
        match (self, base) {
            (Self::Replace(value), _) => Ok(value),
            (Self::Fields(edits), Some(Value::Record(mut fields))) => {
                for (key, edit) in edits {
                    let slot = fields.get_mut(&key).ok_or("missing product field")?;
                    *slot = edit.apply(Some(std::mem::replace(slot, Value::Unit)))?;
                }
                Ok(Value::Record(fields))
            }
            (Self::Entries(mut edits), Some(Value::Function(mut rows))) => {
                if edits.len() == 1 {
                    let (input, edit) = edits.pop().unwrap();
                    if let Some(row) = rows.iter_mut().find(|row| row.input == input) {
                        row.output =
                            edit.apply(Some(std::mem::replace(&mut row.output, Value::Unit)))?;
                    } else {
                        rows.push(FuncBinding {
                            input,
                            output: edit.apply(None)?,
                        });
                    }
                    return Ok(Value::Function(rows));
                }
                // The change already indexes its keys. Keep indices stable until
                // the remaining insertions have been appended in source order.
                let mut applied = bit_set::BitSet::with_capacity(edits.len());
                let mut remaining = edits.len();
                for row in &mut rows {
                    if let Some((i, _, slot)) = edits.get_full_mut(&row.input) {
                        let edit = std::mem::replace(slot, Self::Replace(Value::Unit));
                        row.output =
                            edit.apply(Some(std::mem::replace(&mut row.output, Value::Unit)))?;
                        applied.insert(i);
                        remaining -= 1;
                        if remaining == 0 {
                            break;
                        }
                    }
                }
                for (i, (input, edit)) in edits.into_iter().enumerate() {
                    if !applied.contains(i) {
                        rows.push(FuncBinding {
                            input,
                            output: edit.apply(None)?,
                        });
                    }
                }
                Ok(Value::Function(rows))
            }
            (_, None) => Err("a projected write needs an existing base"),
            _ => Err("projection does not match the base value"),
        }
    }

    /// Compose in execution order. Replacing a parent discards earlier child writes.
    pub(crate) fn compose(self, later: Self) -> Result<Self, &'static str> {
        match (self, later) {
            (_, replacement @ Self::Replace(_)) => Ok(replacement),
            (Self::Replace(value), edit) => edit.apply(Some(value)).map(Self::Replace),
            (Self::Fields(mut first), Self::Fields(second)) => {
                merge(&mut first, second)?;
                Ok(Self::Fields(first))
            }
            (Self::Entries(mut first), Self::Entries(second)) => {
                merge(&mut first, second)?;
                Ok(Self::Entries(first))
            }
            _ => Err("successive projections require the same base shape"),
        }
    }
}

fn merge<K: Eq + std::hash::Hash>(
    first: &mut IndexMap<K, Change>,
    second: IndexMap<K, Change>,
) -> Result<(), &'static str> {
    for (key, edit) in second {
        if let Some(slot) = first.get_mut(&key) {
            *slot = std::mem::replace(slot, Change::Replace(Value::Unit)).compose(edit)?;
        } else {
            first.insert(key, edit);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_path_keeps_existing_positions_and_appends_in_first_write_order() {
        let put = |k, v| Change::Entries([(Value::int(k), Change::Replace(Value::int(v)))].into());
        let base = Value::Function(vec![FuncBinding {
            input: Value::int(2),
            output: Value::int(0),
        }]);
        let edits = put(3, 5)
            .compose(put(2, 8))
            .unwrap()
            .compose(put(1, 7))
            .unwrap()
            .compose(put(3, 9))
            .unwrap();
        let value = edits.apply(Some(base)).unwrap();
        let pairs = value
            .as_function()
            .iter()
            .map(|b| (b.input.clone(), b.output.clone()))
            .collect::<Vec<_>>();
        assert_eq!(
            pairs,
            [(2, 8), (3, 9), (1, 7)].map(|(k, v)| (Value::int(k), Value::int(v)))
        );
    }
}
