//! Ordered changes to a value.
use crate::interpreter::{FuncBinding, Value};
use indexmap::IndexMap;
use smol_str::SmolStr;
use std::borrow::Cow;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Change {
    Remove,
    Replace(Value),
    Fields(IndexMap<SmolStr, Change>),
    Entries(IndexMap<Value, Change>),
}

impl Change {
    pub(in crate::interpreter) fn bindings(bindings: Vec<(Value, Option<Value>)>) -> Self {
        Self::Entries(
            bindings
                .into_iter()
                .map(|(key, value)| (key, value.map_or(Self::Remove, Self::Replace)))
                .collect(),
        )
    }

    /// A lookup needs only the edits to its entry since its last replacement or removal.
    #[cfg(test)]
    pub(in crate::interpreter) fn lookup<'a>(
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
    pub(in crate::interpreter) fn fold<'a>(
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
                if edits.values().any(|edit| matches!(edit, Self::Remove)) {
                    rows.retain(|row| !matches!(edits.get(&row.input), Some(Self::Remove)));
                    edits.retain(|_, edit| !matches!(edit, Self::Remove));
                    if edits.is_empty() {
                        return Ok(Value::Function(rows));
                    }
                }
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
            (_, Self::Remove) => Ok(Self::Remove),
            // A removed entry written again holds what the write gives it.
            (Self::Remove, replacement @ Self::Replace(_)) => Ok(replacement),
            (Self::Remove, _) => Err("an edit inside an entry needs the entry present"),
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

#[cfg(any(test, debug_assertions))]
fn entry<'a>(bindings: &'a [FuncBinding], key: &Value) -> Option<&'a Value> {
    bindings
        .iter()
        .find(|binding| binding.input == *key)
        .map(|binding| &binding.output)
}

#[cfg(any(test, debug_assertions))]
pub(in crate::interpreter) fn map_entry<'a>(map: &'a Value, key: &Value) -> Option<&'a Value> {
    match map {
        Value::Function(bindings) => entry(bindings, key),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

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
        let seed = Value::Function(vec![FuncBinding {
            input: k.clone(),
            output: row(8),
        }]);
        let log = [
            put(7, Change::Replace(row(9))),
            put(42, Change::Replace(row(0))),
            patch("a", 1),
            put(9, Change::Replace(row(2))),
            patch("b", 3),
            put(42, Change::Remove),
            put(42, Change::Replace(row(4))),
            patch("a", 5),
            Change::Replace(Value::Function(vec![])),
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
