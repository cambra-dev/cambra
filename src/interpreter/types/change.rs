//! An evaluated write relative to a value. The caller represents no write by
//! omitting the change. Even an equal replacement is a write.
use super::{BaseType, Extent, FuncBinding, Value};
use indexmap::IndexMap;
use smol_str::SmolStr;

#[derive(Clone, serde::Serialize, serde::Deserialize)]
#[cfg_attr(test, derive(PartialEq, Debug))]
pub(crate) enum Change {
    Replace(Value),
    Fields(IndexMap<SmolStr, Change>),
    Entries(IndexMap<Value, Change>),
}

/// Check checkpoint payloads against the compiled layout before installation.
/// A restriction describes progress, not the shape of the persisted value.
pub(crate) fn value_matches(value: &Value, extent: &Extent) -> bool {
    use intervalsets::ops::Contains;
    match (value, extent) {
        (_, Extent::Restricted { base, .. }) => value_matches(value, base),
        (Value::Int(_), Extent::Base(BaseType::Int))
        | (Value::UInt(_), Extent::Base(BaseType::UInt))
        | (Value::Bool(_), Extent::Base(BaseType::Bool))
        | (Value::String(_), Extent::Base(BaseType::String))
        | (Value::Unit, Extent::Base(BaseType::Unit)) => true,
        (Value::UInt(i), Extent::UIntRange(range)) => range.contains(i),
        (Value::Record(fields), Extent::Record(shape)) => {
            fields.len() == shape.len()
                && fields
                    .iter()
                    .all(|(k, v)| shape.get(k).is_some_and(|ty| value_matches(v, ty)))
        }
        (Value::Union { tag, inner }, Extent::Union(arms)) => {
            arms.get(tag).is_some_and(|ty| value_matches(inner, ty))
        }
        (Value::Function(rows), Extent::Function { domain, codomain }) => {
            let mut keys = std::collections::HashSet::with_capacity(rows.len());
            rows.iter().all(|row| {
                value_matches(&row.input, domain)
                    && keys.insert(&row.input)
                    && value_matches(&row.output, codomain)
            })
        }
        _ => false,
    }
}

impl Change {
    pub(crate) fn matches_extent(&self, extent: &Extent) -> bool {
        match (self, extent) {
            (_, Extent::Restricted { base, .. }) => self.matches_extent(base),
            (Self::Replace(value), ty) => value_matches(value, ty),
            (Self::Fields(edits), Extent::Record(shape)) => {
                !edits.is_empty()
                    && edits
                        .iter()
                        .all(|(k, edit)| shape.get(k).is_some_and(|ty| edit.matches_extent(ty)))
            }
            (Self::Entries(edits), Extent::Function { domain, codomain }) => {
                !edits.is_empty()
                    && edits
                        .iter()
                        .all(|(k, edit)| value_matches(k, domain) && edit.matches_extent(codomain))
            }
            _ => false,
        }
    }

    /// Decode the typed packet produced from a concrete Place by the writer walk.
    /// The caller selects this representation from the writer's static layout.
    pub(crate) fn from_edits(value: Value) -> Result<Self, &'static str> {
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
            (Some(base), Some(suffix)) => base.compose(suffix),
            (Some(change), None) | (None, Some(change)) => Ok(change),
            (None, None) => Err("a fired root has at least one edit"),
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
                let position =
                    |name: &SmolStr| name.strip_prefix('_').and_then(|i| i.parse::<usize>().ok());
                if first.keys().all(|k| position(k).is_some()) {
                    first.sort_by(|a, _, b, _| position(a).cmp(&position(b)));
                } else {
                    first.sort_keys();
                }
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
    use super::Change::*;
    use super::*;
    use Value::{Function, Int, Record};
    fn at(k: i64, c: Change) -> Change {
        Entries([(Int(k), c)].into())
    }
    fn field(k: &str, c: Change) -> Change {
        Fields([(k.into(), c)].into())
    }
    fn item(n: i64) -> Value {
        Record([("n".into(), Int(n)), ("other".into(), Int(42))].into())
    }
    fn row(k: i64, n: i64) -> FuncBinding {
        FuncBinding {
            input: Int(k),
            output: item(n),
        }
    }

    #[test]
    fn every_grouping_preserves_entry_order_and_nested_replacements() {
        let base = Function(vec![row(7, 0), row(2, 1)]);
        let edits = [
            at(4, Replace(item(2))),
            at(7, field("n", Replace(Int(3)))),
            at(5, Replace(item(4))),
            at(4, field("n", Replace(Int(5)))),
            at(7, Replace(item(6))),
            at(5, field("n", Replace(Int(7)))),
        ];
        let expected = Function(vec![row(7, 6), row(2, 1), row(4, 5), row(5, 7)]);
        for cuts in 0..1 << (edits.len() - 1) {
            let mut value = base.clone();
            let mut pending: Option<Change> = None;
            for (i, edit) in edits.iter().cloned().enumerate() {
                let combined = match pending.take() {
                    None => edit,
                    Some(c) => c.compose(edit).unwrap(),
                };
                if i + 1 == edits.len() || cuts & (1 << i) != 0 {
                    value = combined.apply(Some(value)).unwrap();
                } else {
                    pending = Some(combined);
                }
            }
            assert_eq!(value, expected, "reclaim cuts {cuts:b}");
        }
    }

    #[test]
    fn projected_edits_need_a_compatible_base() {
        assert!(
            at(1, field("n", Replace(Int(1))))
                .apply(Some(Function(vec![])))
                .is_err()
        );
        assert!(field("x", Replace(Int(1))).apply(Some(item(0))).is_err());
        assert!(at(1, Replace(Int(1))).apply(Some(Int(1))).is_err());
        assert_eq!(Replace(Int(1)).apply(None).unwrap(), Int(1));
    }

    #[test]
    fn tuple_order_and_parent_replacement() {
        let edits = field("_10", Replace(Int(9)))
            .compose(field("_2", Replace(Int(7))))
            .unwrap();
        let Fields(ref fields) = edits else {
            unreachable!()
        };
        assert_eq!(
            fields.keys().map(SmolStr::as_str).collect::<Vec<_>>(),
            ["_2", "_10"]
        );
        let new = Record([("_2".into(), Int(4)), ("_10".into(), Int(8))].into());
        assert_eq!(
            edits
                .compose(Replace(new.clone()))
                .unwrap()
                .apply(None)
                .unwrap(),
            new
        );
    }
}
