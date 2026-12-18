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
