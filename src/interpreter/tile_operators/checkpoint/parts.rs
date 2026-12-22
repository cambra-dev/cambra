//! Only part keys require canonical bytes. A record's iteration order, even
//! beneath a collection or a tag, must never change the address of a write.
use crate::{
    ccl::FieldKey,
    interpreter::{FuncBinding, Value},
};
use serde::{Deserialize, Serialize};
use smol_str::SmolStr;
use std::collections::{BTreeMap, HashSet};

#[derive(PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
enum Key {
    UInt([u8; 8]),
    Index([u8; 8]),
    Int(crate::int::Int),
    String(SmolStr),
    Bool(bool),
    Unit,
    Record(BTreeMap<SmolStr, Key>),
    Function(Vec<(Key, Key)>),
    Union(FieldKey, Box<Key>),
}
impl From<Value> for Key {
    fn from(value: Value) -> Self {
        match value {
            Value::UInt(n) => Self::UInt(n.to_be_bytes()),
            Value::Int(n) => match n.to_u64() {
                Some(index) => Self::Index(index.to_be_bytes()),
                None => Self::Int(n),
            },
            Value::String(s) => Self::String(s),
            Value::Bool(b) => Self::Bool(b),
            Value::Unit => Self::Unit,
            Value::Record(m) => {
                Self::Record(m.into_iter().map(|(name, v)| (name, v.into())).collect())
            }
            Value::Function(f) => {
                let mut entries: Vec<(Key, Key)> = f
                    .into_iter()
                    .map(|b| (b.input.into(), b.output.into()))
                    .collect();
                // Function equality ignores binding order, including in nested keys.
                entries.sort_unstable();
                Self::Function(entries)
            }
            Value::Union { tag, inner } => Self::Union(tag, Box::new((*inner).into())),
            Value::Store(_) => panic!("a store row cannot address a checkpoint part"),
            Value::ComputableFunction(_) => {
                panic!("a compiled function cannot address a checkpoint part")
            }
        }
    }
}
impl From<Key> for Value {
    fn from(key: Key) -> Self {
        match key {
            Key::UInt(bytes) => Self::UInt(u64::from_be_bytes(bytes)),
            Key::Index(bytes) => Self::index(u64::from_be_bytes(bytes)),
            Key::Int(n) => Self::Int(n),
            Key::String(s) => Self::String(s),
            Key::Bool(b) => Self::Bool(b),
            Key::Unit => Self::Unit,
            Key::Record(m) => {
                Self::Record(m.into_iter().map(|(name, v)| (name, v.into())).collect())
            }
            Key::Function(f) => Self::Function(
                f.into_iter()
                    .map(|(input, output)| FuncBinding {
                        input: input.into(),
                        output: output.into(),
                    })
                    .collect(),
            ),
            Key::Union(tag, inner) => Self::Union {
                tag,
                inner: Box::new((*inner).into()),
            },
        }
    }
}
/// Numeric ranges share a prefix and end in either stream positions or list indices.
/// Other paths support exact lookup and removal.
pub(crate) fn path(values: Vec<Value>) -> Vec<u8> {
    let keys: Vec<Key> = values.into_iter().map(Key::from).collect();
    postcard::to_allocvec(&keys).expect("a path contains only serializable keys")
}
pub(crate) fn read(bytes: &[u8]) -> Result<Vec<Value>, String> {
    let keys: Vec<Key> = postcard::from_bytes(bytes).map_err(|e| e.to_string())?;
    let values: Vec<Value> = keys.into_iter().map(Value::from).collect();
    if path(values.clone()) != bytes {
        return Err("noncanonical checkpoint path".into());
    }
    Ok(values)
}

/// Repeated mutations of a key need one lookup at capture. Resolve its
/// final presence there so deletion followed by insertion writes the value.
pub(crate) fn detach<K: Eq + std::hash::Hash, V>(
    dirty: &mut Option<HashSet<K>>,
    initial: impl FnOnce() -> Vec<(K, V)>,
    lookup: impl Fn(&K) -> Option<V>,
) -> Vec<(K, Option<V>)> {
    match dirty.replace(HashSet::new()) {
        None => initial().into_iter().map(|(k, v)| (k, Some(v))).collect(),
        Some(keys) => keys
            .into_iter()
            .map(|k| {
                let v = lookup(&k);
                (k, v)
            })
            .collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn permuting_inner_bindings_preserves_the_checkpoint_address() {
        let entry = |n| FuncBinding {
            input: Value::UInt(n),
            output: Value::UInt(n),
        };
        let outer = |a, b| {
            Value::Function(vec![FuncBinding {
                input: Value::Function(vec![entry(a), entry(b)]),
                output: Value::Unit,
            }])
        };
        let original = vec![outer(1, 2)];
        let permuted = vec![outer(2, 1)];
        assert_eq!(original, permuted);
        let address = path(original);
        assert_eq!(address, path(permuted.clone()));
        assert_eq!(read(&address).unwrap(), permuted);
    }

    #[test]
    fn nested_record_paths_are_stable_and_only_uint_uses_numeric_order() {
        let nested = |reverse: bool| {
            let mut fields = std::collections::HashMap::new();
            for i in 0..20 {
                let n = if reverse { 19 - i } else { i };
                fields.insert(n.to_string().into(), Value::int(n));
            }
            Value::Union {
                tag: FieldKey::Index(2),
                inner: Box::new(Value::Function(vec![FuncBinding {
                    input: Value::Unit,
                    output: Value::Record(fields),
                }])),
            }
        };
        let mut bytes = path(vec![nested(false)]);
        assert_eq!(bytes, path(vec![nested(true)]));
        assert_eq!(read(&bytes).unwrap(), vec![nested(false)]);
        bytes.push(0);
        assert!(
            read(&bytes).is_err(),
            "an extended path cannot alias its prefix"
        );
        assert_ne!(
            path(vec![Value::UInt(1)]),
            path(vec![Value::index(1)]),
            "stream positions and list indices have distinct addresses"
        );
        for key in [Value::UInt as fn(u64) -> Value, Value::index] {
            assert_eq!(read(&path(vec![key(1)])).unwrap(), vec![key(1)]);
            let ordered = [0, 127, 128, 255, 256, u64::MAX].map(|n| path(vec![key(n)]));
            assert!(
                ordered.windows(2).all(|p| p[0] < p[1]),
                "numeric bounds preserve order across byte widths"
            );
        }
    }
    #[test]
    fn exact_integer_keys_round_trip_beyond_machine_range() {
        for text in ["-9223372036854775809", "18446744073709551616"] {
            let value = Value::Int(text.parse().unwrap());
            let bytes = path(vec![value.clone()]);
            assert_eq!(read(&bytes).unwrap(), vec![value.clone()]);
            assert_eq!(path(read(&bytes).unwrap()), bytes);
        }
    }

    #[test]
    fn a_key_is_resolved_once_at_the_cut() {
        let mut dirty = None;
        assert_eq!(
            detach(&mut dirty, || vec![(1, 7)], |_| unreachable!()),
            vec![(1, Some(7))]
        );
        dirty.as_mut().unwrap().extend([1, 1, 1]);
        let detached = detach(&mut dirty, || unreachable!(), |_| Some(9));
        dirty.as_mut().unwrap().insert(1);
        assert_eq!(detached, vec![(1, Some(9))]);
        assert_eq!(
            detach(&mut dirty, || unreachable!(), |_| None::<i32>),
            vec![(1, None)]
        );
    }
}
