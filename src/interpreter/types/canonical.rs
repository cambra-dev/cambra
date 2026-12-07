//! A `serialize_with` encoding of a hash map whose bytes depend on the map's entries alone, not on
//! the order its buckets iterate in. A checkpoint part's key is the encoding of a value
//! (`checkpoint::encode_key` in `src/interpreter/tile_operators/checkpoint.rs`), and one key
//! encodes to one sequence of bytes only where every map in it does.

use std::collections::HashMap;

use serde::{Serialize, Serializer};

/// The entries of `map` in ascending key order, in the shape the derived encoding writes, so the
/// derived decoding reads it.
pub(crate) fn map_by_key<K: Ord + Serialize, V: Serialize, H, S: Serializer>(
    map: &HashMap<K, V, H>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let mut entries: Vec<(&K, &V)> = map.iter().collect();
    entries.sort_unstable_by_key(|(key, _)| *key);
    serializer.collect_map(entries)
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use smol_str::SmolStr;

    use crate::interpreter::Value;
    use crate::interpreter::tile_operators::checkpoint::encode_key;

    /// A record built with its fields inserted in two orders, into maps of different capacities,
    /// encodes to one sequence of bytes as a part's key.
    #[test]
    fn a_record_key_encodes_its_fields_in_name_order() {
        let names: Vec<SmolStr> = (0..16).map(|at| SmolStr::new(format!("f{at}"))).collect();
        let mut forward = HashMap::with_capacity(1);
        for (at, name) in names.iter().enumerate() {
            forward.insert(name.clone(), Value::Int(at as i64));
        }
        let mut backward = HashMap::with_capacity(64);
        for (at, name) in names.iter().enumerate().rev() {
            backward.insert(name.clone(), Value::Int(at as i64));
        }
        assert_eq!(
            encode_key(&Value::Record(forward)),
            encode_key(&Value::Record(backward))
        );
    }
}
