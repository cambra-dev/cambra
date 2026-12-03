//! `serialize_with` encodings of the hash maps, hash sets and bit sets a checkpoint holds. Each
//! writes the shape the derived encoding writes, so the derived decoding reads it. The bytes depend
//! on the value alone: two equal states encode to equal bytes whatever order their maps iterate in
//! and whatever capacity their bit sets have.
//!
//! [`checkpoint::encode`](crate::interpreter::tile_operators::checkpoint::encode) writes the
//! checkpoint. This module sits with the core types because [`Value`](crate::interpreter::Value),
//! [`Tile`](crate::interpreter::Tile) and the other types it encodes name it in their derives.

use std::collections::HashMap;
#[cfg(debug_assertions)]
use std::collections::HashSet;

use bit_set::BitSet;
use serde::ser::SerializeStruct as _;
use serde::{Serialize, Serializer};

/// The entries of `map` in ascending key order.
pub(crate) fn map_by_key<K: Ord + Serialize, V: Serialize, H, S: Serializer>(
    map: &HashMap<K, V, H>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let mut entries: Vec<(&K, &V)> = map.iter().collect();
    entries.sort_unstable_by_key(|(key, _)| *key);
    serializer.collect_map(entries)
}

/// `set` without the trailing blocks that hold no member. Two equal bit sets can differ in
/// capacity, which the derived encoding writes.
pub(crate) fn bit_set<S: Serializer>(set: &BitSet, serializer: S) -> Result<S::Ok, S::Error> {
    Trimmed(set).serialize(serializer)
}

/// The entries of `map` in ascending key order, each bit set as [`bit_set`] writes it.
pub(crate) fn bit_sets_by_key<K: Ord + Serialize, H, S: Serializer>(
    map: &HashMap<K, BitSet, H>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let mut entries: Vec<(&K, Trimmed<'_>)> =
        map.iter().map(|(key, set)| (key, Trimmed(set))).collect();
    entries.sort_unstable_by_key(|(key, _)| *key);
    serializer.collect_map(entries)
}

/// A bit set that encodes as [`bit_set`] writes it: the derived shape of the set after
/// [`BitSet::shrink_to_fit`], which is `BitSet { bit_vec: BitVec { storage, nbits } }` with the
/// trailing zero blocks dropped from `storage` and `nbits` the bits of the blocks kept. It writes
/// that shape from the set's blocks rather than from a shrunk copy, so an encode allocates nothing.
struct Trimmed<'a>(&'a BitSet);

impl Serialize for Trimmed<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        struct BitVec<'a>(&'a [u32]);
        impl Serialize for BitVec<'_> {
            fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                let mut bit_vec = serializer.serialize_struct("BitVec", 2)?;
                bit_vec.serialize_field("storage", self.0)?;
                bit_vec.serialize_field("nbits", &(self.0.len() * u32::BITS as usize))?;
                bit_vec.end()
            }
        }
        let storage = self.0.get_ref().storage();
        let kept = storage.len()
            - storage
                .iter()
                .rev()
                .take_while(|&&block| block == 0)
                .count();
        let mut set = serializer.serialize_struct("BitSet", 1)?;
        set.serialize_field("bit_vec", &BitVec(&storage[..kept]))?;
        set.end()
    }
}

/// The entries of `map` in ascending order of their keys' encodings. A key type with no total
/// order, such as [`Value`](crate::interpreter::Value), orders by its encoding. That encoding is
/// canonical where the key's own maps encode through this module.
pub(crate) fn map_by_encoding<K: Serialize, V: Serialize, H, S: Serializer>(
    map: &HashMap<K, V, H>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    serializer.collect_map(by_encoding::<_, _, S::Error>(map.iter(), |(key, _)| *key)?)
}

/// The members of `set` in ascending order of their encodings. Only a debug build's checkpoints
/// hold a hash set.
#[cfg(debug_assertions)]
pub(crate) fn set_by_encoding<T: Serialize, H, S: Serializer>(
    set: &HashSet<T, H>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    serializer.collect_seq(by_encoding::<_, _, S::Error>(set.iter(), |member| *member)?)
}

/// The elements of `items` in ascending order of their encodings, for a sequence filled in hash
/// order. The elements must be distinct. A postcard encoding is prefix-free, so a tuple element
/// orders by its first component's encoding, then by its second's.
pub(crate) fn seq_by_encoding<T: Serialize, S: Serializer>(
    items: &[T],
    serializer: S,
) -> Result<S::Ok, S::Error> {
    serializer.collect_seq(by_encoding::<_, _, S::Error>(items.iter(), |item| *item)?)
}

/// `items` in ascending order of the encoding of the key `key` reads from each. The items of one
/// map or set, and the elements [`seq_by_encoding`] takes, have distinct keys, so no two encodings
/// tie.
fn by_encoding<'a, T, K: Serialize + 'a, E: serde::ser::Error>(
    items: impl Iterator<Item = T>,
    key: impl Fn(&T) -> &'a K,
) -> Result<Vec<T>, E> {
    let mut keyed = items
        .map(|item| Ok((postcard::to_allocvec(key(&item)).map_err(E::custom)?, item)))
        .collect::<Result<Vec<_>, E>>()?;
    keyed.sort_unstable_by(|(a, _), (b, _)| a.cmp(b));
    Ok(keyed.into_iter().map(|(_, item)| item).collect())
}

#[cfg(test)]
mod tests {
    use bit_set::BitSet;

    use super::Trimmed;

    /// [`Trimmed`] writes the bytes the derived encoding writes for the set after
    /// [`BitSet::shrink_to_fit`].
    #[test]
    fn a_trimmed_bit_set_encodes_as_the_shrunk_set() {
        let mut wide = BitSet::with_capacity(1024);
        wide.insert(3);
        wide.insert(40);
        let mut short = BitSet::from_bytes(&[0b0100_0000]);
        short.insert(5);
        for set in [wide, short, BitSet::new(), BitSet::with_capacity(100)] {
            let mut shrunk = set.clone();
            shrunk.shrink_to_fit();
            assert_eq!(
                postcard::to_allocvec(&Trimmed(&set)).expect("a bit set encodes"),
                postcard::to_allocvec(&shrunk).expect("a bit set encodes"),
                "{set:?}"
            );
        }
    }
}
