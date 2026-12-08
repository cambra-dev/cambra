//! The encoding of a breaker's checkpoint: [`encode`] writes each part a breaker copies out
//! ([`Checkpointed`](super::Checkpointed)) as bytes, and [`try_decode`] reads it back for
//! [`Checkpointed::decode_parts`](super::Checkpointed::decode_parts). The durable run writes the
//! parts to its committer (`crate::interpreter::durability`).

use std::collections::HashSet;
use std::hash::Hash;
use std::sync::Arc;

use serde::{Serialize, de::DeserializeOwned};

/// The version of the encoding [`encode`] writes, its first byte. A change to a checkpointed
/// type's serialized shape changes it, and [`decode`] refuses any other. Its high bit marks a
/// build with debug assertions, whose checkpoints hold fields a release build's do not.
pub(crate) const FORMAT: u8 = 3 | if cfg!(debug_assertions) { 0x80 } else { 0 };

/// Encode `state`, which the breaker `breaker` copies out, as its checkpoint's bytes: the
/// [`FORMAT`] byte, then `state` in postcard.
///
/// # Panics
///
/// Where `state` holds a value with no encoding, such as a compiled scalar function.
pub(crate) fn encode<T: Serialize + ?Sized>(breaker: &str, state: &T) -> Vec<u8> {
    postcard::to_extend(state, vec![FORMAT])
        .unwrap_or_else(|error| panic!("{breaker} encodes its state: {error}"))
}

/// Decode the state [`encode`] wrote for `breaker`.
///
/// # Panics
///
/// Where `bytes` begins with another [`FORMAT`], or does not hold a `T` ([`try_decode`]).
pub(crate) fn decode<T: DeserializeOwned>(breaker: &str, bytes: &[u8]) -> T {
    try_decode(breaker, bytes).unwrap_or_else(|why| panic!("{why}"))
}

/// [`decode`], answering why `bytes` holds no `T` [`encode`] wrote for `breaker`: it is empty,
/// begins with another [`FORMAT`], or holds something else.
pub(crate) fn try_decode<T: DeserializeOwned>(breaker: &str, bytes: &[u8]) -> Result<T, String> {
    let Some((&format, state)) = bytes.split_first() else {
        return Err(format!("{breaker} restores from an empty checkpoint"));
    };
    if format != FORMAT {
        return Err(format!(
            "{breaker} restores a checkpoint of format {format}, not {FORMAT}"
        ));
    }
    let (value, rest) = postcard::take_from_bytes(state)
        .map_err(|error| format!("{breaker} restores the state it encoded: {error}"))?;
    if !rest.is_empty() {
        return Err(format!(
            "{breaker} has {} trailing checkpoint bytes",
            rest.len()
        ));
    }
    Ok(value)
}

/// A part of a breaker's state: the unit a checkpoint record holds and a copy writes or deletes
/// (`docs/durability.md`, "Parts"). Every breaker's state is a map from part to bytes. A
/// whole-state breaker holds only [`Part::Unkeyed`]. A keyed breaker holds one [`Part::Key`] per
/// key of its state, and the state that no key holds, such as what its input stated, under
/// [`Part::Unkeyed`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Part {
    /// The state no key holds.
    Unkeyed,
    /// The state under one key, the key encoded by [`encode_key`].
    Key(Vec<u8>),
}

/// A breaker's keyed parts: each key, as [`Part::Key`] holds it, with its encoded part.
pub type KeyedParts = Vec<(Vec<u8>, Vec<u8>)>;

/// Encode a part's key as [`Part::Key`] holds it: postcard, with no [`FORMAT`] byte, since the
/// record the key names carries one.
///
/// # Panics
///
/// Where `key` holds a value with no encoding.
pub(crate) fn encode_key<T: Serialize + ?Sized>(key: &T) -> Vec<u8> {
    postcard::to_allocvec(key).unwrap_or_else(|error| panic!("a part's key encodes: {error}"))
}

/// Decode a key [`encode_key`] wrote.
///
/// # Panics
///
/// Where `bytes` does not hold a `T` ([`try_decode_key`]).
pub(crate) fn decode_key<T: DeserializeOwned>(bytes: &[u8]) -> T {
    try_decode_key(bytes).unwrap_or_else(|why| panic!("{why}"))
}

/// [`decode_key`], answering why `bytes` holds no `T`.
pub(crate) fn try_decode_key<T: DeserializeOwned>(bytes: &[u8]) -> Result<T, String> {
    let (key, rest) = postcard::take_from_bytes(bytes)
        .map_err(|error| format!("cannot decode a checkpoint key: {error}"))?;
    if !rest.is_empty() {
        return Err(format!(
            "{} trailing bytes after a checkpoint key",
            rest.len()
        ));
    }
    Ok(key)
}

/// Refuse `keyed` where it holds a part: `breaker` holds its whole state as one part.
pub(crate) fn unkeyed_only(breaker: &str, keyed: &KeyedParts) -> Result<(), String> {
    match keyed.is_empty() {
        true => Ok(()),
        false => Err(format!(
            "{breaker} holds its whole state as one part, and the checkpoint holds {} keyed parts \
             of it",
            keyed.len()
        )),
    }
}

/// A breaker's parts as [`Checkpointed::decode_parts`](super::Checkpointed::decode_parts) answers
/// them, for [`Checkpointed::install_parts`](super::Checkpointed::install_parts) of the same
/// breaker. Each breaker decodes to a type of its own, which only that breaker reads.
pub type DecodedParts = Box<dyn std::any::Any>;

/// The `T` that `decoded` holds, which `breaker`'s
/// [`decode_parts`](super::Checkpointed::decode_parts) answered.
///
/// # Panics
///
/// Where `decoded` holds another type: another breaker decoded it.
pub(crate) fn decoded<T: 'static>(breaker: &str, decoded: DecodedParts) -> T {
    *decoded
        .downcast::<T>()
        .unwrap_or_else(|_| panic!("{breaker} installs only the parts it decoded itself"))
}

/// Which keys of a breaker's parts a removal names, by the key as [`Part::Key`] holds it. A
/// durable run's commit thread calls it on every keyed record it holds of the breaker
/// (`docs/durability.md`, "Parts"), so it holds no handle on the breaker.
pub(crate) type KeyFilter = Arc<dyn Fn(&[u8]) -> bool + Send + Sync>;

/// What changed in a breaker since its previous copy
/// ([`Checkpointed::take_changes`](super::Checkpointed::take_changes)).
pub enum Changes {
    /// The breaker gathered nothing, so any part may have changed: a keyed breaker answers it
    /// until a copy first asks. A copy writes every part.
    Every,
    /// The parts that changed. A copy removes the keys the filters name before it writes
    /// `changed`. The two key sets are disjoint, every key in `changed` is one the breaker holds,
    /// and no key in `removed` or named by a filter is, unless `changed` holds it.
    Since {
        /// The keys whose parts the breaker added or replaced, each with its part encoded.
        changed: KeyedParts,
        /// The keys whose parts the breaker dropped.
        removed: Vec<Vec<u8>>,
        /// Filters that name more keys the breaker dropped.
        removed_where: Vec<KeyFilter>,
        /// Whether the unkeyed part changed.
        unkeyed: bool,
    },
}

impl Changes {
    /// A change of the unkeyed part alone, which a whole-state breaker answers for every copy.
    pub(crate) fn unkeyed() -> Self {
        Self::Since {
            changed: Vec::new(),
            removed: Vec::new(),
            removed_where: Vec::new(),
            unkeyed: true,
        }
    }
}

/// The keys a keyed breaker changed and removed since a durable run's latest copy took them,
/// and whether its unkeyed part changed. A breaker keeps it as an `Option`, `None` until the first
/// copy asks ([`take`](Self::take)), so a run that copies nothing gathers nothing.
pub(crate) struct KeyChanges<K> {
    changed: HashSet<K>,
    removed: HashSet<K>,
    removed_where: Vec<KeyFilter>,
    unkeyed: bool,
}

impl<K: Hash + Eq + Serialize> KeyChanges<K> {
    /// Record that the part under `key` was added or replaced.
    pub(crate) fn change(&mut self, key: K) {
        self.removed.remove(&key);
        self.changed.insert(key);
    }

    /// Record that the part under `key` was dropped.
    pub(crate) fn remove(&mut self, key: K) {
        self.changed.remove(&key);
        self.removed.insert(key);
    }

    /// Record that the breaker dropped the part under every key `covers` names, a region it read
    /// off a release rather than a list of keys. A change recorded earlier of a key it names is
    /// dropped: the copy removes the key, and a later change writes it again after the removal.
    pub(crate) fn remove_where(&mut self, covers: KeyFilter) {
        self.changed.retain(|key| !covers(&encode_key(key)));
        self.removed_where.push(covers);
    }

    /// [`remove_where`](Self::remove_where) for a filter that names every key the filters recorded
    /// before it named, such as one over a breaker's cumulative released guard: it replaces them,
    /// so a copy applies one filter however many releases came between copies.
    pub(crate) fn remove_where_superseding(&mut self, covers: KeyFilter) {
        self.removed_where.clear();
        self.remove_where(covers);
    }

    /// Record that the unkeyed part changed.
    pub(crate) fn change_unkeyed(&mut self) {
        self.unkeyed = true;
    }

    /// Answer what `changes` gathered, each changed key with its part as `encode` encodes it, and
    /// start gathering again. A first call answers [`Changes::Every`], since nothing gathered
    /// before it. The breaker records a change of a key after it adds or replaces the key's part,
    /// and a removal after it drops the part, so the latest record of a key says whether the
    /// breaker holds it. The caller holds the lock that guards the breaker's state and `changes`
    /// ([`Checkpointed::take_changes`](super::Checkpointed::take_changes)).
    pub(crate) fn take(
        changes: &mut Option<Self>,
        mut encode: impl FnMut(&K) -> Vec<u8>,
    ) -> Changes {
        let Some(taken) = changes.replace(Self {
            changed: HashSet::new(),
            removed: HashSet::new(),
            removed_where: Vec::new(),
            unkeyed: false,
        }) else {
            return Changes::Every;
        };
        Changes::Since {
            changed: taken
                .changed
                .iter()
                .map(|key| (encode_key(key), encode(key)))
                .collect(),
            removed: taken.removed.iter().map(encode_key).collect(),
            removed_where: taken.removed_where,
            unkeyed: taken.unkeyed,
        }
    }
}

/// Whether `a` and `b`, two encodings of a `T` that the breaker `breaker` wrote, decode to equal
/// values: [`Checkpointed::same_part`](super::Checkpointed::same_part) of a part that holds a map,
/// which encodes in its iteration order.
pub(crate) fn same_decoded<T: DeserializeOwned + PartialEq>(
    breaker: &str,
    a: &[u8],
    b: &[u8],
) -> bool {
    decode::<T>(breaker, a) == decode::<T>(breaker, b)
}

#[cfg(test)]
mod tests {
    use std::collections::{HashMap, HashSet};
    use std::fmt::Debug;

    use bit_set::BitSet;
    use intervalsets::{Interval, IntervalSet};
    use serde::{Serialize, de::DeserializeOwned};

    use super::{decode, encode};
    use crate::ccl::nominal::{NominalCtor, NominalDecl};
    use crate::ccl::{BaseType, FieldKey, Label, TagMap, Type};
    use crate::interpreter::tile_operators::test_helpers::two_levels_of_ints;
    use crate::interpreter::{ColumnValue, FunctionDef, Predicate, Tile, Value};

    const PINNED: [u8; 22] = [
        8, 1, 4, 115, 111, 109, 101, 0, 0, 5, 3, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 4,
    ];

    /// [`the_encoding_is_pinned`]'s collection tile, encoded.
    const PINNED_TILE: [u8; 17] = [3, 1, 0, 0, 2, 2, 2, 5, 0, 1, 2, 1, 6, 1, 0, 0, 2];

    fn decodes_to_itself<T: Serialize + DeserializeOwned + PartialEq + Debug>(state: T) {
        assert_eq!(decode::<T>("a test", &encode("a test", &state)), state);
    }

    fn tag(name: &str) -> FieldKey {
        FieldKey::Name(Label::new(name))
    }

    #[test]
    fn a_predicate_decodes_to_the_one_encoded() {
        let intervals = Predicate::Intervals(IntervalSet::new(vec![
            Interval::unbound_open(Value::Int(-4)),
            Interval::open_closed(Value::Int(3), Value::Int(9)),
            Interval::closed_unbound(Value::Int(20)),
        ]));
        decodes_to_itself(intervals.clone());
        decodes_to_itself(Predicate::Intervals(IntervalSet::new(vec![
            Interval::unbounded(),
        ])));
        decodes_to_itself(Predicate::qualified(
            Predicate::point(Value::UInt(1)),
            intervals.clone(),
        ));
        decodes_to_itself(Predicate::tagged(
            TagMap::from_arms(vec![
                (tag("commit"), intervals),
                (tag("retry"), Predicate::True),
            ]),
            false,
        ));
        decodes_to_itself(Predicate::record(HashMap::from([
            ("a".into(), Predicate::point(Value::String("x".into()))),
            ("b".into(), Predicate::False),
        ])));
        // Two overlapping boxes are correlated, so their union is an indexed record predicate.
        let span = |(lo, hi): (u64, u64)| {
            Predicate::intervals(IntervalSet::new(vec![Interval::closed(
                Value::UInt(lo),
                Value::UInt(hi),
            )]))
        };
        let rect = |a: (u64, u64), b: (u64, u64)| {
            Predicate::normalized_record(HashMap::from([
                ("a".into(), span(a)),
                ("b".into(), span(b)),
            ]))
        };
        let indexed = rect((0, 4), (0, 2)).union(&rect((2, 6), (1, 5)));
        assert!(
            matches!(
                indexed,
                Predicate::Record(crate::interpreter::tiling::RecordPredicate::Indexed(_))
            ),
            "{indexed:?}"
        );
        decodes_to_itself(indexed.clone());
        // The keys of one record row are an indexed predicate of one product.
        let one_box = Predicate::from_column_value(&Tile::record(HashMap::from([
            ("a".into(), Tile::from_uints(vec![1])),
            ("b".into(), Tile::from_uints(vec![0])),
        ])));
        assert!(
            matches!(
                &one_box,
                Predicate::Record(crate::interpreter::tiling::RecordPredicate::Indexed(_))
            ),
            "{one_box:?}"
        );
        decodes_to_itself(one_box);
        // Equal predicates encode to equal bytes, however each was built.
        assert_eq!(
            encode("a test", &indexed),
            encode("a test", &rect((2, 6), (1, 5)).union(&rect((0, 4), (0, 2)))),
        );
    }

    #[test]
    fn a_tile_decodes_to_the_one_encoded() {
        decodes_to_itself(two_levels_of_ints().0);
        let union = Value::Union {
            tag: tag("some"),
            inner: Box::new(Value::Record(HashMap::from([
                ("at".into(), Value::UInt(7)),
                ("ok".into(), Value::Bool(true)),
            ]))),
        };
        decodes_to_itself(Tile::data_function(
            Tile::Scalar(ColumnValue::Variants(vec![union, Value::Unit])),
            Box::new(Tile::Scalar(ColumnValue::Strings(vec![
                "a".into(),
                "b".into(),
            ]))),
            Predicate::False,
            BitSet::from_bytes(&[0b0100_0000]),
        ));
    }

    #[test]
    // postcard reports a custom error without its message.
    #[should_panic(expected = "a test encodes its state")]
    fn a_compiled_function_has_no_encoding() {
        encode("a test", &Value::ComputableFunction(FunctionDef::Insert));
    }

    /// The bytes of one value of each shape a checkpoint holds most. A change to the order of a
    /// variant or a field moves them, and then [`super::FORMAT`] changes too.
    #[test]
    fn the_encoding_is_pinned() {
        let value = Value::Union {
            tag: tag("some"),
            inner: Box::new(Value::Int(-3)),
        };
        let guard = crate::interpreter::TileGuard::Function(
            crate::interpreter::FunctionGuard::Domain(Predicate::Intervals(IntervalSet::new(
                vec![Interval::closed(Value::UInt(1), Value::UInt(4))],
            ))),
        );
        assert_eq!(
            encode("a test", &(value, guard))[1..],
            PINNED,
            "the encoding after the format byte"
        );
        let tile = Tile::data_function(
            Tile::from_uints(vec![2, 5]),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![-1, 3]))),
            Predicate::False,
            BitSet::new(),
        );
        assert_eq!(
            encode("a test", &tile)[1..],
            PINNED_TILE,
            "a collection tile's encoding after the format byte"
        );
    }

    /// The declaration `lights::Light` with the constructors `red(Int)` and `green(Int)`. Each
    /// call builds it anew, and every build has one [`DeclId`](crate::ccl::nominal::DeclId).
    fn light() -> std::rc::Rc<NominalDecl> {
        declaration("Light", &["red", "green"])
    }

    fn declaration(name: &str, ctors: &[&str]) -> std::rc::Rc<NominalDecl> {
        let span = chl_parser::ast::Span::new(chl_parser::FileId::ROOT, 0, 0);
        let decl =
            NominalDecl::declared_in(vec!["lights".into()], name.into(), Vec::new(), span, false);
        decl.define(
            ctors
                .iter()
                .map(|c| {
                    NominalCtor::unwritten(
                        (*c).into(),
                        span,
                        vec![(None, Type::Base(BaseType::Int))],
                    )
                })
                .collect(),
        )
        .expect("no parameters to use");
        decl
    }

    #[test]
    fn a_constructor_tag_decodes_to_its_declaration() {
        // A fingerprint decodes to the first declaration of its content this process built, so
        // the test builds a declaration no other test shares.
        let tag = declaration("Signal", &["stop", "go"]).tag("stop");
        let decoded: Label = decode("a test", &encode("a test", &tag));
        assert_eq!(decoded, tag);
        assert_eq!(decoded.decl(), tag.decl());
    }

    /// The environment variable that carries [`a_record_decodes_in_a_new_process`]'s bytes to
    /// [`the_new_process_decodes_the_record`], as comma-separated decimals.
    const RECORD_BYTES: &str = "CAMBRA_CHECKPOINT_RECORD_BYTES";

    /// A record encoded in this process decodes in another, whose declaration table this
    /// process's ids do not reach.
    #[test]
    fn a_record_decodes_in_a_new_process() {
        let record = Value::Union {
            tag: FieldKey::Name(light().tag("green")),
            inner: Box::new(Value::Int(3)),
        };
        let bytes = encode("a test", &record);
        let bytes: Vec<String> = bytes.iter().map(u8::to_string).collect();
        let output = std::process::Command::new(std::env::current_exe().expect("the test binary"))
            .args([
                "--exact",
                "interpreter::tile_operators::checkpoint::tests::the_new_process_decodes_the_record",
                "--include-ignored",
                "--test-threads=1",
            ])
            .env(RECORD_BYTES, bytes.join(","))
            .output()
            .expect("the test binary runs");
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(
            output.status.success() && stdout.contains("1 passed"),
            "the new process decodes the record:\n{stdout}\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }

    #[test]
    #[ignore = "a_record_decodes_in_a_new_process runs it in a new process"]
    fn the_new_process_decodes_the_record() {
        let bytes: Vec<u8> = std::env::var(RECORD_BYTES)
            .expect("the bytes to decode")
            .split(',')
            .map(|b| b.parse().expect("a byte"))
            .collect();
        // Declarations seen before `Light` give it another `DeclId` here than the encoding
        // process gave it.
        for name in ["Signal", "Lamp", "Beam"] {
            declaration(name, &["on"]).tag("on");
        }
        let green = light().tag("green");
        let decoded: Value = decode("a test", &bytes);
        let Value::Union {
            tag: FieldKey::Name(tag),
            inner,
        } = decoded
        else {
            panic!("the record is a constructor's value, not {decoded:?}");
        };
        assert_eq!(tag, green);
        assert_eq!(tag.decl(), green.decl());
        assert_eq!(*inner, Value::Int(3));
    }

    /// A fingerprint no declaration of this process has fails the decode instead of panicking.
    #[test]
    fn an_unknown_fingerprint_fails_the_decode() {
        let bytes = postcard::to_allocvec(&("red", Some(0_u64))).expect("a pair encodes");
        assert!(postcard::from_bytes::<Label>(&bytes).is_err());
    }

    #[test]
    fn a_checkpoint_with_trailing_bytes_is_refused() {
        let mut bytes = encode("a test", &Value::UInt(1));
        bytes.push(0);
        assert!(
            super::try_decode::<Value>("a test", &bytes)
                .unwrap_err()
                .contains("trailing checkpoint bytes")
        );
    }

    #[test]
    #[should_panic(expected = "restores a checkpoint of format")]
    fn a_checkpoint_of_another_format_is_refused() {
        let mut bytes = encode("a test", &Value::UInt(1));
        bytes[0] = 1 | (bytes[0] & 0x80);
        decode::<Value>("a test", &bytes);
    }

    /// A first take answers every part. Later takes answer what was gathered since the one
    /// before, and a key's latest record says whether it is changed or removed.
    #[test]
    fn key_changes_answer_what_changed_since_the_previous_take() {
        let mut changes: Option<super::KeyChanges<u64>> = None;
        let part = |key: &u64| vec![u8::try_from(*key).expect("a small key")];
        assert!(matches!(
            super::KeyChanges::take(&mut changes, part),
            super::Changes::Every
        ));
        let gathered = changes.as_mut().expect("a take starts gathering");
        gathered.change(1);
        gathered.change(2);
        gathered.remove(2);
        gathered.remove(3);
        gathered.change(3);
        let taken = super::KeyChanges::take(&mut changes, part);
        let keys = |keys: &[Vec<u8>]| -> HashSet<u64> {
            keys.iter().map(|key| super::decode_key(key)).collect()
        };
        let super::Changes::Since {
            changed,
            removed,
            unkeyed: false,
            ..
        } = taken
        else {
            panic!("a take after the first answers what changed, and the unkeyed part did not");
        };
        assert_eq!(
            changed.iter().cloned().collect::<HashSet<_>>(),
            HashSet::from([
                (super::encode_key(&1_u64), vec![1]),
                (super::encode_key(&3_u64), vec![3])
            ]),
            "each changed key with its part"
        );
        assert_eq!(keys(&removed), HashSet::from([2]));
        changes
            .as_mut()
            .expect("a take starts gathering")
            .change_unkeyed();
        let taken = super::KeyChanges::take(&mut changes, part);
        assert!(
            matches!(
                taken,
                super::Changes::Since { changed, removed, unkeyed: true, .. }
                    if changed.is_empty() && removed.is_empty()
            ),
            "a change of the unkeyed part alone"
        );
    }
}
