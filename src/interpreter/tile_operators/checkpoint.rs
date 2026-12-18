//! The encoding of a breaker's checkpoint: [`encode`] writes what
//! [`Checkpointed::reserve_checkpoint`](super::Checkpointed::reserve_checkpoint) copies out as bytes, and
//! [`decode`] reads it back for
//! [`Checkpointed::restore`](super::Checkpointed::restore). The durable run writes them
//! to its store (`crate::interpreter::durability`).

use serde::{Serialize, de::DeserializeOwned};

pub(crate) mod parts;

/// The version of the encoding [`encode`] writes, its first byte. A change to a checkpointed
/// type's serialized shape changes it, and [`decode`] refuses any other. Its high bit marks a
/// build with debug assertions, whose checkpoints hold fields a release build's do not.
pub(crate) const FORMAT: u8 = 54 | if cfg!(debug_assertions) { 0x80 } else { 0 };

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

/// Independent captures may wait for one breaker. Groups only try locks so they never
/// wait for a member that can call back into a held member.
#[derive(Clone, Copy)]
pub enum Reservation {
    Independent,
    Group,
}
impl Reservation {
    pub(crate) fn lock<T>(
        self,
        mutex: &std::sync::Mutex<T>,
    ) -> Option<std::sync::MutexGuard<'_, T>> {
        match self {
            Self::Independent => Some(
                mutex
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner),
            ),
            Self::Group => super::try_unpoison(mutex.try_lock()).ok(),
        }
    }
    pub(crate) fn read<T>(
        self,
        lock: &std::sync::RwLock<T>,
    ) -> Option<std::sync::RwLockReadGuard<'_, T>> {
        match self {
            Self::Independent => Some(
                lock.read()
                    .unwrap_or_else(std::sync::PoisonError::into_inner),
            ),
            Self::Group => super::try_unpoison(lock.try_read()).ok(),
        }
    }
    pub(crate) fn write<T>(
        self,
        lock: &std::sync::RwLock<T>,
    ) -> Option<std::sync::RwLockWriteGuard<'_, T>> {
        match self {
            Self::Independent => Some(
                lock.write()
                    .unwrap_or_else(std::sync::PoisonError::into_inner),
            ),
            Self::Group => super::try_unpoison(lock.try_write()).ok(),
        }
    }
}
/// A group obtains every reservation before detaching its first value.
/// The encoded result is independent of every guard and live producer.
pub type Reserved<'a> = Box<dyn FnMut() -> Detached + 'a>;
pub type Detached = Box<dyn FnOnce() -> Snapshot + Send>;

/// Encoding runs after every reservation has been dropped. Point changes
/// follow range removals within the same atomic batch.
pub struct Snapshot {
    pub(crate) state: Vec<u8>,
    pub(crate) guards: Vec<u8>,
    pub(crate) parts: Vec<(Vec<u8>, Option<Vec<u8>>)>,
    pub(crate) ranges: Vec<std::ops::RangeInclusive<Vec<u8>>>,
}

#[cfg(test)]
impl Snapshot {
    pub(crate) fn whole(self) -> (Vec<u8>, Vec<u8>) {
        assert!(
            self.parts.is_empty() && self.ranges.is_empty(),
            "a whole-state test frame must preserve every checkpoint part"
        );
        (self.state, self.guards)
    }
}

pub fn detach<T: Serialize + Send + 'static>(
    name: String,
    state: T,
    inputs: Vec<crate::interpreter::TileGuard>,
) -> Detached {
    Box::new(move || Snapshot {
        state: encode(&name, &state),
        guards: encode("input guards", &inputs),
        parts: Vec::new(),
        ranges: Vec::new(),
    })
}

/// Borrow a store and its participating breakers without waiting on the cycle.
/// Failure drops reservations before any member copies state. Encoding begins
/// after all the reservations and the store borrow have been released.
pub(crate) fn detach_group(
    store: &super::StoreCell,
    handles: &[crate::interpreter::dispatcher::BreakerHandle],
) -> Option<Vec<Detached>> {
    let store = store.try_read().ok()?;
    let members = handles
        .iter()
        .map(|h| &**h)
        .chain(std::iter::once(store.as_breaking()?));
    let mut reserved = members
        .map(|p| p.reserve_checkpoint(Reservation::Group))
        .collect::<Option<Vec<_>>>()?;
    Some(reserved.iter_mut().map(|copy| copy()).collect())
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;
    use std::fmt::Debug;

    use bit_set::BitSet;
    use intervalsets::{Interval, IntervalSet};
    use serde::{Serialize, de::DeserializeOwned};

    use super::{decode, encode};
    use crate::ccl::{FieldKey, Label, TagMap};
    use crate::interpreter::tile_operators::test_helpers::two_levels_of_ints;
    use crate::interpreter::{ColumnValue, FunctionDef, Predicate, Tile, Value};

    const PINNED: [u8; 23] = [
        8, 1, 4, 115, 111, 109, 101, 0, 0, 0, 5, 3, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 4,
    ];

    fn decodes_to_itself<T: Serialize + DeserializeOwned + PartialEq + Debug>(state: T) {
        assert_eq!(decode::<T>("a test", &encode("a test", &state)), state);
    }

    fn tag(name: &str) -> FieldKey {
        FieldKey::Name(Label::new(name))
    }

    #[test]
    fn a_predicate_decodes_to_the_one_encoded() {
        let intervals = Predicate::Intervals(IntervalSet::new(vec![
            Interval::unbound_open(Value::int(-4)),
            Interval::open_closed(Value::int(3), Value::int(9)),
            Interval::closed_unbound(Value::int(20)),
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
            inner: Box::new(Value::int(-3)),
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
        bytes[0] = 17 | (bytes[0] & 0x80);
        decode::<Value>("a test", &bytes);
    }
}

#[test]
fn a_restored_constructor_retains_its_payload_order() {
    use crate::{ccl::Label, interpreter::ValueOrder};
    let order = ValueOrder::Fields(vec![
        ("z".into(), ValueOrder::Natural),
        ("a".into(), ValueOrder::Natural),
    ]);
    let tag = Label::ctor_tag("placed", order.into());
    let restored: Label = decode("constructor", &encode("constructor", &tag));
    assert_eq!(restored, tag);
    assert_eq!(
        restored.payload_order(),
        tag.payload_order(),
        "a recovered constructor compares fields in declaration order"
    );
}
