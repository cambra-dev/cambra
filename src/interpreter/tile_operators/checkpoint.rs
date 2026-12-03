//! The encoding of a breaker's checkpoint: [`encode`] writes what
//! [`Checkpointed::checkpoint`](super::Checkpointed::checkpoint) copies out as bytes, and
//! [`decode`] reads it back for
//! [`Checkpointed::restore`](super::Checkpointed::restore). The durable run writes them
//! to its store (`crate::interpreter::durability`).

use serde::{Serialize, de::DeserializeOwned};

use crate::interpreter::TileGuard;

/// The version of the encoding [`encode`] writes, its first byte. A change to a checkpointed
/// type's serialized shape changes it, and [`decode`] refuses any other. Its high bit marks a
/// build with debug assertions, whose checkpoints hold fields a release build's do not.
pub(crate) const FORMAT: u8 = 6 | if cfg!(debug_assertions) { 0x80 } else { 0 };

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
/// Where `bytes` begins with another [`FORMAT`], or does not hold a `T`.
pub(crate) fn decode<T: DeserializeOwned>(breaker: &str, bytes: &[u8]) -> T {
    let Some((&format, state)) = bytes.split_first() else {
        panic!("{breaker} restores from an empty checkpoint");
    };
    assert_eq!(
        format, FORMAT,
        "{breaker} restores a checkpoint of format {format}, not {FORMAT}"
    );
    postcard::from_bytes(state)
        .unwrap_or_else(|error| panic!("{breaker} restores the state it encoded: {error}"))
}

/// What changed in a breaker since its previous copy
/// ([`Checkpointed::take_changes`](super::Checkpointed::take_changes)).
pub enum Changes {
    /// The copy is the whole checkpoint: the breaker does not name its changes.
    Whole,
    /// The state outside `changed` and `removed`, two regions of the breaker's tiling, is as the
    /// previous copy had it. `changed` covers every part of the state the breaker added or
    /// replaced since that copy. `removed` covers every part it dropped, and no part it holds
    /// outside `changed`. `whole_changed` is `false` only where no operation since that copy
    /// changed the whole parts. Where both regions are empty and `whole_changed` is `false`, a
    /// copy encodes none of the state and writes nothing while the breaker's issued releases are
    /// as the latest record has them. Where those releases moved, the copy writes a delta that
    /// carries the whole parts unchanged.
    Keyed {
        changed: TileGuard,
        removed: TileGuard,
        whole_changed: bool,
    },
}

/// The payload of a delta, as
/// [`Checkpointed::checkpoint_delta`](super::Checkpointed::checkpoint_delta) encodes it.
pub struct DeltaParts {
    /// The state restricted to the changed region.
    pub(crate) region: Vec<u8>,
    /// The whole parts: the state that no region of the breaker's tiling holds.
    pub(crate) whole: Vec<u8>,
}

/// One delta of a breaker's checkpoint chain: what
/// [`Checkpointed::apply_deltas`](super::Checkpointed::apply_deltas) applies to the state
/// before it.
#[derive(serde::Serialize, serde::Deserialize)]
pub struct Delta {
    pub(crate) changed: TileGuard,
    pub(crate) removed: TileGuard,
    pub(crate) region: Vec<u8>,
    pub(crate) whole: Vec<u8>,
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;
    use std::fmt::Debug;

    use bit_set::BitSet;
    use intervalsets::{Interval, IntervalSet};
    use serde::{Serialize, de::DeserializeOwned};
    use smol_str::SmolStr;

    use super::{decode, encode};
    use crate::ccl::nominal::{NominalCtor, NominalDecl};
    use crate::ccl::{BaseType, FieldKey, Label, TagMap, Type};
    use crate::interpreter::commit_operator::CommitEngine;
    use crate::interpreter::tile_operators::test_helpers::two_levels_of_ints;
    use crate::interpreter::{
        ColumnValue, FunctionDef, Position, Predicate, Tile, TileGuard, Value,
    };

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
        decodes_to_itself(Predicate::Record(HashMap::from([
            ("a".into(), Predicate::point(Value::String("x".into()))),
            ("b".into(), Predicate::False),
        ])));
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

    /// A hash set as a debug build's checkpoint holds one.
    #[cfg(debug_assertions)]
    #[derive(Serialize, PartialEq)]
    struct Members(
        #[serde(serialize_with = "crate::interpreter::types::canonical::set_by_encoding")]
        std::collections::HashSet<Value>,
    );

    /// A commit engine seeded with `keys` and stepped once, writing each of them.
    fn stepped_engine(keys: Vec<u64>) -> CommitEngine {
        let mut engine = CommitEngine::seeded_at(
            None,
            keys.iter()
                .map(|&at| (Value::UInt(at), Value::Int(-1)))
                .collect(),
        );
        engine.step(
            Position::new(Value::UInt(1)),
            Some(
                keys.iter()
                    .map(|&at| (Value::UInt(at), Value::Int(at as i64)))
                    .collect(),
            ),
        );
        engine
    }

    /// A record tile with a field per key, each absent at its first row. Each absent bit set's
    /// capacity follows the first key, so two orders of `keys` give the bit sets two capacities.
    fn record_with_absent_rows(keys: Vec<u64>) -> Tile {
        let capacity = 1 + 64 * keys[0] as usize;
        let name = |at: u64| SmolStr::from(format!("f{at}"));
        let absent = keys
            .iter()
            .map(|&at| {
                let mut rows = BitSet::with_capacity(capacity);
                rows.insert(0);
                (name(at), rows)
            })
            .collect();
        let fields = keys
            .into_iter()
            .map(|at| (name(at), Tile::Scalar(ColumnValue::UInts(vec![at, at]))))
            .collect();
        Tile::Record { fields, absent }
    }

    /// Each map and set a checkpoint holds, built twice from one set of entries in opposite
    /// insertion orders, encodes to one sequence of bytes, as does a bit set at two capacities. Two
    /// maps built apart iterate in different orders.
    #[test]
    fn equal_states_encode_to_equal_bytes() {
        fn twice<T: Serialize + PartialEq>(build: impl Fn(Vec<u64>) -> T) {
            let keys: Vec<u64> = (0..64).collect();
            let (forward, backward) =
                (build(keys.clone()), build(keys.into_iter().rev().collect()));
            assert!(forward == backward, "the two builds hold one state");
            assert_eq!(encode("a test", &forward), encode("a test", &backward));
        }
        let name = |at: u64| SmolStr::from(format!("f{at}"));
        twice(|keys| {
            Value::Record(
                keys.into_iter()
                    .map(|at| (name(at), Value::UInt(at)))
                    .collect(),
            )
        });
        twice(|keys| {
            Tile::record(
                keys.into_iter()
                    .map(|at| (name(at), Tile::Scalar(ColumnValue::UInts(vec![at]))))
                    .collect(),
            )
        });
        twice(|keys| {
            Predicate::Record(
                keys.into_iter()
                    .map(|at| (name(at), Predicate::point(Value::UInt(at))))
                    .collect(),
            )
        });
        twice(|keys| {
            TileGuard::Record(
                keys.into_iter()
                    .map(|at| {
                        (
                            name(at),
                            TileGuard::Scalar(Predicate::point(Value::UInt(at))),
                        )
                    })
                    .collect(),
            )
        });
        twice(stepped_engine);
        twice(record_with_absent_rows);
        #[cfg(debug_assertions)]
        twice(|keys| Members(keys.into_iter().map(Value::UInt).collect()));
        let mut wide = BitSet::with_capacity(1024);
        wide.insert(0);
        let deleted = |deleted: BitSet| {
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(vec![0])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![0]))),
                Predicate::False,
                deleted,
            )
        };
        let (wide, narrow) = (deleted(wide), deleted(BitSet::from_bytes(&[0b1000_0000])));
        assert_eq!(wide, narrow);
        assert_eq!(encode("a test", &wide), encode("a test", &narrow));
    }

    #[test]
    fn a_record_tile_and_a_commit_engine_decode_to_the_ones_encoded() {
        let keys: Vec<u64> = (0..8).rev().collect();
        decodes_to_itself(record_with_absent_rows(keys.clone()));
        let engine = stepped_engine(keys);
        assert!(decode::<CommitEngine>("a test", &encode("a test", &engine)) == engine);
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
        let guard = TileGuard::Function(crate::interpreter::FunctionGuard::Domain(
            Predicate::Intervals(IntervalSet::new(vec![Interval::closed(
                Value::UInt(1),
                Value::UInt(4),
            )])),
        ));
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
    #[should_panic(expected = "restores a checkpoint of format 0, not")]
    fn a_checkpoint_of_another_format_is_refused() {
        let mut bytes = encode("a test", &Value::UInt(1));
        bytes[0] = 0;
        decode::<Value>("a test", &bytes);
    }
}
