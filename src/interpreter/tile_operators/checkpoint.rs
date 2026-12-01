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
pub(crate) const FORMAT: u8 = 5 | if cfg!(debug_assertions) { 0x80 } else { 0 };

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
    /// outside `changed`. The whole parts are compared by their [`DeltaParts::whole`] bytes.
    Keyed {
        changed: TileGuard,
        removed: TileGuard,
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

    use super::{decode, encode};
    use crate::ccl::nominal::{NominalCtor, NominalDecl};
    use crate::ccl::{BaseType, FieldKey, Label, TagMap, Type};
    use crate::interpreter::tile_operators::test_helpers::two_levels_of_ints;
    use crate::interpreter::{ColumnValue, FunctionDef, Predicate, Tile, Value};

    const PINNED: [u8; 22] = [
        8, 1, 4, 115, 111, 109, 101, 0, 0, 5, 3, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 4,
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
