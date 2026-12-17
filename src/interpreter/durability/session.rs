//! A covered group advances its own subscriptions before publishing outcomes.
use super::ReleaseGate;
use crate::interpreter::{
    TileGuard,
    tile_operators::{TileProducer, checkpoint},
};
use std::sync::Arc;

pub(crate) type Gates = Vec<Vec<Option<Arc<ReleaseGate>>>>;
type Edge = (Arc<ReleaseGate>, TileGuard);
pub(crate) fn edges(inputs: &[Option<Arc<ReleaseGate>>], bytes: &[u8]) -> Vec<Edge> {
    let guards: Vec<TileGuard> = checkpoint::decode("input guards", bytes);
    assert_eq!(
        guards.len(),
        inputs.len(),
        "a checkpoint covers each declared input once"
    );
    inputs
        .iter()
        .zip(guards)
        .filter_map(|(gate, guard)| Some((gate.clone()?, guard)))
        .collect()
}

pub(crate) fn advance(p: &dyn TileProducer) {
    if let Some(gate) = p.base().release_gate.get()
        && let Some(g) = gate.advance()
    {
        p.deliver_release(g);
    }
}
