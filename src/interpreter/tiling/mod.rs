//! Core tiling types: [`Tiling`], [`Tile`], [`TileGuard`], [`FunctionGuard`], [`Predicate`].
//!
//! These types describe the shape, data, and region-tracking for the tile-based
//! dataflow evaluation model.

use std::{collections::HashMap, hash::Hash};

mod curry_level;
mod guard;
mod interval_sets;
mod missing_rows;
mod predicate;
mod projection;
mod tile;
mod tiling_kind;

pub(crate) use curry_level::*;
pub(crate) use guard::*;
pub(crate) use interval_sets::*;
pub(crate) use missing_rows::*;
pub(crate) use predicate::*;
pub(crate) use projection::*;
pub(crate) use tile::*;
pub(crate) use tiling_kind::*;

/// Apply `f` to every value in a `HashMap`, producing a new map with the same keys.
pub(crate) fn transform_hashmap_values<K: Clone + Eq + Hash, InputV, V, F: Fn(&InputV) -> V>(
    source: &HashMap<K, InputV>,
    f: F,
) -> HashMap<K, V> {
    source.iter().map(|(k, v)| (k.clone(), f(v))).collect()
}

#[cfg(test)]
pub(super) mod tests {
    use smol_str::SmolStr;

    use crate::ccl::BaseType;
    use crate::interpreter::{Extent, Tiling};

    // ── helpers ───────────────────────────────────────────────────────────────

    pub(crate) fn int() -> Extent {
        Extent::Base(BaseType::Int)
    }

    pub(crate) fn bool_ext() -> Extent {
        Extent::Base(BaseType::Bool)
    }

    pub(crate) fn range(end: u64) -> Extent {
        Extent::uint_range(end)
    }

    /// A one-level function tiling over a scalar codomain.
    pub(crate) fn scalar_function(domain: Extent, codomain: Extent) -> Tiling {
        Tiling::data_function(domain, Tiling::cells(codomain))
    }

    /// A two-level tiling, the shape most callers want.
    pub(crate) fn two_level(outer: Extent, inner: Extent, codomain: Extent) -> Tiling {
        Tiling::data_function(outer, Tiling::data_function(inner, Tiling::cells(codomain)))
    }

    pub(crate) fn record_tiling(fields: &[(&str, Tiling)]) -> Tiling {
        Tiling::Record(
            fields
                .iter()
                .map(|(k, v)| (SmolStr::from(*k), v.clone()))
                .collect(),
        )
    }
}
