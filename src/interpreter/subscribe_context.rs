//! What a `TileOperator::subscribe` records about the producers it builds.

use super::{
    Consumer, Projection, SharedConsumer, SourceRegistry, TileGuard, Tiling, value_probe::ProbeSlot,
};
use std::{
    collections::HashMap,
    sync::{Arc, Weak},
};

#[derive(Clone)]
struct InitialPush {
    reader: Weak<dyn Consumer>,
    region: StartupRegion,
}

/// A whole-record reader can use its initial wake only while every field remains held.
#[derive(Clone)]
pub(crate) enum StartupRegion {
    Keys(Projection),
    WholeRecord,
}

impl From<Projection> for StartupRegion {
    fn from(region: Projection) -> Self {
        Self::Keys(region)
    }
}

impl StartupRegion {
    pub(crate) fn held(&self, released: &TileGuard, tiling: &Tiling) -> Projection {
        match self {
            Self::Keys(region) => region.minus(&Projection::keys_named_whole(released, tiling)),
            Self::WholeRecord if released.is_empty() => Projection::Everything,
            Self::WholeRecord => Projection::Nothing,
        }
    }
}

/// Initial pushes handed to the planner during subscription. Compiled versions share
/// the table until a later subscription adds work. A weak key cannot keep a reader
/// alive or have its address reused while it remains in the table.
#[derive(Clone, Default)]
pub(crate) struct StartupPushes(Arc<HashMap<usize, InitialPush>>);

impl StartupPushes {
    pub(crate) fn record(&mut self, reader: &SharedConsumer, region: impl Into<StartupRegion>) {
        let key = Arc::as_ptr(reader) as *const () as usize;
        let old = Arc::make_mut(&mut self.0).insert(
            key,
            InitialPush {
                reader: Arc::downgrade(reader),
                region: region.into(),
            },
        );
        debug_assert!(
            old.is_none(),
            "a subscription registers its initial push once"
        );
    }

    pub(crate) fn for_reader(&self, reader: &SharedConsumer) -> Option<&StartupRegion> {
        self.0
            .get(&(Arc::as_ptr(reader) as *const () as usize))
            .map(|push| &push.region)
    }

    pub(crate) fn include(&self, tables: &mut Vec<Self>) {
        if !self.0.is_empty() && !tables.iter().any(|other| Arc::ptr_eq(&other.0, &self.0)) {
            tables.push(self.clone());
        }
    }

    pub(crate) fn snapshot(&mut self) -> Self {
        if self.0.values().any(|push| push.reader.strong_count() == 0) {
            Arc::make_mut(&mut self.0).retain(|_, push| push.reader.strong_count() != 0);
        }
        self.clone()
    }
}

/// What a `subscribe` records about the producers it builds: the probe slot each takes, and the
/// source producers each compilation and fan-out registered. A `GlobalContext` owns one as long
/// as it lives, and lends it to every `TileOperator::subscribe` of its compilations.
#[derive(Default)]
pub struct SubscribeContext {
    pub(crate) probes: ProbeSlot,
    pub(crate) startup: StartupPushes,
    /// The source producers registered under each subscription still in progress, innermost last
    /// ([`begin_source_producers`](Self::begin_source_producers)).
    producer_frames: Vec<Vec<String>>,
    /// Source lifetimes and notification registrations.
    sources: SourceRegistry,
}

impl SubscribeContext {
    pub fn new() -> Self {
        Self::default()
    }

    /// The probe slot every producer subscribed under this context holds. Every `subscribe`
    /// receives the context, so a producer takes the slot at construction with no ambient state.
    pub fn probes(&self) -> &ProbeSlot {
        &self.probes
    }

    /// Open a frame recording every producer that registers with a data source until the matching
    /// [`end_source_producers`](Self::end_source_producers).
    ///
    /// A source producer is attributed to whatever subscribed it, so the branch table can say which
    /// producers a branch holds: a fan-out records the producers its input chain registered, and a
    /// compilation the producers its outputs registered (`src/ccl/design/program-evolution.md`,
    /// "Routes across branches"). Frames nest, because a fan-out's input is subscribed from inside
    /// a compilation's.
    pub fn begin_source_producers(&mut self) {
        self.producer_frames.push(Vec::new());
    }

    /// Close the innermost frame and return the producers registered in it.
    ///
    /// The producers are also added to the enclosing frame, so a frame's record covers every
    /// producer registered below it, including those under a nested fan-out.
    pub fn end_source_producers(&mut self) -> Vec<String> {
        let producers = self
            .producer_frames
            .pop()
            .expect("`end_source_producers` closes a frame `begin_source_producers` opened");
        if let Some(outer) = self.producer_frames.last_mut() {
            outer.extend(producers.iter().cloned());
        }
        producers
    }

    /// Record that the producer named `producer` registered with a data source.
    ///
    /// A registration outside every frame is attributed to nothing. Only a subscription made
    /// outside a compilation does that, which a test that subscribes an operator by hand is.
    pub fn note_source_producer(&mut self, producer: String) {
        if let Some(frame) = self.producer_frames.last_mut() {
            frame.push(producer);
        }
    }

    /// The sources and notification registrations owned by this context.
    pub fn source_registry(&mut self) -> &mut SourceRegistry {
        &mut self.sources
    }
}
