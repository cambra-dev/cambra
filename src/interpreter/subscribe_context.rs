//! What a `TileOperator::subscribe` records about the producers it builds.

use super::source_delivery::RunSources;
use super::{
    Extent, Predicate, Projection, SharedConsumer, SourceRegistry, Tile, value_probe::ProbeSlot,
};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

/// Capture one dimension's delivery and return the keys newly known to be absent in that dimension.
pub(crate) trait RecordDimension: Send + Sync {
    fn key_reader(&self, path: &[smol_str::SmolStr]) -> Option<&str>;
    fn capture(
        &self,
        path: &[smol_str::SmolStr],
        present: Option<Tile>,
        decided: Predicate,
    ) -> Predicate;
}

/// Deliveries registered by an output and the shared inputs it reads.
#[derive(Default)]
pub(crate) struct SourceSubscriptions {
    finite: Vec<SharedConsumer>,
    ranges: Vec<RegisteredRange>,
    shared: Vec<Arc<Self>>,
}

pub(crate) struct SourceSubscription {
    input: SourceInput,
    source: Option<Extent>,
}

enum SourceInput {
    Range(SharedConsumer),
    Field(super::tile_operators::RecordInput),
}

impl SourceSubscription {
    pub(crate) fn range(reader: SharedConsumer, source: Option<Extent>) -> Self {
        Self {
            input: SourceInput::Range(reader),
            source,
        }
    }

    pub(crate) fn field(input: super::tile_operators::RecordInput, extent: &Extent) -> Self {
        Self {
            input: SourceInput::Field(input),
            source: extent.reads_a_source().then(|| extent.clone()),
        }
    }

    fn key_reader(&self) -> Option<&str> {
        match &self.input {
            SourceInput::Field(field) => field.key_reader(),
            SourceInput::Range(_) => None,
        }
    }

    pub(super) fn bind(&self, sources: &RunSources) -> super::source_delivery::ExtentSubscription {
        super::source_delivery::ExtentSubscription::new(
            self.source.as_ref(),
            self.key_reader(),
            sources,
        )
    }

    pub(super) fn deliver(
        &self,
        subscription: &mut super::source_delivery::ExtentSubscription,
        sources: &RunSources,
        landing: &mut super::dispatcher::Landing<'_>,
    ) {
        if !landing.is_delivery() {
            return;
        }
        let Some(super::source_delivery::Delta {
            present: keys,
            membership,
        }) = subscription.take(self.key_reader(), sources)
        else {
            return;
        };
        let decided = membership.decided;
        match &self.input {
            SourceInput::Range(reader) => {
                landing.publish(reader, &Projection::admitting(decided), None)
            }
            SourceInput::Field(field) => {
                let present = (!keys.is_empty()).then(|| {
                    Tile::from_values(keys, self.source.as_ref().expect("a live dimension"))
                });
                field.receive(present, decided, landing);
            }
        }
    }
}

struct RegisteredRange {
    reader: SharedConsumer,
    inputs: Vec<SourceSubscription>,
}

/// Each run tracks the decisions its range subscriptions have delivered.
pub(crate) struct RangeDelivery<'a> {
    range: &'a RegisteredRange,
    inputs: Vec<super::source_delivery::ExtentSubscription>,
    pub(crate) published: Predicate,
}

impl RangeDelivery<'_> {
    pub(crate) fn deliver(&mut self, sources: &RunSources) {
        let published =
            super::dispatcher::Landing::range_deliveries(&self.range.reader, |landing| {
                for (input, subscription) in self.range.inputs.iter().zip(&mut self.inputs) {
                    input.deliver(subscription, sources, landing);
                }
            });
        self.published = self.published.union(&published);
    }
}

impl SourceSubscriptions {
    pub(crate) fn include(&mut self, shared: &Arc<Self>) {
        self.shared.push(shared.clone());
    }

    pub(crate) fn register_finite(&mut self, reader: SharedConsumer) {
        self.finite.push(reader);
    }

    pub(crate) fn register_range(
        &mut self,
        reader: SharedConsumer,
        inputs: Vec<SourceSubscription>,
    ) {
        self.ranges.push(RegisteredRange { reader, inputs });
    }

    /// A shared input can reach several selected outputs or several slots of a single output.
    fn groups(&self) -> Vec<&Self> {
        let mut groups = Vec::new();
        let mut pending = vec![self];
        let mut seen = HashSet::new();
        while let Some(group) = pending.pop() {
            if seen.insert(std::ptr::from_ref(group)) {
                pending.extend(group.shared.iter().map(Arc::as_ref));
                groups.push(group);
            }
        }
        groups
    }

    pub(crate) fn open(&self, landing: &mut super::dispatcher::Landing<'_>) {
        for reader in self.groups().into_iter().flat_map(|group| &group.finite) {
            super::notifications::notify_shared(reader, &Projection::Everything, landing);
        }
    }

    fn ranges(&self) -> impl Iterator<Item = &RegisteredRange> {
        self.groups().into_iter().flat_map(|group| &group.ranges)
    }

    pub(crate) fn claim_sources(&self) -> Result<RunSources, String> {
        RunSources::claim(self.ranges().flat_map(|range| {
            range
                .inputs
                .iter()
                .filter_map(|input| input.source.as_ref())
        }))
    }

    pub(crate) fn deliveries(&self, sources: &RunSources) -> HashMap<usize, RangeDelivery<'_>> {
        self.ranges()
            .map(|range| {
                (
                    Arc::as_ptr(&range.reader) as *const () as usize,
                    RangeDelivery {
                        range,
                        inputs: range
                            .inputs
                            .iter()
                            .map(|input| input.bind(sources))
                            .collect(),
                        published: Predicate::False,
                    },
                )
            })
            .collect()
    }

    #[cfg(test)]
    pub(crate) fn inputs(&self, reader: &SharedConsumer) -> &[SourceSubscription] {
        &self
            .ranges
            .iter()
            .find(|range| Arc::ptr_eq(&range.reader, reader))
            .expect("a directly subscribed test range")
            .inputs
    }
}

/// What a `subscribe` records about the producers it builds: the probe slot each takes, and the
/// source producers each compilation and fan-out registered. A `GlobalContext` owns one as long
/// as it lives, and lends it to every `TileOperator::subscribe` of its compilations.
#[derive(Default)]
pub struct SubscribeContext {
    pub(crate) probes: ProbeSlot,
    pub(crate) subscriptions: Option<SourceSubscriptions>,
    /// The source producers registered under each subscription still in progress, innermost last
    /// ([`begin_source_producers`](Self::begin_source_producers)).
    producer_frames: Vec<Vec<String>>,
    /// The live fields of the record being subscribed, in the order its products subscribe them.
    pub(crate) record_dimensions: Option<Vec<Arc<dyn RecordDimension>>>,
    /// Source lifetimes and notification registrations.
    sources: SourceRegistry,
}

impl SubscribeContext {
    pub(crate) fn capture_subscriptions<T>(
        &mut self,
        subscribe: impl FnOnce(&mut Self) -> T,
    ) -> (T, Arc<SourceSubscriptions>) {
        let outer = self.subscriptions.replace(SourceSubscriptions::default());
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| subscribe(self)));
        let captured =
            std::mem::replace(&mut self.subscriptions, outer).expect("an open subscription frame");
        match result {
            Ok(value) => (value, Arc::new(captured)),
            Err(panic) => std::panic::resume_unwind(panic),
        }
    }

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
