//! What a `TileOperator::subscribe` records about the producers it builds.

use super::{
    Extent, Predicate, Projection, SharedConsumer, SourceRegistry, Tile, value_probe::ProbeSlot,
};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

/// Capture one dimension's delivery and return the keys newly known to be absent in that dimension.
pub(crate) trait RecordDimension: Send + Sync {
    fn key_reader(&self, path: &[smol_str::SmolStr]) -> Option<(&str, Predicate)>;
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

pub(crate) struct SourceCursor {
    decided: Predicate,
    /// Keys read or decided at each physical source of a compound field, in its extent's walk order.
    physical: Vec<Predicate>,
}

impl SourceCursor {
    pub(crate) fn new() -> Self {
        Self {
            decided: Predicate::False,
            physical: Vec::new(),
        }
    }

    /// The first poll also enumerates the compound field's finite arms. Later polls need only
    /// check for new physical keys until one of them can add a key of the field.
    fn compound_keys_changed(&mut self, extent: &Extent, reader: &str) -> bool {
        let mut changed = self.physical.is_empty();
        let mut at = 0;
        extent.for_each_source(&mut |source| {
            if at == self.physical.len() {
                self.physical.push(Predicate::False);
            }
            let captured = &mut self.physical[at];
            at += 1;
            if captured.is_true() {
                return;
            }
            let source = source
                .read()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            let fresh = source.get_elements_in(reader, &Predicate::True.minus(captured));
            if !fresh.is_empty() {
                changed = true;
                *captured = captured.union(&Predicate::from_column_value(&fresh));
            }
            *captured = captured.union(&source.get_yield_predicate());
        });
        changed
    }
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

    pub(crate) fn deliver(
        &self,
        cursor: &mut SourceCursor,
        landing: &mut super::dispatcher::Landing<'_>,
    ) {
        if !landing.is_delivery() || cursor.decided.is_true() {
            return;
        }
        let keys = match &self.input {
            SourceInput::Field(field) => field.key_reader(),
            SourceInput::Range(_) => None,
        };
        let (decided, present) = match (&self.source, keys) {
            (Some(Extent::DataSourceDomain(source)), Some((reader, pending))) => {
                let source = source
                    .read()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                let present =
                    (!pending.is_false()).then(|| source.get_elements_in(reader, &pending));
                (source.get_yield_predicate(), present)
            }
            (Some(extent), Some((reader, pending))) => {
                // A compound extent can span sources. Read decisions first so every key that
                // belongs to those decisions is already visible when its source is read.
                let decided = extent.complete_region();
                let present = (!pending.is_false() && cursor.compound_keys_changed(extent, reader))
                    .then(|| {
                        let mut keys = super::tile_operators::iterate_extent(extent, reader);
                        let keep: Vec<_> = (0..keys.len())
                            .map(|i| pending.contains(&keys.index_at(i)))
                            .collect();
                        keys.retain(&keep);
                        keys
                    });
                (decided, present)
            }
            (extent, None) => (
                extent
                    .as_ref()
                    .map_or(Predicate::True, Extent::complete_region),
                None,
            ),
            (None, Some(_)) => unreachable!("a key reader belongs to a live field"),
        };
        let present = present.filter(|keys| !keys.is_empty());
        let fresh = decided.minus(&cursor.decided);
        if fresh.is_false() && present.is_none() {
            return;
        }
        match &self.input {
            SourceInput::Range(reader) => landing.publish(
                reader,
                &Projection::admitting(decided.clone()),
                Some(&Projection::admitting(cursor.decided.clone())),
            ),
            SourceInput::Field(field) => field.receive(present, fresh, landing),
        }
        cursor.decided = decided;
    }
}

struct RegisteredRange {
    reader: SharedConsumer,
    inputs: Vec<SourceSubscription>,
}

/// Each run tracks the decisions its range subscriptions have delivered.
pub(crate) struct RangeDelivery<'a> {
    range: &'a RegisteredRange,
    cursors: Vec<SourceCursor>,
    pub(crate) published: Predicate,
}

impl RangeDelivery<'_> {
    pub(crate) fn sources(&self) -> impl Iterator<Item = &Extent> {
        self.range
            .inputs
            .iter()
            .filter_map(|input| input.source.as_ref())
    }

    pub(crate) fn poll(&mut self) {
        let published =
            super::dispatcher::Landing::range_deliveries(&self.range.reader, |landing| {
                for (input, cursor) in self.range.inputs.iter().zip(&mut self.cursors) {
                    input.deliver(cursor, landing);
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

    pub(crate) fn deliveries(&self) -> HashMap<usize, RangeDelivery<'_>> {
        self.groups()
            .into_iter()
            .flat_map(|group| &group.ranges)
            .map(|range| {
                (
                    Arc::as_ptr(&range.reader) as *const () as usize,
                    RangeDelivery {
                        range,
                        cursors: range.inputs.iter().map(|_| SourceCursor::new()).collect(),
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
