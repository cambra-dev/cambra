//! Late wiring for operator inputs whose target depends on the rest of the graph.

use super::*;

/// A store fills its feedback slot after building the writer. An ordinary reader knows
/// its input shape before conversion determines whether several readers share that input.
/// Only the store marks its feedback edge as deferred during graph inspection.
#[derive(Default)]
pub(crate) struct OperatorSlot {
    // shared-state-ok: construction installs one operator, never a runtime value.
    input: OnceLock<Arc<dyn TileOperator>>,
    shape: Option<Arc<dyn TileOperator>>,
}

impl OperatorSlot {
    pub(crate) fn new() -> Arc<Self> {
        Arc::default()
    }

    pub(crate) fn with_shape(input: Arc<dyn TileOperator>) -> Arc<Self> {
        Arc::new(Self {
            shape: Some(input),
            ..Self::default()
        })
    }

    pub(crate) fn wire(&self, input: Arc<dyn TileOperator>) {
        assert!(
            self.input.set(input).is_ok(),
            "an operator slot is wired once"
        );
    }

    /// The setter keeps the slot alive while the writer is built.
    pub(crate) fn setter(self: &Arc<Self>) -> impl FnOnce(Arc<dyn TileOperator>) + use<> {
        let slot = self.clone();
        move |input| slot.wire(input)
    }

    pub(crate) fn peek(&self, visit: &mut dyn FnMut(&dyn TileOperator)) {
        if let Some(input) = self.input.get() {
            visit(input.as_ref());
        }
    }

    pub(crate) fn get(&self) -> Option<Arc<dyn TileOperator>> {
        self.input.get().cloned()
    }

    fn target(&self) -> &Arc<dyn TileOperator> {
        self.input
            .get()
            .expect("conversion wires every retained input before graph inspection or subscription")
    }

    fn shape(&self) -> &dyn TileOperator {
        self.shape
            .as_deref()
            .unwrap_or_else(|| self.target().as_ref())
    }
}

impl TileOperator for OperatorSlot {
    fn tiling(&self) -> &Tiling {
        self.shape().tiling()
    }
    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        self.shape().result_correlation()
    }
    fn field_correlation(&self, field: &str) -> Option<Vec<TilePathStep>> {
        self.shape().field_correlation(field)
    }
    fn operator_id(&self) -> Option<NodeId> {
        self.target().operator_id()
    }
    fn kind(&self) -> &'static str {
        self.target().kind()
    }
    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        self.target().visit_inputs(visit);
    }
    fn inspect_in(&self, walk: &mut Inspection<'_>) -> InspectNode {
        self.target().inspect_in(walk)
    }
    fn inspect_annotation(&self) -> Option<String> {
        self.target().inspect_annotation()
    }
    fn subscribe(
        self: Arc<Self>,
        guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        self.target().clone().subscribe(guard, consumer, cx)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::BaseType;

    #[test]
    #[should_panic(expected = "an operator slot is wired once")]
    fn two_setters_cannot_replace_the_same_feedback_input() {
        let slot = OperatorSlot::new();
        let first = slot.setter();
        let second = slot.setter();
        let input = Arc::new(Constant::new(Value::int(7), Extent::Base(BaseType::Int)));
        first(input.clone());
        second(input);
    }

    #[test]
    #[should_panic(expected = "conversion wires every retained input")]
    fn a_shape_alone_does_not_authorize_graph_inspection() {
        let input = Arc::new(Constant::new(Value::int(7), Extent::Base(BaseType::Int)));
        let slot = OperatorSlot::with_shape(input.clone());
        assert!(std::ptr::eq(slot.tiling(), input.tiling()));
        slot.kind();
    }
}
