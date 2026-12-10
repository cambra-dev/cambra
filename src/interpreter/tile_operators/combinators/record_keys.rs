//! Uncurry the dimensions of a static identity collection into one named record key.

use super::*;
use crate::interpreter::tiling::RecordPredicate;
use smol_str::SmolStr;

impl Uncurry {
    pub(in crate::interpreter::tile_operators) fn record_keys(
        input: Arc<dyn TileOperator>,
        extent: Extent,
        fields: Vec<SmolStr>,
    ) -> Self {
        let tiling = Tiling::data_function(extent.clone(), Tiling::cells(extent.as_values()));
        Self {
            base: OperatorBase::new(tiling),
            input,
            level: CurryLevel::OUTERMOST,
            record_fields: Some(fields.into()),
        }
    }

    pub(super) fn subscribe_record(
        self: Arc<Self>,
        fields: Arc<[SmolStr]>,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let names = fields.clone();
        let consumer = crate::interpreter::notifications::restating(
            Box::new(move |region| record_region(region, &names)),
            consumer,
        );
        let input =
            self.input
                .clone()
                .subscribe(self.input.tiling().universal_guard(), consumer, cx);
        Box::new(RecordKeysProducer {
            base: ProducerBase::new(
                RecordKeysProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            input,
            fields,
        })
    }
}

/// A dimension delivery names every record whose prefix reaches the delivered paths.
fn record_region(region: &Projection, fields: &[SmolStr]) -> Projection {
    match region.above(CurryLevel::new(fields.len())).rows() {
        Projection::Keys { level, keys } => Projection::keys_at(
            CurryLevel::OUTERMOST,
            record_predicate(&keys, level.index(), fields),
        ),
        Projection::Or(arms) => {
            Projection::any_of(arms.iter().map(|arm| record_region(arm, fields)))
        }
        whole => whole,
    }
}

fn record_predicate(paths: &Predicate, depth: usize, fields: &[SmolStr]) -> Predicate {
    if let Predicate::Or(arms) = paths {
        return arms
            .iter()
            .map(|arm| record_predicate(arm, depth, fields))
            .collect();
    }
    let (above, here) = paths.split_qualification();
    let component = Predicate::normalized_record(
        fields
            .iter()
            .enumerate()
            .map(|(i, name)| {
                (
                    name.clone(),
                    if i == depth {
                        here.clone()
                    } else {
                        Predicate::True
                    },
                )
            })
            .collect(),
    );
    if depth == 0 || above.is_true() {
        component
    } else {
        record_predicate(above, depth - 1, fields).intersect(&component)
    }
}

/// The paths of the last dimension admitted by a region of flat record keys.
fn dimension_paths(records: &Predicate, fields: &[SmolStr]) -> Predicate {
    if let Some(arms) = records.alternatives() {
        return arms
            .iter()
            .map(|arm| dimension_paths(arm, fields))
            .collect();
    }
    match records {
        Predicate::True | Predicate::False => records.clone(),
        Predicate::Record(RecordPredicate::Factorized(parts)) => {
            fields.iter().fold(Predicate::True, |prefix, name| {
                Predicate::qualified(prefix, parts.get(name).cloned().unwrap_or(Predicate::True))
            })
        }
        other => unreachable!("a region of record keys is a record predicate: {other:?}"),
    }
}

struct RecordKeysProducer {
    base: ProducerBase,
    input: Box<dyn TileProducer>,
    fields: Arc<[SmolStr]>,
}

impl RecordKeysProducer {
    fn nested_guard(&self, records: &Predicate) -> TileGuard {
        Projection::keys_at(
            CurryLevel::new(self.fields.len() - 1),
            dimension_paths(records, &self.fields),
        )
        .guard(self.input.tiling())
    }
}

impl TileProducer for RecordKeysProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    fn input_level(&self, _: &str, _: CurryLevel) -> Option<CurryLevel> {
        Some(CurryLevel::new(self.fields.len() - 1))
    }

    fn get_impl(&self, guard: TileGuard) -> Tile {
        let asked = guard.projection_for(self);
        let rows = asked.above(CurryLevel::new(1)).rows();
        let records = match rows {
            Projection::Nothing => return self.tiling().empty_tile(),
            Projection::Everything => Predicate::True,
            Projection::Keys { keys, .. } => keys,
            other => unreachable!("a record iteration has one level of keys: {other:?}"),
        };
        let mut tile = self.input.get(self.nested_guard(&records));
        tile.compact();
        // A key-pairing Product already carries the nested pair in its leaf value.
        let mut prefix = tile;
        for _ in self.fields.iter() {
            let Tile::DataFunction { codomain, .. } = prefix else {
                unreachable!("each dimension is a collection")
            };
            prefix = *codomain;
        }
        let mut columns = HashMap::with_capacity(self.fields.len());
        for name in self.fields[1..].iter().rev() {
            let Tile::Record { mut fields, .. } = prefix else {
                unreachable!("uncurried keys are pairs")
            };
            columns.insert(
                name.clone(),
                fields.remove(&tuple_field(1)).expect("the last dimension"),
            );
            prefix = fields
                .remove(&tuple_field(0))
                .expect("the preceding dimensions");
        }
        columns.insert(self.fields[0].clone(), prefix);
        let keys = Tile::record(columns);
        let mut out = Tile::data_function(
            keys.clone(),
            Box::new(keys),
            self.tiling()
                .domain_extent()
                .expect("record keys")
                .complete_region(),
            BitSet::new(),
        );
        out.restrict_to(&asked, self.tiling());
        self.base.remove_locally_released(&mut out);
        out
    }

    fn release_impl(&self, guard: TileGuard) {
        if let TileGuard::Function(FunctionGuard::Domain(records)) = guard {
            self.input.release(self.nested_guard(&records));
        }
    }
}
