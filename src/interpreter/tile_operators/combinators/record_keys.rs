//! Uncurry the dimensions of an identity collection into one named record key.

use super::*;
use crate::interpreter::subscribe_context::RecordDimension;
use crate::interpreter::tiling::RecordPredicate;
use smol_str::SmolStr;

impl Uncurry {
    pub(in crate::interpreter::tile_operators) fn record_keys(
        input: Arc<dyn TileOperator>,
        extent: Extent,
        fields: Vec<Vec<SmolStr>>,
    ) -> Self {
        let tiling = Tiling::data_function(extent.clone(), Tiling::cells(extent));
        Self {
            base: OperatorBase::new(tiling),
            input,
            level: CurryLevel::OUTERMOST,
            record_fields: Some(fields.into()),
        }
    }

    pub(super) fn subscribe_record(
        self: Arc<Self>,
        fields: Arc<[Vec<SmolStr>]>,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let extent = self.tiling().domain_extent().expect("record keys");
        let mut base = ProducerBase::new(
            RecordKeysProducer::alloc_id(),
            self.tiling(),
            self.clone(),
            cx,
        );
        let mut subscriptions = Vec::new();
        let (input, delivered) = if extent.reads_a_source() {
            // The dispatcher polls a record as one range, so a round sees all of its dimensions
            // as of the same delivery. Products subscribe their outer input before their inner.
            let parent = cx.record_dimensions.replace(Vec::new());
            let input = self.input.clone().subscribe(
                self.input.tiling().universal_guard(),
                Box::new(|| {}),
                cx,
            );
            let consumers =
                std::mem::replace(&mut cx.record_dimensions, parent).expect("record subscription");
            let parts = extent.record_fields().expect("record dimensions");
            let live = fields
                .iter()
                .filter(|axis| axis.iter().any(|name| parts[name].reads_a_source()));
            assert_eq!(live.clone().count(), consumers.len());
            let dimensions = live.cloned().zip(consumers).collect();
            let empty_factor = parts.values().any(statically_empty);
            let field = Arc::new(RecordDelivery {
                dimensions,
                progress: RwLock::new(RecordProgress {
                    axes: undecided(&extent),
                    decided: Predicate::False,
                }),
                empty_factor,
                extent,
            });
            let reader = shared_consumer(consumer);
            if let Some(parent) = &mut cx.record_dimensions {
                parent.push(field.clone());
            } else {
                field.subscribe_fields(&field.extent, &mut Vec::new(), &reader, &mut subscriptions);
            }
            base = base.leaf(reader);
            (input, Some(field))
        } else {
            let names: Vec<_> = fields.iter().map(|axis| axis[0].clone()).collect();
            let consumer = crate::interpreter::notifications::restating(
                Box::new(move |region| record_region(region, &names)),
                consumer,
            );
            (
                self.input
                    .clone()
                    .subscribe(self.input.tiling().universal_guard(), consumer, cx),
                None,
            )
        };
        Box::new(RecordKeysProducer {
            base,
            subscriptions,
            input,
            fields,
            delivered,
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
fn dimension_paths(records: &Predicate, fields: &[Vec<SmolStr>]) -> Predicate {
    if let Some(arms) = records.alternatives() {
        return arms
            .iter()
            .map(|arm| dimension_paths(arm, fields))
            .collect();
    }
    match records {
        Predicate::True | Predicate::False => records.clone(),
        Predicate::Record(RecordPredicate::Factorized(parts)) => {
            fields.iter().fold(Predicate::True, |prefix, axis| {
                Predicate::qualified(prefix, axis_predicate(parts, axis))
            })
        }
        other => unreachable!("a region of record keys is a record predicate: {other:?}"),
    }
}

/// A dimension can itself be the flat record of the remaining fields.
fn axis_predicate(parts: &HashMap<SmolStr, Predicate>, axis: &[SmolStr]) -> Predicate {
    let get = |name: &SmolStr| parts.get(name).cloned().unwrap_or(Predicate::True);
    if let [name] = axis {
        return get(name);
    }
    if axis
        .iter()
        .all(|n| parts.get(n).is_none_or(Predicate::is_true))
    {
        return Predicate::True;
    }
    Predicate::normalized_record(axis.iter().map(|n| (n.clone(), get(n))).collect())
}

/// Capture each dimension before its record subscriber receives the newly decided region.
struct RecordDelivery {
    extent: Extent,
    dimensions: Vec<(Vec<SmolStr>, Arc<dyn RecordDimension>)>,
    // shared-state-ok: this range publishes the decision captured for its own record reader.
    progress: RwLock<RecordProgress>,
    empty_factor: bool,
}

struct RecordProgress {
    /// Each axis's last yield, including the yields of the partners of an empty axis.
    axes: Predicate,
    decided: Predicate,
}

fn undecided(extent: &Extent) -> Predicate {
    match extent {
        Extent::Record(fields) if !fields.is_empty() => Predicate::record(
            fields
                .iter()
                .map(|(name, field)| (name.clone(), undecided(field)))
                .collect(),
        ),
        _ => Predicate::False,
    }
}

/// One source field of a record. Its notification names keys of that field.
struct RecordInput {
    record: Arc<RecordDelivery>,
    path: Vec<SmolStr>,
    reader: SharedConsumer,
}

impl Consumer for RecordInput {
    fn notify(
        &self,
        region: &Projection,
        landing: &mut crate::interpreter::dispatcher::Landing<'_>,
    ) {
        if !landing.is_delivery() {
            return;
        }
        let keys = match region {
            Projection::Everything => Predicate::True,
            Projection::Keys {
                level: CurryLevel::OUTERMOST,
                keys,
            } => keys.clone(),
            Projection::Nothing => Predicate::False,
            other => unreachable!("a source field publishes its keys: {other:?}"),
        };
        let decision = self.record.receive(&self.path, keys);
        landing.publish(
            &self.reader,
            &Projection::admitting(decision.decided),
            Some(&Projection::admitting(decision.previous)),
        );
    }
}

struct RecordChange {
    previous: Predicate,
    decided: Predicate,
    /// Newly absent slices that an enclosing product can extend across its other dimensions.
    absent: Predicate,
}

impl RecordDimension for RecordDelivery {
    fn capture(&self, path: &[SmolStr], decided: Predicate) -> Predicate {
        self.receive(path, decided).absent
    }
}

impl RecordDelivery {
    fn subscribe_fields(
        self: &Arc<Self>,
        extent: &Extent,
        path: &mut Vec<SmolStr>,
        downstream: &SharedConsumer,
        subscriptions: &mut Vec<SourceSubscription>,
    ) {
        if let Extent::Record(fields) = extent
            && !fields.is_empty()
        {
            for (name, field) in fields {
                path.push(name.clone());
                self.subscribe_fields(field, path, downstream, subscriptions);
                path.pop();
            }
        } else {
            let input: SharedConsumer = Arc::new(RecordInput {
                record: self.clone(),
                path: path.clone(),
                reader: downstream.clone(),
            });
            subscriptions.push(if extent.reads_a_source() {
                SourceSubscription::Live(input, extent.clone())
            } else {
                SourceSubscription::Available(input, Projection::Everything)
            });
        }
    }

    /// Keep each field's decision even while another field's empty region makes the
    /// Cartesian product of the decisions empty.
    fn receive(&self, path: &[SmolStr], keys: Predicate) -> RecordChange {
        let mut progress = self
            .progress
            .write()
            .unwrap_or_else(PoisonError::into_inner);
        let before = progress.decided.clone();
        if self.empty_factor {
            progress.decided = Predicate::True;
            return RecordChange {
                absent: Predicate::True.minus(&before),
                decided: Predicate::True,
                previous: before,
            };
        }
        let mut axis = &mut progress.axes;
        for name in path {
            let Predicate::Record(RecordPredicate::Factorized(fields)) = axis else {
                unreachable!("a field subscription follows its record extent")
            };
            axis = fields.get_mut(name).expect("a subscribed field");
        }
        *axis = axis.union(&keys);

        let mut absent = Predicate::False;
        if let Some((names, dimension)) = self
            .dimensions
            .iter()
            .find(|(names, _)| names.contains(&path[0]))
        {
            // A nested record owns its field name. A flattened suffix shares the parent's names.
            let field_path = if names.len() == 1 { &path[1..] } else { path };
            let missing = dimension.capture(field_path, keys);
            if !missing.is_false() {
                absent = axis_slice(
                    &missing,
                    names,
                    self.extent.record_fields().expect("record range"),
                );
            }
        }
        progress.decided = before.union(&progress.axes).union(&absent);
        RecordChange {
            previous: before,
            decided: progress.decided.clone(),
            absent,
        }
    }
}

/// A single field keeps its key intact, including a record-valued key. A suffix axis carries
/// several fields of the result, so each product in its region extends over the other fields.
fn axis_slice(keys: &Predicate, axis: &[SmolStr], fields: &HashMap<SmolStr, Extent>) -> Predicate {
    if let [field] = axis {
        return Predicate::normalized_record(
            fields
                .keys()
                .map(|name| {
                    (
                        name.clone(),
                        if name == field {
                            keys.clone()
                        } else {
                            Predicate::True
                        },
                    )
                })
                .collect(),
        );
    }
    if let Some(arms) = keys.alternatives() {
        return arms
            .iter()
            .map(|arm| axis_slice(arm, axis, fields))
            .collect();
    }
    match keys {
        Predicate::True | Predicate::False => keys.clone(),
        Predicate::Record(RecordPredicate::Factorized(parts)) => Predicate::normalized_record(
            fields
                .keys()
                .map(|n| (n.clone(), parts.get(n).cloned().unwrap_or(Predicate::True)))
                .collect(),
        ),
        _ => unreachable!("a suffix axis consists of record keys"),
    }
}

struct RecordKeysProducer {
    base: ProducerBase,
    subscriptions: Vec<SourceSubscription>,
    input: Box<dyn TileProducer>,
    fields: Arc<[Vec<SmolStr>]>,
    delivered: Option<Arc<RecordDelivery>>,
}

impl RecordKeysProducer {
    /// Read correlated alternatives separately so that unrelated outer and inner keys never pair.
    fn keys(&self, records: &Predicate) -> Tile {
        if self.delivered.is_some()
            && let Some(arms) = records.alternatives()
        {
            let mut keys = Vec::new();
            let mut seen = std::collections::HashSet::new();
            for arm in arms.iter() {
                for key in self.keys(arm).drain_to_value_iter() {
                    if seen.insert(key.clone()) {
                        keys.push(key);
                    }
                }
            }
            return Tile::from_values(keys, &self.tiling().domain_extent().expect("record keys"));
        }
        let mut tile = self.input.get(self.nested_guard(records));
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
        for axis in self.fields[1..].iter().rev() {
            let Tile::Record { mut fields, .. } = prefix else {
                unreachable!("uncurried keys are pairs")
            };
            let last = fields.remove(&tuple_field(1)).expect("the last dimension");
            if let [name] = axis.as_slice() {
                columns.insert(name.clone(), last);
            } else {
                let Tile::Record { fields, .. } = last else {
                    unreachable!("the suffix is a record")
                };
                columns.extend(fields);
            }
            prefix = fields
                .remove(&tuple_field(0))
                .expect("the preceding dimensions");
        }
        columns.insert(self.fields[0][0].clone(), prefix);
        Tile::record(columns)
    }

    fn nested_guard(&self, records: &Predicate) -> TileGuard {
        Projection::keys_at(
            CurryLevel::new(self.fields.len() - 1),
            dimension_paths(records, &self.fields),
        )
        .guard(self.input.tiling())
    }
}

impl TileProducer for RecordKeysProducer {
    fn source_subscriptions(&self) -> &[SourceSubscription] {
        &self.subscriptions
    }

    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    fn visit_chain_inputs(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        // The live record is one scheduling range; it brings its own dimension deliveries.
        if self.delivered.is_none() {
            self.visit_input_producers(visit);
        }
    }

    fn data_sources(&self) -> Vec<Arc<RwLock<dyn DataSourceDomainExtentImpl>>> {
        let mut sources = Vec::new();
        if self.delivered.is_some() {
            self.tiling()
                .domain_extent()
                .expect("record keys")
                .for_each_source(&mut |s| sources.push(s.clone()));
        }
        sources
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
        let delivery = self
            .delivered
            .as_ref()
            .map(|p| p.progress.read().unwrap_or_else(PoisonError::into_inner));
        let keys = if self.delivered.as_ref().is_some_and(|s| s.empty_factor) {
            Tile::from_values(
                Vec::new(),
                &self.tiling().domain_extent().expect("record keys"),
            )
        } else {
            self.keys(&records)
        };
        let mut out = Tile::data_function(
            keys.clone(),
            Box::new(keys),
            delivery
                .as_deref()
                .map(|p| p.decided.clone())
                .unwrap_or_else(|| {
                    self.tiling()
                        .domain_extent()
                        .expect("record keys")
                        .complete_region()
                }),
            BitSet::new(),
        );
        out.restrict_to(&asked, self.tiling());
        self.base.remove_locally_released(&mut out);
        out
    }

    fn release_impl(&self, _: TileGuard) {
        // Several record releases together can cover a whole dimension slice.
        self.input
            .release(self.nested_guard(&self.obsolete_guard().whole_keys()));
    }
}
