//! Changes to the membership of append-only source domains.

use super::{DataSourceDomainExtentImpl, Extent, Predicate, Tile, Value};
use crate::ccl::TagMap;
use itertools::Itertools;
use smol_str::SmolStr;
use std::sync::{Arc, PoisonError, RwLock};

/// The positions settled by a source, including the subset settled as gaps. That subset
/// decides an entire slice of a product even for a reader that only receives decisions.
#[derive(Clone)]
pub(crate) struct Membership {
    pub(crate) decided: Predicate,
    absent: Predicate,
}

impl Default for Membership {
    fn default() -> Self {
        Self {
            decided: Predicate::False,
            absent: Predicate::False,
        }
    }
}

impl Membership {
    pub(crate) fn finite(empty: bool) -> Self {
        Self {
            decided: Predicate::True,
            absent: if empty {
                Predicate::True
            } else {
                Predicate::False
            },
        }
    }

    pub(crate) fn record<'a>(
        fields: impl Iterator<Item = (&'a SmolStr, &'a Self)> + Clone,
    ) -> Self {
        let product = Predicate::normalized_record(
            fields
                .clone()
                .map(|(name, part)| (name.clone(), part.decided.clone()))
                .collect(),
        );
        let absent = fields
            .clone()
            .filter(|(_, part)| !part.absent.is_false())
            .map(|(axis, part)| {
                Predicate::normalized_record(
                    fields
                        .clone()
                        .map(|(name, _)| {
                            (
                                name.clone(),
                                if name == axis {
                                    part.absent.clone()
                                } else {
                                    Predicate::True
                                },
                            )
                        })
                        .collect(),
                )
            })
            .collect::<Predicate>();
        Self {
            decided: product.union(&absent),
            absent,
        }
    }

    pub(crate) fn tagged<T>(parts: &TagMap<T>, membership: impl Fn(&T) -> &Self) -> Self {
        Self {
            decided: Predicate::over_every_tag(parts.map(|_, p| membership(p).decided.clone())),
            absent: Predicate::over_every_tag(parts.map(|_, p| membership(p).absent.clone())),
        }
    }

    fn extend(&mut self, fresh: &Self) {
        self.decided = self.decided.union(&fresh.decided);
        self.absent = self.absent.union(&fresh.absent);
    }

    fn advance_to(&mut self, total: Self) -> Self {
        let fresh = Self {
            decided: total.decided.minus(&self.decided),
            absent: total.absent.minus(&self.absent),
        };
        *self = total;
        fresh
    }
}

pub(super) struct Delta {
    pub(super) present: Vec<Value>,
    pub(super) membership: Membership,
}

/// Membership of an append-only source and its one batch of changes since the last dispatch.
#[derive(Default)]
pub struct SourceChanges {
    pub(crate) membership: Membership,
    pending: Option<Batch>,
}

impl SourceChanges {
    /// Each key must occur once in the batch and must be new to the source. Its append
    /// decides its position. The batch can also settle gaps around its keys.
    pub fn append(&mut self, mut keys: Tile, gaps: Predicate) {
        let rows = Predicate::from_column_value(&keys);
        debug_assert!(
            rows.intersect(&self.membership.decided).is_false(),
            "appended keys are new"
        );
        let absent = gaps.minus(&self.membership.decided).minus(&rows);
        let fresh = Membership {
            decided: rows.union(&absent),
            absent,
        };
        self.record(fresh, || keys.drain_to_value_iter());
    }

    /// Settle the additional positions that can no longer acquire a row.
    pub fn settle(&mut self, region: &Predicate) {
        let absent = region.minus(&self.membership.decided);
        let fresh = Membership {
            decided: absent.clone(),
            absent,
        };
        self.record(fresh, std::iter::empty);
    }

    fn record<I: Iterator<Item = Value>>(&mut self, fresh: Membership, keys: impl FnOnce() -> I) {
        if fresh.decided.is_false() {
            return;
        }
        self.membership.extend(&fresh);
        if let Some(batch) = &mut self.pending {
            batch.membership.extend(&fresh);
            if let Some(present) = &mut batch.keys {
                present.extend(keys());
            }
        }
    }
}

/// The opening batch reads retained keys from its decided region. Later batches carry the new keys.
struct Batch {
    keys: Option<Vec<Value>>,
    membership: Membership,
}

struct RunSource {
    source: Arc<RwLock<dyn DataSourceDomainExtentImpl>>,
    batch: Option<Batch>,
}

impl RunSource {
    fn claim(handle: Arc<RwLock<dyn DataSourceDomainExtentImpl>>) -> Result<Self, String> {
        let mut source = handle.write().unwrap_or_else(PoisonError::into_inner);
        if source.changes().pending.is_some() {
            return Err(format!(
                "physical source `{}` already has an active dispatcher",
                source.get_id()
            ));
        }
        let changes = source.changes_mut();
        changes.pending = Some(Batch {
            keys: None,
            membership: changes.membership.clone(),
        });
        drop(source);
        Ok(Self {
            source: handle,
            batch: None,
        })
    }
}

impl Drop for RunSource {
    fn drop(&mut self) {
        self.source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .changes_mut()
            .pending = None;
    }
}

/// Every range input referring to the same physical source reads the same slot in a pass.
pub(crate) struct RunSources(Vec<RunSource>);

impl RunSources {
    pub(crate) fn claim<'a>(extents: impl IntoIterator<Item = &'a Extent>) -> Result<Self, String> {
        let mut physical = Vec::new();
        for extent in extents {
            extent.note_sources(&mut physical);
        }
        // Each acquired slot drops its claim if a later source is already in use.
        physical
            .into_iter()
            .map(RunSource::claim)
            .collect::<Result<_, _>>()
            .map(Self)
    }

    fn slot(&self, source: &Arc<RwLock<dyn DataSourceDomainExtentImpl>>) -> usize {
        self.0
            .iter()
            .position(|slot| Arc::ptr_eq(&slot.source, source))
            .expect("a range reads a claimed source")
    }

    pub(crate) fn poll(&mut self) {
        for slot in &mut self.0 {
            let mut source = slot.source.write().unwrap_or_else(PoisonError::into_inner);
            source.check_for_new_data();
            let pending = source
                .changes_mut()
                .pending
                .as_mut()
                .expect("the dispatcher owns this source");
            let batch = std::mem::replace(
                pending,
                Batch {
                    keys: Some(Vec::new()),
                    membership: Membership::default(),
                },
            );
            slot.batch = (!batch.membership.decided.is_false()).then_some(batch);
        }
    }

    fn delivery(&self, slot: usize, reader: Option<&str>) -> Option<Delta> {
        let source = &self.0[slot];
        let batch = source.batch.as_ref()?;
        let present = reader.map_or_else(Vec::new, |name| {
            let source = source.source.read().unwrap_or_else(PoisonError::into_inner);
            let released = source.reader_release(name);
            if released.is_true() {
                return Vec::new();
            }
            match &batch.keys {
                Some(keys) => keys
                    .iter()
                    .filter(|k| !released.contains(k))
                    .cloned()
                    .collect(),
                None => source
                    .get_elements_in(name, &batch.membership.decided)
                    .drain_to_value_iter()
                    .collect(),
            }
        });
        Some(Delta {
            present,
            membership: batch.membership.clone(),
        })
    }
}

enum Input {
    Source(usize),
    Finite(Option<Delta>),
    Union(TagMap<Part>, Membership),
    Record(Vec<Field>, Membership),
}

/// One axis of a record inside a tagged arm. Later arrivals on its partners need the keys already received.
struct Field {
    name: SmolStr,
    input: Part,
    keys: Vec<Value>,
}

pub(super) struct ExtentSubscription {
    input: Input,
}

struct Part {
    subscription: ExtentSubscription,
    membership: Membership,
}

impl Part {
    fn new(extent: &Extent, reader: Option<&str>, sources: &RunSources) -> Self {
        Self {
            subscription: ExtentSubscription::new(Some(extent), reader, sources),
            membership: Membership::default(),
        }
    }

    fn take(&mut self, reader: Option<&str>, sources: &RunSources) -> Option<Delta> {
        let delta = self.subscription.take(reader, sources)?;
        self.membership.extend(&delta.membership);
        Some(delta)
    }
}

impl ExtentSubscription {
    pub(super) fn new(extent: Option<&Extent>, reader: Option<&str>, sources: &RunSources) -> Self {
        let empty = extent.is_some_and(super::tile_operators::statically_empty);
        let input = match extent {
            Some(Extent::DataSourceDomain(source)) => Input::Source(sources.slot(source)),
            Some(Extent::Union(arms)) if !empty => Input::Union(
                arms.map(|_, arm| Part::new(arm, reader, sources)),
                Membership::default(),
            ),
            Some(Extent::Record(fields)) if !empty && !fields.is_empty() => Input::Record(
                fields
                    .iter()
                    .map(|(name, field)| Field {
                        name: name.clone(),
                        input: Part::new(field, reader, sources),
                        keys: Vec::new(),
                    })
                    .collect(),
                Membership::default(),
            ),
            finite => {
                let present = finite.zip(reader).filter(|_| !empty).map_or_else(
                    Vec::new,
                    |(extent, name)| {
                        super::tile_operators::iterate_extent(extent, name)
                            .drain_to_value_iter()
                            .collect()
                    },
                );
                Input::Finite(Some(Delta {
                    present,
                    membership: Membership::finite(empty),
                }))
            }
        };
        Self { input }
    }

    pub(super) fn take(&mut self, reader: Option<&str>, sources: &RunSources) -> Option<Delta> {
        let mut delta = match &mut self.input {
            Input::Source(slot) => sources.delivery(*slot, reader),
            Input::Finite(opening) => opening.take(),
            Input::Union(arms, previous) => {
                let mut present = Vec::new();
                let mut changed = false;
                for (tag, arm) in arms.iter_mut() {
                    if let Some(delta) = arm.take(reader, sources) {
                        changed = true;
                        present.extend(delta.present.into_iter().map(|key| Value::Union {
                            tag: tag.clone(),
                            inner: Box::new(key),
                        }));
                    }
                }
                changed.then(|| Delta {
                    present,
                    membership: previous
                        .advance_to(Membership::tagged(arms, |arm| &arm.membership)),
                })
            }
            Input::Record(fields, previous) => {
                let mut present = Vec::new();
                let mut changed = false;
                for i in 0..fields.len() {
                    // A field released by its consumer still carries decisions to the range.
                    if reader.is_none() && fields[i].keys.capacity() != 0 {
                        fields[i].keys = Vec::new();
                    }
                    let Some(delta) = fields[i].input.take(reader, sources) else {
                        continue;
                    };
                    changed = true;
                    if delta.present.is_empty() {
                        continue;
                    }
                    // Pair this batch with the keys received on the other axes. Updating one
                    // axis at a time forms each tuple once when several axes have pending keys.
                    let factors = fields.iter().enumerate().map(|(j, field)| {
                        let keys = if i == j { &delta.present } else { &field.keys };
                        keys.iter().map(|key| (field.name.clone(), key.clone()))
                    });
                    present.extend(
                        factors
                            .multi_cartesian_product()
                            .map(|tuple| Value::Record(tuple.into_iter().collect())),
                    );
                    fields[i].keys.extend(delta.present);
                }
                changed.then(|| Delta {
                    present,
                    membership: previous.advance_to(Membership::record(
                        fields
                            .iter()
                            .map(|field| (&field.name, &field.input.membership)),
                    )),
                })
            }
        }
        .filter(|delta| !delta.membership.decided.is_false());
        if let Some(delta) = &mut delta
            && reader.is_none()
        {
            delta.present.clear();
        }
        if matches!(&self.input, Input::Record(_, decision) | Input::Union(_, decision) if decision.decided.is_true())
        {
            self.input = Input::Finite(None);
        }
        delta
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ccl::{FieldKey, Type},
        interpreter::{BaseType, DataSourceDomainExtentImpl, TestDataSource},
    };

    #[test]
    fn one_dispatcher_owns_each_source_until_it_drops() {
        let source = |name| {
            TestDataSource::new(name, Type::Base(BaseType::Int), Extent::Base(BaseType::Int))
        };
        let (a, b) = (source("a"), source("b"));
        let a_extent = Extent::DataSourceDomain(a.runtime());
        let b_extent = Extent::DataSourceDomain(b.runtime());
        let _readers = ["left", "right"].map(|name| a.write().unwrap().register_reader(name));
        let append = |key| {
            a.write()
                .unwrap()
                .add_data(&[(Value::UInt(key), Value::Int(1))])
        };
        append(5);
        let mut run = RunSources::claim([&a_extent, &a_extent]).unwrap();
        assert_eq!(run.0.len(), 1);
        run.poll();
        assert_eq!(
            run.delivery(0, Some("right")).unwrap().present,
            [Value::UInt(5)]
        );
        let reads = || {
            a.read()
                .unwrap()
                .key_reads
                .load(std::sync::atomic::Ordering::Relaxed)
        };
        let before = reads();
        append(10);
        let err = RunSources::claim([&b_extent, &a_extent])
            .err()
            .expect("a is busy");
        assert!(err.contains("`a`"));
        let independent = RunSources::claim([&b_extent]).expect("the failed claim returned b");
        a.write()
            .unwrap()
            .release("left", Predicate::point(Value::UInt(10)));
        run.poll();
        append(20);
        let left = run.delivery(0, Some("left")).unwrap();
        assert!(left.present.is_empty() && left.membership.decided.contains(&Value::UInt(10)));
        assert_eq!(
            run.delivery(0, Some("right")).unwrap().present,
            [Value::UInt(10)]
        );
        assert_eq!(reads(), before);
        drop(run);
        let mut reopened = RunSources::claim([&a_extent]).unwrap();
        reopened.poll();
        assert_eq!(
            reopened.delivery(0, Some("right")).unwrap().present,
            [Value::UInt(5), Value::UInt(10), Value::UInt(20)]
        );
        reopened.poll();
        assert!(reopened.delivery(0, Some("right")).is_none());
        drop(independent);
    }

    #[test]
    fn pruning_an_empty_union_arm_still_polls_its_source() {
        let source = TestDataSource::new(
            "source",
            Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        );
        let extent = Extent::Union(TagMap::from_positional(vec![
            Extent::Record(
                [
                    ("a".into(), Extent::DataSourceDomain(source.runtime())),
                    ("b".into(), Extent::uint_range(0)),
                ]
                .into(),
            ),
            Extent::uint_range(1),
        ]));
        let mut sources = RunSources::claim([&extent]).unwrap();
        let mut subscription = ExtentSubscription::new(Some(&extent), None, &sources);
        source.write().unwrap().set_has_data(true);
        sources.poll();
        assert!(!source.write().unwrap().check_for_new_data());
        let delta = subscription.take(None, &sources).unwrap();
        assert!(delta.membership.decided.is_true());
    }

    #[test]
    fn a_tagged_product_pairs_each_append_once_and_replays_for_later_readers() {
        let source = |name| {
            TestDataSource::new(name, Type::Base(BaseType::Int), Extent::Base(BaseType::Int))
        };
        let (a, b) = (source("a"), source("b"));
        let _readers = [&a, &b].map(|s| s.write().unwrap().register_reader("range"));
        let tag = FieldKey::Name("pair".into());
        let extent = Extent::Union(TagMap::from_arms(vec![(
            tag.clone(),
            Extent::Record(
                [
                    ("a".into(), Extent::DataSourceDomain(a.runtime())),
                    ("b".into(), Extent::DataSourceDomain(b.runtime())),
                ]
                .into(),
            ),
        )]));
        let mut sources = RunSources::claim([&extent]).unwrap();
        let mut first = ExtentSubscription::new(Some(&extent), Some("range"), &sources);
        a.write().unwrap().add_data(&[]);
        sources.poll();
        assert!(first.take(Some("range"), &sources).is_none());
        let pair = |a, b| Value::Union {
            tag: tag.clone(),
            inner: Box::new(Value::Record(
                [("a".into(), Value::UInt(a)), ("b".into(), Value::UInt(b))].into(),
            )),
        };
        a.write()
            .unwrap()
            .add_data(&[(Value::UInt(10), Value::Int(1))]);
        b.write()
            .unwrap()
            .add_data(&[(Value::UInt(3), Value::Int(2))]);
        sources.poll();
        let opening = first.take(Some("range"), &sources).unwrap();
        assert_eq!(opening.present, [pair(10, 3)]);
        assert!(opening.membership.decided.contains(&pair(10, 3)));
        a.write()
            .unwrap()
            .add_data(&[(Value::UInt(5), Value::Int(3))]);
        b.write()
            .unwrap()
            .add_data(&[(Value::UInt(8), Value::Int(4))]);
        sources.poll();
        let fresh = first.take(Some("range"), &sources).unwrap();
        assert_eq!(fresh.present.len(), 3);
        for key in [pair(5, 3), pair(5, 8), pair(10, 8)] {
            assert!(fresh.present.contains(&key) && fresh.membership.decided.contains(&key));
        }
        assert!(!fresh.membership.decided.contains(&pair(10, 3)));
        drop(sources);
        let mut other_run = RunSources::claim([&extent]).unwrap();
        let mut second = ExtentSubscription::new(Some(&extent), Some("range"), &other_run);
        let mut decisions = ExtentSubscription::new(Some(&extent), None, &other_run);
        other_run.poll();
        assert_eq!(
            second
                .take(Some("range"), &other_run)
                .unwrap()
                .present
                .len(),
            4
        );
        let only = decisions.take(None, &other_run).unwrap();
        assert!(only.present.is_empty());
        other_run.poll();
        assert!(second.take(Some("range"), &other_run).is_none());
        a.write()
            .unwrap()
            .set_yield_predicate(Predicate::at_or_below(Value::UInt(10)));
        other_run.poll();
        let only = decisions.take(None, &other_run).unwrap();
        assert!(only.present.is_empty());
        assert!(only.membership.decided.contains(&pair(6, 90)));
        assert!(!only.membership.decided.contains(&pair(5, 90)));
        assert!(extent.complete_region().contains(&pair(6, 90)));
        assert!(second.take(None, &other_run).unwrap().present.is_empty());
        let Input::Union(arms, _) = &second.input else {
            panic!("tagged subscription")
        };
        let Input::Record(fields, _) = &arms.get(&tag).unwrap().subscription.input else {
            panic!("product arm")
        };
        assert!(fields.iter().all(|field| field.keys.capacity() == 0));
    }
}
