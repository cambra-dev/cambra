//! Changes to the membership of append-only source domains.

use super::{DataSourceDomainExtentImpl, Extent, Predicate, Tile, Value};
use crate::ccl::TagMap;
use itertools::Itertools;
use smol_str::SmolStr;
use std::sync::{Arc, PoisonError, RwLock, Weak};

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

    fn since(&self, old: &Self) -> Self {
        Self {
            decided: self.decided.minus(&old.decided),
            absent: self.absent.minus(&old.absent),
        }
    }

    fn advance_to(&mut self, total: Self) -> Self {
        let fresh = total.since(self);
        *self = total;
        fresh
    }
}

#[derive(Default)]
pub(super) struct Delta {
    pub(super) present: Vec<Value>,
    pub(super) membership: Membership,
}

/// Membership of an append-only source and its one batch of changes since the last dispatch.
#[derive(Default)]
pub struct SourceChanges {
    pub(crate) membership: Arc<Membership>,
    pending: Delta,
    // A run holds the boundary at which it last took a batch. With no run there, opening
    // readers get the retained state directly and the source need not accumulate key rows.
    boundary: Weak<Membership>,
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
        Arc::make_mut(&mut self.membership).extend(&fresh);
        if self.boundary.strong_count() > 0 {
            self.pending.present.extend(keys());
            self.pending.membership.extend(&fresh);
        } else {
            self.pending = Delta::default();
        }
    }

    fn take(&mut self, seen: &mut Option<Arc<Membership>>) -> Option<Batch> {
        let old = seen.replace(self.membership.clone());
        if old
            .as_ref()
            .is_some_and(|old| Arc::ptr_eq(old, &self.membership))
        {
            return None;
        }
        let pending = std::mem::take(&mut self.pending);
        let boundary = std::mem::replace(&mut self.boundary, Arc::downgrade(&self.membership));
        let batch = match old {
            Some(old) if boundary.ptr_eq(&Arc::downgrade(&old)) => Batch {
                keys: Some(pending.present),
                membership: pending.membership,
            },
            // Another dispatcher may have taken a batch. Immutable keys let this run replay
            // exactly the newly decided region, even if it missed several passes.
            Some(old) => Batch {
                keys: None,
                membership: self.membership.since(&old),
            },
            None => Batch {
                keys: None,
                membership: (*self.membership).clone(),
            },
        };
        (!batch.membership.decided.is_false()).then_some(batch)
    }
}

/// One physical source's contribution to the current pass. Opening and catch-up batches
/// read the retained keys in their region, respecting each producer's release.
struct Batch {
    keys: Option<Vec<Value>>,
    membership: Membership,
}

struct RunSource {
    source: Arc<RwLock<dyn DataSourceDomainExtentImpl>>,
    seen: Option<Arc<Membership>>,
    batch: Option<Batch>,
}

/// Every range input referring to the same physical source reads the same slot in a pass.
#[derive(Default)]
pub(crate) struct RunSources(Vec<RunSource>);

impl RunSources {
    fn slot(&mut self, source: &Arc<RwLock<dyn DataSourceDomainExtentImpl>>) -> usize {
        if let Some(i) = self.0.iter().position(|s| Arc::ptr_eq(&s.source, source)) {
            return i;
        }
        let slot = self.0.len();
        self.0.push(RunSource {
            source: source.clone(),
            seen: None,
            batch: None,
        });
        slot
    }

    pub(crate) fn poll(&mut self) {
        for slot in &mut self.0 {
            let mut source = slot.source.write().unwrap_or_else(PoisonError::into_inner);
            source.check_for_new_data();
            slot.batch = source.changes_mut().take(&mut slot.seen);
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
    fn new(extent: &Extent, reader: Option<&str>, sources: &mut RunSources) -> Self {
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
    pub(super) fn new(
        extent: Option<&Extent>,
        reader: Option<&str>,
        sources: &mut RunSources,
    ) -> Self {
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
                // Pruning an empty product skips enumeration. Physical sources underneath
                // still take their I/O poll along with the other sources in this range.
                if let Some(extent) = finite {
                    extent.for_each_source(&mut |source| {
                        sources.slot(source);
                    });
                }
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
    fn one_batch_reaches_both_readers_and_a_slower_run_catches_up() {
        let source = TestDataSource::new(
            "source",
            Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        );
        let _readers = ["left", "right"].map(|name| source.write().unwrap().register_reader(name));
        let handle: Arc<RwLock<dyn DataSourceDomainExtentImpl>> = source.runtime();
        let mut fast = RunSources::default();
        let slot = fast.slot(&handle);
        assert_eq!(fast.slot(&handle), slot);
        let mut slow = RunSources::default();
        let other = slow.slot(&handle);
        fast.poll();
        slow.poll();
        let reads = || {
            source
                .read()
                .unwrap()
                .key_reads
                .load(std::sync::atomic::Ordering::Relaxed)
        };
        let append = |key| {
            source
                .write()
                .unwrap()
                .add_data(&[(Value::UInt(key), Value::Int(1))])
        };
        append(10);
        source
            .write()
            .unwrap()
            .release("left", Predicate::point(Value::UInt(10)));
        fast.poll();
        let left = fast.delivery(slot, Some("left")).unwrap();
        assert!(left.present.is_empty() && left.membership.decided.contains(&Value::UInt(10)));
        assert_eq!(
            fast.delivery(slot, Some("right")).unwrap().present,
            [Value::UInt(10)]
        );
        assert_eq!(reads(), 0, "ordinary dispatch uses the shared batch");
        slow.poll();
        assert_eq!(
            slow.delivery(other, Some("right")).unwrap().present,
            [Value::UInt(10)]
        );
        let replayed_left = slow.delivery(other, Some("left")).unwrap();
        assert!(replayed_left.present.is_empty());
        assert!(replayed_left.membership.decided.contains(&Value::UInt(10)));
        let before = reads();
        for key in [20, 30] {
            append(key);
            fast.poll();
            assert_eq!(
                fast.delivery(slot, Some("right")).unwrap().present,
                [Value::UInt(key)]
            );
        }
        assert_eq!(reads(), before);
        slow.poll();
        append(40);
        let caught_up = slow.delivery(other, Some("right")).unwrap();
        assert_eq!(caught_up.present, [Value::UInt(20), Value::UInt(30)]);
        assert!(!caught_up.membership.decided.contains(&Value::UInt(10)));
        assert!(!caught_up.membership.decided.contains(&Value::UInt(40)));
        slow.poll();
        assert_eq!(
            slow.delivery(other, Some("right")).unwrap().present,
            [Value::UInt(40)]
        );
        slow.poll();
        assert!(slow.delivery(other, Some("right")).is_none());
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
        let mut sources = RunSources::default();
        let mut subscription = ExtentSubscription::new(Some(&extent), None, &mut sources);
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
        let mut sources = RunSources::default();
        let mut first = ExtentSubscription::new(Some(&extent), Some("range"), &mut sources);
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
        let mut other_run = RunSources::default();
        let mut second = ExtentSubscription::new(Some(&extent), Some("range"), &mut other_run);
        let mut decisions = ExtentSubscription::new(Some(&extent), None, &mut other_run);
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
        sources.poll();
        other_run.poll();
        assert!(
            first.take(Some("range"), &sources).is_none()
                && second.take(Some("range"), &other_run).is_none()
        );
        a.write()
            .unwrap()
            .set_yield_predicate(Predicate::at_or_below(Value::UInt(10)));
        sources.poll();
        let gap = first.take(Some("range"), &sources).unwrap();
        assert!(gap.present.is_empty());
        assert!(gap.membership.decided.contains(&pair(6, 90)));
        assert!(!gap.membership.decided.contains(&pair(5, 90)));
        other_run.poll();
        let only = decisions.take(None, &other_run).unwrap();
        assert!(only.present.is_empty());
        assert!(only.membership.decided.contains(&pair(6, 90)));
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
