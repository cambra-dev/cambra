//! Changes to the membership of append-only source domains.

use super::{Extent, Predicate, Tile, Value};
use crate::ccl::TagMap;
use itertools::Itertools;
use smol_str::SmolStr;
use std::sync::{Arc, PoisonError, Weak, mpsc};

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

/// The receiver owns the sending endpoint so that a source can discard a finished run's
/// registration even if it stays idle while other runs subscribe.
struct Inbox {
    _sender: Arc<mpsc::Sender<Delta>>,
    receiver: mpsc::Receiver<Delta>,
}

/// Readers of one physical source. Dropping a subscription ends its interest in new rows.
#[derive(Default)]
pub struct SourceListeners {
    pub(crate) membership: Membership,
    readers: Vec<(Option<String>, Weak<mpsc::Sender<Delta>>)>,
}

impl SourceListeners {
    /// Each key must occur once in the batch and must be new to the source. Its append
    /// decides its position. The batch can also settle gaps around its keys.
    pub fn append(
        &mut self,
        mut keys: Tile,
        gaps: Predicate,
        obsolete: impl Fn(&str) -> Predicate,
    ) {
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
        self.membership.extend(&fresh);
        if !self.readers.is_empty() {
            let present = keys.drain_to_value_iter().collect::<Vec<_>>();
            self.publish(&present, &fresh, obsolete);
        }
    }

    /// Settle the additional positions that can no longer acquire a row.
    pub fn settle(&mut self, region: &Predicate) {
        let absent = region.minus(&self.membership.decided);
        let fresh = Membership {
            decided: absent.clone(),
            absent,
        };
        self.membership.extend(&fresh);
        self.publish(&[], &fresh, |_| {
            unreachable!("a decision without keys needs no release")
        });
    }

    fn publish(
        &mut self,
        keys: &[Value],
        membership: &Membership,
        obsolete: impl Fn(&str) -> Predicate,
    ) {
        if membership.decided.is_false() {
            return;
        }
        self.readers.retain(|(reader, inbox)| {
            let Some(inbox) = inbox.upgrade() else {
                return false;
            };
            let present = match reader {
                Some(name) if !keys.is_empty() => {
                    let released = obsolete(name);
                    keys.iter()
                        .filter(|key| !released.contains(key))
                        .cloned()
                        .collect()
                }
                _ => Vec::new(),
            };
            inbox
                .send(Delta {
                    present,
                    membership: membership.clone(),
                })
                .is_ok()
        });
    }

    fn register(&mut self, reader: Option<&str>, opening: Delta) -> Inbox {
        let (sender, receiver) = mpsc::channel();
        let sender = Arc::new(sender);
        debug_assert!(
            opening
                .present
                .iter()
                .all(|key| opening.membership.decided.contains(key))
        );
        if !opening.membership.decided.is_false() {
            sender.send(opening).expect("the receiver is open");
        }
        self.readers.retain(|(_, inbox)| inbox.strong_count() != 0);
        self.readers
            .push((reader.map(str::to_owned), Arc::downgrade(&sender)));
        Inbox {
            _sender: sender,
            receiver,
        }
    }
}

enum Input {
    Source(Inbox),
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
    fn new(extent: &Extent, reader: Option<&str>) -> Self {
        Self {
            subscription: ExtentSubscription::new(Some(extent), reader),
            membership: Membership::default(),
        }
    }

    fn take(&mut self, keep_keys: bool) -> Option<Delta> {
        let delta = self.subscription.take(keep_keys)?;
        self.membership.extend(&delta.membership);
        Some(delta)
    }
}

impl ExtentSubscription {
    pub(super) fn new(extent: Option<&Extent>, reader: Option<&str>) -> Self {
        let input = match extent {
            Some(Extent::DataSourceDomain(handle)) => {
                let mut source = handle.write().unwrap_or_else(PoisonError::into_inner);
                let present = reader.map_or_else(Vec::new, |name| {
                    source.get_elements(name).drain_to_value_iter().collect()
                });
                let opening = Delta {
                    present,
                    membership: source.listeners().membership.clone(),
                };
                Input::Source(source.listeners_mut().register(reader, opening))
            }
            Some(extent) if super::tile_operators::statically_empty(extent) => {
                Input::Finite(Some(Delta {
                    present: Vec::new(),
                    membership: Membership::finite(true),
                }))
            }
            Some(Extent::Union(arms)) => Input::Union(
                arms.map(|_, arm| Part::new(arm, reader)),
                Membership::default(),
            ),
            Some(Extent::Record(fields)) if !fields.is_empty() => Input::Record(
                fields
                    .iter()
                    .map(|(name, field)| Field {
                        name: name.clone(),
                        input: Part::new(field, reader),
                        keys: Vec::new(),
                    })
                    .collect(),
                Membership::default(),
            ),
            finite => Input::Finite(Some(Delta {
                present: finite.zip(reader).map_or_else(Vec::new, |(extent, name)| {
                    super::tile_operators::iterate_extent(extent, name)
                        .drain_to_value_iter()
                        .collect()
                }),
                membership: Membership::finite(false),
            })),
        };
        Self { input }
    }

    pub(super) fn take(&mut self, keep_keys: bool) -> Option<Delta> {
        let mut delta = match &mut self.input {
            Input::Source(inbox) => {
                let mut batches = inbox.receiver.try_iter();
                let mut delta = batches.next()?;
                for batch in batches {
                    delta.present.extend(batch.present);
                    delta.membership.extend(&batch.membership);
                }
                Some(delta)
            }
            Input::Finite(opening) => opening.take(),
            Input::Union(arms, previous) => {
                let mut present = Vec::new();
                let mut changed = false;
                for (tag, arm) in arms.iter_mut() {
                    if let Some(delta) = arm.take(keep_keys) {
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
                    if !keep_keys && fields[i].keys.capacity() != 0 {
                        fields[i].keys = Vec::new();
                    }
                    let Some(delta) = fields[i].input.take(keep_keys) else {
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
            && !keep_keys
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
        let bind = || ExtentSubscription::new(Some(&extent), Some("range"));
        let mut first = bind();
        a.write().unwrap().add_data(&[]);
        assert!(first.take(true).is_none());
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
        let opening = first.take(true).unwrap();
        assert_eq!(opening.present, [pair(10, 3)]);
        assert!(opening.membership.decided.contains(&pair(10, 3)));
        let mut second = bind();
        let mut decisions = ExtentSubscription::new(Some(&extent), None);
        a.write()
            .unwrap()
            .add_data(&[(Value::UInt(5), Value::Int(3))]);
        b.write()
            .unwrap()
            .add_data(&[(Value::UInt(8), Value::Int(4))]);
        let fresh = first.take(true).unwrap();
        assert_eq!(fresh.present.len(), 3);
        for key in [pair(5, 3), pair(5, 8), pair(10, 8)] {
            assert!(fresh.present.contains(&key) && fresh.membership.decided.contains(&key));
        }
        assert!(!fresh.membership.decided.contains(&pair(10, 3)));
        assert_eq!(second.take(true).unwrap().present.len(), 4);
        assert!(first.take(true).is_none() && second.take(true).is_none());
        a.write()
            .unwrap()
            .set_yield_predicate(Predicate::at_or_below(Value::UInt(10)));
        let gap = first.take(true).unwrap();
        assert!(gap.present.is_empty());
        assert!(gap.membership.decided.contains(&pair(6, 90)));
        assert!(!gap.membership.decided.contains(&pair(5, 90)));
        let only = decisions.take(false).unwrap();
        assert!(only.present.is_empty());
        assert!(only.membership.decided.contains(&pair(6, 90)));
        assert!(extent.complete_region().contains(&pair(6, 90)));
        assert!(second.take(false).unwrap().present.is_empty());
        let Input::Union(arms, _) = &second.input else {
            panic!("tagged subscription")
        };
        let Input::Record(fields, _) = &arms.get(&tag).unwrap().subscription.input else {
            panic!("product arm")
        };
        assert!(fields.iter().all(|field| field.keys.capacity() == 0));
    }
}
