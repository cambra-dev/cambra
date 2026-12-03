//! The [`Predicate`] type: subset-of-an-extent descriptions used by guards, plus
//! the column-value conversions and the function domain-sort helper.

use smol_str::SmolStr;
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::PoisonError;

use bit_set::BitSet;
use intervalsets::{
    Bounding, Interval, IntervalSet, MaybeEmpty, Side,
    numeric::Domain,
    ops::{Complement, Difference, Intersection, Union},
};

use super::interval_sets::{holds, right_ends_ascend, single_interval_set};
use crate::{
    ccl::{BaseType, FieldKey, TagMap},
    interpreter::{
        ColumnValue, Extent, HasDifference, Position, Tile, UnionArm, Value,
        transform_hashmap_values,
    },
};

/// Whether two predicates admit the same values, whatever each is spelled as.
pub(crate) fn same_region(a: &Predicate, b: &Predicate) -> bool {
    a == b || (a.subsumes(b) && b.subsumes(a))
}

/// A borrowed view of the two operands of a product operation. Only the subtraction
/// staircase needs the fields in value order.
enum Componentwise<'a> {
    Record(
        &'a HashMap<SmolStr, Predicate>,
        &'a HashMap<SmolStr, Predicate>,
    ),
    Qualified([(&'a Predicate, &'a Predicate); 2]),
}

impl<'a> Componentwise<'a> {
    fn of(a: &'a Predicate, b: &'a Predicate) -> Option<Self> {
        match (a, b) {
            (Predicate::Qualified { .. }, _) | (_, Predicate::Qualified { .. }) => {
                let (p, x) = a.split_qualification();
                let (q, y) = b.split_qualification();
                Some(Self::Qualified([(p, q), (x, y)]))
            }
            (Predicate::Record(left), Predicate::Record(right)) => {
                assert!(
                    left.len() == right.len() && left.keys().all(|k| right.contains_key(k)),
                    "records over one domain have one schema: {a:?} and {b:?}"
                );
                Some(Self::Record(left, right))
            }
            _ => None,
        }
    }

    fn pairs(&self) -> impl Iterator<Item = (&'a Predicate, &'a Predicate)> + '_ {
        match self {
            Self::Record(left, right) => {
                itertools::Either::Left(left.iter().map(|(k, p)| (p, &right[k])))
            }
            Self::Qualified(pairs) => itertools::Either::Right(pairs.iter().copied()),
        }
    }

    /// Build in the same component order as `pairs`, without sorting or copying the inputs.
    fn map(&self, mut f: impl FnMut(usize, &Predicate, &Predicate) -> Predicate) -> Predicate {
        match self {
            Self::Record(left, right) => Predicate::record(
                left.iter()
                    .enumerate()
                    .map(|(i, (k, p))| (k.clone(), f(i, p, &right[k])))
                    .collect(),
            ),
            Self::Qualified([(p, q), (x, y)]) => Predicate::qualified(f(0, p, q), f(1, x, y)),
        }
    }

    fn join(&self) -> Option<Predicate> {
        let mut differences = self
            .pairs()
            .enumerate()
            .filter(|(_, (p, q))| !same_region(p, q));
        let differing = differences.next().map(|(i, _)| i);
        if differences.next().is_some() {
            return None;
        }
        Some(self.map(|i, p, q| {
            if Some(i) == differing {
                p.union(q)
            } else {
                p.clone()
            }
        }))
    }

    /// Step i agrees with both inputs before i, differs at i and keeps the left tail.
    fn minus(&self) -> Predicate {
        fn staircase(
            pairs: &[(&Predicate, &Predicate)],
            build: impl Fn(Vec<Predicate>) -> Predicate,
        ) -> Predicate {
            Predicate::union_all(
                (0..pairs.len())
                    .map(|i| {
                        build(
                            pairs
                                .iter()
                                .enumerate()
                                .map(|(j, &(p, q))| match j.cmp(&i) {
                                    Ordering::Less => p.intersect(q),
                                    Ordering::Equal => p.minus(q),
                                    Ordering::Greater => p.clone(),
                                })
                                .collect(),
                        )
                    })
                    .filter(|p| !p.is_false())
                    .collect(),
            )
        }
        match self {
            Self::Record(left, right) => {
                let fields = crate::interpreter::fields_in_order(left.keys());
                let pairs: Vec<_> = fields.iter().map(|&k| (&left[k], &right[k])).collect();
                staircase(&pairs, |parts| {
                    Predicate::record(fields.iter().map(|&k| k.clone()).zip(parts).collect())
                })
            }
            Self::Qualified(pairs) => staircase(pairs, |parts| {
                let [enclosing, here] = parts.try_into().expect("two qualification components");
                Predicate::qualified(enclosing, here)
            }),
        }
    }
}

fn join(a: &Predicate, b: &Predicate) -> Option<Predicate> {
    if let (Predicate::Intervals(a), Predicate::Intervals(b)) = (a, b) {
        return Some(Predicate::intervals(a.union(b)));
    }
    Componentwise::of(a, b)?.join()
}

/// A record can join only an arm equal on all but one field. Index the omitted-field
/// projections. Fingerprints only select candidates; the existing join decides equality.
#[derive(Default)]
struct JoinBuckets {
    slots: HashMap<u64, Vec<usize>>,
    unindexed: Vec<usize>,
}

impl JoinBuckets {
    /// Equal regions must have the same fingerprint. Canonical interval bounds and
    /// named product or tag components have one spelling. An Or can have several.
    fn fingerprint(p: &Predicate) -> Option<u64> {
        fn bound(b: &intervalsets::Bound<Value>) -> (bool, &Value) {
            (b.is_closed(), b.value())
        }
        let mut hash = DefaultHasher::new();
        match p {
            Predicate::Intervals(set) => {
                let runs = set.intervals();
                // Only the two endpoints are needed for a filter, even for sparse sets.
                runs.first()?.left().map(bound).hash(&mut hash);
                runs.last()?.right().map(bound).hash(&mut hash);
            }
            Predicate::Record(fields) => {
                let mut product = 0;
                for (name, field) in fields {
                    product ^= Self::named(name, Self::fingerprint(field)?);
                }
                product.hash(&mut hash);
            }
            Predicate::Union { tags, rest } => {
                rest.hash(&mut hash);
                let mut named = 0;
                for (tag, field) in tags.iter() {
                    named ^= Self::named(tag, Self::fingerprint(field)?);
                }
                named.hash(&mut hash);
            }
            // A whole or empty component can also be spelled structurally. Let the
            // semantic comparison handle it, qualifications, and alternate Or spellings.
            Predicate::True | Predicate::False | Predicate::Qualified { .. } | Predicate::Or(_) => {
                return None;
            }
        }
        Some(hash.finish())
    }

    fn named(name: impl Hash, value: u64) -> u64 {
        let mut hash = DefaultHasher::new();
        name.hash(&mut hash);
        value.hash(&mut hash);
        hash.finish()
    }

    fn projections(arm: &Predicate) -> Option<Vec<u64>> {
        let Predicate::Record(fields) = arm else {
            return None;
        };
        if fields.is_empty() {
            return None;
        }
        let mut whole = 0;
        let mut parts = Vec::with_capacity(fields.len());
        for (name, p) in fields {
            let component = Self::named(name, Self::fingerprint(p)?);
            whole ^= component;
            parts.push(component ^ Self::named(name, 0));
        }
        // XOR removes the omitted component independent of map iteration order.
        // Mixing its name back in keeps different projections in separate buckets.
        for part in &mut parts {
            *part ^= whole;
        }
        Some(parts)
    }

    fn add(&mut self, keys: Option<&[u64]>, slot: usize) {
        if let Some(keys) = keys {
            for key in keys {
                self.slots.entry(*key).or_default().push(slot);
            }
        } else {
            self.unindexed.push(slot);
        }
    }

    fn remove(&mut self, arm: &Predicate, slot: usize) {
        if let Some(keys) = Self::projections(arm) {
            for key in keys {
                if let std::collections::hash_map::Entry::Occupied(mut bucket) =
                    self.slots.entry(key)
                {
                    bucket.get_mut().retain(|&s| s != slot);
                    if bucket.get().is_empty() {
                        bucket.remove();
                    }
                }
            }
        } else {
            self.unindexed.retain(|&s| s != slot);
        }
    }

    fn candidates(&self, keys: &[u64]) -> Vec<usize> {
        let mut slots = self.unindexed.clone();
        for key in keys {
            if let Some(bucket) = self.slots.get(key) {
                slots.extend(bucket);
            }
        }
        slots.sort_unstable();
        slots.dedup();
        slots
    }
}

/// A union being normalized in input order. Unchanged arms came from a single
/// normalized union, so only a new or clipped arm can join or cover one of them.
#[derive(Default)]
struct NormalizingUnion {
    // Merges occupy the earliest participating slot. Stable slots keep both scans
    // in the same order as full normalization, including after a cascading merge.
    arms: Vec<Option<Predicate>>,
    changed: std::collections::BTreeSet<usize>,
    buckets: Option<JoinBuckets>,
}

impl NormalizingUnion {
    fn extend(&mut self, arms: impl Iterator<Item = (Predicate, bool)>) {
        for (arm, changed) in arms {
            match arm {
                Predicate::Or(parts) => {
                    for p in parts {
                        self.insert(p, changed);
                    }
                }
                p => self.insert(p, changed),
            }
        }
    }

    fn insert(&mut self, mut arm: Predicate, mut changed: bool) {
        let mut slot = self.arms.len();
        let mut keys;
        loop {
            keys = self
                .buckets
                .as_ref()
                .and_then(|_| JoinBuckets::projections(&arm));
            let try_join = |i: usize| Some((i, join(&arm, self.arms[i].as_ref()?)?));
            let hit = if let (Some(buckets), Some(keys)) = (&self.buckets, &keys) {
                buckets.candidates(keys).into_iter().find_map(try_join)
            } else if changed {
                (0..self.arms.len()).find_map(try_join)
            } else {
                self.changed.iter().copied().find_map(try_join)
            };
            let Some((i, merged)) = hit else { break };
            if let Some(buckets) = &mut self.buckets {
                buckets.remove(self.arms[i].as_ref().unwrap(), i);
            }
            self.arms[i] = None;
            self.changed.remove(&i);
            slot = slot.min(i);
            arm = merged;
            changed = true;
        }
        if let Some(buckets) = &mut self.buckets {
            buckets.add(keys.as_deref(), slot);
        }
        if slot == self.arms.len() {
            self.arms.push(Some(arm));
        } else {
            self.arms[slot] = Some(arm);
        }
        if changed {
            self.changed.insert(slot);
        }
    }

    fn finish(mut self) -> Predicate {
        // Test coverage in both directions. Equivalent arms keep their earlier slot.
        // Mark before removing so every comparison sees the same set of candidates.
        let mut covered = Vec::new();
        for (i, arm) in self.arms.iter().enumerate() {
            let Some(arm) = arm else { continue };
            let covers = |j: usize| {
                i != j
                    && self.arms[j]
                        .as_ref()
                        .is_some_and(|p| p.subsumes(arm) && (j < i || !arm.subsumes(p)))
            };
            let remove = if self.changed.contains(&i) {
                (0..self.arms.len()).any(covers)
            } else {
                self.changed.iter().copied().any(covers)
            };
            if remove {
                covered.push(i);
            }
        }
        for i in covered {
            self.arms[i] = None;
        }
        let mut kept: Vec<_> = self.arms.into_iter().flatten().collect();
        match kept.len() {
            0 => Predicate::False,
            1 => kept.pop().unwrap(),
            _ => Predicate::Or(kept),
        }
    }
}

#[derive(Clone, Copy)]
enum KeyOperation {
    Union,
    Intersect,
    Minus,
}

/// Field order and scalar kinds for comparing exact record points on one domain.
struct PointFields<'a>(Vec<(&'a SmolStr, std::mem::Discriminant<Value>)>);

impl<'a> PointFields<'a> {
    fn of(arm: &'a Predicate) -> Option<Self> {
        let Predicate::Record(schema) = arm else {
            return None;
        };
        schema
            .iter()
            .map(|(name, p)| Some((name, std::mem::discriminant(p.single_key_value()?))))
            .collect::<Option<_>>()
            .map(Self)
    }

    fn key<'b>(&self, arm: &'b Predicate) -> Option<Vec<&'b Value>> {
        let Predicate::Record(record) = arm else {
            return None;
        };
        if record.len() != self.0.len() {
            return None;
        }
        self.0
            .iter()
            .map(|(name, kind)| {
                let value = record.get(*name)?.single_key_value()?;
                (std::mem::discriminant(value) == *kind).then_some(value)
            })
            .collect()
    }

    fn distinct_in(arms: &[Predicate]) -> bool {
        let Some(fields) = arms.first().and_then(PointFields::of) else {
            return false;
        };
        let mut keys = HashSet::with_capacity(arms.len());
        arms.iter()
            .all(|p| fields.key(p).is_some_and(|key| keys.insert(key)))
    }
}

/// Try set membership when the operands enumerate individual record keys.
fn record_key_operation<'a>(
    left: &'a Predicate,
    right: &'a Predicate,
    op: KeyOperation,
) -> Option<Predicate> {
    use Predicate::{Or, Record};
    let (left, right) = match (left, right) {
        (Or(a), Or(b)) => (a.as_slice(), b.as_slice()),
        (Or(a), Record(_)) => (a.as_slice(), std::slice::from_ref(right)),
        (Record(_), Or(b)) => (std::slice::from_ref(left), b.as_slice()),
        _ => return None,
    };
    let sample = if left.len() <= right.len() {
        left
    } else {
        right
    };
    let fields = PointFields::of(sample.first()?)?;
    let key = |p: &'a Predicate| fields.key(p);

    match op {
        KeyOperation::Union => {
            let mut keys = HashSet::with_capacity(left.len() + right.len());
            let mut arms = Vec::new();
            for arm in left.iter().chain(right) {
                if keys.insert(key(arm)?) {
                    arms.push(arm);
                }
            }
            // Two different points can merge exactly when dropping one field makes them
            // equal. If any can merge, give normalization the surviving points in input order.
            let mergeable = (0..fields.0.len()).any(|i| {
                let mut projections = HashSet::with_capacity(keys.len());
                keys.iter()
                    .any(|k| !projections.insert((&k[..i], &k[i + 1..])))
            });
            let kept = arms.into_iter().cloned().collect();
            Some(if mergeable {
                Predicate::normalize_batch(kept, true)
            } else {
                Predicate::from_normalized_arms(kept)
            })
        }
        KeyOperation::Intersect | KeyOperation::Minus => {
            let right_keys = right.iter().map(key).collect::<Option<HashSet<_>>>()?;
            let mut kept = Vec::new();
            for arm in left {
                if right_keys.contains(&key(arm)?) == matches!(op, KeyOperation::Intersect) {
                    kept.push(arm.clone());
                }
            }
            // These are a subset of the left operand's already normalized arms.
            Some(Predicate::from_normalized_arms(kept))
        }
    }
}

/// A region of values or paths used for completeness and release.
///
/// [`intervals`](Self::intervals) and [`flatten_or`](Self::flatten_or) build normalized
/// representations. Release accumulation compares representations with
/// `PartialEq`, so normalization prevents repeated equivalent releases from appearing to grow.
/// General unions can still have different representations of one region;
/// [`subsumes`](Self::subsumes) tests containment.
/// See `src/interpreter/design-operators.md`, "Predicate".
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Predicate {
    True,
    False,
    /// An ordered scalar key's admitted values. Never built over records: a record key is
    /// described field by field, as a [`Record`](Self::Record) or a union of them.
    Intervals(IntervalSet<Value>),
    /// A componentwise predicate over a record key: the AND of each field's predicate.
    Record(HashMap<SmolStr, Predicate>),
    /// The union of multiple predicates — admits any value accepted by any arm.
    ///
    /// A union of componentwise predicates as [`Predicate::flatten_or`] leaves it: no two arms join
    /// into one componentwise predicate ([`Componentwise`]). Three or more arms can still cover one
    /// componentwise predicate that no two of them make, so an `Or` is not proof the region is no
    /// single componentwise predicate. Invariant: arms never directly nest another `Or`.
    Or(Vec<Predicate>),
    /// Payload predicates for named tags, with `rest` applying to every unnamed tag.
    ///
    /// [`tagged`](Self::tagged) removes entries equal to `rest`. A constructor with
    /// the complete domain tag set uses [`over_every_tag`](Self::over_every_tag) to recognize
    /// universality. Points and columns need not know that full set; complementing their
    /// predicate also complements `rest`.
    Union {
        tags: TagMap<Predicate>,
        rest: bool,
    },
    /// Keys admitted by `here` under paths admitted by `enclosing`.
    ///
    /// [`qualified`](Self::qualified) builds it, removing empty or universal qualifications.
    /// [`contains_path`](Self::contains_path) reads it; `contains` panics on it.
    /// `enclosing` can itself be qualified; an `Or` can contain qualified arms.
    /// See `src/interpreter/design-operators.md`, "Qualified predicates".
    Qualified {
        enclosing: Box<Predicate>,
        here: Box<Predicate>,
    },
}

/// A region of an ordered domain that is a prefix of it ([`Predicate::as_prefix_in`]).
pub enum Prefix {
    /// No position.
    Nothing,
    /// Every position at or below this one.
    Through(Position),
    /// Every position.
    All,
}

impl Predicate {
    /// This region as a prefix of the domain `extent`, or `None` where it is not one: where a
    /// position it does not hold lies below one it holds.
    ///
    /// Exact: a region is `Through(𝑣)` only where it equals `at_or_below_in(𝑣, extent)`, so a
    /// release of the positions `{0, 2}` is no prefix. A prefix cursor seeded from a region
    /// asserts it through this rather than widening it to the region's upper bound.
    pub fn as_prefix_in(&self, extent: Option<&Extent>) -> Option<Prefix> {
        match self {
            Predicate::False => Some(Prefix::Nothing),
            Predicate::True => Some(Prefix::All),
            _ => {
                let last = self.max_released_position()?;
                let prefix = Predicate::up_to(last.value().clone(), true, extent, None);
                (prefix.subsumes(self) && self.subsumes(&prefix)).then_some(Prefix::Through(last))
            }
        }
    }

    /// The largest position this predicate covers, for a prefix-style release of a
    /// monotone domain — a commit clock or an iteration's positions.
    ///
    /// `None` for a predicate with no concrete upper bound (`True`, `False`). `True` is
    /// the terminal release, after which the consumer pulls no more, so there is no
    /// position to advance past.
    pub fn max_released_position(&self) -> Option<Position> {
        match self {
            Predicate::Intervals(iset) => iset
                .intervals()
                .iter()
                .filter_map(|iv| iv.rval().cloned().map(Position::new))
                .max(),
            Predicate::Or(arms) => arms
                .iter()
                .filter_map(Predicate::max_released_position)
                .max(),
            // A union key is ordered by its tag, then within the tag, so the largest
            // position covered lies under the last tag named, and it is a key of the union:
            // the bound within that tag wrapped in the tag. A position of one tag alone is
            // not a position of the union's domain, and compares with none of its keys.
            //
            // A region naming its last tag whole is not a drive's prefix: a drive releases
            // `at_or_below_in(𝑡(𝑣))`, which bounds its head tag, and a drive that finishes
            // releases everything. Such a region comes from a consumer that is not a drive,
            // a feed's arms say, which nothing places a drive over, so it has no watermark.
            Predicate::Union { tags, rest: false } => {
                let (tag, within) = tags.iter().max_by(|(a, _), (b, _)| a.cmp(b))?;
                if within.is_true() {
                    return None;
                }
                let inner = within.max_released_position()?;
                Some(Position::new(Value::Union {
                    tag: tag.clone(),
                    inner: Box::new(inner.value().clone()),
                }))
            }
            // Every tag it does not name is whole, so there is no watermark to read.
            Predicate::Union { rest: true, .. } => None,
            // A qualified predicate names a position under one enclosing path, and the
            // caller wants a watermark over a flat domain, so there is nothing to answer.
            Predicate::Qualified { .. } => None,
            // A record key is not a position, and `True` and `False` bound nothing.
            Predicate::Record(_) | Predicate::True | Predicate::False => None,
        }
    }

    /// The union of `arms`: `False` for none, and one [`flatten_or`](Self::flatten_or) over
    /// all of them otherwise. Folding [`union`](Self::union) instead re-runs the join and
    /// subsumption pass on every step, which is quadratic in the arms each time.
    pub fn union_all(arms: Vec<Predicate>) -> Predicate {
        if arms.is_empty() {
            Predicate::False
        } else {
            Predicate::flatten_or(arms)
        }
    }

    /// Reassemble surviving arms whose pairwise normalization is already known.
    fn from_normalized_arms(mut arms: Vec<Predicate>) -> Predicate {
        match arms.len() {
            0 => Predicate::False,
            1 => arms.pop().unwrap(),
            _ => Predicate::Or(arms),
        }
    }

    fn normalize_batch(arms: Vec<Predicate>, disjoint: bool) -> Predicate {
        // For small unions a direct scan is cheaper. Only enable the index for a
        // batch of records on one schema; other shapes keep their usual join rules.
        let indexed = arms.len() >= 8
            && matches!(arms.first(), Some(Predicate::Record(schema))
            if arms.iter().all(|p| matches!(p, Predicate::Record(fields)
                if fields.len() == schema.len() && schema.keys().all(|k| fields.contains_key(k)))));
        // A batch of distinct exact points stays disjoint through every join, even
        // when it came through flatten_or without a column's disjointness guarantee.
        let disjoint = disjoint || (indexed && PointFields::distinct_in(&arms));
        let mut union = NormalizingUnion::default();
        for arm in arms {
            // A large batch can still collapse into one arm throughout (for
            // example, distinct customers with the same order). Keep scanning
            // until there are enough actual slots to justify constructing the index.
            if indexed && union.buckets.is_none() && union.arms.len() >= 8 {
                let mut buckets = JoinBuckets::default();
                for (i, p) in union.arms.iter().enumerate() {
                    if let Some(p) = p {
                        buckets.add(JoinBuckets::projections(p).as_deref(), i);
                    }
                }
                union.buckets = Some(buckets);
            }
            union.extend(std::iter::once((arm, true)));
        }
        if disjoint {
            Self::from_normalized_arms(union.arms.into_iter().flatten().collect())
        } else {
            union.finish()
        }
    }

    /// The scalar value of a point. A half-bounded interval can also be the
    /// canonical spelling of a point at the boundary of its type.
    fn single_key_value(&self) -> Option<&Value> {
        let Predicate::Intervals(set) = self else {
            return None;
        };
        let [run] = set.intervals().as_slice() else {
            return None;
        };
        match (run.left(), run.right()) {
            (Some(lo), Some(hi))
                if lo.is_closed() && hi.is_closed() && lo.value() == hi.value() =>
            {
                Some(lo.value())
            }
            (None, Some(end)) | (Some(end), None) if end.is_closed() => {
                let v = end.value();
                (Predicate::point(v.clone()) == *self).then_some(v)
            }
            _ => None,
        }
    }

    /// Builds a `Predicate` from a list of arms, flattening any nested `Or`
    /// variants.  Returns the single element directly when `arms` has length
    /// one to avoid gratuitous wrapping.
    pub fn flatten_or(arms: Vec<Predicate>) -> Predicate {
        assert!(!arms.is_empty(), "flatten_or called with no arms");
        Self::normalize_batch(arms, false)
    }

    fn normalize_changes(arms: impl Iterator<Item = (Predicate, bool)>) -> Predicate {
        let mut union = NormalizingUnion::default();
        union.extend(arms);
        union.finish()
    }

    fn restrict_arms(arms: &[Predicate], restrict: impl Fn(&Predicate) -> Predicate) -> Predicate {
        Self::normalize_changes(arms.iter().filter_map(|arm| {
            let part = restrict(arm);
            let changed = part != *arm;
            (!part.is_false()).then_some((part, changed))
        }))
    }

    /// This region of paths read `levels` levels further in: every path extending one it
    /// admits. What a statement about a level's keys says of the levels beneath them, since
    /// completeness closes downward.
    pub fn descend(&self, levels: usize) -> Predicate {
        (0..levels).fold(self.clone(), |region, _| {
            Predicate::qualified(region, Predicate::True)
        })
    }

    /// A [`Record`](Self::Record) componentwise predicate over `fields`, in canonical form: a field
    /// admitting nothing makes the componentwise predicate admit nothing ([`Componentwise`]).
    pub(crate) fn record(fields: HashMap<SmolStr, Predicate>) -> Predicate {
        if fields.values().any(Predicate::is_false) {
            Predicate::False
        } else {
            Predicate::Record(fields)
        }
    }

    /// [`Qualified`](Self::Qualified) in canonical form.
    ///
    /// An `enclosing` that admits everything says nothing, so the arm is dropped and
    /// `here` alone spells the same region. Either side empty admits nothing.
    pub fn qualified(enclosing: Predicate, here: Predicate) -> Predicate {
        if enclosing.is_false() || here.is_false() {
            return Predicate::False;
        }
        if enclosing.is_true() {
            return here;
        }
        Predicate::Qualified {
            enclosing: Box::new(enclosing),
            here: Box::new(here),
        }
    }

    /// A union predicate in canonical form: `tags` for the tags named, `rest` for every other.
    /// A tag stating what `rest` does is dropped, and one naming nothing collapses to `rest`.
    pub fn tagged(tags: TagMap<Predicate>, rest: bool) -> Predicate {
        let kept: Vec<(FieldKey, Predicate)> = tags
            .iter()
            .filter(|(_, p)| p.as_bool() != Some(rest))
            .map(|(tag, p)| (tag.clone(), p.clone()))
            .collect();
        match (kept.is_empty(), rest) {
            (true, true) => Predicate::True,
            (true, false) => Predicate::False,
            (false, _) => Predicate::Union {
                tags: TagMap::from_arms(kept),
                rest,
            },
        }
    }

    /// A union predicate over `tags`, which name every tag of the domain: `rest` is vacuous,
    /// so every tag `True` is `True` and every tag `False` is `False`.
    pub fn over_every_tag(tags: TagMap<Predicate>) -> Predicate {
        let rest = tags.values().all(Predicate::is_true);
        Predicate::tagged(tags, rest)
    }

    /// `True` or `False`.
    fn of_bool(b: bool) -> Predicate {
        match b {
            true => Predicate::True,
            false => Predicate::False,
        }
    }

    /// What this predicate over a union domain admits under `tag`, over that tag's payload.
    /// `None` for a predicate of another shape.
    pub(crate) fn under_tag(&self, tag: &FieldKey) -> Option<Predicate> {
        match self {
            Predicate::True | Predicate::False => Some(self.clone()),
            Predicate::Union { tags, rest } => Some(Predicate::at_tag(tags, *rest, tag)),
            _ => None,
        }
    }

    /// What a union predicate admits under `tag`: its own predicate, or `rest`.
    fn at_tag(tags: &TagMap<Predicate>, rest: bool, tag: &FieldKey) -> Predicate {
        match tags.get(tag) {
            Some(p) => p.clone(),
            None => Predicate::of_bool(rest),
        }
    }

    /// Two union predicates combined tag by tag, over every tag either names, with `rest`
    /// combined the same way.
    fn zip_tags(
        (ps, pr): (&TagMap<Predicate>, bool),
        (qs, qr): (&TagMap<Predicate>, bool),
        f: impl Fn(&Predicate, &Predicate) -> Predicate,
    ) -> Predicate {
        let mut named: Vec<&FieldKey> = ps.keys().chain(qs.keys()).collect();
        named.sort();
        named.dedup();
        let tags = named
            .into_iter()
            .map(|tag| {
                let combined = f(
                    &Predicate::at_tag(ps, pr, tag),
                    &Predicate::at_tag(qs, qr, tag),
                );
                (tag.clone(), combined)
            })
            .collect();
        let rest = f(&Predicate::of_bool(pr), &Predicate::of_bool(qr))
            .as_bool()
            .unwrap_or_else(|| unreachable!("True and False combine to True or False"));
        Predicate::tagged(TagMap::from_arms(tags), rest)
    }

    /// The part of this predicate that says the same under every enclosing path: its
    /// unqualified arms, all of it where it is unqualified, and nothing where it is
    /// qualified throughout.
    pub fn unqualified_arms(&self) -> Predicate {
        match self {
            Predicate::Or(arms) => Predicate::union_all(
                arms.iter()
                    .filter(|arm| !arm.qualifies())
                    .cloned()
                    .collect(),
            ),
            one if !one.qualifies() => one.clone(),
            _ => Predicate::False,
        }
    }

    /// Whether this predicate names an enclosing path anywhere in it.
    ///
    /// What [`contains`](Self::contains) checks before reading a bare key: a bare key does
    /// not say which enclosing path it sits under, so it cannot answer for a qualified
    /// predicate.
    pub fn qualifies(&self) -> bool {
        match self {
            Predicate::Qualified { .. } => true,
            Predicate::Or(arms) => arms.iter().any(Predicate::qualifies),
            _ => false,
        }
    }

    /// This predicate split into the enclosing paths it is qualified by and the keys it
    /// admits under them.
    ///
    /// An unqualified predicate splits as `(True, self)`, admitting its keys under every
    /// enclosing path. Reading both shapes this way is what lets one rule serve them: the
    /// lattice operations below combine the two halves rather than carrying a mixed arm.
    pub(crate) fn split_qualification(&self) -> (&Predicate, &Predicate) {
        match self {
            Predicate::Qualified { enclosing, here } => (enclosing, here),
            unqualified => (&Predicate::True, unqualified),
        }
    }

    /// `Some(true)` where this admits every value, `Some(false)` where it admits none.
    ///
    /// Exact for emptiness, given canonical interval sets ([`intervals`](Self::intervals),
    /// which every operation answers through): every constructor that can produce an empty
    /// region reports it through one of the arms below, so `Some(false)` is returned for
    /// every predicate admitting nothing. Universality is answered only
    /// where the spelling shows it — a union of arms that together cover everything but
    /// none alone answers `None` — so a caller needing the exact answer asks
    /// [`subsumes`](Self::subsumes).
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Predicate::False => Some(false),
            Predicate::True => Some(true),
            Predicate::Record(m) if m.iter().all(|(_, p)| p.is_true()) => Some(true),
            // A record's fields are an AND, so one empty field admits nothing however
            // much the others admit. Reading only an all-empty record as empty leaves a
            // predicate admitting nothing looking like one that admits something, and
            // every simplification that tests for emptiness then declines to make itself.
            Predicate::Record(m) if m.iter().any(|(_, p)| p.is_false()) => Some(false),
            Predicate::Intervals(i) if i.is_empty() => Some(false),
            Predicate::Intervals(i) if is_whole(i, sample(i).and_then(type_range).as_ref()) => {
                Some(true)
            }
            // Or is true if any arm is true; false if all arms are false.
            Predicate::Or(arms) => {
                if arms.iter().any(|p| p.as_bool() == Some(true)) {
                    Some(true)
                } else if arms.iter().all(|p| p.as_bool() == Some(false)) {
                    Some(false)
                } else {
                    None
                }
            }
            // True or false where every named tag says what `rest` does, which the canonical
            // form collapses; a union naming a tag that differs from `rest` is neither.
            Predicate::Union { tags, rest } => {
                match tags.values().all(|p| p.as_bool() == Some(*rest)) {
                    true => Some(*rest),
                    false => None,
                }
            }
            // Componentwise, so one empty side empties it, as for a record.
            Predicate::Qualified { enclosing, here } if enclosing.is_false() || here.is_false() => {
                Some(false)
            }
            _ => None,
        }
    }

    // Returns whether `self` is equivalent to Predicate::True
    pub fn is_true(&self) -> bool {
        self.as_bool().unwrap_or(false)
    }

    // Returns whether `self` is equivalent to Predicate::False
    pub fn is_false(&self) -> bool {
        !self.as_bool().unwrap_or(true)
    }

    pub fn split_record<V>(&self, fields: &HashMap<SmolStr, V>) -> HashMap<SmolStr, Predicate> {
        match self {
            p if p.as_bool().is_some() => fields
                .keys()
                .map(|f| {
                    (
                        f.clone(),
                        if p.as_bool().unwrap() {
                            Predicate::True
                        } else {
                            Predicate::False
                        },
                    )
                })
                .collect(),
            Predicate::Record(m) => {
                assert!(fields.len() == m.len() && fields.keys().all(|f| m.contains_key(f)));
                m.clone()
            }
            _ => panic!(
                "Cannot split as record with keys [{:?}]: {:?}",
                fields.keys().collect::<Vec<_>>(),
                self
            ),
        }
    }

    /// Returns the predicate that admits exactly the values accepted by both `self` and `other`.
    pub fn intersect(&self, other: &Predicate) -> Predicate {
        if let Some(result) = record_key_operation(self, other, KeyOperation::Intersect) {
            return result;
        }
        match (self, other) {
            // True is the universal predicate: identity under intersection.
            (Predicate::True, p) | (p, Predicate::True) => p.clone(),
            // False is the empty predicate: annihilator under intersection.
            (Predicate::False, _) | (_, Predicate::False) => Predicate::False,
            (Predicate::Intervals(a), Predicate::Intervals(b)) => {
                Predicate::intervals(a.intersection(b))
            }
            // Or distributes over intersect: (A | B) & C = (A & C) | (B & C).
            (Predicate::Or(arms), _) => Self::restrict_arms(arms, |a| a.intersect(other)),
            (_, Predicate::Or(arms)) => Self::restrict_arms(arms, |a| self.intersect(a)),
            // Union: intersect tag by tag over every tag either names, and over the tags neither
            // names (`zip_tags`).
            (Predicate::Union { tags: ps, rest: pr }, Predicate::Union { tags: qs, rest: qr }) => {
                Predicate::zip_tags((ps, *pr), (qs, *qr), Predicate::intersect)
            }
            (a, b) => match Componentwise::of(a, b) {
                Some(shape) => shape.map(|_, p, q| p.intersect(q)),
                None => panic!("Cannot intersect incompatible predicates: {self:?} and {other:?}"),
            },
        }
    }

    /// Returns the predicate that admits values in `self` but not in `other` (set difference).
    ///
    /// `self ∖ other = { x | x ∈ self ∧ x ∉ other }`
    pub fn minus(&self, other: &Predicate) -> Predicate {
        if let Some(result) = record_key_operation(self, other, KeyOperation::Minus) {
            return result;
        }
        match (self, other) {
            // p ∖ ∅ = p
            (s, o) if o.is_false() => s.clone(),
            // p ∖ U = ∅
            (_, o) if o.is_true() => Predicate::False,
            // ∅ ∖ p = ∅
            (s, _) if s.is_false() => Predicate::False,
            (Predicate::Intervals(a), Predicate::Intervals(b)) => {
                Predicate::intervals(a.difference(b))
            }
            // U ∖ Intervals(s): everything not in s — representable as the complement.
            (s, Predicate::Intervals(i)) if s.is_true() => Predicate::intervals(i.complement()),
            // Or ∖ p: distribute the subtraction over each arm.
            (Predicate::Or(arms), _) => Self::restrict_arms(arms, |a| a.minus(other)),
            (s, Predicate::Or(arms)) => {
                let mut res = s.clone();
                for arm in arms {
                    res = res.minus(arm);
                }
                res
            }
            // Union: subtract tag by tag over every tag either names, and over the tags neither
            // names (`zip_tags`).
            (Predicate::Union { tags: ps, rest: pr }, Predicate::Union { tags: qs, rest: qr }) => {
                Predicate::zip_tags((ps, *pr), (qs, *qr), Predicate::minus)
            }
            // `True` has no arms or fields of its own to subtract from, so it takes those of
            // the predicate it loses, each admitting everything. Only the bare `True`: a
            // record or union that admits everything already has its own, and expanding it
            // again would expand forever.
            (Predicate::True, Predicate::Union { tags, rest }) => {
                Predicate::tagged(tags.map(|_, q| Predicate::True.minus(q)), !rest)
            }
            (Predicate::True, Predicate::Record(m)) => {
                let whole = m.keys().map(|k| (k.clone(), Predicate::True)).collect();
                Predicate::Record(whole).minus(other)
            }
            (a, b) => match Componentwise::of(a, b) {
                Some(shape) => shape.minus(),
                None => panic!("Cannot subtract incompatible predicates: {self:?} minus {other:?}"),
            },
        }
    }

    /// Returns the predicate that admits exactly the values accepted by either `self` or `other`.
    pub fn union(&self, other: &Predicate) -> Predicate {
        if let Some(result) = record_key_operation(self, other, KeyOperation::Union) {
            return result;
        }
        match (self, other) {
            // True is the universal predicate: annihilator under union.
            (Predicate::True, _) | (_, Predicate::True) => Predicate::True,
            // False is the empty predicate: identity under union.
            (Predicate::False, p) | (p, Predicate::False) => p.clone(),
            (Predicate::Intervals(a), Predicate::Intervals(b)) => Predicate::intervals(a.union(b)),
            (Predicate::Or(left), Predicate::Or(right)) => {
                let left_changed = left.len() < right.len();
                Self::normalize_changes(
                    left.iter()
                        .cloned()
                        .map(|p| (p, left_changed))
                        .chain(right.iter().cloned().map(|p| (p, !left_changed))),
                )
            }
            (Predicate::Or(arms), p) => Self::normalize_changes(
                arms.iter()
                    .cloned()
                    .map(|arm| (arm, false))
                    .chain(std::iter::once((p.clone(), true))),
            ),
            (p, Predicate::Or(arms)) => Self::normalize_changes(
                std::iter::once((p.clone(), true))
                    .chain(arms.iter().cloned().map(|arm| (arm, false))),
            ),
            // Union: union tag by tag over every tag either names, and over the tags neither
            // names (`zip_tags`).
            (Predicate::Union { tags: ps, rest: pr }, Predicate::Union { tags: qs, rest: qr }) => {
                Predicate::zip_tags((ps, *pr), (qs, *qr), Predicate::union)
            }
            // Two componentwise predicates join into one where they agree on every component but
            // one; otherwise the join is the two of them, which is what `Or` is for.
            (a, b) => match Componentwise::of(a, b) {
                Some(shape) => shape.join().unwrap_or_else(|| {
                    if a.subsumes(b) {
                        a.clone()
                    } else if b.subsumes(a) {
                        b.clone()
                    } else {
                        Predicate::Or(vec![a.clone(), b.clone()])
                    }
                }),
                None => panic!("Cannot union incompatible predicates: {self:?} and {other:?}"),
            },
        }
    }

    /// Returns `true` if the node at `path` is admitted by this predicate.
    ///
    /// `path` names the node from the outermost level down, one component per level.
    /// Only [`Qualified`](Self::Qualified) reads more than its last component: every
    /// other arm describes a key value under every enclosing path, so an unqualified
    /// predicate answers for the key alone.
    pub fn contains_path(&self, path: &[Value]) -> bool {
        match self {
            Predicate::True => true,
            Predicate::False => false,
            Predicate::Qualified { enclosing, here } => {
                let Some((key, above)) = path.split_last() else {
                    return false;
                };
                enclosing.contains_path(above) && here.contains(key)
            }
            // An arm may be qualified, so the whole path goes down rather than the key.
            Predicate::Or(arms) => arms.iter().any(|a| a.contains_path(path)),
            unqualified => path.last().is_some_and(|key| unqualified.contains(key)),
        }
    }

    /// Returns `true` if `value` is admitted by this predicate.
    ///
    /// The key alone, which answers only for an unqualified predicate. A predicate naming an
    /// enclosing path needs [`contains_path`](Self::contains_path) and is refused here
    /// rather than answered approximately: the key does not say which enclosing path it
    /// sits under, and a conservative `false` would make a release build disagree with a
    /// debug one about a value the caller acts on.
    pub fn contains(&self, value: &Value) -> bool {
        match self {
            Predicate::True => true,
            Predicate::False => false,
            Predicate::Intervals(s) => holds(s, value),
            Predicate::Record(m) => match value {
                Value::Record(fields) => m
                    .iter()
                    .all(|(k, p)| fields.get(k).map(|v| p.contains(v)).unwrap_or(false)),
                _ => false,
            },
            // Or: value is admitted if any arm admits it.
            Predicate::Or(arms) => arms.iter().any(|a| a.contains(value)),
            // Union: value is admitted if the per-variant predicate for its tag admits its inner value.
            Predicate::Union { tags, rest } => match value {
                Value::Union { tag, inner } => match tags.get(tag) {
                    Some(p) => p.contains(inner),
                    None => *rest,
                },
                _ => false,
            },
            // Refused rather than approximated: the caller holds a key where the
            // predicate asks about a path, so there is no answer to give.
            Predicate::Qualified { .. } => panic!(
                "a predicate naming an enclosing path is read against the whole path, not \
                 the key {value:?} alone: {self:?}"
            ),
        }
    }

    /// Returns `true` if every value admitted by `other` is also admitted by `self`: `other ⊆
    /// self`, exactly.
    ///
    /// Two componentwise predicates compare component by component, and a union on the right is
    /// contained when each of its arms is; both rules are exact. A union on the left may cover a
    /// region no single arm covers, so where no arm answers alone the question becomes whether
    /// `other ∖ self` is empty. Two predicates over different domains have no answer, and
    /// [`minus`](Self::minus) refuses them.
    pub fn subsumes(&self, other: &Predicate) -> bool {
        match (self, other) {
            // Everything subsumes the empty set, and the universal set subsumes everything.
            (_, o) if o.is_false() => true,
            (s, _) if s.is_true() => true,
            // `a` covers `b` when `b ∖ a` is empty. `has_difference` stops at the first interval of
            // `b` that `a` does not cover and builds no set.
            (Predicate::Intervals(a), Predicate::Intervals(b)) => !b.has_difference(a),
            // self subsumes a union iff it subsumes every arm.
            (_, Predicate::Or(arms)) => arms.iter().all(|a| self.subsumes(a)),
            (Predicate::Or(arms), _) => {
                arms.iter().any(|a| a.subsumes(other)) || other.minus(self).is_false()
            }
            // Tag by tag over every tag either names, and over the tags neither names.
            (Predicate::Union { tags: ps, rest: pr }, Predicate::Union { tags: qs, rest: qr }) => {
                (*pr || !*qr)
                    && ps.keys().chain(qs.keys()).all(|tag| {
                        Predicate::at_tag(ps, *pr, tag).subsumes(&Predicate::at_tag(qs, *qr, tag))
                    })
            }
            (a, b) => match Componentwise::of(a, b) {
                // `other` is nonempty, having passed the first arm.
                Some(shape) => shape.pairs().all(|(p, q)| p.subsumes(q)),
                None => other.minus(self).is_false(),
            },
        }
    }

    /// Exactly `v`, and nothing else. A record is the componentwise predicate of its fields'
    /// points, and `Unit`, the one value of its type, is everything, as
    /// [`from_column_value`](Self::from_column_value) spells a column of it.
    pub(crate) fn point(v: Value) -> Predicate {
        match v {
            Value::Unit => Predicate::True,
            // One tag, with nothing under the others.
            Value::Union { tag, inner } => Predicate::tagged(
                TagMap::from_arms(vec![(tag, Predicate::point(*inner))]),
                false,
            ),
            Value::Record(fields) => Predicate::Record(
                fields
                    .into_iter()
                    .map(|(name, field)| (name, Predicate::point(field)))
                    .collect(),
            ),
            scalar => Predicate::intervals(IntervalSet::new(vec![Interval::closed(
                scalar.clone(),
                scalar,
            )])),
        }
    }

    /// Exactly the node at `path`, and nothing else — one qualified component per level.
    ///
    /// What a drive names when it says which enclosing row it is inside: the levels above
    /// pinned to the keys the path reaches, so a statement about that row's keys says
    /// nothing about the same keys under a sibling. The empty path is every node, there
    /// being no level to pin.
    pub(crate) fn exactly(path: &[Value]) -> Predicate {
        path.iter().fold(Predicate::True, |above, key| {
            Predicate::qualified(above, Predicate::point(key.clone()))
        })
    }

    /// This predicate, over the keys `depth` levels beneath the row at path `row`, restated
    /// over the paths of that row's group taken out on its own: restricted to paths under
    /// `row`, with `row`'s components removed. The inverse of [`beneath`](Self::beneath).
    ///
    /// A row's group is a collection in its own right, so an operator acting on one reads
    /// and writes its completeness over the group's own paths; a statement read over the
    /// whole tile's paths would be about other rows too.
    pub(crate) fn within(&self, row: &[Value], depth: usize) -> Predicate {
        match self {
            Predicate::Or(arms) => Predicate::union_all(
                arms.iter()
                    .map(|arm| arm.within(row, depth))
                    .filter(|arm| !arm.is_false())
                    .collect(),
            ),
            Predicate::Qualified { enclosing, here } => match depth {
                0 => match enclosing.contains_path(row) {
                    true => (**here).clone(),
                    false => Predicate::False,
                },
                _ => Predicate::qualified(enclosing.within(row, depth - 1), (**here).clone()),
            },
            unqualified => unqualified.clone(),
        }
    }

    /// This predicate, stated over the paths of the group of the row at path `row`, `depth`
    /// levels beneath it, restated over whole paths: qualified by `row`, so it says nothing
    /// of any other row's group. The inverse of [`within`](Self::within).
    pub(crate) fn beneath(&self, row: &[Value], depth: usize) -> Predicate {
        self.qualified_by(&Predicate::exactly(row), depth)
    }

    /// This predicate, stated over the paths of a column of groups `depth` levels beneath its
    /// rows, restated over whole paths: qualified by `rows`, a predicate over the paths
    /// that reach those rows. A statement a column makes of every group can only be about
    /// the rows it is attached to, so it says nothing of any other row.
    /// [`beneath`](Self::beneath) is the case of one row.
    pub(crate) fn qualified_by(&self, rows: &Predicate, depth: usize) -> Predicate {
        match self {
            Predicate::False => Predicate::False,
            Predicate::Or(arms) => arms
                .iter()
                .map(|arm| arm.qualified_by(rows, depth))
                .fold(Predicate::False, |all, one| all.union(&one)),
            Predicate::Qualified { enclosing, here } => {
                assert!(
                    depth > 0,
                    "a group's own level names no enclosing path within the group: {self:?}"
                );
                Predicate::qualified(enclosing.qualified_by(rows, depth - 1), (**here).clone())
            }
            unqualified => {
                let enclosing = match depth {
                    0 => rows.clone(),
                    _ => Predicate::True.qualified_by(rows, depth - 1),
                };
                Predicate::qualified(enclosing, unqualified.clone())
            }
        }
    }

    /// This predicate, over the paths reaching level `level`, with component `at`
    /// (`at ≤ level`) restated by `restate`, which rewrites that level's keys one to one.
    ///
    /// What an operator owes the values beneath a level whose keys it respells: a statement
    /// naming a path through the old spelling of a key now names it through the new one.
    /// `restate` must keep `True` and `False` as they are, since an unqualified statement
    /// says nothing of the component and reads the same either way.
    pub(crate) fn with_component_restated(
        &self,
        level: usize,
        at: usize,
        restate: &dyn Fn(&Predicate) -> Predicate,
    ) -> Predicate {
        match self {
            Predicate::Or(arms) => arms
                .iter()
                .map(|arm| arm.with_component_restated(level, at, restate))
                .fold(Predicate::False, |all, one| all.union(&one)),
            _ if at == level => {
                let (enclosing, here) = self.split_qualification();
                Predicate::qualified(enclosing.clone(), restate(here))
            }
            Predicate::Qualified { enclosing, here } => Predicate::qualified(
                enclosing.with_component_restated(level - 1, at, restate),
                (**here).clone(),
            ),
            unqualified => unqualified.clone(),
        }
    }

    /// This predicate, over the paths reaching level `level`, restated after a level is
    /// inserted before component `at` (`at ≤ level`): every path gains a component there,
    /// and the statement admits anything in it.
    ///
    /// What an operator owes the values it moves beneath a new level: a statement that
    /// named a path by its first `at` components still has to, and an unqualified one — read
    /// against a path's last component alone — reads the same either way.
    pub(crate) fn with_level_inserted(&self, level: usize, at: usize) -> Predicate {
        match self {
            Predicate::Or(arms) => arms
                .iter()
                .map(|arm| arm.with_level_inserted(level, at))
                .fold(Predicate::False, |all, one| all.union(&one)),
            Predicate::Qualified { enclosing, here } => {
                let enclosing = match at == level {
                    true => Predicate::qualified((**enclosing).clone(), Predicate::True),
                    false => enclosing.with_level_inserted(level - 1, at),
                };
                Predicate::qualified(enclosing, (**here).clone())
            }
            unqualified => unqualified.clone(),
        }
    }

    /// The inverse of [`with_level_inserted`](Self::with_level_inserted): this predicate, over
    /// the paths reaching level `level`, with component `at` (`at < level`) removed, where every
    /// arm admits anything there. `None` where an arm names particular values at `at`.
    pub(crate) fn without_open_level(&self, level: usize, at: usize) -> Option<Predicate> {
        match self {
            Predicate::Or(arms) => arms.iter().try_fold(Predicate::False, |all, arm| {
                Some(all.union(&arm.without_open_level(level, at)?))
            }),
            Predicate::Qualified { enclosing, here } => {
                let enclosing = match level - 1 == at {
                    true => match &**enclosing {
                        Predicate::Qualified {
                            enclosing: above,
                            here: open,
                        } if open.is_true() => (**above).clone(),
                        _ => return None,
                    },
                    false => enclosing.without_open_level(level - 1, at)?,
                };
                Some(Predicate::qualified(enclosing, (**here).clone()))
            }
            unqualified => Some(unqualified.clone()),
        }
    }

    /// This predicate, over the paths reaching level `level`, restated after components
    /// `at` and `at + 1` (`at < level`) merge into one pair record `{fields.0: …, fields.1: …}`.
    ///
    /// What an operator owes the values beneath two levels it merges into one keyed by
    /// pairs: a statement naming the outer and inner keys separately now names the pair.
    pub(crate) fn with_levels_paired(
        &self,
        level: usize,
        at: usize,
        fields: (&str, &str),
    ) -> Predicate {
        match self {
            Predicate::Or(arms) => arms
                .iter()
                .map(|arm| arm.with_levels_paired(level, at, fields))
                .fold(Predicate::False, |all, one| all.union(&one)),
            _ if at + 1 == level => {
                // The last two components merge: this level's keys pair with the level
                // above's, which is the enclosing statement's last component.
                let (enclosing, here) = self.split_qualification();
                let (above, outer) = enclosing.split_qualification();
                Predicate::qualified(
                    above.clone(),
                    Predicate::record(HashMap::from([
                        (SmolStr::from(fields.0), outer.clone()),
                        (SmolStr::from(fields.1), here.clone()),
                    ])),
                )
            }
            Predicate::Qualified { enclosing, here } => Predicate::qualified(
                enclosing.with_levels_paired(level - 1, at, fields),
                (**here).clone(),
            ),
            unqualified => unqualified.clone(),
        }
    }

    /// This predicate, over the paths reaching level `level`, restated after component `at`
    /// (`at ≤ level`), a pair record `{fields.0: …, fields.1: …}`, splits into two components.
    /// The inverse of [`with_levels_paired`](Self::with_levels_paired).
    ///
    /// What an operator owes a region named over the pairs when it hands the region back to
    /// the two levels the pairs were formed from: a release of paired keys, or of what stands
    /// beneath them.
    pub(crate) fn with_levels_unpaired(
        &self,
        level: usize,
        at: usize,
        fields: (&str, &str),
    ) -> Predicate {
        match self {
            Predicate::Or(arms) => arms
                .iter()
                .map(|arm| arm.with_levels_unpaired(level, at, fields))
                .fold(Predicate::False, |all, one| all.union(&one)),
            _ if at == level => {
                // The last component is the pair: its outer half extends the enclosing path, and
                // its inner half is the component that now comes last. A union of componentwise
                // predicates over pairs — a prefix over the pairs is a staircase of them — splits
                // one componentwise predicate at a time, since unpairing is one-to-one.
                let (enclosing, here) = self.split_qualification();
                let halves =
                    HashMap::from([(SmolStr::from(fields.0), ()), (SmolStr::from(fields.1), ())]);
                let arms = match here {
                    Predicate::Or(arms) => arms.clone(),
                    one => vec![one.clone()],
                };
                arms.iter()
                    .map(|pair| {
                        let mut split = pair.split_record(&halves);
                        Predicate::qualified(
                            Predicate::qualified(
                                enclosing.clone(),
                                split.remove(fields.0).unwrap(),
                            ),
                            split.remove(fields.1).unwrap(),
                        )
                    })
                    .fold(Predicate::False, |all, one| all.union(&one))
            }
            Predicate::Qualified { enclosing, here } => Predicate::qualified(
                enclosing.with_levels_unpaired(level - 1, at, fields),
                (**here).clone(),
            ),
            unqualified => unqualified.clone(),
        }
    }

    /// The exact bounds of a single closed UInt interval, including a single key.
    pub(crate) fn as_uint_range(&self) -> Option<std::ops::RangeInclusive<u64>> {
        let Self::Intervals(set) = self else {
            return None;
        };
        let [run] = set.intervals().as_slice() else {
            return None;
        };
        let (left, right) = (run.left()?, run.right()?);
        match (left.value(), right.value()) {
            (Value::UInt(first), Value::UInt(last)) if left.is_closed() && right.is_closed() => {
                Some(*first..=*last)
            }
            _ => None,
        }
    }

    /// The `v` this is [`at_or_below`](Self::at_or_below), where it is one — the watermark
    /// a prefix release or a store's frontier names.
    pub fn as_at_or_below(&self) -> Option<Value> {
        let Predicate::Intervals(iset) = self else {
            return None;
        };
        let [only] = iset.intervals().as_slice() else {
            return None;
        };
        let top = only.rval()?.clone();
        (Predicate::at_or_below(top.clone()) == *self).then_some(top)
    }

    /// This predicate, over the keys of level `above.len()`, without the regions the
    /// levels `above` already name whole, or `None` where it keeps all of them. `above[d]` is
    /// a predicate over the paths reaching level `d`, outermost first.
    ///
    /// A level names a key whole when it says the key is complete, or releases it, at every
    /// depth beneath, so a path running through that key says nothing the level has not.
    /// Each arm loses those paths from the enclosing paths it is qualified by, which is
    /// exact ([`minus`](Self::minus)) however the arm's paths are spelled, and an arm left
    /// qualified by none is dropped. An unqualified arm stands under every enclosing path,
    /// so it goes only where every path is covered: removing some would qualify an arm that
    /// said nothing about paths, a longer spelling of the same statement.
    pub(crate) fn without_covered(&self, above: &[Predicate]) -> Option<Predicate> {
        let covered = Predicate::covered_from(above);
        if covered.is_false() {
            return None;
        }
        let arms: Vec<&Predicate> = match self {
            Predicate::Or(arms) => arms.iter().collect(),
            one => vec![one],
        };
        let kept: Vec<Predicate> = arms
            .iter()
            .map(|arm| match arm {
                Predicate::Qualified { enclosing, here } => {
                    Predicate::qualified(enclosing.minus(&covered), (**here).clone())
                }
                _ if covered.subsumes(&Predicate::True) => Predicate::False,
                unqualified => (*unqualified).clone(),
            })
            .filter(|arm| !arm.is_false())
            .collect();
        let kept = match kept.is_empty() {
            true => Predicate::False,
            false => Predicate::flatten_or(kept),
        };
        (kept != *self).then_some(kept)
    }

    /// The paths reaching the keys of level `above.len()` that `above` names whole, where
    /// `above[d]` is a predicate over the paths reaching level `d`, outermost first: `above[d]`
    /// read `above.len() - 1 - d` levels further in ([`descend`](Self::descend)).
    pub(crate) fn covered_from(above: &[Predicate]) -> Predicate {
        let depth = above.len();
        above
            .iter()
            .enumerate()
            .map(|(level, whole)| whole.descend(depth - 1 - level))
            .fold(Predicate::False, |all, region| all.union(&region))
    }

    /// The predicate admitting exactly `set`, in canonical form.
    ///
    /// Every operation that yields an interval set answers through here, so one region has
    /// one spelling. The set is clamped to its type's range ([`type_range`]): the crate
    /// does not know that a `UInt` stops at 0, and `(-∞, 3]` and `[0, 3]` spell one set of
    /// positions. Each bound is normalized, which the crate does for a finite interval and
    /// not for a half-bounded one, so a complement's `(4, ∞)` reads as `[5, ∞)`. Then the
    /// empty set is [`Predicate::False`], a set covering its type is [`Predicate::True`],
    /// and intervals that meet, at a shared value or at adjacent discrete values, are merged.
    ///
    /// `set` holds no inverted interval, such as the `[5, 4]` that `Interval::open(4, 5)` is over
    /// `UInt`. One stops `IntervalSet::new` merging the intervals around it, and the clamp drops
    /// it but not what it left unmerged: `[4, 7], [5, 4], [6, 6]` comes out `[4, 7], [6, 6]`. That
    /// set is not the canonical spelling of `[4, 7]`, and its right ends do not ascend, which
    /// `canonical_runs` debug-asserts.
    pub(crate) fn intervals(set: IntervalSet<Value>) -> Predicate {
        let range = sample(&set).and_then(type_range);
        let set = match &range {
            Some(range) => set.intersection(range),
            None => set,
        };
        let set = canonical_runs(set);
        if set.is_empty() {
            return Predicate::False;
        }
        if is_whole(&set, range.as_ref()) {
            return Predicate::True;
        }
        Predicate::Intervals(set)
    }

    /// The rows this predicate, a statement of the level beneath them, calls complete in full:
    /// every row where it is `True`, and the enclosing rows of each arm that the arms covering
    /// those rows together state complete. A row stated in parts, such as its positions in one arm
    /// and the keys past its last position in another, is whole where one arm's enclosing rows lie
    /// within every other's; parts under overlapping row sets that neither contains are not
    /// united. A whole child domain closes its enclosing row, so a reader uniting statements made
    /// at the level beneath reads them there.
    pub(crate) fn rows_whole_beneath(&self) -> Predicate {
        let arms: Vec<&Predicate> = match self {
            Predicate::Or(arms) => arms.iter().collect(),
            one => vec![one],
        };
        // Unqualified child keys count toward the completion of every row.
        let shared_keys = self.unqualified_arms();
        if shared_keys.is_true() {
            return Predicate::True;
        }
        let qualified: Vec<(&Predicate, &Predicate)> = arms
            .iter()
            .filter_map(|arm| match arm {
                Predicate::Qualified { enclosing, here } => Some((&**enclosing, &**here)),
                _ => None,
            })
            .collect();
        Predicate::union_all(
            qualified
                .iter()
                .filter(|(row, here)| {
                    let mut keys = here.union(&shared_keys);
                    for (covering, more) in &qualified {
                        if keys.is_true() {
                            break;
                        }
                        if !std::ptr::eq(*covering, *row) && covering.subsumes(row) {
                            keys = keys.union(more);
                        }
                    }
                    keys.is_true()
                })
                .map(|(row, _)| (*row).clone())
                .collect(),
        )
    }

    /// Whether this predicate admits every position of `positions`, a set of `UInt` positions
    /// whose every run is bounded: the region states every key of a domain whose extent is
    /// `positions` (`Extent::UIntRange`), though it is not `True`.
    pub fn covers_positions(&self, positions: &IntervalSet<u64>) -> bool {
        positions.intervals().iter().all(|run| {
            let (Some(first), Some(last)) = (run.left(), run.right()) else {
                return false;
            };
            let first = *first.value() + u64::from(!first.is_closed());
            let Some(last) = last.value().checked_sub(u64::from(!last.is_closed())) else {
                return true;
            };
            if first > last {
                return true;
            }
            let through = Predicate::at_or_below(Value::UInt(last));
            let run = match first.checked_sub(1) {
                Some(before) => through.minus(&Predicate::at_or_below(Value::UInt(before))),
                None => through,
            };
            self.subsumes(&run)
        })
    }

    /// Everything ordered at or below `v`: the watermark a prefix release names.
    ///
    /// A record key is ordered lexicographically over its fields in name order, as [`Value`]'s
    /// comparison orders it, and a prefix of that order is a staircase of componentwise predicates
    /// ([`Componentwise`]), one per field: `≤ (𝑎, 𝑏)` is `{_0 < 𝑎} ∪ {_0 = 𝑎, _1 ≤ 𝑏}`. That is the
    /// construction [`domain_prefix`](super::domain_prefix) takes across levels, taken across
    /// fields.
    pub fn at_or_below(v: Value) -> Predicate {
        Predicate::up_to(v, true, None, None)
    }

    /// [`at_or_below`](Self::at_or_below) over the domain `extent`, which names the tags a
    /// union key's prefix takes whole.
    ///
    /// A union key `𝑡(𝑣)` is ordered by its tag, then within the tag, so its prefix is every
    /// tag before `𝑡` whole, `𝑣`'s own prefix under `𝑡`, and no tag after: `≤ 1(𝑣)` over a
    /// three-tag union is `tagged({0: True, 1: ≤ 𝑣})` with no `rest`. Every tag is named,
    /// since one `rest` covers every unnamed tag alike and cannot tell those before `𝑡` from
    /// those after it. A record key's fields recurse with their own domains.
    pub fn at_or_below_in(v: Value, extent: &Extent) -> Predicate {
        Predicate::up_to(v, true, Some(extent), None)
    }

    /// [`below`](Self::below) over the domain `extent`.
    pub(crate) fn below_in(v: Value, extent: &Extent) -> Predicate {
        Predicate::up_to(v, false, Some(extent), None)
    }

    /// Everything ordered strictly below `v`.
    ///
    /// What the keys before a path prefix's head are: the head's own key is only partly
    /// covered, so it is excluded rather than taken whole. A record is a staircase, as in
    /// [`at_or_below`](Self::at_or_below).
    pub(crate) fn below(v: Value) -> Predicate {
        Predicate::up_to(v, false, None, None)
    }

    /// `order` is the order `v`'s fields compare in, where a declaration states one: a nominal
    /// value's payload's ([`crate::ccl::nominal::payload_order`]). Without one, a record's
    /// fields step in [`crate::interpreter::fields_in_order`].
    fn up_to(
        v: Value,
        inclusive: bool,
        extent: Option<&Extent>,
        order: Option<&crate::interpreter::ValueOrder>,
    ) -> Predicate {
        // A prefix of a union domain is the tags ordered before the bound's whole, part of its
        // own, and none after. One `rest` for every unnamed tag cannot spell that, so the
        // domain's tags have to be named, which takes the domain.
        if let Value::Union { tag, inner } = v {
            let Some(Extent::Union(arms)) = extent else {
                panic!(
                    "a union key has no prefix spelling without its domain's tags: \
                     `{tag}({inner}) over {extent:?}"
                )
            };
            let tags = arms
                .iter()
                .filter_map(|(t, e)| match t.cmp(&tag) {
                    Ordering::Less => Some((t.clone(), Predicate::True)),
                    Ordering::Equal => {
                        let payload = match &tag {
                            FieldKey::Name(label) => label
                                .decl()
                                .and_then(|d| crate::ccl::nominal::payload_order(d, label.name())),
                            FieldKey::Index(_) => None,
                        };
                        Some((
                            t.clone(),
                            Predicate::up_to(
                                (*inner).clone(),
                                inclusive,
                                Some(e),
                                payload.as_deref(),
                            ),
                        ))
                    }
                    Ordering::Greater => None,
                })
                .collect();
            return Predicate::tagged(TagMap::from_arms(tags), false);
        }
        // `Unit` is the one value of its type: `≤ ()` is everything and `< ()` nothing.
        if v == Value::Unit {
            return match inclusive {
                true => Predicate::True,
                false => Predicate::False,
            };
        }
        let Value::Record(fields) = v else {
            let bound = match inclusive {
                true => Interval::unbound_closed(v),
                false => Interval::unbound_open(v),
            };
            return Predicate::intervals(IntervalSet::new(vec![bound]));
        };
        let (names, orders): (Vec<&SmolStr>, Vec<Option<&crate::interpreter::ValueOrder>>) =
            match order {
                Some(crate::interpreter::ValueOrder::Fields(ordered)) => {
                    ordered.iter().map(|(name, o)| (name, Some(o))).unzip()
                }
                _ => {
                    let names = crate::interpreter::fields_in_order(fields.keys());
                    let orders = vec![None; names.len()];
                    (names, orders)
                }
            };
        // Step `i` agrees with `v` on the fields before `i`, lies below it on field `i`,
        // and admits anything after. The last step's field takes `v`'s own value too where
        // the bound is inclusive, which is what puts `v` itself in the region.
        let steps: Vec<Predicate> = (0..names.len())
            .map(|i| {
                let last = i + 1 == names.len();
                Predicate::Record(
                    names
                        .iter()
                        .enumerate()
                        .map(|(j, name)| {
                            let field = fields[*name].clone();
                            let p = match j.cmp(&i) {
                                Ordering::Less => Predicate::point(field),
                                Ordering::Equal => Predicate::up_to(
                                    field,
                                    inclusive && last,
                                    match extent {
                                        Some(Extent::Record(fs)) => fs.get(*name),
                                        _ => None,
                                    },
                                    orders[j],
                                ),
                                Ordering::Greater => Predicate::True,
                            };
                            ((*name).clone(), p)
                        })
                        .collect(),
                )
            })
            .filter(|step| !step.is_false())
            .collect();
        match steps.is_empty() {
            // A record with no fields has one value, so `≤` admits it and `<` does not.
            true if names.is_empty() && inclusive => Predicate::True,
            true => Predicate::False,
            false => Predicate::flatten_or(steps),
        }
    }

    /// Converts a batch of concrete domain values into the predicate admitting exactly those values.
    ///
    /// Each scalar value becomes a point interval; records are split field-by-field. An integer
    /// column is sorted and merged as integers, since a column of keys can hold millions.
    pub fn from_column_value(cv: &Tile) -> Predicate {
        match cv {
            // Unit is a single-value type; any Unit value satisfies the predicate.
            Tile::Scalar(ColumnValue::Units(len)) => {
                if *len > 0 {
                    Predicate::True
                } else {
                    Predicate::False
                }
            }
            Tile::Scalar(ColumnValue::Ints(v)) => Predicate::intervals(single_interval_set(v)),
            Tile::Scalar(ColumnValue::UInts(v)) => Predicate::intervals(single_interval_set(v)),
            Tile::Scalar(ColumnValue::Bools(v)) => {
                let mut vec = Vec::new();
                if v.iter().any(|&b| b) {
                    vec.push(true)
                }
                if v.iter().any(|&b| !b) {
                    vec.push(false)
                }
                vec_to_predicate(&vec)
            }
            Tile::Scalar(ColumnValue::Strings(v)) => vec_to_predicate(v),
            Tile::Scalar(ColumnValue::Variants(v)) => vec_to_predicate(v),
            Tile::Record { fields, .. } => {
                let len = fields.values().next().map_or(0, |cv| cv.len());
                if len == 0 {
                    return Predicate::False;
                }
                // Each group fixes every field except the last. Only that last field
                // can be unioned independently without introducing absent combinations.
                let names = crate::interpreter::fields_in_order(fields.keys());
                let (last_name, prefix) = names.split_last().expect("nonempty record column");
                let prefix: Vec<_> = prefix.iter().map(|&name| (name, &fields[name])).collect();
                let last = &fields[*last_name];
                let group = |first: usize, suffix: &Tile| {
                    let mut arm: HashMap<_, _> = prefix
                        .iter()
                        .map(|&(name, column)| {
                            let value = column.slice(first..first + 1);
                            (name.clone(), Predicate::from_column_value(&value))
                        })
                        .collect();
                    arm.insert((*last_name).clone(), Predicate::from_column_value(suffix));
                    Predicate::Record(arm)
                };
                let mut groups = HashMap::<Vec<Value>, Vec<usize>>::new();
                if !prefix.is_empty() {
                    for row in 0..len {
                        let key = prefix
                            .iter()
                            .map(|(_, column)| column.index_at(row))
                            .collect();
                        groups.entry(key).or_default().push(row);
                    }
                }
                // With a single prefix (including the empty prefix), the entire suffix
                // column belongs to the first row's group.
                if groups.len() <= 1 {
                    return group(0, last);
                }
                let mut groups: Vec<_> = groups.into_values().collect();
                groups.sort_unstable_by_key(|rows| rows[0]);
                let arms = groups
                    .into_iter()
                    .map(|rows| {
                        group(
                            rows[0],
                            &last.select_indices(rows.iter().copied(), rows.len()),
                        )
                    })
                    .collect();
                Predicate::normalize_batch(arms, true)
            }
            // Union domains: build one predicate per variant, tracking tags separately.
            Tile::Union(arms) => {
                if arms.values().all(UnionArm::is_empty) {
                    return Predicate::False;
                }
                // A column names only the tags it holds; the rest admit nothing.
                Predicate::tagged(
                    arms.map(|_, arm| Predicate::from_column_value(arm.values())),
                    false,
                )
            }
            _ => panic!("a key must be a materialized value"),
        }
    }

    /// Check whether this predicate is structurally valid for the given [`Extent`].
    ///
    /// A predicate is applicable when it makes sense to use it as a filter over values drawn from
    /// that extent:
    ///
    /// - [`Predicate::True`] and [`Predicate::False`] are applicable to any extent.
    /// - [`Predicate::Intervals`] is applicable to a **scalar** ordered extent ([`Extent::Base`],
    ///   [`Extent::UIntRange`]) whose element type matches the predicate's value type.
    /// - [`Predicate::Record`] is applicable to [`Extent::Record`] when the key sets match and each
    ///   field predicate is applicable to its field extent.
    /// - [`Predicate::Or`] is applicable when every arm is applicable to the extent.
    ///
    /// A record extent therefore takes only per-field componentwise predicates. A prefix of its
    /// lexicographic order is one of those too, a staircase ([`at_or_below`](Self::at_or_below)),
    /// so an interval over record values is refused here rather than left to meet a componentwise
    /// predicate it has no rule against.
    ///
    /// One extent, so a predicate naming an enclosing path is **not** applicable: the domain it
    /// claims has levels this one does not. [`is_applicable_over`](Self::is_applicable_over) is the
    /// form that carries them.
    pub fn is_applicable_to(&self, extent: &Extent) -> bool {
        self.is_applicable_over(std::slice::from_ref(extent))
    }

    /// [`is_applicable_to`](Self::is_applicable_to) over the levels a path runs through,
    /// outermost first.
    ///
    /// The mirror of [`contains_path`](Self::contains_path): a predicate that names an
    /// enclosing path is checked against that path's extents, so a component read
    /// against the wrong level is refused here rather than at the value that trips over
    /// it. Every other arm describes the innermost level alone.
    pub fn is_applicable_over(&self, extents: &[Extent]) -> bool {
        match self {
            Predicate::Qualified { enclosing, here } => {
                let Some((own, above)) = extents.split_last() else {
                    return false;
                };
                !above.is_empty()
                    && enclosing.is_applicable_over(above)
                    && here.is_applicable_over(std::slice::from_ref(own))
            }
            // An arm may name an enclosing path, so the levels go down whole.
            Predicate::Or(arms) => arms.iter().all(|p| p.is_applicable_over(extents)),
            innermost => extents
                .last()
                .is_some_and(|extent| innermost.applies_to_level(extent)),
        }
    }

    fn applies_to_level(&self, extent: &Extent) -> bool {
        // Resolve transparent extent wrappers before matching.
        let extent = match extent {
            Extent::DataSourceDomain(src) => src
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .element_extent(),
            Extent::Restricted { base, .. } => *base.clone(),
            other => other.clone(),
        };
        match self {
            Predicate::True | Predicate::False => true,
            Predicate::Intervals(s) => {
                // An empty interval set is semantically False — applicable everywhere.
                let Some(sample) = s
                    .intervals()
                    .first()
                    .and_then(|iv| iv.lval().or_else(|| iv.rval()))
                else {
                    return true;
                };
                value_is_of_extent(sample, &extent)
            }
            Predicate::Record(pred_fields) => match &extent {
                Extent::Record(ext_fields) => {
                    pred_fields.len() == ext_fields.len()
                        && pred_fields
                            .iter()
                            .all(|(k, p)| ext_fields.get(k).is_some_and(|e| p.is_applicable_to(e)))
                }
                _ => false,
            },
            // Handled by `is_applicable_over`, which carries the levels these two need.
            Predicate::Qualified { .. } | Predicate::Or(_) => {
                unreachable!("a path-shaped predicate is checked over its levels")
            }
            // Union: each per-variant predicate must be applicable to its variant extent.
            Predicate::Union { tags, .. } => match &extent {
                // Width subtyping: the predicate may name fewer tags than the extent
                // declares, and `rest` covers the others, but every tag it does name must
                // match that tag's extent.
                Extent::Union(ext_arms) => tags
                    .iter()
                    .all(|(k, p)| ext_arms.get(k).is_some_and(|e| p.is_applicable_to(e))),
                _ => false,
            },
        }
    }
}

/// The whole of `sample`'s type as an interval, where the type has a least or greatest
/// value; `None` for a type unbounded on both sides.
///
/// `Value`'s discrete [`Domain`] knows each value's neighbours but not where a type ends,
/// so the crate reads `(-∞, 0)` over `UInt` as nonempty. Clamping every set to this range
/// is what makes emptiness, universality, and containment exact.
fn type_range(sample: &Value) -> Option<Interval<Value>> {
    match sample {
        Value::UInt(_) => Some(Interval::closed_unbound(Value::UInt(0))),
        Value::Int(_) => Some(Interval::closed(Value::Int(i64::MIN), Value::Int(i64::MAX))),
        Value::Bool(_) => Some(Interval::closed(Value::Bool(false), Value::Bool(true))),
        Value::String(_) => Some(Interval::closed_unbound(Value::String("".into()))),
        _ => None,
    }
}

/// A value `set` names, from which its type is read.
fn sample(set: &IntervalSet<Value>) -> Option<&Value> {
    set.intervals()
        .iter()
        .find_map(|iv| iv.lval().or_else(|| iv.rval()))
}

/// Whether canonical `set` holds every value of its type, whose range is `range`: the
/// range itself once clamped and normalized, or the unbounded interval for a type with no
/// least or greatest value.
fn is_whole(set: &IntervalSet<Value>, range: Option<&Interval<Value>>) -> bool {
    match (set.intervals().as_slice(), range) {
        ([only], Some(range)) => only == range,
        ([only], None) => only.left().is_none() && only.right().is_none(),
        _ => false,
    }
}

/// Returns `true` if `v`'s runtime type is consistent with `extent`'s element type.
///
/// Used by [`Predicate::is_applicable_to`] to verify that an [`Predicate::Intervals`] is
/// paired with a scalar extent whose values it can be compared against. `Unit` is excluded
/// because predicates over a single-valued type are always `True`/`False` — no interval
/// set is ever created for a Unit column.
fn value_is_of_extent(v: &Value, extent: &Extent) -> bool {
    matches!(
        (v, extent),
        (Value::Int(_), Extent::Base(BaseType::Int))
            | (Value::UInt(_), Extent::Base(BaseType::UInt))
            | (Value::UInt(_), Extent::UIntRange(_))
            | (Value::Bool(_), Extent::Base(BaseType::Bool))
            | (Value::String(_), Extent::Base(BaseType::String))
    )
}

/// Converts a slice of values into a `Predicate::Intervals` with adjacent discrete values merged
/// into contiguous ranges.
///
/// `IntervalSet::new` has a fast-path that skips `merge_sorted` when intervals are already sorted
/// and non-overlapping — which point intervals always are. By sorting the values ourselves and
/// explicitly extending runs of adjacent discrete values, we produce a minimal interval set.
fn vec_to_predicate<T: Clone>(data: &[T]) -> Predicate
where
    Value: From<T>,
{
    if data.is_empty() {
        return Predicate::False;
    }

    // Sort and deduplicate so we can do a single linear scan for adjacent runs.
    let mut vals: Vec<Value> = data.iter().map(|x| Value::from(x.clone())).collect();
    vals.sort_by(|a, b| {
        a.partial_cmp(b)
            .expect("values in a Tile column must be mutually comparable")
    });
    vals.dedup();

    // Walk the sorted values, extending the current interval whenever the next value
    // is the immediate successor of the current end.
    let mut intervals: Vec<Interval<Value>> = Vec::new();
    let mut start = vals[0].clone();
    let mut end = vals[0].clone();
    for v in &vals[1..] {
        if end.try_adjacent(Side::Right).as_ref() == Some(v) {
            end = v.clone();
        } else {
            intervals.push(Interval::closed(start, end));
            start = v.clone();
            end = v.clone();
        }
    }
    intervals.push(Interval::closed(start, end));

    // Intervals are already sorted and merged, so skip the invariant check.
    Predicate::intervals(IntervalSet::new_unchecked(intervals))
}

/// `set` with each bound normalized and the intervals that meet with no gap between them
/// merged: at a shared value, or at adjacent discrete values.
///
/// Normalizing closes a bound where the domain names the neighbouring value
/// ([`Bound::normalized`](intervalsets::Bound::normalized)). The crate does it for a finite
/// interval when the interval is built and not for a half-bounded one, so only the half-bounded
/// intervals change here. Moving an open bound inward by one value cannot make an interval empty.
/// A set that is not sorted and disjoint, which `IntervalSet::new` accepts for half-bounded
/// intervals (it keeps two equal ones), is rebuilt by `IntervalSet::new` after the first pass.
///
/// `intervalsets` merges intervals that overlap, and over a discrete domain those that are
/// adjacent, but only when its input is unsorted or overlapping: [`IntervalSet::new`] skips
/// `merge_sorted` for sorted, disjoint input, so `[3, 4]` and `[5, 5]` stay two intervals. It
/// also leaves `(-∞, 𝑥)` beside `[𝑥, 𝑦]` as two — neither holds a value the other does, and
/// `𝑥` has no predecessor to make them adjacent. Together they are `(-∞, 𝑦]`. Where the shared
/// value is open on both sides it belongs to neither, which is a real gap and stays.
fn canonical_runs(set: IntervalSet<Value>) -> IntervalSet<Value> {
    let (mut merged, ordered) = normalize_and_join(set);
    if !ordered {
        // The crate's `intersection` with the type's range turns two equal half-bounded
        // intervals into two equal finite ones. `IntervalSet::new` sorts and merges them.
        let ordered;
        (merged, ordered) = normalize_and_join(IntervalSet::new(merged));
        debug_assert!(
            ordered,
            "canonical_runs: intervals of a set built by `IntervalSet::new` are sorted and disjoint: {merged:?}"
        );
    }
    debug_assert!(
        right_ends_ascend(&merged),
        "canonical_runs: the right ends ascend, which `holds` searches by: {merged:?}"
    );
    IntervalSet::new_unchecked(merged)
}

/// The intervals of `set` normalized and joined where they meet, and whether the result is sorted
/// and disjoint.
///
/// One comparison per interval checks the order, which is cheap beside the clones it replaces.
fn normalize_and_join(set: IntervalSet<Value>) -> (Vec<Interval<Value>>, bool) {
    let mut ordered = true;
    let mut merged: Vec<Interval<Value>> = Vec::with_capacity(set.intervals().len());
    for next in set {
        let next = match (next.left(), next.right()) {
            (Some(left), None) => {
                Interval::new_half_bounded(Side::Left, left.clone().normalized(Side::Left))
            }
            (None, Some(right)) => {
                Interval::new_half_bounded(Side::Right, right.clone().normalized(Side::Right))
            }
            (Some(left), Some(right)) => {
                debug_assert!(
                    *left == left.clone().normalized(Side::Left)
                        && *right == right.clone().normalized(Side::Right),
                    "canonical_runs: a finite interval is normalized when `intervalsets` builds it: {next:?}"
                );
                next
            }
            (None, None) => next,
        };
        match merged.last().and_then(|prev| joined(prev, &next)) {
            Some(one) => *merged.last_mut().expect("joined with the last interval") = one,
            None => {
                if let Some(prev) = merged.last() {
                    ordered &= *prev < next;
                }
                merged.push(next);
            }
        }
    }
    (merged, ordered)
}

/// `a` and `b` as one interval where they meet at a single value or at adjacent discrete values
/// with no gap, else `None`.
fn joined(a: &Interval<Value>, b: &Interval<Value>) -> Option<Interval<Value>> {
    let (end, start) = (a.right()?, b.left()?);
    let meets = if end.value() == start.value() {
        !(end.is_open() && start.is_open())
    } else {
        !end.is_open()
            && !start.is_open()
            && end.value().try_adjacent(Side::Right).as_ref() == Some(start.value())
    };
    if !meets {
        return None;
    }
    Some(match (a.left(), b.right()) {
        (None, None) => Interval::unbounded(),
        (None, Some(right)) => Interval::new_half_bounded(Side::Right, right.clone()),
        (Some(left), None) => Interval::new_half_bounded(Side::Left, left.clone()),
        (Some(left), Some(right)) => Interval::new_finite(left.clone(), right.clone()),
    })
}

/// Sort a one-level `Tile::DataFunction` by its domain values for deterministic comparison.
///
/// Handles `Ints`, `UInts` and record domains paired with a scalar codomain of `Ints`,
/// `UInts`, `Strings` or `Bools`; all other tile forms are returned unchanged, a deeper
/// function among them — reordering its outermost level would have to carry every group with
/// it. This is needed wherever row order depends on [`HashMap`] iteration order (e.g. GroupBy,
/// MapSource) or on the order a breaker took its rows in.
pub fn sort_function_by_domain(tile: Tile) -> Tile {
    /// `column` with its rows in `order`, or `None` for a column this helper does not reorder.
    fn permuted(column: &Tile, order: &[usize]) -> Option<Tile> {
        fn pick<T: Clone>(values: &[T], order: &[usize]) -> Vec<T> {
            order.iter().map(|&row| values[row].clone()).collect()
        }
        Some(match column {
            Tile::Scalar(ColumnValue::Ints(values)) => {
                Tile::Scalar(ColumnValue::Ints(pick(values, order)))
            }
            Tile::Scalar(ColumnValue::UInts(values)) => {
                Tile::Scalar(ColumnValue::UInts(pick(values, order)))
            }
            Tile::Scalar(ColumnValue::Strings(values)) => {
                Tile::Scalar(ColumnValue::Strings(pick(values, order)))
            }
            Tile::Scalar(ColumnValue::Bools(values)) => {
                Tile::Scalar(ColumnValue::Bools(pick(values, order)))
            }
            _ => return None,
        })
    }

    /// Sort the rows by `domain_vals`, carrying the codomain `cod` along, then rebuild the tile.
    /// `None` where the codomain is a column [`permuted`] does not reorder.
    fn sort_and_rebuild<K: PartialOrd + Clone>(
        domain_vals: Vec<K>,
        cod: &Tile,
        domain_predicate: Predicate,
        mk_domain: impl Fn(Vec<K>) -> Tile,
    ) -> Option<Tile> {
        let mut order: Vec<usize> = (0..domain_vals.len()).collect();
        order.sort_by(|&a, &b| domain_vals[a].partial_cmp(&domain_vals[b]).unwrap());
        let codomain = permuted(cod, &order)?;
        let sorted_d = order.iter().map(|&row| domain_vals[row].clone()).collect();
        Some(Tile::data_function(
            mk_domain(sorted_d),
            Box::new(codomain),
            domain_predicate,
            BitSet::new(),
        ))
    }

    fn record_cv_to_extent(fields: &HashMap<SmolStr, Tile>) -> Extent {
        Extent::Record(transform_hashmap_values(fields, |cv| match cv {
            Tile::Scalar(ColumnValue::UInts(_)) => Extent::Base(BaseType::UInt),
            Tile::Record { fields: inner, .. } => record_cv_to_extent(inner),
            _ => todo!(),
        }))
    }

    match tile {
        Tile::DataFunction {
            row_starts,
            domain,
            codomain,
            domain_predicate,
            deleted,
            ..
        } if row_starts.len() == 1 && !codomain.is_data_function() => {
            let sorted = match (&*codomain, &*domain) {
                (cod @ Tile::Scalar(_), Tile::Scalar(ColumnValue::Ints(dom))) => {
                    sort_and_rebuild(dom.clone(), cod, domain_predicate.clone(), Tile::from_ints)
                }
                (cod @ Tile::Scalar(_), Tile::Scalar(ColumnValue::UInts(dom))) => {
                    sort_and_rebuild(dom.clone(), cod, domain_predicate.clone(), Tile::from_uints)
                }
                (cod @ Tile::Scalar(_), r @ Tile::Record { fields, .. }) => sort_and_rebuild(
                    r.clone().drain_to_value_iter().collect(),
                    cod,
                    domain_predicate.clone(),
                    |v| Tile::from_values(v, &record_cv_to_extent(fields)),
                ),
                _ => None,
            };
            if let Some(sorted) = sorted {
                return sorted;
            }
            match (*codomain, *domain) {
                // Union domain: canonicalize entries by `(tag, slot)` so two tiles
                // representing the same multiset of `(tag, payload) → cod` entries
                // compare equal regardless of the order the arms happened to be
                // drained in.
                //
                // The arm-keyed column already *stores* that pair — arms are in
                // canonical tag order and each arm's rows ascend by slot — so
                // concatenating the arms in order **is** the canonical sequence, and
                // the codomain just follows the same permutation.
                (Tile::Scalar(ColumnValue::Ints(cod_ints)), Tile::Union(arms)) => {
                    let mut sorted_cod: Vec<i64> = Vec::with_capacity(cod_ints.len());
                    let mut next_row = 0usize;
                    let canonical = arms.map(|_, arm| {
                        for &row in arm.rows() {
                            sorted_cod.push(cod_ints[row]);
                        }
                        let rows: Vec<usize> = (next_row..next_row + arm.len()).collect();
                        next_row += arm.len();
                        UnionArm::new(rows, arm.values().clone())
                    });
                    let domain = Tile::Union(canonical);
                    domain.debug_assert_union_invariants();
                    Tile::data_function(
                        domain,
                        Box::new(Tile::Scalar(ColumnValue::Ints(sorted_cod))),
                        domain_predicate,
                        BitSet::new(),
                    )
                }
                (other_codomain, domain) => {
                    Tile::data_function(domain, Box::new(other_codomain), domain_predicate, deleted)
                }
            }
        }
        other => other,
    }
}

#[cfg(test)]
mod tests {
    use crate::ccl::FieldKey;
    use intervalsets::ops::Contains;

    use super::*;
    use crate::interpreter::tuple_field;
    use crate::interpreter::{
        BaseType, ColumnValue, Extent, Value,
        tiling::tests::{bool_ext, int, range},
    };

    /// A row stated in parts across arms, its positions under rows `0..=1` and the keys past its
    /// last position under row 1 alone, is whole; row 0, whose keys past the last position no arm
    /// states, is not.
    #[test]
    fn a_row_stated_complete_in_parts_is_whole() {
        let uint = |n: u64| Value::UInt(n);
        let through_two = Predicate::at_or_below(uint(2));
        let past_two = Predicate::True.minus(&through_two);
        let rows = Predicate::at_or_below(uint(1));
        let stated = Predicate::Or(vec![
            Predicate::qualified(rows, through_two),
            Predicate::qualified(Predicate::point(uint(1)), past_two),
        ]);
        assert_eq!(stated.rows_whole_beneath(), Predicate::point(uint(1)));
        let short = Predicate::Or(vec![
            Predicate::qualified(
                Predicate::at_or_below(uint(1)),
                Predicate::at_or_below(uint(2)),
            ),
            Predicate::qualified(
                Predicate::point(uint(1)),
                Predicate::True.minus(&Predicate::at_or_below(uint(3))),
            ),
        ]);
        assert!(
            short.rows_whole_beneath().is_false(),
            "key 3 of row 1 is not stated"
        );
    }

    /// A region is a prefix exactly where it equals every position through its last: `{0, 2}`
    /// is not one, and neither is a point above an empty start.
    #[test]
    fn a_region_is_a_prefix_only_where_it_holds_every_position_through_its_last() {
        let extent = Extent::Base(crate::interpreter::BaseType::UInt);
        let uint = |n: u64| Value::UInt(n);
        let through = |pred: Predicate| match pred.as_prefix_in(Some(&extent)) {
            Some(Prefix::Through(last)) => Some(last.into_value()),
            _ => None,
        };
        assert!(matches!(
            Predicate::False.as_prefix_in(Some(&extent)),
            Some(Prefix::Nothing)
        ));
        assert!(matches!(
            Predicate::True.as_prefix_in(Some(&extent)),
            Some(Prefix::All)
        ));
        assert_eq!(through(Predicate::at_or_below(uint(4))), Some(uint(4)));
        let holes = Predicate::point(uint(0)).union(&Predicate::point(uint(2)));
        assert!(holes.as_prefix_in(Some(&extent)).is_none());
        assert!(
            Predicate::point(uint(2))
                .as_prefix_in(Some(&extent))
                .is_none()
        );
        assert_eq!(through(Predicate::point(uint(0))), Some(uint(0)));
    }

    // ── helpers ───────────────────────────────────────────────────────────────

    fn record_pred(fields: &[(&str, Predicate)]) -> Predicate {
        Predicate::Record(
            fields
                .iter()
                .map(|(k, v)| (SmolStr::from(*k), v.clone()))
                .collect(),
        )
    }

    // ── Predicate::as_bool ────────────────────────────────────────────────────

    #[test]
    fn predicate_as_bool_true() {
        assert_eq!(Predicate::True.as_bool(), Some(true));
    }

    #[test]
    fn predicate_as_bool_false() {
        assert_eq!(Predicate::False.as_bool(), Some(false));
    }

    #[test]
    fn predicate_as_bool_at_or_below_is_none() {
        assert_eq!(Predicate::at_or_below(Value::Int(5)).as_bool(), None);
    }

    #[test]
    fn predicate_as_bool_record_all_true() {
        let p = record_pred(&[("a", Predicate::True), ("b", Predicate::True)]);
        assert_eq!(p.as_bool(), Some(true));
    }

    #[test]
    fn predicate_as_bool_record_all_false() {
        let p = record_pred(&[("a", Predicate::False), ("b", Predicate::False)]);
        assert_eq!(p.as_bool(), Some(false));
    }

    #[test]
    fn predicate_as_bool_record_partial_field_is_none() {
        let p = record_pred(&[
            ("a", Predicate::True),
            ("b", Predicate::at_or_below(Value::UInt(3))),
        ]);
        assert_eq!(p.as_bool(), None);
    }

    /// A record's fields are an AND, so it admits nothing as soon as one of them does —
    /// whatever the others admit.
    #[test]
    fn predicate_as_bool_record_with_one_empty_field_is_false() {
        let p = record_pred(&[("a", Predicate::True), ("b", Predicate::False)]);
        assert_eq!(p.as_bool(), Some(false));
        assert!(p.is_false());
    }

    #[test]
    fn predicate_as_bool_nonempty_intervals_is_none() {
        // A non-trivial interval set has no boolean representation.
        let p = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![1, 2, 3])));
        assert_eq!(p.as_bool(), None);
    }

    #[test]
    fn predicate_as_bool_empty_interval_set_is_false() {
        // Directly constructing Intervals(∅): from_column_value on empty input
        // produces Predicate::False, but interval arithmetic can produce Intervals(∅).
        let empty: IntervalSet<Value> = IntervalSet::new(vec![]);
        assert_eq!(Predicate::Intervals(empty).as_bool(), Some(false));
    }

    // ── Predicate::is_true / is_false ─────────────────────────────────────────

    #[test]
    fn predicate_is_true_for_true_variant() {
        assert!(Predicate::True.is_true());
    }

    #[test]
    fn predicate_is_true_false_for_false_variant() {
        assert!(!Predicate::False.is_true());
    }

    #[test]
    fn predicate_is_true_false_for_none_case() {
        // A proper prefix is neither empty nor whole.
        assert!(!Predicate::at_or_below(Value::Int(5)).is_true());
    }

    #[test]
    fn predicate_is_false_for_false_variant() {
        assert!(Predicate::False.is_false());
    }

    #[test]
    fn predicate_is_false_false_for_true_variant() {
        assert!(!Predicate::True.is_false());
    }

    #[test]
    fn predicate_is_false_false_for_none_case() {
        // A proper prefix is neither empty nor whole.
        assert!(!Predicate::at_or_below(Value::Int(5)).is_false());
    }

    // ── Predicate::Qualified ──────────────────────────────────────────────────

    /// A key of a level, as a path of one component.
    fn at(key: u64) -> Vec<Value> {
        vec![Value::UInt(key)]
    }

    /// A node of the second level, as the path that reaches it.
    fn under(outer: u64, key: u64) -> Vec<Value> {
        vec![Value::UInt(outer), Value::UInt(key)]
    }

    fn u(v: u64) -> Value {
        Value::UInt(v)
    }

    /// Exactly `{k}`.
    fn only(k: u64) -> Predicate {
        Predicate::point(u(k))
    }

    /// The nodes of a 2×2 grid's second level that a statement per level calls complete.
    ///
    /// A level naming a node makes every node beneath it complete, so a depth-1 node is
    /// answered by either level — which is what lets a statement about the running
    /// enclosing row describe that row alone.
    fn complete_pairs(levels: &[Predicate]) -> Vec<(u64, u64)> {
        let mut out = Vec::new();
        for outer in 0..2 {
            for key in 0..2 {
                let path = under(outer, key);
                if levels[0].contains_path(&path[..1]) || levels[1].contains_path(&path) {
                    out.push((outer, key));
                }
            }
        }
        out
    }

    /// Restating a component rewrites the key the path names at that component, at any depth
    /// beneath it, and leaves an unqualified statement alone.
    #[test]
    fn a_restated_component_renames_the_paths_through_it() {
        let bump = |p: &Predicate| match p {
            Predicate::True | Predicate::False => p.clone(),
            _ if *p == only(1) => only(5),
            other => panic!("restated an unexpected key {other:?}"),
        };
        // A statement of the second level, under the first level's key 1.
        let beneath = Predicate::exactly(&under(1, 0));
        let restated = beneath.with_component_restated(1, 0, &bump);
        assert!(restated.contains_path(&under(5, 0)));
        assert!(!restated.contains_path(&under(1, 0)));
        // The same statement one level further down.
        let deeper = Predicate::exactly(&[u(1), u(0), u(2)]);
        let restated = deeper.with_component_restated(2, 0, &bump);
        assert!(restated.contains_path(&[u(5), u(0), u(2)]));
        // A level's own keys are its last component.
        assert_eq!(only(1).with_component_restated(0, 0, &bump), only(5));
        // An unqualified statement of a deeper level names no key of the component.
        assert_eq!(only(0).with_component_restated(1, 0, &bump), only(0));
    }

    /// `beneath` and `within` are inverse, at the group's own level and deeper.
    #[test]
    fn beneath_and_within_are_inverse() {
        let row = [u(3)];
        let flat = Predicate::at_or_below(u(1));
        let placed = flat.beneath(&row, 0);
        assert!(placed.contains_path(&under(3, 1)) && !placed.contains_path(&under(2, 1)));
        assert_eq!(placed.within(&row, 0), flat);
        assert_eq!(flat.beneath(&[u(2)], 0).within(&row, 0), Predicate::False);

        let deep = Predicate::qualified(only(0), Predicate::at_or_below(u(4)));
        let placed = deep.beneath(&row, 1);
        assert!(placed.contains_path(&[u(3), u(0), u(4)]));
        assert!(!placed.contains_path(&[u(2), u(0), u(4)]));
        assert!(!placed.contains_path(&[u(3), u(1), u(4)]));
        assert_eq!(placed.within(&row, 1), deep);
    }

    /// `qualified_by` states a column's groups beneath its rows and nowhere else.
    #[test]
    fn qualified_by_states_a_column_only_under_its_rows() {
        let rows = uint_intervals(&[0, 1]);
        let q = Predicate::True.qualified_by(&rows, 0);
        assert!(q.contains_path(&under(1, 7)));
        assert!(!q.contains_path(&under(2, 7)));
        let deeper = Predicate::at_or_below(u(0)).qualified_by(&rows, 1);
        assert!(deeper.contains_path(&[u(1), u(9), u(0)]));
        assert!(!deeper.contains_path(&[u(2), u(9), u(0)]));
        assert!(!deeper.contains_path(&[u(1), u(9), u(1)]));
    }

    fn tagged_uint(tag: usize, v: u64) -> Value {
        Value::Union {
            tag: FieldKey::Index(tag),
            inner: Box::new(u(v)),
        }
    }

    /// A union key's prefix is the tags before its own whole, its own up to the key, and
    /// none after, which is what a loop over a concatenation releases as it runs.
    #[test]
    fn a_union_key_prefix_takes_the_tags_before_it_whole() {
        let domain = Extent::Union(TagMap::from_positional(vec![
            Extent::Base(BaseType::UInt);
            3
        ]));
        let upto = Predicate::at_or_below_in(tagged_uint(1, 2), &domain);
        let below = Predicate::below_in(tagged_uint(1, 2), &domain);
        for (key, in_upto, in_below) in [
            (tagged_uint(0, 9), true, true),
            (tagged_uint(1, 1), true, true),
            (tagged_uint(1, 2), true, false),
            (tagged_uint(1, 3), false, false),
            (tagged_uint(2, 0), false, false),
        ] {
            assert_eq!(upto.contains(&key), in_upto, "≤ 1(2) at {key:?}");
            assert_eq!(below.contains(&key), in_below, "< 1(2) at {key:?}");
        }
    }

    /// A record key's fields take their own domains, so a union-valued field's prefix names
    /// the tags before it too.
    #[test]
    fn a_record_key_prefix_spells_a_union_field_over_its_domain() {
        let domain = Extent::Record(HashMap::from([
            (
                tuple_field(0),
                Extent::Union(TagMap::from_positional(vec![
                    Extent::Base(BaseType::UInt);
                    3
                ])),
            ),
            (tuple_field(1), Extent::Base(BaseType::UInt)),
        ]));
        let pair = |a: Value, b: u64| {
            Value::Record(HashMap::from([(tuple_field(0), a), (tuple_field(1), u(b))]))
        };
        let upto = Predicate::at_or_below_in(pair(tagged_uint(1, 2), 5), &domain);
        for (key, inside) in [
            (pair(tagged_uint(0, 9), 99), true),
            (pair(tagged_uint(1, 1), 99), true),
            (pair(tagged_uint(1, 2), 5), true),
            (pair(tagged_uint(1, 2), 6), false),
            (pair(tagged_uint(2, 0), 0), false),
        ] {
            assert_eq!(upto.contains(&key), inside, "≤ (1(2), 5) at {key:?}");
        }
    }

    /// `as_at_or_below` reads back the watermark `at_or_below` was built from, and nothing
    /// else is one.
    #[test]
    fn as_at_or_below_reads_back_its_watermark() {
        for w in [0u64, 3, 100] {
            assert_eq!(Predicate::at_or_below(u(w)).as_at_or_below(), Some(u(w)));
        }
        assert_eq!(uint_intervals(&[0, 1, 2]).as_at_or_below(), Some(u(2)));
        assert_eq!(uint_intervals(&[1, 2]).as_at_or_below(), None);
        assert_eq!(Predicate::True.as_at_or_below(), None);
    }

    /// `Unit` has one value, so its point and `≤ ()` are everything and `< ()` is nothing,
    /// as `from_column_value` spells a column of units: taking a unit key out of a statement
    /// leaves one that still applies to a `Unit` domain.
    #[test]
    fn a_unit_key_is_the_whole_unit_domain() {
        let unit = Extent::Base(BaseType::Unit);
        assert_eq!(Predicate::point(Value::Unit), Predicate::True);
        assert_eq!(Predicate::at_or_below(Value::Unit), Predicate::True);
        assert_eq!(Predicate::below(Value::Unit), Predicate::False);
        assert_eq!(
            Predicate::point(Value::Unit),
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::Units(1)))
        );
        let rest = Predicate::True.minus(&Predicate::exactly(&[Value::Unit]));
        assert_eq!(rest, Predicate::False);
        assert!(rest.is_applicable_to(&unit));
    }

    #[test]
    fn qualified_by_everything_is_the_unqualified_predicate() {
        let here = Predicate::at_or_below(u(1));
        assert_eq!(Predicate::qualified(Predicate::True, here.clone()), here);
    }

    #[test]
    fn qualified_with_an_empty_side_is_empty() {
        assert_eq!(
            Predicate::qualified(Predicate::False, Predicate::at_or_below(u(1))),
            Predicate::False
        );
        assert_eq!(
            Predicate::qualified(only(1), Predicate::False),
            Predicate::False
        );
    }

    /// A qualified arm admits its keys under some enclosing paths only, so it drops out, and
    /// an unqualified arm stays as it is.
    #[test]
    fn unqualified_arms_keep_only_the_keys_admitted_under_every_enclosing_path() {
        let qualified = Predicate::qualified(only(1), Predicate::at_or_below(u(5)));
        assert_eq!(qualified.unqualified_arms(), Predicate::False);
        assert_eq!(only(3).unqualified_arms(), only(3));
        let mixed = only(7).union(&qualified);
        assert!(mixed.qualifies());
        let unqualified = mixed.unqualified_arms();
        assert!(unqualified.contains(&u(7)));
        assert!(!unqualified.contains(&u(2)));
    }

    #[test]
    fn an_unqualified_predicate_answers_for_the_key_under_every_enclosing_path() {
        let rect = Predicate::at_or_below(u(1));
        assert!(rect.contains_path(&under(0, 1)));
        assert!(
            rect.contains_path(&under(7, 1)),
            "including a row not yet seen"
        );
        assert!(!rect.contains_path(&under(0, 2)));
    }

    #[test]
    fn a_qualified_predicate_answers_only_under_its_enclosing_path() {
        let box_ = Predicate::qualified(only(1), Predicate::at_or_below(u(0)));
        assert!(box_.contains_path(&under(1, 0)));
        assert!(!box_.contains_path(&under(1, 1)), "past the keys it names");
        assert!(
            !box_.contains_path(&under(0, 0)),
            "under another enclosing row"
        );
        assert!(
            !box_.contains_path(&at(1)),
            "the enclosing node is not itself whole"
        );
    }

    /// The case the arm exists for: a sequential drive through `(1, 0)` of a 2×2 nest.
    ///
    /// Without it the second level can only name key *values*, so the nearest statement
    /// it can make is `{0, 1}`, which claims `(1, 1)` — a position the drive has not run.
    #[test]
    fn a_drive_prefix_is_one_statement_per_level() {
        let prefix = [
            Predicate::below(u(1)),
            Predicate::qualified(only(1), Predicate::at_or_below(u(0))),
        ];
        assert_eq!(complete_pairs(&prefix), vec![(0, 0), (0, 1), (1, 0)]);

        let unqualified = [
            Predicate::below(u(1)),
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![0, 1]))),
        ];
        assert_eq!(
            complete_pairs(&unqualified),
            vec![(0, 0), (0, 1), (1, 0), (1, 1)],
            "read under every enclosing row, which is all the level could state before \
             this arm, (1, 1) is over-claimed"
        );
    }

    /// Completeness that really does hold under every enclosing row stays the cheapest
    /// thing to say, including under rows not yet seen.
    #[test]
    fn a_slice_across_every_enclosing_row_needs_no_enclosing_path() {
        let slice = Predicate::at_or_below(u(1));
        assert!(!slice.qualifies());
        for outer in [0u64, 1, 99] {
            assert!(slice.contains_path(&under(outer, 0)));
            assert!(slice.contains_path(&under(outer, 1)));
            assert!(!slice.contains_path(&under(outer, 2)));
        }
    }

    #[test]
    fn qualified_predicates_sharing_a_component_join_into_one() {
        let (a, b) = (
            Predicate::qualified(only(1), only(0)),
            Predicate::qualified(only(1), only(1)),
        );
        assert_eq!(
            a.union(&b),
            Predicate::qualified(only(1), only(0).union(&only(1))),
            "the same enclosing path gains keys"
        );

        let (c, d) = (
            Predicate::qualified(only(0), only(1)),
            Predicate::qualified(only(1), only(1)),
        );
        assert_eq!(
            c.union(&d),
            Predicate::qualified(only(0).union(&only(1)), only(1)),
            "the same keys gain enclosing paths"
        );
    }

    #[test]
    fn qualified_predicates_sharing_no_component_join_as_a_union() {
        let (a, b) = (
            Predicate::qualified(only(0), only(0)),
            Predicate::qualified(only(1), only(1)),
        );
        let joined = a.union(&b);
        assert!(joined.contains_path(&under(0, 0)));
        assert!(joined.contains_path(&under(1, 1)));
        assert!(!joined.contains_path(&under(0, 1)));
        assert!(!joined.contains_path(&under(1, 0)));
    }

    #[test]
    fn qualified_predicates_meet_componentwise() {
        let a = Predicate::qualified(Predicate::at_or_below(u(1)), Predicate::at_or_below(u(1)));
        let b = Predicate::qualified(only(1), Predicate::at_or_below(u(0)));
        assert_eq!(
            a.intersect(&b),
            b,
            "the tighter component wins on each side"
        );
    }

    #[test]
    fn an_unqualified_predicate_meets_a_qualified_one_by_narrowing_its_keys() {
        let qualified = Predicate::qualified(only(1), Predicate::at_or_below(u(1)));
        let unqualified = Predicate::at_or_below(u(0));
        assert_eq!(
            qualified.intersect(&unqualified),
            Predicate::qualified(only(1), Predicate::at_or_below(u(0))),
            "the enclosing path it already named, over the keys both admit"
        );
    }

    #[test]
    fn removing_a_qualified_predicate_leaves_the_rows_it_did_not_name() {
        // Everything of the 2×2 grid, less the keys `≤ 0` under enclosing row 1.
        let all = Predicate::True;
        let taken = Predicate::qualified(only(1), Predicate::at_or_below(u(0)));
        let left = all.minus(&taken);
        let held: Vec<(u64, u64)> = (0..2)
            .flat_map(|o| (0..2).map(move |k| (o, k)))
            .filter(|(o, k)| left.contains_path(&under(*o, *k)))
            .collect();
        assert_eq!(held, vec![(0, 0), (0, 1), (1, 1)]);
    }

    #[test]
    fn an_unqualified_predicate_subsumes_a_qualified_one_over_the_same_keys() {
        let everywhere = Predicate::at_or_below(u(1));
        let under_one = Predicate::qualified(only(1), only(0));
        assert!(everywhere.subsumes(&under_one));
        assert!(
            !under_one.subsumes(&everywhere),
            "a qualified region covers no row it does not name"
        );
    }

    #[test]
    fn a_union_drops_a_qualified_predicate_an_unqualified_one_covers() {
        let unqualified = Predicate::at_or_below(u(1));
        let qualified = Predicate::qualified(only(1), only(0));
        assert_eq!(unqualified.union(&qualified), unqualified);
    }

    /// Two interval arms of one key are one interval set, so a union covering every key is
    /// `True` however its arms arrived.
    #[test]
    fn a_union_of_interval_arms_is_one_interval_set() {
        let points = Predicate::flatten_or(vec![Predicate::point(u(0)), Predicate::point(u(1))]);
        assert_eq!(points, Predicate::at_or_below(u(1)));
        let rest = Predicate::True.minus(&Predicate::at_or_below(u(1)));
        assert_eq!(
            Predicate::flatten_or(vec![rest, Predicate::point(u(0)), Predicate::point(u(1))]),
            Predicate::True
        );
    }

    /// A component inserted that admits anything is removed again, at the outermost level and
    /// beneath one, through an `Or`; a path naming values there has no such component to remove.
    #[test]
    fn a_level_inserted_open_is_removed_again() {
        let keys = Predicate::at_or_below(u(4));
        let beneath_zero = Predicate::qualified(Predicate::point(u(0)), keys.clone());
        for (stated, level, at) in [
            (keys.clone(), 0, 0),
            (beneath_zero.clone(), 1, 1),
            (beneath_zero.clone(), 1, 0),
            (keys.union(&beneath_zero), 1, 1),
        ] {
            let inserted = stated.with_level_inserted(level, at);
            assert_eq!(
                inserted.without_open_level(level + 1, at),
                Some(stated.clone()),
                "{stated:?} at {level}, inserted at {at}: {inserted:?}"
            );
        }
        let named = Predicate::qualified(
            Predicate::qualified(Predicate::point(u(0)), Predicate::point(u(5))),
            keys,
        );
        assert_eq!(named.without_open_level(2, 1), None);
    }

    #[test]
    fn exactly_a_path_admits_that_node_and_no_sibling() {
        let node = Predicate::exactly(&[u(1), u(0)]);
        assert!(node.contains_path(&under(1, 0)));
        assert!(!node.contains_path(&under(1, 1)));
        assert!(!node.contains_path(&under(0, 0)));
    }

    #[test]
    fn exactly_the_empty_path_pins_no_level() {
        assert_eq!(Predicate::exactly(&[]), Predicate::True);
    }

    #[test]
    fn a_qualified_predicate_is_not_applicable_to_a_single_level() {
        let box_ = Predicate::qualified(only(1), only(0));
        assert!(
            !box_.is_applicable_to(&range(2)),
            "it names an enclosing level the domain does not have"
        );
        assert!(box_.is_applicable_over(&[range(2), range(2)]));
    }

    /// The half of the check that a predicate over one level cannot make: whether the
    /// enclosing component belongs to the level above.
    #[test]
    fn a_qualified_predicates_enclosing_is_checked_against_the_level_above() {
        let box_ = Predicate::qualified(only(1), only(0));
        assert!(
            !box_.is_applicable_over(&[bool_ext(), range(2)]),
            "the enclosing component is a key, not a boolean"
        );
    }

    #[test]
    #[should_panic(expected = "read against the whole path")]
    fn reading_a_qualified_predicate_by_key_alone_is_refused() {
        let box_ = Predicate::qualified(only(1), only(0));
        box_.contains(&u(0));
    }

    // ── Predicate::intersect ──────────────────────────────────────────────────

    #[test]
    fn predicate_intersect_true_is_identity() {
        assert_eq!(
            Predicate::True.intersect(&Predicate::at_or_below(Value::Int(3))),
            Predicate::at_or_below(Value::Int(3))
        );
        assert_eq!(
            Predicate::at_or_below(Value::Int(3)).intersect(&Predicate::True),
            Predicate::at_or_below(Value::Int(3))
        );
    }

    #[test]
    fn predicate_intersect_false_is_annihilator() {
        assert_eq!(
            Predicate::False.intersect(&Predicate::True),
            Predicate::False
        );
        assert_eq!(
            Predicate::at_or_below(Value::Int(3)).intersect(&Predicate::False),
            Predicate::False
        );
    }

    #[test]
    fn predicate_intersect_at_or_below_picks_tighter() {
        // min(5, 3) → at_or_below(3)
        assert_eq!(
            Predicate::at_or_below(Value::Int(5)).intersect(&Predicate::at_or_below(Value::Int(3))),
            Predicate::at_or_below(Value::Int(3))
        );
        // min(3, 5) → at_or_below(3)
        assert_eq!(
            Predicate::at_or_below(Value::Int(3)).intersect(&Predicate::at_or_below(Value::Int(5))),
            Predicate::at_or_below(Value::Int(3))
        );
    }

    #[test]
    fn predicate_intersect_record_field_by_field() {
        let p1 = record_pred(&[("a", Predicate::True), ("b", uint_intervals(&[1, 2]))]);
        let p2 = record_pred(&[("a", uint_intervals(&[0])), ("b", Predicate::True)]);
        assert_eq!(
            p1.intersect(&p2),
            record_pred(&[("a", uint_intervals(&[0])), ("b", uint_intervals(&[1, 2]))])
        );
    }

    /// A componentwise predicate with an empty component admits nothing, and its meet says so
    /// rather than keeping a record that reads as nonempty.
    #[test]
    fn a_record_meet_with_an_empty_field_is_empty() {
        let p1 = record_pred(&[("a", Predicate::True), ("b", uint_intervals(&[1]))]);
        let p2 = record_pred(&[("a", Predicate::True), ("b", uint_intervals(&[2]))]);
        assert_eq!(p1.intersect(&p2), Predicate::False);
    }

    // ── Predicate::from_column_value ─────────────────────────────────────────

    #[test]
    fn from_column_value_empty_ints_is_false() {
        assert_eq!(
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::Ints(vec![]))),
            Predicate::False
        );
    }

    #[test]
    fn from_column_value_single_int() {
        let p = Predicate::from_column_value(&Tile::Scalar(ColumnValue::Ints(vec![7])));
        let Predicate::Intervals(s) = p else {
            panic!("expected Intervals");
        };
        // The single point [7, 7] should contain 7 but not 6 or 8.
        assert!(s.contains(&Value::Int(7)));
        assert!(!s.contains(&Value::Int(6)));
        assert!(!s.contains(&Value::Int(8)));
    }

    #[test]
    fn from_column_value_multiple_ints_contains_all() {
        let p = Predicate::from_column_value(&Tile::Scalar(ColumnValue::Ints(vec![1, 3, 5])));
        let Predicate::Intervals(s) = p else {
            panic!("expected Intervals");
        };
        assert!(s.contains(&Value::Int(1)));
        assert!(s.contains(&Value::Int(3)));
        assert!(s.contains(&Value::Int(5)));
        assert!(!s.contains(&Value::Int(2)));
        assert!(!s.contains(&Value::Int(4)));
    }

    #[test]
    fn from_column_value_uints() {
        let p = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![0, 2])));
        let Predicate::Intervals(s) = p else {
            panic!("expected Intervals");
        };
        assert!(s.contains(&Value::UInt(0)));
        assert!(s.contains(&Value::UInt(2)));
        assert!(!s.contains(&Value::UInt(1)));
    }

    #[test]
    fn from_column_value_compact() {
        let p =
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2, 5, 6, 7])));
        let Predicate::Intervals(s) = p else {
            panic!("expected Intervals");
        };
        assert_eq!(s.intervals().len(), 2, "{s:?}");
    }

    #[test]
    fn from_column_value_empty_uints_is_false() {
        assert_eq!(
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![]))),
            Predicate::False
        );
    }

    #[test]
    fn from_column_value_bools_both_values() {
        let mut bv = vec![false; 2];
        bv[0] = true;
        bv[1] = false;
        // Both values are the whole of `Bool`, which has one spelling.
        assert_eq!(
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::Bools(bv))),
            Predicate::True
        );
    }

    #[test]
    fn from_column_value_bools_only_true() {
        let bv = vec![true; 3];
        let p = Predicate::from_column_value(&Tile::Scalar(ColumnValue::Bools(bv)));
        let Predicate::Intervals(s) = p else {
            panic!("expected Intervals");
        };
        assert!(s.contains(&Value::Bool(true)));
        assert!(!s.contains(&Value::Bool(false)));
    }

    #[test]
    fn from_column_value_empty_bools_is_false() {
        assert_eq!(
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::Bools(Vec::new()))),
            Predicate::False
        );
    }

    #[test]
    fn from_column_value_units_nonempty_is_true() {
        assert_eq!(
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::Units(3))),
            Predicate::True
        );
    }

    #[test]
    fn from_column_value_units_empty_is_false() {
        assert_eq!(
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::Units(0))),
            Predicate::False
        );
    }

    fn pair(a: u64, b: u64) -> Value {
        Value::Record(HashMap::from([
            ("_0".into(), Value::UInt(a)),
            ("_1".into(), Value::UInt(b)),
        ]))
    }

    /// A prefix of a record key's lexicographic order is a staircase of records, one per
    /// field: `≤ (1, 0)` is `{_0 < 1} ∪ {_0 = 1, _1 ≤ 0}`, a per-field region like any other.
    #[test]
    fn a_prefix_of_a_record_key_is_a_staircase_of_records() {
        let prefix = Predicate::at_or_below(pair(1, 0));
        assert_eq!(
            prefix,
            Predicate::Or(vec![
                record_pred(&[("_0", uint_intervals(&[0])), ("_1", Predicate::True)]),
                record_pred(&[("_0", uint_intervals(&[1])), ("_1", uint_intervals(&[0]))]),
            ])
        );
        assert!(
            prefix.contains(&pair(0, 9)),
            "a prefix reaches past a field's bound"
        );
        assert!(prefix.contains(&pair(1, 0)));
        assert!(!prefix.contains(&pair(1, 1)));
        assert!(!Predicate::below(pair(1, 0)).contains(&pair(1, 0)));
        let extent = Extent::Record(HashMap::from([
            ("_0".into(), Extent::Base(BaseType::UInt)),
            ("_1".into(), Extent::Base(BaseType::UInt)),
        ]));
        assert!(prefix.is_applicable_to(&extent));
    }

    /// A prefix and a region per field meet under the componentwise algebra, where two readings of
    /// one record key would have no rule between them.
    #[test]
    fn a_record_prefix_meets_a_per_field_region() {
        let prefix = Predicate::at_or_below(pair(1, 0));
        let column = Predicate::from_column_value(&pairs(&[0, 1], &[0, 0]));
        assert!(prefix.subsumes(&column));
        assert!(!column.subsumes(&prefix));
        let rest = prefix.minus(&column);
        assert!(rest.contains(&pair(0, 9)));
        assert!(!rest.contains(&pair(0, 0)) && !rest.contains(&pair(1, 0)));
        // The same region, though a union of componentwise predicates may spell it with different
        // componentwise predicates.
        let joined = prefix.union(&column);
        assert!(
            joined.subsumes(&prefix) && prefix.subsumes(&joined),
            "{joined:?}"
        );
    }

    /// An interval over record values has no rule against a per-field region, so it is
    /// refused where a guard is checked rather than built.
    #[test]
    fn an_interval_over_record_values_is_not_applicable() {
        let extent = Extent::Record(HashMap::from([
            ("_0".into(), Extent::Base(BaseType::UInt)),
            ("_1".into(), Extent::Base(BaseType::UInt)),
        ]));
        let over_records =
            Predicate::Intervals(IntervalSet::new(vec![Interval::unbound_closed(pair(1, 0))]));
        assert!(!over_records.is_applicable_to(&extent));
    }

    // ── Exact containment and one spelling per region ─────────────────────────

    /// A union can cover a componentwise predicate that none of its arms covers alone. Here the
    /// arms differ in both fields, so they do not join, and each holds half of the componentwise
    /// predicate's `_1` range.
    #[test]
    fn a_union_subsumes_a_componentwise_predicate_its_arms_cover_only_together() {
        let low = record_pred(&[
            ("_0", uint_intervals(&[0, 1])),
            ("_1", uint_intervals(&[0, 1, 2])),
        ]);
        let high = record_pred(&[
            ("_0", uint_intervals(&[0, 1, 2])),
            ("_1", uint_intervals(&[3, 4])),
        ]);
        let both = low.union(&high);
        assert_eq!(arm_count(&both), 2, "{both:?}");
        let box_ = record_pred(&[
            ("_0", uint_intervals(&[0, 1])),
            ("_1", uint_intervals(&[0, 1, 2, 3, 4])),
        ]);
        assert!(!low.subsumes(&box_) && !high.subsumes(&box_));
        assert!(both.subsumes(&box_));
        assert!(
            !box_.subsumes(&both),
            "the union holds (2, 3), the componentwise predicate does not"
        );
    }

    /// The interval crate does not know that a `UInt` stops at 0, so `(-∞, 3]` and `[0, 3]`
    /// would be two spellings of one set of positions. `Predicate::intervals` makes them
    /// one, and a set covering the type is `True`.
    #[test]
    fn a_uint_set_has_one_spelling() {
        let half_line = Predicate::intervals(IntervalSet::new(vec![Interval::unbound_closed(
            Value::UInt(3),
        )]));
        assert_eq!(half_line, uint_intervals(&[0, 1, 2, 3]));
        assert_eq!(half_line, Predicate::at_or_below(Value::UInt(3)));
        assert_eq!(
            Predicate::True.minus(&half_line),
            Predicate::intervals(IntervalSet::new(vec![Interval::closed_unbound(
                Value::UInt(4)
            )]))
        );
        assert_eq!(
            half_line.union(&Predicate::True.minus(&half_line)),
            Predicate::True
        );
        assert!(Predicate::below(Value::UInt(0)).is_false());
    }

    /// Two predicates over different domains have no containment to answer.
    #[test]
    #[should_panic(expected = "incompatible predicates")]
    fn subsumes_refuses_predicates_over_different_domains() {
        uint_intervals(&[1]).subsumes(&record_pred(&[("_0", uint_intervals(&[1]))]));
    }

    /// Rows stated one at a time, each a componentwise predicate qualified by its own enclosing
    /// row, join into one componentwise predicate where their keys agree, not one arm per row.
    #[test]
    fn rows_stated_one_at_a_time_join_into_one_componentwise_predicate() {
        let row = |r: u64| Predicate::qualified(Predicate::point(u(r)), uint_intervals(&[0, 1]));
        let rows = (1..4).fold(row(0), |acc, r| acc.union(&row(r)));
        assert_eq!(
            rows,
            Predicate::qualified(uint_intervals(&[0, 1, 2, 3]), uint_intervals(&[0, 1]))
        );
    }

    // ── Joining record arms ───────────────────────────────────────────────────

    fn pairs(outer: &[u64], inner: &[u64]) -> Tile {
        Tile::record(HashMap::from([
            (
                "_0".into(),
                Tile::Scalar(ColumnValue::UInts(outer.to_vec())),
            ),
            (
                "_1".into(),
                Tile::Scalar(ColumnValue::UInts(inner.to_vec())),
            ),
        ]))
    }

    #[test]
    fn interleaved_pair_groups_preserve_holes_and_duplicate_keys() {
        let keys = [(7, 3), (9, 4), (7, 8), (9, 3), (7, 3), (8, 8)];
        let (outer, inner): (Vec<_>, Vec<_>) = keys.iter().copied().unzip();
        let predicate = Predicate::from_column_value(&pairs(&outer, &inner));
        for a in 6..=10 {
            for b in 2..=9 {
                let key = pairs(&[a], &[b]).index_at(0);
                assert_eq!(
                    predicate.contains(&key),
                    keys.contains(&(a, b)),
                    "({a}, {b})"
                );
            }
        }
        assert_eq!(
            predicate,
            Predicate::from_column_value(&pairs(&outer, &inner))
        );
    }

    #[test]
    fn record_groups_preserve_the_column_spelling_of_nested_and_variant_keys() {
        let tags = vec![tagged_uint(0, 7), tagged_uint(1, 7), tagged_uint(0, 7)];
        let tagged = Tile::Union(TagMap::from_arms(vec![
            (
                FieldKey::Index(0),
                UnionArm::new(vec![0, 2], Tile::from_uints(vec![7, 7])),
            ),
            (
                FieldKey::Index(1),
                UnionArm::new(vec![1], Tile::from_uints(vec![7])),
            ),
        ]));
        for prefix in [
            Tile::Scalar(ColumnValue::Variants(tags)),
            tagged,
            pairs(&[1, 2, 1], &[7, 7, 7]),
        ] {
            let suffix = Tile::from_uints(vec![3, 5, 9]);
            let tile = Tile::record(HashMap::from([
                ("_0".into(), prefix.clone()),
                ("_1".into(), suffix.clone()),
            ]));
            let grouped = Predicate::from_column_value(&tile);
            let per_row = Predicate::union_all(
                (0..3)
                    .map(|row| {
                        Predicate::Record(HashMap::from([
                            (
                                "_0".into(),
                                Predicate::from_column_value(&prefix.slice(row..row + 1)),
                            ),
                            (
                                "_1".into(),
                                Predicate::from_column_value(&suffix.slice(row..row + 1)),
                            ),
                        ]))
                    })
                    .collect(),
            );
            assert!(same_region(&grouped, &per_row));
            for (row, order, present) in [
                (0, 3, true),
                (0, 9, true),
                (1, 5, true),
                (1, 9, false),
                (0, 5, false),
            ] {
                assert_eq!(
                    grouped.contains(&Value::Record(HashMap::from([
                        ("_0".into(), prefix.index_at(row)),
                        ("_1".into(), Value::UInt(order)),
                    ]))),
                    present
                );
            }
        }
    }

    #[test]
    fn grouping_string_keys_keeps_boolean_values_with_their_own_key() {
        let keys = Tile::record(HashMap::from([
            (
                "name".into(),
                Tile::Scalar(ColumnValue::Strings(vec![
                    "b".into(),
                    "a".into(),
                    "b".into(),
                ])),
            ),
            (
                "seen".into(),
                Tile::Scalar(ColumnValue::Bools(vec![true, false, false])),
            ),
        ]));
        let p = Predicate::from_column_value(&keys);
        for row in 0..keys.len() {
            assert!(p.contains(&keys.index_at(row)));
        }
        let missing = Value::Record(HashMap::from([
            ("name".into(), Value::String("a".into())),
            ("seen".into(), Value::Bool(true)),
        ]));
        assert!(!p.contains(&missing));
    }

    #[test]
    fn disjoint_record_prefixes_join_when_their_last_fields_match() {
        let grouped = Predicate::from_column_value(&pairs(
            &[7, 9, 7, 13, 9, 13],
            &[101, 103, 103, 101, 101, 103],
        ));
        let expected = Predicate::record(HashMap::from([
            (
                "_0".into(),
                Predicate::from_column_value(&Tile::from_uints(vec![7, 9, 13])),
            ),
            (
                "_1".into(),
                Predicate::from_column_value(&Tile::from_uints(vec![101, 103])),
            ),
        ]));
        assert_eq!(grouped, expected);
    }

    #[test]
    fn bucketed_record_joins_match_the_scan_with_collisions_cascades_and_coverage() {
        let row = |xs: &[u64], ys: &[u64]| {
            record_pred(&[("x", uint_intervals(xs)), ("y", uint_intervals(ys))])
        };
        let mut arms: Vec<_> = (50..58).map(|i| row(&[i], &[i])).collect();
        arms.extend([
            row(&[1, 3, 5], &[10]),
            row(&[1, 5], &[20]), // Same bounds, different interior.
            row(&[1, 3, 5], &[20]),
            row(&[1, 5], &[10]),
            row(&[7], &[10, 20]),
            row(&[8], &[30]),
            row(&[9], &[40]),
            row(&[10], &[50]),
            row(&[1], &[10]), // Already covered by a wider rectangle.
        ]);
        for offset in 0..arms.len() {
            let mut input = arms.clone();
            input.rotate_left(offset);
            let mut scan = NormalizingUnion::default();
            scan.extend(input.iter().cloned().map(|p| (p, true)));
            assert_eq!(Predicate::flatten_or(input), scan.finish());
        }
    }

    #[test]
    fn indexed_and_unindexed_records_can_join_in_either_order() {
        let simple = uint_intervals(&[1, 3]);
        let same = Predicate::Or(vec![simple.clone()]);
        let arm = |x, y| record_pred(&[("x", x), ("y", uint_intervals(&[y]))]);
        // A nested Or needs semantic region comparison. Even if its peer is indexed,
        // probing either arm must consider the other.
        let mut arms: Vec<_> = (0..8).map(|i| arm(uint_intervals(&[i + 10]), i)).collect();
        arms.extend([arm(simple, 10), arm(same, 11)]);
        for _ in 0..2 {
            let mut scan = NormalizingUnion::default();
            scan.extend(arms.iter().cloned().map(|p| (p, true)));
            assert_eq!(Predicate::flatten_or(arms.clone()), scan.finish());
            arms.swap(8, 9);
        }
    }

    #[test]
    fn direct_union_checks_containment_when_two_record_fields_differ() {
        let broad = record_pred(&[
            ("x", uint_intervals(&[1, 2])),
            ("y", uint_intervals(&[3, 4])),
        ]);
        let inside = record_pred(&[("x", uint_intervals(&[1])), ("y", uint_intervals(&[3]))]);
        assert_eq!(broad.union(&inside), broad);
        assert_eq!(inside.union(&broad), broad);

        let crossing = record_pred(&[("x", uint_intervals(&[1])), ("y", uint_intervals(&[3, 5]))]);
        for (left, right) in [(&broad, &crossing), (&crossing, &broad)] {
            assert_eq!(
                left.union(right),
                Predicate::Or(vec![left.clone(), right.clone()])
            );
        }
    }

    #[test]
    fn union_of_record_points_merges_disjoint_prefixes_and_keeps_holes() {
        let keys = |xs, ys| Predicate::from_column_value(&pairs(xs, ys));
        let left = keys(&[7, 11], &[101, 103]);
        let right = keys(&[9, 11], &[101, 103]);
        let joined = left.union(&right);
        assert_eq!(arm_count(&joined), 2);
        for customer in [7, 9, 11] {
            for order in [101, 103] {
                assert_eq!(
                    joined.contains(&pair(customer, order)),
                    matches!((customer, order), (7 | 9, 101) | (11, 103))
                );
            }
        }
    }

    #[test]
    fn intersecting_a_union_retains_whole_arms_on_either_side() {
        let rows = Predicate::from_column_value(&pairs(&[7, 9, 11], &[2, 4, 6]));
        for customers in [vec![13], vec![9], vec![7, 11], vec![7, 9, 11]] {
            let orders = [2, 4, 6];
            let survivors: Vec<_> = [7, 9, 11]
                .into_iter()
                .zip(orders)
                .filter(|(customer, _)| customers.contains(customer))
                .collect();
            let (xs, ys): (Vec<_>, Vec<_>) = survivors.into_iter().unzip();
            let expected = Predicate::from_column_value(&pairs(&xs, &ys));
            let mask = Predicate::record(HashMap::from([
                (
                    "_0".into(),
                    Predicate::from_column_value(&Tile::from_uints(customers)),
                ),
                ("_1".into(), Predicate::True),
            ]));
            assert_eq!(rows.intersect(&mask), expected);
            assert_eq!(mask.intersect(&rows), expected);
        }
    }

    #[test]
    fn intersecting_clipped_arms_joins_their_common_field() {
        let rows = Predicate::from_column_value(&pairs(&[7, 7, 9, 9], &[4, 5, 4, 6]));
        assert_eq!(arm_count(&rows), 2);
        let mask = Predicate::record(HashMap::from([
            ("_0".into(), Predicate::True),
            ("_1".into(), Predicate::point(Value::UInt(4))),
        ]));
        let expected = Predicate::from_column_value(&pairs(&[7, 9], &[4, 4]));
        assert!(matches!(expected, Predicate::Record(_)));
        assert_eq!(rows.intersect(&mask), expected);
        assert_eq!(mask.intersect(&rows), expected);
    }

    #[test]
    fn exact_record_membership_keeps_holes_at_any_width() {
        // The extra fields are constant. The parity bit makes every two valid
        // four-bit rows differ in at least two positions, though each field repeats.
        for width in [4, 7, 12] {
            let row = |bits: u8| {
                Value::Record(
                    (0..width)
                        .map(|i| {
                            let v = match i {
                                0 => Value::Bool(bits & 1 != 0),
                                1 => Value::String(if bits & 2 == 0 { "" } else { "day" }.into()),
                                2 => Value::UInt(if bits & 4 == 0 { 0 } else { u64::MAX }),
                                3 => Value::Int(if bits & 8 == 0 { i64::MIN } else { i64::MAX }),
                                _ => Value::UInt(i as u64),
                            };
                            (format!("field_{i}").into(), v)
                        })
                        .collect(),
                )
            };
            let keys = |range: std::ops::Range<u8>| {
                Predicate::union_all(
                    range
                        .filter(|n| n.count_ones() % 2 == 0)
                        .map(|n| Predicate::point(row(n)))
                        .collect(),
                )
            };
            let left = keys(0..12);
            let right = keys(5..16);
            for (op, result) in [
                (KeyOperation::Union, left.union(&right)),
                (KeyOperation::Intersect, left.intersect(&right)),
                (KeyOperation::Minus, left.minus(&right)),
            ] {
                assert!(record_key_operation(&left, &right, op).is_some());
                for n in 0u8..16 {
                    let a = n < 12 && n.count_ones() % 2 == 0;
                    let b = n >= 5 && n.count_ones() % 2 == 0;
                    let expected = match op {
                        KeyOperation::Union => a || b,
                        KeyOperation::Intersect => a && b,
                        KeyOperation::Minus => a && !b,
                    };
                    assert_eq!(
                        result.contains(&row(n)),
                        expected,
                        "width={width}, bits={n}"
                    );
                }
            }
        }
    }

    #[test]
    fn exact_record_union_normalizes_a_new_mergeable_neighbor() {
        let row = |customer, day, order| {
            Value::Record(
                [
                    ("customer".into(), Value::UInt(customer)),
                    ("day".into(), Value::UInt(day)),
                    ("order".into(), Value::UInt(order)),
                ]
                .into(),
            )
        };
        let a = Predicate::point(row(7, 1, 10));
        let b = Predicate::point(row(7, 2, 11));
        let c = Predicate::point(row(7, 1, 11));
        let left = a.union(&b);
        let out = record_key_operation(&left, &c, KeyOperation::Union).unwrap();
        assert_eq!(arm_count(&out), 2);
        assert!(
            out.contains(&row(7, 1, 10))
                && out.contains(&row(7, 1, 11))
                && out.contains(&row(7, 2, 11))
        );
        assert!(!out.contains(&row(7, 2, 10)));
        assert!(record_key_operation(&out, &left, KeyOperation::Minus).is_none());
        let difference = out.minus(&left);
        assert!(difference.contains(&row(7, 1, 11)) && !difference.contains(&row(7, 1, 10)));
    }

    #[test]
    fn wide_record_keys_preserve_the_observed_combinations() {
        // Duplicate and interleaved rows. Each field varies independently in the
        // candidate domain, but the tile holds only a few of those combinations.
        for width in [1, 3, 4, 6, 12] {
            let observed = [1u32, 6, 8, 1, 21, 9, 7, 39, 1 | (1 << (width - 1))];
            let names: Vec<_> = (0..width).map(|i| SmolStr::from(format!("_{i}"))).collect();
            let tile = Tile::record(
                names
                    .iter()
                    .enumerate()
                    .map(|(i, name)| {
                        (
                            name.clone(),
                            Tile::from_uints(
                                observed.iter().map(|&v| u64::from((v >> i) & 1)).collect(),
                            ),
                        )
                    })
                    .collect(),
            );
            let predicate = Predicate::from_column_value(&tile);
            let mask = (1 << width) - 1;
            for candidate in 0..=mask {
                let key = Value::Record(
                    names
                        .iter()
                        .enumerate()
                        .map(|(i, name)| {
                            (name.clone(), Value::UInt(u64::from((candidate >> i) & 1)))
                        })
                        .collect(),
                );
                assert_eq!(
                    predicate.contains(&key),
                    observed.iter().any(|v| v & mask == candidate),
                    "width={width}, key={candidate}"
                );
            }
        }
    }

    #[test]
    fn incremental_record_unions_match_full_normalization_in_both_input_orders() {
        let row = |x, y| Predicate::point(pair(x, y));
        let product =
            |xs, ys| record_pred(&[("_0", uint_intervals(xs)), ("_1", uint_intervals(ys))]);
        let changes = [
            row(1, 1),
            product(&[0, 1], &[0, 1]),
            product(&[0, 1, 2], &[0, 1, 2]),
        ];
        for mask in 1..64 {
            let arms = (0..6)
                .filter(|i| mask & (1 << i) != 0)
                .map(|i| row(i / 2, i % 2))
                .collect();
            let Predicate::Or(arms) = Predicate::union_all(arms) else {
                continue;
            };
            let old = Predicate::Or(arms.clone());
            for change in &changes {
                let mut after = arms.clone();
                after.push(change.clone());
                assert_eq!(old.union(change), Predicate::flatten_or(after));
                let mut before = vec![change.clone()];
                before.extend(arms.clone());
                assert_eq!(change.union(&old), Predicate::flatten_or(before));
                let restrictions = |op: fn(&Predicate, &Predicate) -> Predicate| {
                    Predicate::union_all(
                        arms.iter()
                            .map(|p| op(p, change))
                            .filter(|p| !p.is_false())
                            .collect(),
                    )
                };
                assert_eq!(old.intersect(change), restrictions(Predicate::intersect));
                assert_eq!(old.minus(change), restrictions(Predicate::minus));
            }
        }
        let almost = product(&[0, 1], &[0]).union(&row(0, 1));
        assert_eq!(almost.union(&row(1, 1)), product(&[0, 1], &[0, 1]));
    }

    #[test]
    fn subtracting_record_rows_preserves_sparse_keys_and_joins_clipped_arms() {
        let keys = |xs: &[u64], ys: &[u64]| Predicate::from_column_value(&pairs(xs, ys));
        let customer = |x| {
            Predicate::record(HashMap::from([
                ("_0".into(), Predicate::point(Value::UInt(x))),
                ("_1".into(), Predicate::True),
            ]))
        };
        let sparse = keys(&[1, 2, 3], &[4, 5, 6]);
        assert_eq!(sparse.minus(&customer(2)), keys(&[1, 3], &[4, 6]));
        assert_eq!(sparse.minus(&customer(9)), sparse);
        assert!(sparse.minus(&sparse).is_false());
        let overlap = keys(&[1, 2], &[4, 4]).union(&keys(&[1], &[5]));
        assert_eq!(arm_count(&overlap), 2);
        // Trimming the (1 or 2, 4) arm now lets its remainder join (1, 5).
        let remaining = overlap.minus(&keys(&[2], &[4]));
        assert_eq!(remaining, keys(&[1, 1], &[4, 5]));
        assert_eq!(arm_count(&remaining), 1);
    }

    fn arm_count(p: &Predicate) -> usize {
        match p {
            Predicate::Or(arms) => arms.len(),
            _ => 1,
        }
    }

    /// A column of pairs filling a product is one record, whichever way it is assembled:
    /// read whole, or unioned in one point at a time.
    #[test]
    fn pairs_filling_a_product_join_into_one_record() {
        let square = pairs(&[0, 0, 1, 1], &[0, 1, 0, 1]);
        let whole = Predicate::from_column_value(&square);
        assert_eq!(arm_count(&whole), 1, "{whole:?}");
        let point = |a: u64, b: u64| Predicate::from_column_value(&pairs(&[a], &[b]));
        let one_by_one = [(0, 1), (1, 0), (1, 1)]
            .into_iter()
            .fold(point(0, 0), |acc, (a, b)| acc.union(&point(a, b)));
        assert_eq!(one_by_one, whole);
        for (a, b) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
            assert!(whole.contains(&Value::Record(HashMap::from([
                ("_0".into(), Value::UInt(a)),
                ("_1".into(), Value::UInt(b)),
            ]))));
        }
    }

    /// Rows of different lengths have no single record, and the join is greedy: arms join
    /// in the order they arrive, so the result is exact and at most one arm per row rather
    /// than the fewest records covering the set.
    #[test]
    fn rows_of_different_lengths_stay_exact_within_an_arm_per_row() {
        let jagged = pairs(&[0, 0, 1, 2, 2], &[0, 1, 0, 0, 1]);
        let p = Predicate::from_column_value(&jagged);
        assert!(arm_count(&p) <= 3, "one arm per row at most: {p:?}");
        let pair = |a: u64, b: u64| {
            Value::Record(HashMap::from([
                ("_0".into(), Value::UInt(a)),
                ("_1".into(), Value::UInt(b)),
            ]))
        };
        for (a, b) in [(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)] {
            assert!(p.contains(&pair(a, b)), "({a}, {b}) is in the column");
        }
        assert!(!p.contains(&pair(1, 1)), "(1, 1) is not");
    }

    // ── Predicate::split_record ───────────────────────────────────────────────

    #[test]
    fn split_record_true_broadcasts() {
        let fields: HashMap<SmolStr, ()> = [("x", ()), ("y", ())]
            .iter()
            .map(|(k, v)| (SmolStr::from(*k), *v))
            .collect();
        let result = Predicate::True.split_record(&fields);
        assert_eq!(result["x"], Predicate::True);
        assert_eq!(result["y"], Predicate::True);
    }

    #[test]
    fn split_record_false_broadcasts() {
        let fields: HashMap<SmolStr, ()> = [("a", ())]
            .iter()
            .map(|(k, v)| (SmolStr::from(*k), *v))
            .collect();
        let result = Predicate::False.split_record(&fields);
        assert_eq!(result["a"], Predicate::False);
    }

    #[test]
    fn split_record_record_returns_its_own_fields() {
        let fields: HashMap<SmolStr, ()> = [("a", ()), ("b", ())]
            .iter()
            .map(|(k, v)| (SmolStr::from(*k), *v))
            .collect();
        let p = record_pred(&[
            ("a", Predicate::True),
            ("b", Predicate::at_or_below(Value::UInt(3))),
        ]);
        let result = p.split_record(&fields);
        assert_eq!(result["a"], Predicate::True);
        assert_eq!(result["b"], Predicate::at_or_below(Value::UInt(3)));
    }

    /// A record that admits nothing gives every field nothing, rather than handing one of
    /// them a share of a row it never held.
    #[test]
    fn split_record_of_an_empty_record_gives_every_field_nothing() {
        let fields: HashMap<SmolStr, ()> = [("a", ()), ("b", ())]
            .iter()
            .map(|(k, v)| (SmolStr::from(*k), *v))
            .collect();
        let p = record_pred(&[("a", Predicate::True), ("b", Predicate::False)]);
        let result = p.split_record(&fields);
        assert_eq!(result["a"], Predicate::False);
        assert_eq!(result["b"], Predicate::False);
    }

    // ── Predicate::union ──────────────────────────────────────────────────────

    /// Helper: assert that a `Predicate::Intervals` contains / does not contain a value.
    fn intervals_contains(p: &Predicate, v: Value) -> bool {
        let Predicate::Intervals(s) = p else {
            panic!("expected Predicate::Intervals, got {p:?}");
        };
        s.contains(&v)
    }

    // True is the annihilator: True ∪ x = True and x ∪ True = True.
    #[test]
    fn union_true_annihilates_lhs() {
        assert_eq!(
            Predicate::True.union(&Predicate::at_or_below(Value::UInt(5))),
            Predicate::True
        );
    }

    #[test]
    fn union_true_annihilates_rhs() {
        assert_eq!(
            Predicate::at_or_below(Value::UInt(5)).union(&Predicate::True),
            Predicate::True
        );
    }

    // False is the identity: False ∪ x = x and x ∪ False = x.
    #[test]
    fn union_false_identity_lhs() {
        let p = Predicate::at_or_below(Value::UInt(3));
        assert_eq!(Predicate::False.union(&p), p);
    }

    #[test]
    fn union_false_identity_rhs() {
        let p = Predicate::at_or_below(Value::UInt(3));
        assert_eq!(p.union(&Predicate::False), p);
    }

    // at_or_below ∪ at_or_below: keep the looser (larger) bound.
    #[test]
    fn union_at_or_below_keeps_larger() {
        assert_eq!(
            Predicate::at_or_below(Value::UInt(7)).union(&Predicate::at_or_below(Value::UInt(3))),
            Predicate::at_or_below(Value::UInt(7))
        );
        assert_eq!(
            Predicate::at_or_below(Value::UInt(3)).union(&Predicate::at_or_below(Value::UInt(7))),
            Predicate::at_or_below(Value::UInt(7))
        );
    }

    #[test]
    fn union_at_or_below_equal_bounds() {
        assert_eq!(
            Predicate::at_or_below(Value::UInt(5)).union(&Predicate::at_or_below(Value::UInt(5))),
            Predicate::at_or_below(Value::UInt(5))
        );
    }

    // A prefix ∪ a point beyond it: one interval set holding both.
    #[test]
    fn union_at_or_below_with_intervals_lhs() {
        // [0, 3] ∪ {7} → Intervals containing both 0, 3, and 7; but not 4 or 6.
        let intervals = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![7])));
        let result = Predicate::at_or_below(Value::UInt(3)).union(&intervals);
        assert!(intervals_contains(&result, Value::UInt(0)), "0 in [0,3]");
        assert!(intervals_contains(&result, Value::UInt(3)), "3 in [0,3]");
        assert!(
            !intervals_contains(&result, Value::UInt(4)),
            "4 not in result"
        );
        assert!(
            intervals_contains(&result, Value::UInt(7)),
            "7 in point set"
        );
    }

    #[test]
    fn union_at_or_below_with_intervals_rhs() {
        // {7} ∪ [0, 3] — commutative, same outcome.
        let intervals = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![7])));
        let result = intervals.union(&Predicate::at_or_below(Value::UInt(3)));
        assert!(intervals_contains(&result, Value::UInt(3)));
        assert!(!intervals_contains(&result, Value::UInt(4)));
        assert!(intervals_contains(&result, Value::UInt(7)));
    }

    // Intervals ∪ Intervals: standard set union.
    #[test]
    fn union_disjoint_interval_sets() {
        // {1, 2} ∪ {5, 6} → values 1, 2, 5, 6 present; 3, 4 absent.
        let a = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![1, 2])));
        let b = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![5, 6])));
        let result = a.union(&b);
        for v in [1u64, 2, 5, 6] {
            assert!(
                intervals_contains(&result, Value::UInt(v)),
                "{v} should be in union"
            );
        }
        for v in [3u64, 4] {
            assert!(
                !intervals_contains(&result, Value::UInt(v)),
                "{v} should not be in union"
            );
        }
    }

    #[test]
    fn union_overlapping_interval_sets_merges() {
        // {2, 3, 4} ∪ {3, 4, 5} → {2, 3, 4, 5}, all present.
        let a = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![2, 3, 4])));
        let b = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![3, 4, 5])));
        let result = a.union(&b);
        for v in [2u64, 3, 4, 5] {
            assert!(intervals_contains(&result, Value::UInt(v)));
        }
    }

    /// The set below a value, joined with that value on its own, is the set up to it.
    /// `intervalsets` leaves the two apart — neither holds a value the other does, and
    /// `u0` has no predecessor to make them adjacent — so [`canonical_runs`] merges
    /// them. Two spellings of one region compare unequal, which is what release
    /// accumulation reads as a change.
    #[test]
    fn union_below_a_value_with_that_value_is_the_bound() {
        let u0 = Value::UInt(0);
        let point = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![0])));
        let joined = Predicate::below(u0.clone()).union(&point);
        assert_eq!(
            joined,
            Predicate::intervals(IntervalSet::new(vec![Interval::unbound_closed(u0)]))
        );
    }

    /// Only the value shared by two bounds closes the gap. Open on both sides it belongs
    /// to neither interval, so they stay apart.
    #[test]
    fn union_keeps_intervals_open_on_both_sides_of_the_shared_value_apart() {
        let u5 = Value::UInt(5);
        let below = Predicate::below(u5.clone());
        let above = Predicate::intervals(IntervalSet::new(vec![Interval::open_closed(
            u5,
            Value::UInt(9),
        )]));
        let Predicate::Intervals(joined) = below.union(&above) else {
            panic!("two interval sets union to one")
        };
        assert_eq!(joined.intervals().len(), 2, "got {joined:?}");
        assert!(
            !joined.contains(&Value::UInt(5)),
            "the gap holds: {joined:?}"
        );
    }

    /// Merging a pair exposes the next one, so a run of abutting intervals collapses to a
    /// single interval rather than to a shorter run. The keys are strings, which have no
    /// adjacent value: the crate merges neither, so what collapses the run is
    /// [`canonical_runs`] alone.
    #[test]
    fn a_run_of_abutting_intervals_collapses_to_one() {
        let key = |v: &str| Value::String(v.into());
        let run = Predicate::intervals(IntervalSet::new(vec![
            Interval::unbound_open(key("b")),
            Interval::closed_open(key("b"), key("d")),
            Interval::closed(key("d"), key("f")),
        ]));
        assert_eq!(
            run,
            Predicate::intervals(IntervalSet::new(vec![Interval::unbound_closed(key("f"))]))
        );
    }

    /// Integer runs that touch are one run: `IntervalSet::new` leaves `[3, 4]` and `[5, 5]` as
    /// two intervals when its input is sorted and disjoint, so [`canonical_runs`] joins them.
    #[test]
    fn touching_integer_runs_are_one_interval() {
        let closed = |a: u64, b: u64| Interval::closed(Value::UInt(a), Value::UInt(b));
        let touching = Predicate::intervals(IntervalSet::new(vec![
            closed(0, 1),
            closed(3, 4),
            closed(5, 5),
        ]));
        assert_eq!(
            touching,
            Predicate::intervals(IntervalSet::new(vec![closed(0, 1), closed(3, 5)]))
        );
        let Predicate::Intervals(set) = touching else {
            panic!("an interval predicate")
        };
        assert_eq!(set.intervals().len(), 2, "got {set:?}");
    }

    /// `IntervalSet::new` keeps two equal half-bounded intervals, and the crate's `intersection`
    /// with the type's range then returns two equal finite ones. [`canonical_runs`] rebuilds the set.
    #[test]
    fn equal_half_bounded_intervals_are_one_interval() {
        let below = || Interval::unbound_open(Value::Int(5));
        let doubled = IntervalSet::new(vec![below(), below()]);
        assert_eq!(
            doubled.intervals().len(),
            2,
            "`new` keeps both: {doubled:?}"
        );
        let canonical = Predicate::intervals(doubled);
        assert_eq!(
            canonical,
            Predicate::intervals(IntervalSet::new(vec![below()]))
        );
        let Predicate::Intervals(canonical) = canonical else {
            panic!("an interval predicate")
        };
        assert_eq!(canonical.intervals().len(), 1, "got {canonical:?}");
    }

    /// `[3, 6]` minus `{[0, 1], [3, 4], [5, 5]}` is `{6}`. The crate's `difference` answers the
    /// empty set when it is handed the touching runs unmerged.
    #[test]
    fn minus_a_predicate_built_from_touching_runs_keeps_the_gap() {
        let closed = |a: u64, b: u64| Interval::closed(Value::UInt(a), Value::UInt(b));
        let whole = Predicate::intervals(IntervalSet::new(vec![closed(3, 6)]));
        let touching = Predicate::intervals(IntervalSet::new(vec![
            closed(0, 1),
            closed(3, 4),
            closed(5, 5),
        ]));
        let rest = whole.minus(&touching);
        assert_eq!(
            rest,
            Predicate::intervals(IntervalSet::new(vec![closed(6, 6)]))
        );
        assert!(intervals_contains(&rest, Value::UInt(6)));
    }

    /// `union`, `intersect`, `minus`, `subsumes` and `same_region` over random interval
    /// predicates agree with asking each value of a small domain.
    ///
    /// The predicates are built by [`Predicate::intervals`] from sets that hold touching runs
    /// unmerged, which `IntervalSet::new` keeps apart, and from half-bounded intervals with open
    /// bounds, which the crate does not normalize. Both are inputs on which the crate's own set
    /// operations answer wrongly, so the oracle is enumeration and not the crate.
    #[test]
    fn interval_predicate_operations_agree_with_enumeration() {
        use super::super::interval_sets::test_support::{Key, Lcg, random_set};
        for (key, seed, span) in [
            (Key::UInt, 1, 6),
            (Key::UInt, 2, 12),
            (Key::UInt, 3, 30),
            (Key::Int, 5, 12),
        ] {
            let domain = key.domain(span);
            let mut rng = Lcg(seed);
            for _ in 0..20_000 {
                let a = Predicate::intervals(random_set(&mut rng, span, key));
                let b = Predicate::intervals(random_set(&mut rng, span, key));
                let at = |p: &Predicate, v: &Value| p.contains(v);
                let context = || format!("{key:?}: {a:?} against {b:?}");
                for (name, got, want) in [
                    (
                        "union",
                        a.union(&b),
                        Box::new(|v: &Value| at(&a, v) || at(&b, v)) as Box<dyn Fn(&Value) -> bool>,
                    ),
                    (
                        "intersect",
                        a.intersect(&b),
                        Box::new(|v: &Value| at(&a, v) && at(&b, v)),
                    ),
                    (
                        "minus",
                        a.minus(&b),
                        Box::new(|v: &Value| at(&a, v) && !at(&b, v)),
                    ),
                ] {
                    for v in &domain {
                        assert_eq!(
                            got.contains(v),
                            want(v),
                            "{name} at {v:?}, {}: got {got:?}",
                            context()
                        );
                    }
                }
                let covers = domain.iter().all(|v| !at(&b, v) || at(&a, v));
                assert_eq!(a.subsumes(&b), covers, "subsumes, {}", context());
                let same = domain.iter().all(|v| at(&a, v) == at(&b, v));
                assert_eq!(same_region(&a, &b), same, "same_region, {}", context());
            }
        }
    }

    // Record ∪ Record: cannot push OR through AND, result must be Or([r1, r2]).
    #[test]
    fn union_record_predicates_produces_or() {
        // Neither record subsumes the other: r1 is looser on x, r2 is looser on y.
        // r1 admits {x≤5, y≤3}; r2 admits {x≤3, y≤7}.  Each admits records the
        // other does not, so neither is redundant and the union must be an Or.
        let r1 = record_pred(&[
            ("x", Predicate::at_or_below(Value::UInt(5))),
            ("y", Predicate::at_or_below(Value::UInt(3))),
        ]);
        let r2 = record_pred(&[
            ("x", Predicate::at_or_below(Value::UInt(3))),
            ("y", Predicate::at_or_below(Value::UInt(7))),
        ]);
        let result = r1.union(&r2);
        // Must be an Or — OR cannot be pushed through AND for records.
        assert!(
            matches!(result, Predicate::Or(_)),
            "expected Or, got {result:?}"
        );
        assert_eq!(result.as_bool(), None); // non-trivial
    }

    // Predicate::Or::contains: satisfied when any arm matches, regardless of the others.
    #[test]
    fn or_contains_any_arm_matches() {
        // Or([{a: ≤10}, {b: ≤10}]):
        //   - {a:5, b:20}  → first arm matches (5≤10, b unconstrained in first arm)? No —
        //     Record semantics require ALL fields. So first arm is {a:≤10} only;
        //     use single-field records to keep the test unambiguous.
        // Or([{_0: ≤10}, {_1: ≤10}]):
        //   - {_0:5,  _1:20} → first arm:  5≤10 ✓, _1 absent in arm → only _0 checked → true
        //   - {_0:20, _1:5}  → second arm: 5≤10 ✓                                     → true
        //   - {_0:20, _1:20} → neither arm                                             → false
        let pred = Predicate::Or(vec![
            record_pred(&[("_0", Predicate::at_or_below(Value::UInt(10)))]),
            record_pred(&[("_1", Predicate::at_or_below(Value::UInt(10)))]),
        ]);

        let only_first = Value::Record(HashMap::from([
            ("_0".into(), Value::UInt(5)),
            ("_1".into(), Value::UInt(20)),
        ]));
        let only_second = Value::Record(HashMap::from([
            ("_0".into(), Value::UInt(20)),
            ("_1".into(), Value::UInt(5)),
        ]));
        let neither = Value::Record(HashMap::from([
            ("_0".into(), Value::UInt(20)),
            ("_1".into(), Value::UInt(20)),
        ]));

        assert!(
            pred.contains(&only_first),
            "{only_first:?} should match the first arm"
        );
        assert!(
            pred.contains(&only_second),
            "{only_second:?} should match the second arm"
        );
        assert!(!pred.contains(&neither), "{neither:?} should match no arm");
    }

    #[test]
    fn union_record_or_is_empty_when_both_arms_empty() {
        // Both records are all-False, so the Or is effectively empty.
        let r1 = record_pred(&[("a", Predicate::False), ("b", Predicate::False)]);
        let r2 = record_pred(&[("a", Predicate::False), ("b", Predicate::False)]);
        let result = r1.union(&r2);
        assert_eq!(result.as_bool(), Some(false));
    }

    // ── Predicate::subsumes ───────────────────────────────────────────────────

    // True subsumes everything; nothing other than True subsumes True.
    #[test]
    fn subsumes_true_subsumes_all() {
        assert!(Predicate::True.subsumes(&Predicate::True));
        assert!(Predicate::True.subsumes(&Predicate::False));
        assert!(Predicate::True.subsumes(&Predicate::at_or_below(Value::UInt(5))));
    }

    #[test]
    fn subsumes_non_true_does_not_subsume_true() {
        assert!(!Predicate::False.subsumes(&Predicate::True));
        assert!(!Predicate::at_or_below(Value::UInt(5)).subsumes(&Predicate::True));
    }

    // False (empty set) is subsumed by everything; it only subsumes itself.
    #[test]
    fn subsumes_everything_subsumes_false() {
        assert!(Predicate::False.subsumes(&Predicate::False));
        assert!(Predicate::True.subsumes(&Predicate::False));
        assert!(Predicate::at_or_below(Value::UInt(0)).subsumes(&Predicate::False));
    }

    #[test]
    fn subsumes_false_does_not_subsume_nonempty() {
        assert!(!Predicate::False.subsumes(&Predicate::True));
        assert!(!Predicate::False.subsumes(&Predicate::at_or_below(Value::UInt(3))));
    }

    // Prefixes: ≤ a ⊇ ≤ b iff a >= b.
    #[test]
    fn subsumes_at_or_below_looser_subsumes_tighter() {
        assert!(
            Predicate::at_or_below(Value::UInt(7))
                .subsumes(&Predicate::at_or_below(Value::UInt(3)))
        );
    }

    #[test]
    fn subsumes_at_or_below_equal_bounds() {
        assert!(
            Predicate::at_or_below(Value::UInt(5))
                .subsumes(&Predicate::at_or_below(Value::UInt(5)))
        );
    }

    #[test]
    fn subsumes_at_or_below_tighter_does_not_subsume_looser() {
        assert!(
            !Predicate::at_or_below(Value::UInt(3))
                .subsumes(&Predicate::at_or_below(Value::UInt(7)))
        );
    }

    // A prefix vs a point set.
    #[test]
    fn subsumes_at_or_below_subsumes_contained_interval_set() {
        // [0,10] ⊇ {3,7}: both points are <= 10.
        let s = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![3, 7])));
        assert!(Predicate::at_or_below(Value::UInt(10)).subsumes(&s));
    }

    #[test]
    fn subsumes_at_or_below_does_not_subsume_escaping_interval_set() {
        // [0,5] ⊉ {3,7}: 7 > 5.
        let s = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![3, 7])));
        assert!(!Predicate::at_or_below(Value::UInt(5)).subsumes(&s));
    }

    #[test]
    fn subsumes_interval_set_does_not_subsume_at_or_below() {
        // {3,7} ⊉ [0,10]: the prefix holds 0, which the set does not.
        let s = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![3, 7])));
        assert!(!s.subsumes(&Predicate::at_or_below(Value::UInt(10))));
    }

    // Intervals vs Intervals.
    #[test]
    fn subsumes_interval_superset_subsumes_subset() {
        // {1,2,3,4} ⊇ {2,3}.
        let big = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![1, 2, 3, 4])));
        let small = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![2, 3])));
        assert!(big.subsumes(&small));
        assert!(!small.subsumes(&big));
    }

    #[test]
    fn subsumes_equal_interval_sets() {
        let a = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![1, 2, 3])));
        let b = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![1, 2, 3])));
        assert!(a.subsumes(&b));
        assert!(b.subsumes(&a));
    }

    #[test]
    fn subsumes_disjoint_interval_sets_neither_subsumes() {
        let a = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![1, 2])));
        let b = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![3, 4])));
        assert!(!a.subsumes(&b));
        assert!(!b.subsumes(&a));
    }

    // Record: field-by-field AND semantics.
    #[test]
    fn subsumes_record_field_by_field() {
        // {x: ≤10, y: ≤10} ⊇ {x: ≤5, y: ≤3}: both fields are looser in self.
        let big = record_pred(&[
            ("x", Predicate::at_or_below(Value::UInt(10))),
            ("y", Predicate::at_or_below(Value::UInt(10))),
        ]);
        let small = record_pred(&[
            ("x", Predicate::at_or_below(Value::UInt(5))),
            ("y", Predicate::at_or_below(Value::UInt(3))),
        ]);
        assert!(big.subsumes(&small));
        assert!(!small.subsumes(&big));
    }

    #[test]
    fn subsumes_record_incomparable_fields() {
        // {x: ≤5, y: ≤10}: x-field is tighter than r2, y-field is looser.
        // Neither record subsumes the other.
        let r1 = record_pred(&[
            ("x", Predicate::at_or_below(Value::UInt(5))),
            ("y", Predicate::at_or_below(Value::UInt(10))),
        ]);
        let r2 = record_pred(&[
            ("x", Predicate::at_or_below(Value::UInt(10))),
            ("y", Predicate::at_or_below(Value::UInt(5))),
        ]);
        assert!(!r1.subsumes(&r2));
        assert!(!r2.subsumes(&r1));
    }

    #[test]
    fn subsumes_record_with_true_field_subsumes_anything_in_that_field() {
        // {x: True, y: ≤3} ⊇ {x: ≤7, y: ≤3}: True subsumes any x predicate.
        let big = record_pred(&[
            ("x", Predicate::True),
            ("y", Predicate::at_or_below(Value::UInt(3))),
        ]);
        let small = record_pred(&[
            ("x", Predicate::at_or_below(Value::UInt(7))),
            ("y", Predicate::at_or_below(Value::UInt(3))),
        ]);
        assert!(big.subsumes(&small));
        assert!(!small.subsumes(&big));
    }

    // Or: union subsumes `other` if any arm does; self subsumes a union iff it
    // subsumes every arm.
    #[test]
    fn subsumes_or_any_arm_suffices() {
        // Two componentwise predicates differing in both fields, and neither inside the other, stay
        // two arms.
        let arm_a = record_pred(&[
            ("x", Predicate::at_or_below(Value::UInt(10))),
            ("y", Predicate::at_or_below(Value::UInt(10))),
        ]);
        let arm_b = record_pred(&[("x", uint_intervals(&[20])), ("y", uint_intervals(&[20]))]);
        let or_rec = arm_a.union(&arm_b);
        assert!(
            matches!(&or_rec, Predicate::Or(arms) if arms.len() == 2),
            "{or_rec:?}"
        );
        // The first arm covers the target on its own.
        let target = record_pred(&[
            ("x", Predicate::at_or_below(Value::UInt(5))),
            ("y", Predicate::at_or_below(Value::UInt(5))),
        ]);
        assert!(or_rec.subsumes(&target));
    }

    #[test]
    fn subsumes_value_must_subsume_all_or_arms() {
        // ≤10 ⊇ Or([≤3, ≤7]) because 10 >= both 3 and 7.
        let or_pred =
            Predicate::at_or_below(Value::UInt(3)).union(&Predicate::at_or_below(Value::UInt(7)));
        assert!(Predicate::at_or_below(Value::UInt(10)).subsumes(&or_pred));
    }

    #[test]
    fn subsumes_value_does_not_subsume_or_if_any_arm_escapes() {
        // ≤5 ⊉ Or([≤3, ≤7]) because the ≤7 arm extends beyond 5.
        let or_pred =
            Predicate::at_or_below(Value::UInt(3)).union(&Predicate::at_or_below(Value::UInt(7)));
        assert!(!Predicate::at_or_below(Value::UInt(5)).subsumes(&or_pred));
    }

    #[test]
    fn subsumes_record_with_interval_and_true_field_subsumes_itself() {
        // Record({"_0": Intervals((-∞,1)), "_1": True}) should subsume itself,
        // and unioning it with itself should collapse back to the original predicate
        // rather than producing Or([pred, pred]).
        let pred = record_pred(&[
            (
                "_0",
                Predicate::Intervals(IntervalSet::new(vec![Interval::unbound_open(Value::UInt(
                    1,
                ))])),
            ),
            ("_1", Predicate::True),
        ]);
        assert!(pred.subsumes(&pred), "a predicate must subsume itself");
        let union_result = pred.union(&pred);
        assert_eq!(
            union_result, pred,
            "unioning a predicate with itself should return the same predicate, got {union_result:?}"
        );
    }

    // ── Predicate::minus ─────────────────────────────────────────────────────

    #[test]
    fn minus_p_minus_false_is_identity() {
        let p = Predicate::at_or_below(Value::UInt(5));
        assert_eq!(p.minus(&Predicate::False), p.clone());
        assert_eq!(Predicate::True.minus(&Predicate::False), Predicate::True);
        assert_eq!(Predicate::False.minus(&Predicate::False), Predicate::False);
    }

    #[test]
    fn minus_p_minus_true_is_false() {
        assert_eq!(
            Predicate::at_or_below(Value::UInt(5)).minus(&Predicate::True),
            Predicate::False
        );
        assert_eq!(Predicate::True.minus(&Predicate::True), Predicate::False);
    }

    #[test]
    fn minus_false_minus_anything_is_false() {
        assert_eq!(
            Predicate::False.minus(&Predicate::at_or_below(Value::UInt(5))),
            Predicate::False
        );
        assert_eq!(Predicate::False.minus(&Predicate::True), Predicate::False);
    }

    #[test]
    fn minus_intervals_minus_overlapping_intervals_removes_overlap() {
        // {[1,5]} ∖ {[2,3]} = {[1,1]} ∪ {[4,5]}
        let a =
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![1, 2, 3, 4, 5])));
        let b = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![2, 3])));
        let result = a.minus(&b);
        assert!(result.contains(&Value::UInt(1)));
        assert!(!result.contains(&Value::UInt(2)));
        assert!(!result.contains(&Value::UInt(3)));
        assert!(result.contains(&Value::UInt(4)));
        assert!(result.contains(&Value::UInt(5)));
    }

    #[test]
    fn minus_intervals_minus_superset_is_false() {
        // {[1,2]} ∖ {[1,3]} = ∅
        let a = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![1, 2])));
        let b = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![1, 2, 3])));
        assert_eq!(a.minus(&b), Predicate::False);
    }

    #[test]
    fn minus_intervals_minus_disjoint_is_unchanged() {
        // {[1,3]} ∖ {[5,7]} = {[1,3]}
        let a = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![1, 2, 3])));
        let b = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![5, 6, 7])));
        let result = a.minus(&b);
        assert!(result.contains(&Value::UInt(1)));
        assert!(result.contains(&Value::UInt(3)));
        assert!(!result.contains(&Value::UInt(5)));
    }

    #[test]
    fn minus_intervals_minus_at_or_below() {
        // {[1,5]} ∖ (-∞,3] = {[4,5]}
        let a =
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![1, 2, 3, 4, 5])));
        let result = a.minus(&Predicate::at_or_below(Value::UInt(3)));
        assert!(!result.contains(&Value::UInt(1)));
        assert!(!result.contains(&Value::UInt(3)));
        assert!(result.contains(&Value::UInt(4)));
        assert!(result.contains(&Value::UInt(5)));
        assert!(!result.contains(&Value::UInt(6)));
    }

    #[test]
    fn minus_at_or_below_minus_intervals_removes_overlap() {
        // (-∞,10] ∖ {[3,5]} = (-∞,2] ∪ {[6,10]}
        let intervals =
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![3, 4, 5])));
        let result = Predicate::at_or_below(Value::UInt(10)).minus(&intervals);
        assert!(result.contains(&Value::UInt(1)));
        assert!(!result.contains(&Value::UInt(3)));
        assert!(!result.contains(&Value::UInt(5)));
        assert!(result.contains(&Value::UInt(6)));
        assert!(result.contains(&Value::UInt(10)));
        assert!(!result.contains(&Value::UInt(11)));
    }

    #[test]
    fn minus_at_or_below_minus_same_is_false() {
        // (-∞,5] ∖ (-∞,5] = ∅
        let p = Predicate::at_or_below(Value::UInt(5));
        assert_eq!(p.minus(&p.clone()), Predicate::False);
    }

    #[test]
    fn minus_at_or_below_minus_smaller_is_open_interval() {
        // (-∞,5] ∖ (-∞,3] = (3,5] — contains 4, 5 but not 3 or 6.
        let result =
            Predicate::at_or_below(Value::UInt(5)).minus(&Predicate::at_or_below(Value::UInt(3)));
        assert!(!result.contains(&Value::UInt(3)));
        assert!(result.contains(&Value::UInt(4)));
        assert!(result.contains(&Value::UInt(5)));
        assert!(!result.contains(&Value::UInt(6)));
    }

    #[test]
    fn minus_at_or_below_minus_larger_is_false() {
        // (-∞,3] ∖ (-∞,5] = ∅
        let result =
            Predicate::at_or_below(Value::UInt(3)).minus(&Predicate::at_or_below(Value::UInt(5)));
        assert_eq!(result, Predicate::False);
    }

    #[test]
    fn minus_true_minus_intervals_is_complement() {
        // U ∖ {[0,5]} = (5,∞)
        let s =
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2, 3, 4, 5])));
        let result = Predicate::True.minus(&s);
        assert!(!result.contains(&Value::UInt(3)));
        assert!(result.contains(&Value::UInt(100)));
    }

    /// Subtracting a record that admits nothing removes nothing.
    ///
    /// A record's fields are an AND, so `{a: [2], b: False}` admits nothing however much
    /// its `a` field admits. Subtracting field by field into a single record instead takes
    /// `a = 2` out of the minuend, which no row of the subtrahend ever held.
    #[test]
    fn minus_record_minus_an_empty_record_keeps_every_row() {
        let a = record_pred(&[
            (
                "a",
                Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![1, 2, 3]))),
            ),
            ("b", Predicate::True),
        ]);
        let b = record_pred(&[
            (
                "a",
                Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![2]))),
            ),
            ("b", Predicate::False),
        ]);
        assert_eq!(a.minus(&b), a);
    }

    /// A record less a record is one record per field, and each row the subtrahend does
    /// not hold survives — including a row that agrees with it in some fields but not all.
    #[test]
    fn minus_record_minus_record_keeps_the_rows_the_subtrahend_never_held() {
        let pt = |k: u64| Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![k])));
        let pair = |x: u64, y: u64| {
            Value::Record(
                [("a".into(), Value::UInt(x)), ("b".into(), Value::UInt(y))]
                    .into_iter()
                    .collect(),
            )
        };
        let all = record_pred(&[("a", pt(0).union(&pt(1))), ("b", pt(0).union(&pt(1)))]);
        let taken = record_pred(&[("a", pt(1)), ("b", pt(1))]);
        let left = all.minus(&taken);
        let held: Vec<(u64, u64)> = (0..2)
            .flat_map(|x| (0..2).map(move |y| (x, y)))
            .filter(|(x, y)| left.contains(&pair(*x, *y)))
            .collect();
        assert_eq!(held, vec![(0, 0), (0, 1), (1, 0)]);
    }

    /// Two records differing in one field are one record, so a difference that fragments
    /// into several does not stay fragmented where it need not.
    #[test]
    fn union_of_two_records_differing_in_one_field_is_one_record() {
        let pt = |k: u64| Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![k])));
        let left = record_pred(&[("a", pt(0)), ("b", Predicate::True)]);
        let right = record_pred(&[("a", pt(1)), ("b", Predicate::True)]);
        assert_eq!(
            left.union(&right),
            record_pred(&[("a", pt(0).union(&pt(1))), ("b", Predicate::True)])
        );
    }

    #[test]
    fn minus_or_distributes_over_arms() {
        // Or([{1,2}, {4,5}]) ∖ {2} = Or([{1}, {4,5}])
        let or_pred = Predicate::Or(vec![
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![1, 2]))),
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![4, 5]))),
        ]);
        let result = or_pred.minus(&Predicate::from_column_value(&Tile::Scalar(
            ColumnValue::UInts(vec![2]),
        )));
        assert!(result.contains(&Value::UInt(1)));
        assert!(!result.contains(&Value::UInt(2)));
        assert!(result.contains(&Value::UInt(4)));
        assert!(result.contains(&Value::UInt(5)));
    }

    #[test]
    fn minus_p_minus_or_subtracts_all_arms() {
        // {[1,5]} ∖ Or([{2}, {4}]) = {1,3,5}
        let a =
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![1, 2, 3, 4, 5])));
        let or_b = Predicate::Or(vec![
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![2]))),
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![4]))),
        ]);
        let result = a.minus(&or_b);
        assert!(result.contains(&Value::UInt(1)));
        assert!(!result.contains(&Value::UInt(2)));
        assert!(result.contains(&Value::UInt(3)));
        assert!(!result.contains(&Value::UInt(4)));
        assert!(result.contains(&Value::UInt(5)));
    }

    // ── Predicate::is_applicable_to ───────────────────────────────────────────

    fn uint_ext() -> Extent {
        Extent::Base(BaseType::UInt)
    }

    fn str_ext() -> Extent {
        Extent::Base(BaseType::String)
    }

    fn unit_ext() -> Extent {
        Extent::Base(BaseType::Unit)
    }

    fn record_ext(fields: &[(&str, Extent)]) -> Extent {
        Extent::Record(
            fields
                .iter()
                .map(|(k, e)| (SmolStr::from(*k), e.clone()))
                .collect(),
        )
    }

    fn int_intervals(values: &[i64]) -> Predicate {
        Predicate::from_column_value(&Tile::Scalar(ColumnValue::Ints(values.to_vec())))
    }

    fn uint_intervals(values: &[u64]) -> Predicate {
        Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(values.to_vec())))
    }

    #[test]
    fn applicable_true_to_any_extent() {
        assert!(Predicate::True.is_applicable_to(&int()));
        assert!(Predicate::True.is_applicable_to(&bool_ext()));
        assert!(Predicate::True.is_applicable_to(&str_ext()));
        assert!(Predicate::True.is_applicable_to(&unit_ext()));
        assert!(Predicate::True.is_applicable_to(&range(4)));
        assert!(Predicate::True.is_applicable_to(&record_ext(&[("x", int())])));
    }

    #[test]
    fn applicable_false_to_any_extent() {
        assert!(Predicate::False.is_applicable_to(&int()));
        assert!(Predicate::False.is_applicable_to(&unit_ext()));
        assert!(Predicate::False.is_applicable_to(&record_ext(&[("x", int())])));
    }

    #[test]
    fn applicable_at_or_below_int_to_int_extent() {
        assert!(Predicate::at_or_below(Value::Int(5)).is_applicable_to(&int()));
    }

    #[test]
    fn applicable_at_or_below_uint_to_uint_extent() {
        assert!(Predicate::at_or_below(Value::UInt(5)).is_applicable_to(&uint_ext()));
    }

    #[test]
    fn applicable_at_or_below_uint_to_uint_range_extent() {
        assert!(Predicate::at_or_below(Value::UInt(3)).is_applicable_to(&range(10)));
    }

    #[test]
    fn applicable_at_or_below_bool_to_bool_extent() {
        assert!(Predicate::at_or_below(Value::Bool(true)).is_applicable_to(&bool_ext()));
    }

    #[test]
    fn applicable_at_or_below_string_to_string_extent() {
        assert!(Predicate::at_or_below(Value::String("z".into())).is_applicable_to(&str_ext()));
    }

    #[test]
    fn applicable_at_or_below_int_rejects_bool_extent() {
        assert!(!Predicate::at_or_below(Value::Int(5)).is_applicable_to(&bool_ext()));
    }

    #[test]
    fn applicable_at_or_below_int_rejects_uint_extent() {
        assert!(!Predicate::at_or_below(Value::Int(5)).is_applicable_to(&uint_ext()));
    }

    #[test]
    fn applicable_at_or_below_int_rejects_record_extent() {
        assert!(
            !Predicate::at_or_below(Value::Int(5)).is_applicable_to(&record_ext(&[("x", int())]))
        );
    }

    #[test]
    fn applicable_int_intervals_to_int_extent() {
        assert!(int_intervals(&[1, 2, 3]).is_applicable_to(&int()));
    }

    #[test]
    fn applicable_uint_intervals_to_uint_extent() {
        assert!(uint_intervals(&[0, 1]).is_applicable_to(&uint_ext()));
    }

    #[test]
    fn applicable_uint_intervals_to_uint_range_extent() {
        assert!(uint_intervals(&[0, 1]).is_applicable_to(&range(4)));
    }

    #[test]
    fn applicable_int_intervals_rejects_bool_extent() {
        assert!(!int_intervals(&[0, 1]).is_applicable_to(&bool_ext()));
    }

    #[test]
    fn applicable_int_intervals_rejects_record_extent() {
        assert!(!int_intervals(&[1]).is_applicable_to(&record_ext(&[("x", int())])));
    }

    #[test]
    fn applicable_empty_intervals_to_any_extent() {
        // False (empty intervals) is applicable everywhere.
        assert_eq!(uint_intervals(&[]), Predicate::False);
        assert!(Predicate::False.is_applicable_to(&int()));
        assert!(Predicate::False.is_applicable_to(&record_ext(&[("x", int())])));
    }

    #[test]
    fn applicable_record_predicate_to_matching_record_extent() {
        let pred = Predicate::Record(
            [
                ("x".into(), Predicate::True),
                ("y".into(), Predicate::False),
            ]
            .into(),
        );
        assert!(pred.is_applicable_to(&record_ext(&[("x", int()), ("y", bool_ext())])));
    }

    #[test]
    fn applicable_record_predicate_with_typed_fields() {
        let pred = Predicate::Record([("n".into(), int_intervals(&[1, 2]))].into());
        assert!(pred.is_applicable_to(&record_ext(&[("n", int())])));
    }

    #[test]
    fn applicable_record_predicate_rejects_missing_key() {
        let pred = Predicate::Record([("x".into(), Predicate::True)].into());
        // Record extent has "x" and "y" but the predicate only covers "x".
        assert!(!pred.is_applicable_to(&record_ext(&[("x", int()), ("y", int())])));
    }

    #[test]
    fn applicable_record_predicate_rejects_wrong_field_type() {
        // "x" field predicate is an Int interval but the extent says Bool.
        let pred = Predicate::Record([("x".into(), int_intervals(&[1]))].into());
        assert!(!pred.is_applicable_to(&record_ext(&[("x", bool_ext())])));
    }

    #[test]
    fn applicable_record_predicate_rejects_scalar_extent() {
        let pred = Predicate::Record([("x".into(), Predicate::True)].into());
        assert!(!pred.is_applicable_to(&int()));
    }

    #[test]
    fn applicable_or_all_arms_compatible() {
        let pred = Predicate::Or(vec![int_intervals(&[1]), int_intervals(&[3])]);
        assert!(pred.is_applicable_to(&int()));
    }

    #[test]
    fn applicable_or_rejects_when_any_arm_incompatible() {
        // One arm is an Int interval, the other is a UInt interval — mismatch against int().
        let pred = Predicate::Or(vec![int_intervals(&[1]), uint_intervals(&[2])]);
        assert!(!pred.is_applicable_to(&int()));
    }

    // ── Predicate::Union ──────────────────────────────────────────────────────

    fn union_ext() -> Extent {
        Extent::Union(TagMap::from_positional(vec![int(), bool_ext()]))
    }

    fn union_pred(p0: Predicate, p1: Predicate) -> Predicate {
        Predicate::over_every_tag(TagMap::from_positional(vec![p0, p1]))
    }

    fn union_val(tag: usize, inner: Value) -> Value {
        Value::Union {
            tag: FieldKey::Index(tag),
            inner: Box::new(inner),
        }
    }

    /// A union predicate names some tags and says with `rest` what every other admits, so a
    /// point, its complement and their combination are exact without the domain's tag list.
    #[test]
    fn a_union_predicate_is_exact_over_tags_it_does_not_name() {
        let one = Predicate::point(union_val(0, Value::Int(1)));
        assert!(one.contains(&union_val(0, Value::Int(1))));
        assert!(!one.contains(&union_val(0, Value::Int(2))));
        assert!(!one.contains(&union_val(1, Value::Int(1))));
        let rest = Predicate::True.minus(&one);
        assert!(!rest.contains(&union_val(0, Value::Int(1))));
        assert!(rest.contains(&union_val(0, Value::Int(2))));
        assert!(rest.contains(&union_val(1, Value::Int(1))));
        assert!(
            rest.contains(&union_val(7, Value::Int(1))),
            "a tag neither names: {rest:?}"
        );
        assert_eq!(rest.union(&one), Predicate::True);
        assert_eq!(rest.intersect(&one), Predicate::False);
        assert!(rest.is_applicable_to(&union_ext()));
        // A column naming one tag and a statement over both combine without a tag-set match.
        let column = Predicate::from_column_value(&Tile::positional_union(
            &[0],
            vec![Tile::Scalar(ColumnValue::Ints(vec![1]))],
        ));
        let statement = union_pred(int_intervals(&[1, 2]), Predicate::True);
        assert!(statement.subsumes(&column));
        assert!(!column.subsumes(&statement));
        assert_eq!(
            statement.minus(&column),
            union_pred(int_intervals(&[2]), Predicate::True)
        );
    }

    /// A path through a union-typed level is spelled the way that level's own statements
    /// are, so it applies to the level and meets its statements.
    #[test]
    fn a_union_key_path_is_spelled_as_its_levels_statements() {
        let row = Predicate::exactly(&[union_val(0, Value::Int(1))]);
        assert!(row.is_applicable_to(&union_ext()), "{row:?}");
        let stated = union_pred(Predicate::True, Predicate::False);
        assert!(row.minus(&stated).is_false(), "{:?}", row.minus(&stated));
    }

    /// A predicate built over every tag of its domain is `True` when every tag is.
    #[test]
    fn a_union_over_every_tag_all_true_is_true() {
        assert_eq!(
            union_pred(Predicate::True, Predicate::True),
            Predicate::True
        );
        assert_eq!(
            union_pred(Predicate::False, Predicate::False),
            Predicate::False
        );
    }

    #[test]
    fn union_from_column_value_empty_tags_is_false() {
        let cv = Tile::positional_union(
            &[],
            vec![
                Tile::Scalar(ColumnValue::Ints(vec![])),
                Tile::Scalar(ColumnValue::Bools(Vec::new())),
            ],
        );
        assert_eq!(Predicate::from_column_value(&cv), Predicate::False);
    }

    #[test]
    fn union_from_column_value_builds_per_variant_predicate() {
        let cv = Tile::positional_union(
            &[0, 1, 0],
            vec![
                Tile::Scalar(ColumnValue::Ints(vec![1, 3])),
                Tile::Scalar(ColumnValue::Ints(vec![7])),
            ],
        );
        let pred = Predicate::from_column_value(&cv);
        assert!(matches!(pred, Predicate::Union { ref tags, .. } if tags.len() == 2));
        // Tag-0 predicate admits 1 and 3 but not 7.
        assert!(pred.contains(&union_val(0, Value::Int(1))));
        assert!(pred.contains(&union_val(0, Value::Int(3))));
        assert!(!pred.contains(&union_val(0, Value::Int(7))));
        // Tag-1 predicate admits 7 but not 1.
        assert!(pred.contains(&union_val(1, Value::Int(7))));
        assert!(!pred.contains(&union_val(1, Value::Int(1))));
    }

    #[test]
    fn union_as_bool_all_true_is_true() {
        assert_eq!(
            union_pred(Predicate::True, Predicate::True).as_bool(),
            Some(true)
        );
    }

    #[test]
    fn union_as_bool_all_false_is_false() {
        assert_eq!(
            union_pred(Predicate::False, Predicate::False).as_bool(),
            Some(false)
        );
    }

    #[test]
    fn union_as_bool_mixed_is_none() {
        assert_eq!(
            union_pred(Predicate::True, Predicate::False).as_bool(),
            None
        );
    }

    #[test]
    fn union_as_bool_interval_variant_is_none() {
        assert_eq!(
            union_pred(Predicate::True, int_intervals(&[1])).as_bool(),
            None
        );
    }

    #[test]
    fn union_contains_matching_tag_and_inner() {
        let pred = union_pred(int_intervals(&[5]), Predicate::True);
        assert!(pred.contains(&union_val(0, Value::Int(5))));
    }

    #[test]
    fn union_contains_rejects_wrong_inner() {
        let pred = union_pred(int_intervals(&[5]), Predicate::True);
        assert!(!pred.contains(&union_val(0, Value::Int(9))));
    }

    #[test]
    fn union_contains_dispatches_by_tag() {
        // Tag 1 is Predicate::True so any inner is accepted; tag 0 is False so nothing is.
        let pred = union_pred(Predicate::False, Predicate::True);
        assert!(!pred.contains(&union_val(0, Value::Int(0))));
        assert!(pred.contains(&union_val(1, Value::Int(99))));
    }

    #[test]
    fn union_contains_rejects_non_union_value() {
        let pred = union_pred(int_intervals(&[0]), Predicate::True);
        assert!(!pred.contains(&Value::Int(0)));
    }

    #[test]
    fn union_subsumes_element_wise_both_true() {
        let broad = union_pred(Predicate::True, Predicate::True);
        let narrow = union_pred(int_intervals(&[1, 2]), int_intervals(&[3]));
        assert!(broad.subsumes(&narrow));
        assert!(!narrow.subsumes(&broad));
    }

    #[test]
    fn union_subsumes_identical_predicates() {
        let pred = union_pred(int_intervals(&[1]), int_intervals(&[2]));
        assert!(pred.subsumes(&pred));
    }

    #[test]
    fn union_does_not_subsume_when_one_variant_larger() {
        let a = union_pred(int_intervals(&[1]), Predicate::True);
        let b = union_pred(Predicate::True, Predicate::True);
        // a's tag-0 predicate is narrower than b's, so a does not subsume b.
        assert!(!a.subsumes(&b));
    }

    #[test]
    fn union_intersect_element_wise() {
        let a = union_pred(int_intervals(&[1, 2, 3]), int_intervals(&[10, 20]));
        let b = union_pred(int_intervals(&[2, 3, 4]), int_intervals(&[20, 30]));
        let result = a.intersect(&b);
        // Tag-0: {1,2,3} ∩ {2,3,4} = {2,3}
        assert!(result.contains(&union_val(0, Value::Int(2))));
        assert!(result.contains(&union_val(0, Value::Int(3))));
        assert!(!result.contains(&union_val(0, Value::Int(1))));
        assert!(!result.contains(&union_val(0, Value::Int(4))));
        // Tag-1: {10,20} ∩ {20,30} = {20}
        assert!(result.contains(&union_val(1, Value::Int(20))));
        assert!(!result.contains(&union_val(1, Value::Int(10))));
    }

    #[test]
    fn union_intersect_with_false_variant_yields_false_variant() {
        let a = union_pred(int_intervals(&[1]), Predicate::True);
        let b = union_pred(Predicate::False, Predicate::True);
        let result = a.intersect(&b);
        assert!(!result.contains(&union_val(0, Value::Int(1))));
        assert!(result.contains(&union_val(1, Value::Int(42))));
    }

    #[test]
    fn union_minus_element_wise() {
        let a = union_pred(int_intervals(&[1, 2, 3]), int_intervals(&[10, 20]));
        let b = union_pred(int_intervals(&[2]), int_intervals(&[10]));
        let result = a.minus(&b);
        // Tag-0: {1,2,3} ∖ {2} = {1,3}
        assert!(result.contains(&union_val(0, Value::Int(1))));
        assert!(!result.contains(&union_val(0, Value::Int(2))));
        assert!(result.contains(&union_val(0, Value::Int(3))));
        // Tag-1: {10,20} ∖ {10} = {20}
        assert!(!result.contains(&union_val(1, Value::Int(10))));
        assert!(result.contains(&union_val(1, Value::Int(20))));
    }

    #[test]
    fn union_minus_false_leaves_original() {
        let a = union_pred(int_intervals(&[5]), int_intervals(&[6]));
        let b = union_pred(Predicate::False, Predicate::False);
        let result = a.minus(&b);
        assert!(result.contains(&union_val(0, Value::Int(5))));
        assert!(result.contains(&union_val(1, Value::Int(6))));
    }

    #[test]
    fn union_method_element_wise() {
        let a = union_pred(int_intervals(&[1, 2]), int_intervals(&[10]));
        let b = union_pred(int_intervals(&[3, 4]), int_intervals(&[20]));
        let result = a.union(&b);
        // Tag-0: {1,2} ∪ {3,4} = {1,2,3,4}
        for v in [1, 2, 3, 4] {
            assert!(result.contains(&union_val(0, Value::Int(v))));
        }
        assert!(!result.contains(&union_val(0, Value::Int(5))));
        // Tag-1: {10} ∪ {20} = {10,20}
        assert!(result.contains(&union_val(1, Value::Int(10))));
        assert!(result.contains(&union_val(1, Value::Int(20))));
    }

    #[test]
    fn union_method_with_true_yields_true_per_variant() {
        let a = union_pred(int_intervals(&[1]), Predicate::False);
        let b = union_pred(Predicate::True, Predicate::False);
        let result = a.union(&b);
        assert!(result.contains(&union_val(0, Value::Int(999))));
        assert!(!result.contains(&union_val(1, Value::Int(1))));
    }

    #[test]
    fn applicable_union_predicate_to_matching_union_extent() {
        let pred = union_pred(Predicate::True, Predicate::False);
        assert!(pred.is_applicable_to(&union_ext()));
    }

    #[test]
    fn applicable_union_predicate_with_typed_variants() {
        let pred = union_pred(int_intervals(&[1, 2]), Predicate::True);
        assert!(pred.is_applicable_to(&union_ext()));
    }

    #[test]
    fn applicable_union_predicate_rejects_scalar_extent() {
        let pred = union_pred(int_intervals(&[1]), Predicate::True);
        assert!(!pred.is_applicable_to(&int()));
    }

    /// A predicate covering **fewer** arms than the extent is applicable: variant
    /// width subtyping says the uncovered tags simply cannot occur, so there is
    /// nothing to constrain for them. Requiring equal arm counts would reject a
    /// legal subtype.
    #[test]
    fn applicable_union_predicate_accepts_a_subset_of_the_extents_arms() {
        let pred = union_pred(Predicate::True, Predicate::True);
        let three_arm_ext = Extent::Union(TagMap::from_positional(vec![int(), bool_ext(), int()]));
        assert!(pred.is_applicable_to(&three_arm_ext));
    }

    /// The converse is rejected: a predicate constraining a tag the extent does
    /// not carry cannot apply, because that arm has no extent to be checked
    /// against.
    #[test]
    fn applicable_union_predicate_rejects_a_tag_the_extent_lacks() {
        let pred = Predicate::tagged(
            TagMap::from_arms(vec![(FieldKey::Name("nope".into()), Predicate::True)]),
            false,
        );
        let ext = Extent::Union(TagMap::from_positional(vec![int(), bool_ext()]));
        assert!(!pred.is_applicable_to(&ext));
    }

    #[test]
    fn applicable_union_predicate_rejects_wrong_variant_type() {
        // Tag-0 predicate is an Int interval but the extent says Bool for tag 0.
        let pred = union_pred(int_intervals(&[1]), Predicate::True);
        let swapped = Extent::Union(TagMap::from_positional(vec![bool_ext(), int()]));
        assert!(!pred.is_applicable_to(&swapped));
    }

    // ── integer fast paths ────────────────────────────────────────────────────

    /// An integer column's predicate is the one the generic `Value` path builds, for unsigned and
    /// signed columns: random ones with duplicates, adjacent runs and gaps, the greatest and least
    /// of each type, where a run cannot extend, and no values.
    #[test]
    fn from_column_value_of_an_integer_column_agrees_with_the_value_path() {
        use super::super::interval_sets::test_support::Lcg;
        let unsigned = |v: Vec<u64>| {
            assert_eq!(
                Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(v.clone()))),
                vec_to_predicate(&v),
                "{v:?}"
            );
        };
        let signed = |v: Vec<i64>| {
            assert_eq!(
                Predicate::from_column_value(&Tile::Scalar(ColumnValue::Ints(v.clone()))),
                vec_to_predicate(&v),
                "{v:?}"
            );
        };
        let mut rng = Lcg(11);
        for span in [4u64, 16, 200] {
            for _ in 0..500 {
                let count = rng.next(40) as usize;
                unsigned((0..count).map(|_| rng.next(span)).collect());
                signed(
                    (0..count)
                        .map(|_| rng.next(span) as i64 - span as i64 / 2)
                        .collect(),
                );
            }
        }
        unsigned(vec![u64::MAX, 0, u64::MAX - 1, 1, 7]);
        signed(vec![i64::MAX, i64::MIN, i64::MAX - 1, i64::MIN + 1, 0, -1]);
        unsigned(vec![]);
        assert_eq!(
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![]))),
            Predicate::False
        );
    }
}
