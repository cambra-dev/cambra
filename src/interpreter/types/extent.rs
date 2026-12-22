//! Extent (the runtime type of an operator) and the data-source/sink traits
//! that an [`Extent::DataSourceDomain`] is built around.

use smol_str::SmolStr;
use std::sync::PoisonError;
use std::sync::RwLock;
use std::{collections::HashMap, sync::Arc};

use intervalsets::{Bounding, Interval, IntervalSet};

use crate::ccl::TagMap;
use crate::interpreter::{HasDifference, Predicate, Tile, Value};
use crate::util::fmt_record;

/// An Extent represents the set of values a term can take on (its type).
/// Each operator has an extent that corresponds exactly to its type.
#[derive(Clone)]
pub enum Extent {
    /// A base type (e.g., integer, string, boolean)
    Base(BaseType),
    /// The runtime's own counter: the commit clock's ticks and a source's stream indices, held
    /// as [`Value::UInt`](super::Value::UInt). No CHL value has this type: `Type::Txn` and
    /// `Type::DataSource` are subtypes only of themselves, so their keys never meet a number,
    /// and a guard over them keeps the clamp at 0 that the value type gives it.
    UInt,
    /// A function type: domain -> codomain
    Function {
        domain: Box<Extent>,
        codomain: Box<Extent>,
    },
    /// A record type: map of field names to their extents
    Record(HashMap<SmolStr, Extent>),
    /// A union type: one of several possible extents
    Union(TagMap<Extent>),
    /// The positions of a list, an interval set of indices. Its keys are `Int`s: the indices the
    /// set holds are the list's, and every other `Int` is a key the list does not hold
    /// (`src/interpreter/design-operators.md`, "List indices as keys and as values"). The extent
    /// of a value of a range type is `Int` ([`Extent::as_values`]).
    ///
    /// Created from a CCL `UIntRange(n)` type as the full set `0..n`, and
    /// shrunk directly as individual elements or sub-intervals are released. The bound of a
    /// range whose length each value carries is the unbounded set `0..` ([`Extent::all_indices`]).
    UIntRange(IntervalSet<u64>),
    DataSourceDomain(Arc<RwLock<dyn DataSourceDomainExtentImpl>>),
    /// A restricted extent: wraps another extent with a restriction predicate.
    Restricted {
        base: Box<Extent>,
        // shared-state-ok: part of the extent *value*, shared with its own clones so
        // a release narrows every view of one extent. Extents are types, not operators.
        restriction: Arc<RwLock<Restriction>>,
    },
}

impl PartialEq for Extent {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Extent::Base(t1), Extent::Base(t2)) => t1 == t2,
            (Extent::UInt, Extent::UInt) => true,
            (
                Extent::Function {
                    domain: d1,
                    codomain: c1,
                },
                Extent::Function {
                    domain: d2,
                    codomain: c2,
                },
            ) => d1 == d2 && c1 == c2,
            (Extent::Record(a1), Extent::Record(a2)) => a1 == a2,
            (
                Extent::Restricted {
                    base: b1,
                    restriction: r1,
                },
                Extent::Restricted {
                    base: b2,
                    restriction: r2,
                },
            ) => b1 == b2 && Arc::ptr_eq(r1, r2),
            // Union equality is order-sensitive (structural).
            (Extent::Union(u1), Extent::Union(u2)) => u1 == u2,
            (Extent::UIntRange(s1), Extent::UIntRange(s2)) => s1 == s2,
            (Extent::DataSourceDomain(d1), Extent::DataSourceDomain(d2)) => {
                Arc::ptr_eq(d1, d2) || {
                    let left = d1
                        .read()
                        .unwrap_or_else(PoisonError::into_inner)
                        .get_id()
                        .to_owned();
                    left == d2.read().unwrap_or_else(PoisonError::into_inner).get_id()
                }
            }
            _ => false,
        }
    }
}

impl Eq for Extent {}

impl Extent {
    /// Checks the underlying extent. A source supplies its element type under a
    /// read lock that drops before the check descends into any fields.
    pub(crate) fn check_element(&self, check: impl FnOnce(&Self) -> bool) -> bool {
        match self {
            Self::DataSourceDomain(source) => {
                let element = source
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .element_extent();
                check(&element)
            }
            Self::Restricted { base, .. } => check(base),
            other => check(other),
        }
    }

    /// The iteration region whose presence or absence is decided by every source it reads.
    pub(crate) fn complete_region(&self) -> Predicate {
        match self {
            Self::DataSourceDomain(source) => source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .get_yield_predicate(),
            Self::Record(fields) => Predicate::record(
                fields
                    .iter()
                    .map(|(name, extent)| (name.clone(), extent.complete_region()))
                    .collect(),
            ),
            Self::Union(arms) => {
                Predicate::over_every_tag(arms.map(|_, extent| extent.complete_region()))
            }
            _ => Predicate::True,
        }
    }

    /// The extent of the leaf at `path` through nested records.
    ///
    /// Panics where a step does not name a field of a record extent: the paths a source is
    /// read for are checked against the registered type before they reach a reader.
    pub fn at_path(&self, path: &[SmolStr]) -> &Extent {
        let mut extent = self;
        for field in path {
            let Extent::Record(fields) = extent else {
                panic!("cannot step to field {field} of values whose extent is {extent}")
            };
            extent = fields
                .get(field)
                .unwrap_or_else(|| panic!("the values have no field {field}"));
        }
        extent
    }

    /// Whether a collection sits anywhere inside this extent, however a tile holds it
    /// (`src/interpreter/design-operators.md`, "A collection inside a value stays a tile").
    pub fn holds_a_collection(&self) -> bool {
        match self {
            Extent::Function { .. } => true,
            Extent::Record(fields) => fields.values().any(Extent::holds_a_collection),
            Extent::Union(arms) => arms.values().any(Extent::holds_a_collection),
            _ => false,
        }
    }

    /// Whether this extent reaches at least one data source.
    pub fn reads_a_source(&self) -> bool {
        let mut found = false;
        self.for_each_source(&mut |_| found = true);
        found
    }

    /// Every data source this extent reaches, duplicates included, with a
    /// `Record`'s fields in map order.
    ///
    /// The compound arms are the iterable ones: a `Record` cross-product, a
    /// `Union` of arms, a `Restricted` base. Iterating an extent registers a
    /// wake-up against each source here, decides from it whether to subscribe, and
    /// hands each source back its release record when the producer goes. All
    /// three read this one answer, so no walk can reach an arm the others miss.
    pub fn for_each_source(
        &self,
        f: &mut impl FnMut(&Arc<RwLock<dyn DataSourceDomainExtentImpl>>),
    ) {
        match self {
            Extent::DataSourceDomain(source) => f(source),
            Extent::Record(fields) => {
                for field in fields.values() {
                    field.for_each_source(f);
                }
            }
            Extent::Union(arms) => {
                for arm in arms.values() {
                    arm.for_each_source(f);
                }
            }
            Extent::Restricted { base, .. } => base.for_each_source(f),
            Extent::Base(_) | Extent::UInt | Extent::Function { .. } | Extent::UIntRange(_) => {}
        }
    }

    /// Whether this extent includes all of `other` (i.e. `self` is a supertype of `other`,
    /// or equivalently every value in `other` is also a value in `self`).
    pub fn includes(&self, other: &Extent) -> bool {
        match (self, other) {
            // Base types include only the same base type.
            (Extent::Base(t1), Extent::Base(t2)) => t1 == t2,
            (Extent::UInt, Extent::UInt) => true,

            // Function types: self.domain must include other.domain, and the codomains must be equal.
            (
                Extent::Function {
                    domain: d1,
                    codomain: c1,
                },
                Extent::Function {
                    domain: d2,
                    codomain: c2,
                },
            ) => d1.includes(d2) && c1 == c2,

            // Records: same set of field names, each field covariant.
            (Extent::Record(m1), Extent::Record(m2)) => {
                m1.len() == m2.len()
                    && m1
                        .iter()
                        .all(|(k, e1)| m2.get(k).is_some_and(|e2| e1.includes(e2)))
            }

            // Union vs union — **this is variant width subtyping**, stated at the
            // runtime boundary. `other` is included iff every tag it carries is a
            // tag `self` carries, with an included payload. A tag `self` has and
            // `other` lacks is fine (that arm simply cannot occur in `other`); a tag
            // `other` has and `self` lacks is not (`self` could not represent it).
            //
            // Matching is by tag, not by position: a tag's position is relative to
            // its own sum's key set, so pairing arms positionally would compare
            // unrelated payloads whenever the two key sets differ.
            (Extent::Union(vs), Extent::Union(ws)) => ws
                .iter()
                .all(|(k, w)| vs.get(k).is_some_and(|v| v.includes(w))),
            // A sum and a non-sum are **never** in an inclusion relation, in either
            // direction. A tagged value carries its tag, so no untagged space contains
            // one, and a tagged space contains no untagged value.
            //
            // No compiled program reaches this arm — a mixed pair would have to come
            // from one `Case`, whose codomains are tagged together or not at all — so
            // it is stated rather than inferred. If a path does arrive here, being
            // rejected at a conformance check is the signal.
            (Extent::Union(_), _) | (_, Extent::Union(_)) => false,

            // UIntRange: s1 includes s2 iff s2 is a subset of s1, so the unbounded `0..` includes
            // every range.
            (Extent::UIntRange(s1), Extent::UIntRange(s2)) => !s2.has_difference(s1),
            // A list's indices are `Int`s.
            (Extent::Base(BaseType::Int), Extent::UIntRange(_)) => true,

            // DataSourceDomain: identity check
            (Extent::DataSourceDomain(_d1), Extent::DataSourceDomain(_d2)) => self == other,

            // If self is not a DataSourceDomain, then check if it is larger than the inner extent
            // of other.
            (_, Extent::DataSourceDomain(d2)) => self.includes(
                &d2.read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .element_extent(),
            ),

            // Two restricted extents sharing the same restriction object are subsets
            // of the same predicate; inclusion then reduces to base inclusion.
            (
                Extent::Restricted {
                    base: b1,
                    restriction: r1,
                },
                Extent::Restricted {
                    base: b2,
                    restriction: r2,
                },
            ) => Arc::ptr_eq(r1, r2) && b1.includes(b2),

            // An unrestricted extent includes a restricted one iff it includes the
            // base, because the restricted set is always a subset of the base.
            (_, Extent::Restricted { base, .. }) => self.includes(base),

            // All other combinations are incompatible.
            _ => false,
        }
    }
}

/// Placeholder restriction handle for [`Extent::Restricted`].
///
/// Restriction computation is handled by [`crate::interpreter::tile_operators::Filter`] operators in the tile path.
/// This struct exists only to satisfy the [`Extent::Restricted`] variant's type requirement
/// and will panic if any computation method is called.
#[derive(Debug, Default)]
pub struct Restriction;

impl Restriction {
    /// Create a new empty restriction.
    pub fn new() -> Self {
        Self
    }
}

/// Abstraction for sending computed responses back to waiting clients.
///
/// Implemented by sink types (e.g. [`crate::interpreter::http_server::HttpServerSharedState`])
/// that are paired with a [`DataSourceDomainExtentImpl`].  Sources without an
/// output channel do not implement this trait; sources with a
/// corresponding output channel implement it to dispatch responses.
///
/// Receives a full [`Tile`] so the implementation can apply its own
/// domain/codomain extraction and deduplication logic.
pub trait DataSink: Send + Sync {
    /// Receives the live rows of a morsel. Calls on the same sink can overlap and arrive
    /// out of key order.
    fn process(&self, tile: &Tile);

    /// Reconciles the remaining terminal statement after all morsel callbacks return.
    /// A sink buffering the whole answer may now publish it.
    /// A streaming caller supplies `None` if it already delivered a terminal morsel.
    fn finish(&self, rest: Option<&Tile>) {
        if let Some(tile) = rest {
            self.process(tile);
        }
    }

    /// Read and consume complete outer rows, retaining all fields of unfinished rows.
    fn consumes_whole_rows(&self) -> bool {
        false
    }

    /// Deliver the live rows together with the exact input region, including absent keys.
    /// A synchronous sink persists in process. A batching sink retains the delivery with the
    /// buffered rows and releases it only once they are durable, at latest during flush.
    fn deliver(&self, tile: &Tile, input: SinkDelivery) -> Result<(), SinkError> {
        self.process(tile);
        input.release();
        Ok(())
    }

    /// Persist the terminal reconciliation. A buffered implementation can retain
    /// the delivery until the immediately following flush.
    fn finish_delivery(&self, rest: Option<&Tile>, input: SinkDelivery) -> Result<(), SinkError> {
        self.finish(rest);
        input.release();
        Ok(())
    }

    /// Block until every tile sent to [`process`](Self::process) so far is durable. A write
    /// that cannot be made durable answers why: the run ends with the error, and no durable
    /// record holds the tiles' release, so a recovered run sends them again.
    fn flush(&self) -> Result<(), SinkError> {
        Ok(())
    }
}

/// Why a sink could not take or keep what it was sent, as the message says ([`DataSink`]).
#[derive(Clone, Debug)]
pub struct SinkError(pub String);

impl std::fmt::Display for SinkError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "the sink failed: {}", self.0)
    }
}

/// The field names that lead through nested records to a leaf of a source's values.
pub type FieldPath = Vec<SmolStr>;

/// The leaves of `values`, a column of records, at `paths`, moved out of it: the whole of
/// `values` for no paths, one leaf's column for one, and for several a column of records whose
/// component 𝑛 is the leaf at `paths[𝑛]`. This is
/// [`DataSourceDomainExtentImpl::get_fields`] over a source's `get`. The paths are distinct and
/// none lies inside another, since a leaf is moved out once.
pub fn project_leaves(mut values: Tile, paths: &[FieldPath]) -> Tile {
    if paths.is_empty() {
        return values;
    }
    let mut take = |path: &FieldPath| {
        let (last, steps) = path.split_last().expect("a path names at least one field");
        let mut column = &mut values;
        for field in steps {
            let Tile::Record { fields: record, .. } = column else {
                panic!("cannot step to field {field} of source values {column:?}")
            };
            column = record
                .get_mut(field)
                .unwrap_or_else(|| panic!("the source's values have no field {field}"));
        }
        let Tile::Record { fields: record, .. } = column else {
            panic!("cannot step to field {last} of source values {column:?}")
        };
        record.remove(last).unwrap_or_else(|| {
            panic!("the source's values have no field {last}, or a path repeats it")
        })
    };
    match paths {
        [path] => take(path),
        paths => Tile::record(
            paths
                .iter()
                .enumerate()
                .map(|(n, path)| (crate::interpreter::tuple_field(n), take(path)))
                .collect(),
        ),
    }
}

pub trait DataSourceDomainExtentImpl: Send + Sync {
    fn get_id(&self) -> &str;
    fn check_for_new_data(&mut self) -> bool;
    /// Returns the current yield predicate: the region of domain values
    /// available to consume.
    fn get_yield_predicate(&self) -> Predicate;
    /// `region`, a region of the keys this source has yielded, cut into the morsels it is queued
    /// as: at most `rows` of the keys it holds each, in key order. The pieces partition `region`.
    /// A source pushes each morsel separately, so the pipeline reading it takes them in parallel,
    /// or in key order where it is ordered. The default answers `region` whole, which every source
    /// but the test source (`TestDataSource`) does: the HTTP and stdin sources queue each arrival
    /// as one morsel.
    fn morsels(&self, region: &Predicate, _rows: usize) -> Vec<Predicate> {
        vec![region.clone()]
    }
    /// Returns the current set of domain elements as a Tile, according to the stored
    /// obsolete predicate of the producer.
    fn get_elements(&self, producer: &str) -> Tile;
    /// Returns the [`Extent`] of each individual domain element.
    /// Used to construct a typed empty [`Tile`] when the domain is empty.
    fn element_extent(&self) -> Extent;
    /// Returns the output value for a given domain key.
    ///
    /// Used by [`crate::interpreter::tile_operators::MapResultWithSource`] to map each domain
    /// element to its corresponding output value when building a
    /// `DataFunction { domain, codomain: Scalar(output_values) }` tile.
    fn get(&self, keys: Tile) -> Tile;
    /// Returns the leaves at `paths` of the output value of each domain key, for a source whose
    /// values are records. A path is the field names to step through nested records.
    ///
    /// No paths is the whole value, as [`get`](Self::get). One path is that leaf's column.
    /// Several are a column of records whose component 𝑛 is the leaf at `paths[𝑛]`, so the
    /// values are the tuple of those leaves in that order. Each is the column that projecting
    /// `get`'s result along the path gives. The paths are distinct and none lies inside another,
    /// as the paths of a projected [`Source`](crate::ccl::TypedExprNode::Source) are. A source
    /// overrides this method to read the leaves alone, where the default builds the whole
    /// record of every key and moves the leaves out of it. Used by
    /// [`crate::interpreter::tile_operators::MapResultWithSource`] for a projected source read.
    fn get_fields(&self, keys: Tile, paths: &[FieldPath]) -> Tile {
        project_leaves(self.get(keys), paths)
    }
    /// Returns the [`Extent`] of each output value produced by this source.
    /// Used to type the codomain of [`crate::interpreter::tile_operators::MapResultWithSource`].
    fn output_value_extent(&self) -> Extent;
    /// Returns the CCL element type produced by this source (the codomain of its
    /// `Fun(DataSource(name), T)` type).  Used by
    /// [`crate::ccl::context::GlobalContext::register_source`] to build the full
    /// inference type without needing to know the concrete source type.
    /// Release the region described by `obsolete` for the given producer — those domain values no longer
    /// need to be retained by the source.
    fn release(&mut self, producer: &str, obsolete: Predicate);
    /// Record where `predecessor`'s producers stopped, so a producer
    /// registering with this source from now on starts there rather than at the
    /// oldest value the source still holds.
    ///
    /// Called when a branch's version is replaced or a branch is created
    /// ([`LiveProgram`](crate::live_program::LiveProgram)), with the names of
    /// the producers the version being replaced holds. The operators the
    /// replacement rebuilds register as new producers, and a source hands a
    /// newly-registered one everything it has retained, so without this the
    /// replacement recomputes the program's history instead of continuing it
    /// and re-emits an output for every input the replaced version answered.
    ///
    /// What is carried is the intersection of the predecessor's producers'
    /// releases, so an element that arrived but went unhandled is still
    /// delivered to whoever takes over, and another branch's lagging producer
    /// does not pull the start below what the predecessor handled — see
    /// [`ProducerReleases::carry_to_new_producers`](crate::interpreter::producer_releases::ProducerReleases::carry_to_new_producers).
    ///
    /// There is no default: a source that silently did not carry would replay its
    /// history into the replacement, which reads as the program answering every
    /// request it had already answered.
    fn carry_release_to_new_producers(&mut self, predecessor: &std::collections::HashSet<String>);

    /// The first position a producer registering with this source from now on
    /// will be offered.
    ///
    /// An induction store built over this source starts here rather than at `0`.
    /// Its drive bases a window at the position it is handed, so a base below
    /// what the source will offer waits for an element that is not coming. `0`
    /// for a source that has released nothing, which is every source of a
    /// program's first version, so this is `0` wherever there is no predecessor
    /// to have advanced it.
    ///
    /// A store resuming a predecessor over this same source starts at that
    /// store's frontier instead, which is behind this: a drive reads one position
    /// back through its input, so the source still owes the replacement an
    /// element the recurrence has already decided.
    ///
    /// A commit store asks nothing of this and starts at `0` whatever the source
    /// has done. Its drive attempts the lowest position the source still offers
    /// at or above its cursor, so a cursor below the frontier costs a comparison
    /// rather than a wait for an element that is not coming
    /// ([`TransactDriver`](crate::interpreter::commit_operator::TransactDriver)).
    ///
    /// There is no default, for the same reason
    /// [`carry_release_to_new_producers`](Self::carry_release_to_new_producers)
    /// has none: a source that answered `0` when it had advanced would base an
    /// induction drive below every position it will offer, and the drive would
    /// wait for an element that is not coming.
    fn first_position_for_a_new_producer(&self) -> u64;

    /// Answer whatever this source left in flight, because it will never be read
    /// again.
    ///
    /// Called when the endpoint behind the source is retired
    /// ([`SourceSinkRegistry::retire_routes_absent_from`](crate::ccl::context::SourceSinkRegistry))
    /// — see `src/ccl/design/program-evolution.md`, "A route a version stops
    /// serving is retired".
    /// A request that arrived before the retirement has no version left to
    /// compute its reply, and the source holding it is kept alive past the route
    /// by the handover a retired version's operators sit in, so nothing else ends
    /// the client's wait.
    ///
    /// The default does nothing, unlike the release methods above: a source with
    /// no client waiting on it has nothing in flight to answer.
    fn answer_in_flight(&mut self) {}

    /// Register `producer` as a reader, returning the handle whose drop forgets its release
    /// record.
    ///
    /// A source outlives the version of the program reading it, and a producer
    /// does not: replacing a program drops the operators it rebuilt. What a
    /// producer has released constrains what the source may drop and where a
    /// newly-registered one starts, both by intersection over every record, so a
    /// record left behind pins that intersection at wherever a dead producer
    /// stopped. The source then retains everything above it for the life of the
    /// process, and hands each replacement a starting point below what its
    /// predecessor had already handled — which reads as the program answering
    /// requests it answered two versions ago.
    ///
    /// The producer holds the handle, so the record lasts exactly as long as the
    /// producer does. An operator carried across a reload keeps its producer and
    /// so keeps its record, which is what stops the source dropping data that
    /// operator has not finished with.
    ///
    /// Dropping the handle must not acquire the source data lock: another worker
    /// may be reading it, or the last reader may be destroyed by an operation
    /// already holding it.
    fn producer_retirement(&self, producer: &str) -> crate::interpreter::SourceReaderRetirement;

    /// Register `producer` as a reader of this source and return the handle whose drop retires
    /// the registration ([`producer_retirement`](Self::producer_retirement)). The reader starts at
    /// the source's registration point, as a first release of nothing records it. Registering and
    /// capturing the retirement together, under the caller's one write lock, leaves no
    /// registration without its retirement.
    fn register_reader(&mut self, producer: &str) -> crate::interpreter::SourceReaderRetirement {
        self.release(producer, Predicate::False);
        self.producer_retirement(producer)
    }

    /// The half-open range of indices this source still holds, or `None` for a
    /// source that retains nothing addressable.
    ///
    /// A range because every source with a window keeps a contiguous run of
    /// indices: it appends at the end and drops only a released prefix. A
    /// reader can therefore fetch the part it wants with `get` and leave the
    /// rest.
    ///
    /// `&self`, so reading it moves no data and releases nothing — unlike
    /// [`TileProducer::get`](crate::interpreter::tile_operators::TileProducer::get),
    /// which is a consumer taking delivery. `None` and `Some(empty)` are
    /// different answers: the first says this kind of source has no window, the
    /// second that its window is currently empty.
    fn retained_window(&self) -> Option<std::ops::Range<u64>> {
        None
    }
}

impl PartialEq for dyn DataSourceDomainExtentImpl {
    fn eq(&self, other: &Self) -> bool {
        self.get_id() == other.get_id()
    }
}
impl Eq for dyn DataSourceDomainExtentImpl {}

impl std::fmt::Display for BaseType {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.keyword())
    }
}

impl std::fmt::Display for Extent {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Extent::Base(base) => write!(f, "{base}"),
            Extent::UInt => write!(f, "UInt"),
            Extent::Function { domain, codomain } => write!(f, "({domain} -> {codomain})"),
            Extent::Record(fields) => fmt_record(f, fields),
            // CHL's surface spelling, matching `Type::Variant` — see
            // `fmt_variant_arms`. A `Unit` payload is the nullary constructor
            // and renders bare.
            Extent::Union(arms) => crate::util::fmt_variant_arms(
                f,
                arms.iter().map(|(tag, e)| {
                    let payload = match e {
                        Extent::Base(BaseType::Unit) => None,
                        _ => Some(e.to_string()),
                    };
                    (tag.to_string(), payload)
                }),
                // A runtime extent is never an open demand — openness lives only
                // on the right of a subtyping edge and cannot reach here.
                false,
            ),
            Extent::UIntRange(set) => fmt_uint_ranges(f, set),
            Extent::DataSourceDomain(source) => write!(
                f,
                "Source({})",
                source
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .get_id()
            ),
            Extent::Restricted { base, .. } => write!(f, "Restricted({base})"),
        }
    }
}

/// Renders an index set in the notation `Display for Type` gives `Type::UIntRange`: each
/// interval as the half-open `start..end`, disjoint intervals joined by ` ∪ `, and the empty set
/// as `0..0`. An interval with no upper end renders `start..`, and one holding `u64::MAX` has no
/// exclusive end in `u64`, so it renders the inclusive `start..=end` instead. See
/// `src/ccl/design/collections.md`, "Index range notation".
fn fmt_uint_ranges(f: &mut std::fmt::Formatter<'_>, set: &IntervalSet<u64>) -> std::fmt::Result {
    let mut ranges = set
        .intervals()
        .iter()
        .filter_map(|interval| {
            let start = match interval.left() {
                None => 0,
                Some(bound) if bound.is_open() => bound.value().checked_add(1)?,
                Some(bound) => *bound.value(),
            };
            let end = match interval.right() {
                None => None,
                Some(bound) if bound.is_open() => Some(bound.value().checked_sub(1)?),
                Some(bound) => Some(*bound.value()),
            };
            end.is_none_or(|end| start <= end).then_some((start, end))
        })
        .peekable();
    if ranges.peek().is_none() {
        return write!(f, "0..0");
    }
    for (i, (start, end)) in ranges.enumerate() {
        if i != 0 {
            write!(f, " ∪ ")?;
        }
        match end.map(|end| (end, end.checked_add(1))) {
            None => write!(f, "{start}..")?,
            Some((_, Some(exclusive))) => write!(f, "{start}..{exclusive}")?,
            Some((end, None)) => write!(f, "{start}..={end}")?,
        }
    }
    Ok(())
}

impl std::fmt::Debug for Extent {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self}")
    }
}

impl Extent {
    /// Construct a `UIntRange` extent covering `0..n`.
    ///
    /// The resulting interval set contains every unsigned integer in `0..n`.
    /// For `n == 0`, the set is empty.
    pub fn uint_range(n: u64) -> Self {
        Self::uint_range_interval(0, n)
    }

    /// The `UIntRange` extent holding every list index, `0..`: the bound of a range whose length
    /// each value carries.
    pub fn all_indices() -> Self {
        Extent::UIntRange(IntervalSet::from(Interval::closed_unbound(0)))
    }

    /// The key at the position `at` of this extent, a domain of numbered positions: a range's is
    /// the list index `at`, an `Int`, and a count's or a source's is the `UInt` `at`.
    pub fn position(&self, at: u64) -> Value {
        match self {
            Extent::UIntRange(_) => Value::index(at),
            Extent::Restricted { base, .. } => base.position(at),
            _ => Value::UInt(at),
        }
    }

    /// Whether a key of this extent holds a list index: a range, or a record or variant with
    /// one in a field or arm. Such a key read as a value has the extent [`Extent::as_values`]
    /// gives.
    pub fn holds_list_indices(&self) -> bool {
        match self {
            Extent::UIntRange(_) => true,
            Extent::Record(fields) => fields.values().any(Extent::holds_list_indices),
            Extent::Union(arms) => arms.values().any(Extent::holds_list_indices),
            Extent::Restricted { base, .. } => base.holds_list_indices(),
            Extent::Base(_)
            | Extent::UInt
            | Extent::Function { .. }
            | Extent::DataSourceDomain(_) => false,
        }
    }

    /// This extent, of an argument, with only the record fields `domain` declares, at every
    /// depth: what a computed function of domain `domain` reads of the argument. Unlike
    /// `domain`, it holds each list index as the argument does: a value's as `Int`, and a key's
    /// the runtime carries, such as a transaction's item position, as a range.
    pub fn declared_by(&self, domain: &Extent) -> Extent {
        match (self, domain) {
            (Extent::Restricted { base, .. }, domain) => base.declared_by(domain),
            (argument, Extent::Restricted { base, .. }) => argument.declared_by(base),
            (Extent::Record(fields), Extent::Record(declared)) => Extent::Record(
                fields
                    .iter()
                    .filter_map(|(name, field)| {
                        let declared = declared.get(name)?;
                        Some((name.clone(), field.declared_by(declared)))
                    })
                    .collect(),
            ),
            (Extent::Union(arms), Extent::Union(declared)) => {
                Extent::Union(arms.map(|tag, arm| match declared.get(tag) {
                    Some(declared) => arm.declared_by(declared),
                    None => arm.clone(),
                }))
            }
            (argument, _) => argument.clone(),
        }
    }

    /// The extent of this extent's keys read as values: each range is `Int`
    /// (`src/interpreter/design-operators.md`, "List indices as keys and as values").
    pub fn as_values(&self) -> Extent {
        match self {
            _ if !self.holds_list_indices() => self.clone(),
            Extent::UIntRange(_) => Extent::Base(BaseType::Int),
            Extent::Record(fields) => Extent::Record(
                fields
                    .iter()
                    .map(|(name, field)| (name.clone(), field.as_values()))
                    .collect(),
            ),
            Extent::Union(arms) => Extent::Union(arms.map(|_, arm| arm.as_values())),
            Extent::Restricted { base, restriction } => Extent::Restricted {
                base: Box::new(base.as_values()),
                restriction: restriction.clone(),
            },
            Extent::Base(_)
            | Extent::UInt
            | Extent::Function { .. }
            | Extent::DataSourceDomain(_) => {
                unreachable!("{self:?} holds no list index")
            }
        }
    }

    /// Construct a `UIntRange` extent covering `start..end`.
    ///
    /// Returns an empty set when `start >= end`.
    pub fn uint_range_interval(start: u64, end: u64) -> Self {
        if start >= end {
            Extent::UIntRange(IntervalSet::from(Interval::<u64>::empty()))
        } else {
            Extent::UIntRange(IntervalSet::from(Interval::closed_open(start, end)))
        }
    }

    /// Create a function extent from domain and codomain
    pub fn function(domain: Extent, codomain: Extent) -> Self {
        Extent::Function {
            domain: Box::new(domain),
            codomain: Box::new(codomain),
        }
    }

    /// Create a record extent from field extents
    pub fn record(fields: HashMap<SmolStr, Extent>) -> Self {
        Extent::Record(fields)
    }

    /// Wrap any extent in an [`Extent::Restricted`] with a fresh [`Restriction`].
    pub fn restricted(base: Extent) -> Self {
        Extent::Restricted {
            base: Box::new(base),
            restriction: Arc::new(RwLock::new(Restriction::new())),
        }
    }

    /// Return the restriction handle if this is an [`Extent::Restricted`] extent.
    // shared-state-ok: hands out the extent's own restriction handle (see the field).
    pub fn restriction(&mut self) -> Option<Arc<RwLock<Restriction>>> {
        match self {
            Extent::Restricted { restriction, .. } => Some(restriction.clone()),
            _ => None,
        }
    }

    /// Return the field map if this extent is an [`Extent::Record`], or an [`Extent::Restricted`] wrapping one.
    pub fn record_fields(&self) -> Option<&HashMap<SmolStr, Extent>> {
        match self {
            Extent::Record(fields) => Some(fields),
            Extent::Restricted { base, .. } => base.record_fields(),
            _ => None,
        }
    }

    /// Split a function extent into domain and codomain
    pub fn split_function(&self) -> Option<(&Extent, &Extent)> {
        match self {
            Extent::Function { domain, codomain } => Some((domain, codomain)),
            _ => None,
        }
    }
}

/// Base types in CCL — re-exported from [`crate::ccl::BaseType`].
///
/// The authoritative definition lives in `ccl/mod.rs`; this re-export keeps
/// all interpreter callsites (`crate::interpreter::BaseType`) working without
/// changes.
pub use crate::ccl::BaseType;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::FieldKey;
    use intervalsets::ops::Union;
    use std::collections::HashMap;

    /// A key extent holds list indices where a range sits in it, in a field or an arm, and its
    /// keys read as values have `Int` for each such range. A function's domain is its own keys,
    /// not the key's.
    #[test]
    fn list_indices_in_a_key_extent_read_as_ints() {
        let indices = Extent::all_indices();
        let ints = Extent::Base(BaseType::Int);
        let record = |i: &Extent| {
            Extent::Record(HashMap::from([
                ("i".into(), i.clone()),
                ("n".into(), Extent::Base(BaseType::Int)),
            ]))
        };
        let at = FieldKey::Name("at".into());
        let union = |arm: Extent| Extent::Union(TagMap::from_arms(vec![(at.clone(), arm)]));
        assert!(indices.holds_list_indices());
        assert!(record(&indices).holds_list_indices());
        assert!(union(record(&indices)).holds_list_indices());
        assert!(Extent::restricted(indices.clone()).holds_list_indices());
        assert!(!ints.holds_list_indices());
        assert!(!Extent::UInt.holds_list_indices());
        assert!(
            !Extent::Function {
                domain: Box::new(indices.clone()),
                codomain: Box::new(ints.clone()),
            }
            .holds_list_indices()
        );
        assert_eq!(indices.as_values(), ints);
        assert_eq!(record(&indices).as_values(), record(&ints));
        assert_eq!(union(record(&indices)).as_values(), union(record(&ints)));
        assert_eq!(ints.as_values(), ints);
    }

    /// An argument read by a computed function keeps only the fields the function's domain
    /// declares, at every depth, and each list index as the argument holds it.
    #[test]
    fn an_argument_keeps_the_fields_its_domain_declares() {
        let indices = Extent::all_indices();
        let ints = || Extent::Base(BaseType::Int);
        let record = |fields: Vec<(&str, Extent)>| {
            Extent::Record(fields.into_iter().map(|(n, e)| (n.into(), e)).collect())
        };
        let argument = record(vec![
            ("r", record(vec![("i", indices.clone()), ("extra", ints())])),
            ("dropped", ints()),
        ]);
        let domain = record(vec![("r", record(vec![("i", ints())]))]);
        assert_eq!(
            argument.declared_by(&domain),
            record(vec![("r", record(vec![("i", indices)]))])
        );
    }

    // --- Display tests ---

    #[test]
    fn test_extent_display_base() {
        assert_eq!(Extent::Base(BaseType::Int).to_string(), "Int");
        assert_eq!(Extent::UInt.to_string(), "UInt");
        assert_eq!(Extent::Base(BaseType::String).to_string(), "String");
        assert_eq!(Extent::Base(BaseType::Bool).to_string(), "Bool");
        assert_eq!(Extent::Base(BaseType::Unit).to_string(), "Unit");
    }

    #[test]
    fn test_extent_display_function() {
        let e = Extent::function(Extent::Base(BaseType::Int), Extent::Base(BaseType::String));
        assert_eq!(e.to_string(), "(Int -> String)");
    }

    /// A union renders in CHL's surface syntax, arms tagged: the tag is what
    /// identifies an arm, so a rendering that dropped it could not distinguish
    /// two unions with the same payload types under different tags.
    ///
    /// A `Unit` payload is the **nullary** constructor and renders bare
    /// (`` `abort ``, not `` `abort{Unit} ``) — the same collapse `Type::Variant`
    /// makes, so the two sides of the compile/runtime boundary spell one sum one
    /// way. That matters most in a tiling-mismatch panic, which prints an
    /// `Extent` beside the `Type` it was built from.
    #[test]
    fn test_extent_display_union() {
        let positional = Extent::Union(TagMap::from_positional(vec![
            Extent::Base(BaseType::Int),
            Extent::Base(BaseType::Bool),
        ]));
        assert_eq!(positional.to_string(), "{`0{Int} | `1{Bool}}");
        let named = Extent::Union(TagMap::from_arms(vec![
            (FieldKey::Name("commit".into()), Extent::Base(BaseType::Int)),
            (FieldKey::Name("abort".into()), Extent::Base(BaseType::Unit)),
        ]));
        assert_eq!(named.to_string(), "{`abort | `commit{Int}}");
    }

    /// A payload that already renders brace-delimited reuses those braces rather
    /// than doubling them — the surface rule that a nested type inside an arm
    /// omits its own. A payload that does not (a base type, a tuple, a function)
    /// gets the arm's braces around it.
    #[test]
    fn test_extent_display_union_collapses_a_braced_payload() {
        let record = Extent::Record(
            [
                ("a".into(), Extent::Base(BaseType::Int)),
                ("b".into(), Extent::Base(BaseType::Int)),
            ]
            .into_iter()
            .collect(),
        );
        let with_record = Extent::Union(TagMap::from_arms(vec![(
            FieldKey::Name("pair".into()),
            record,
        )]));
        assert_eq!(with_record.to_string(), "{`pair{a: Int, b: Int}}");

        // A nested sum is brace-delimited too, so it collapses the same way.
        let nested = Extent::Union(TagMap::from_arms(vec![(
            FieldKey::Name("outer".into()),
            Extent::Union(TagMap::from_arms(vec![
                (FieldKey::Name("x".into()), Extent::Base(BaseType::Unit)),
                (FieldKey::Name("y".into()), Extent::Base(BaseType::Int)),
            ])),
        )]));
        assert_eq!(nested.to_string(), "{`outer{`x | `y{Int}}}");

        // A function payload renders parenthesised, so the arm supplies braces.
        let func = Extent::Union(TagMap::from_arms(vec![(
            FieldKey::Name("f".into()),
            Extent::Function {
                domain: Box::new(Extent::Base(BaseType::Int)),
                codomain: Box::new(Extent::Base(BaseType::Bool)),
            },
        )]));
        assert_eq!(func.to_string(), "{`f{(Int -> Bool)}}");
    }

    #[test]
    fn test_extent_display_uint_range() {
        let e = Extent::uint_range_interval(2, 5);
        assert_eq!(e.to_string(), "2..5");
        assert_eq!(Extent::uint_range(0).to_string(), "0..0");
        assert_eq!(Extent::uint_range(1).to_string(), "0..1");
        assert_eq!(
            Extent::uint_range(u64::MAX).to_string(),
            format!("0..{}", u64::MAX)
        );
        assert_eq!(
            Extent::UIntRange(Interval::closed(u64::MAX, u64::MAX).into()).to_string(),
            format!("{0}..={0}", u64::MAX)
        );
        assert_eq!(
            Extent::UIntRange(Interval::unbounded().into()).to_string(),
            "0.."
        );
        assert_eq!(Extent::all_indices().to_string(), "0..");
        assert_eq!(
            Extent::UIntRange(Interval::closed_open(1, 3).union(&Interval::closed_open(5, 8)))
                .to_string(),
            "1..3 ∪ 5..8"
        );
    }

    #[test]
    fn test_extent_display_nested_function() {
        // (Int -> (Bool -> String))
        let inner = Extent::function(Extent::Base(BaseType::Bool), Extent::Base(BaseType::String));
        let outer = Extent::function(Extent::Base(BaseType::Int), inner);
        assert_eq!(outer.to_string(), "(Int -> (Bool -> String))");
    }

    // -----------------------------------------------------------------------
    // Extent::includes
    // -----------------------------------------------------------------------

    #[test]
    fn test_includes_base_same() {
        assert!(Extent::Base(BaseType::Int).includes(&Extent::Base(BaseType::Int)));
        assert!(Extent::Base(BaseType::Bool).includes(&Extent::Base(BaseType::Bool)));
    }

    #[test]
    fn test_includes_base_different() {
        assert!(!Extent::Base(BaseType::Int).includes(&Extent::Base(BaseType::Bool)));
        assert!(!Extent::Base(BaseType::String).includes(&Extent::Base(BaseType::Int)));
    }

    #[test]
    fn test_includes_uint_range_subset() {
        let wide = Extent::uint_range(10);
        let narrow = Extent::uint_range_interval(2, 7);
        assert!(wide.includes(&narrow));
        assert!(!narrow.includes(&wide));
    }

    #[test]
    fn test_includes_uint_range_equal() {
        let r = Extent::uint_range_interval(3, 6);
        assert!(r.includes(&r));
    }

    #[test]
    fn test_includes_record_same() {
        let r = Extent::Record(HashMap::from([
            ("a".into(), Extent::Base(BaseType::Int)),
            ("b".into(), Extent::Base(BaseType::Bool)),
        ]));
        assert!(r.includes(&r));
    }

    #[test]
    fn test_includes_record_covariant_field() {
        // Wide has field "a" = Int; narrow has field "a" = Int and "b" = Bool (different size).
        let wide = Extent::Record(HashMap::from([("a".into(), Extent::uint_range(10))]));
        let narrow = Extent::Record(HashMap::from([(
            "a".into(),
            Extent::uint_range_interval(2, 5),
        )]));
        assert!(wide.includes(&narrow));
        assert!(!narrow.includes(&wide));
    }

    /// A sum does **not** include its arms' payload extents, and this holds for an
    /// anonymous positional sum too.
    ///
    /// A positional sum is the all-`Index` case of the same tagged representation, not
    /// an untagged union: a value in an `Int | Bool` column is `Union { tag: Index(i),
    /// inner }`, never a bare `Int`. So the arm's payload space and the sum's value
    /// space are different spaces, and inclusion relates them in neither direction.
    #[test]
    fn test_union_does_not_include_its_arm_payloads() {
        let u = Extent::Union(TagMap::from_positional(vec![
            Extent::Base(BaseType::Int),
            Extent::Base(BaseType::Bool),
        ]));
        assert!(!u.includes(&Extent::Base(BaseType::Int)));
        assert!(!u.includes(&Extent::Base(BaseType::Bool)));
        assert!(!u.includes(&Extent::Base(BaseType::String)));
        // And the other direction: a payload space does not contain tagged values.
        assert!(!Extent::Base(BaseType::Int).includes(&u));
        // The sum does include itself, and a width-narrower sum.
        assert!(u.includes(&u));
        assert!(
            u.includes(&Extent::Union(TagMap::from_positional(vec![Extent::Base(
                BaseType::Int
            )])))
        );
    }

    #[test]
    fn test_includes_union_vs_union() {
        let u = Extent::Union(TagMap::from_positional(vec![
            Extent::Base(BaseType::Int),
            Extent::Base(BaseType::Bool),
        ]));
        assert!(u.includes(&u));
        let subset = Extent::Union(TagMap::from_positional(vec![Extent::Base(BaseType::Int)]));
        assert!(u.includes(&subset));
        assert!(!subset.includes(&u));
    }

    /// **Variant width subtyping is matched by tag, not by position** — the one
    /// case a positional implementation gets wrong, and the reason `TagMap`
    /// exists.
    ///
    /// ``{`b{Int}} <: {`a{String} | `b{Int}}`` is a legal instance of the width
    /// rule, but `b` sits at position 0 in the subtype and position 1 in the
    /// supertype. Pairing arms positionally would compare `b`'s `Int` against
    /// `a`'s `String` and reject the inclusion (and, for a payload pair that
    /// happened to agree, accept a *wrong* one). The positional cases already
    /// covered above cannot see this: there the shared arms are a prefix, so
    /// tag order and position order agree.
    #[test]
    fn includes_variant_width_subtyping_pairs_arms_by_tag_not_position() {
        let wide = named(&[
            ("a", Extent::Base(BaseType::String)),
            ("b", Extent::Base(BaseType::Int)),
        ]);
        // `b` alone — at position 0 here, position 1 in `wide`.
        let narrow = named(&[("b", Extent::Base(BaseType::Int))]);
        assert!(
            wide.includes(&narrow),
            "a narrower tag set is included regardless of where its arms sit"
        );
        assert!(!narrow.includes(&wide), "and the converse does not hold");

        // The same shape with the payloads swapped is *not* an inclusion: `b`
        // pairs with `b`, so the mismatch is seen. A positional pairing would
        // line `b: String` up against `a: String` and wrongly accept.
        let mistagged = named(&[("b", Extent::Base(BaseType::String))]);
        assert!(
            !wide.includes(&mistagged),
            "arm `b`'s payload must be included by arm `b`'s, not by whichever \
             arm shares its position"
        );
    }

    fn named(arms: &[(&str, Extent)]) -> Extent {
        Extent::Union(TagMap::from_arms(
            arms.iter()
                .map(|(t, e)| (FieldKey::Name((*t).into()), e.clone()))
                .collect(),
        ))
    }

    #[test]
    fn test_includes_restricted_subset_of_base() {
        let base = Extent::Base(BaseType::Int);
        let restricted = Extent::restricted(base.clone());
        // The base type includes its restriction (restriction is a subset of base).
        assert!(base.includes(&restricted));
        // A restriction cannot include an unrestricted base of the same kind.
        assert!(!restricted.includes(&base));
    }

    #[test]
    fn test_includes_function_codomain_covariant() {
        let codomain = Extent::Base(BaseType::Int);
        let narrow_domain = Extent::uint_range(5);
        let wide_domain = Extent::uint_range(10);
        let wide_fn = Extent::Function {
            domain: Box::new(wide_domain),
            codomain: Box::new(codomain.clone()),
        };
        let narrow_fn = Extent::Function {
            domain: Box::new(narrow_domain),
            codomain: Box::new(codomain),
        };
        assert!(wide_fn.includes(&narrow_fn));
        assert!(!narrow_fn.includes(&wide_fn));
    }
}

/// A single delivery on the subscription that produced it. A sink may retain it through flush.
/// Dropping it leaves the region unreleased. A completed run cannot release into a later one.
#[must_use]
pub struct SinkDelivery {
    pub(crate) guard: crate::interpreter::TileGuard,
    pub(crate) input: std::sync::Weak<std::sync::Mutex<SinkReleases>>,
}
#[derive(Default)]
pub(crate) struct SinkReleases {
    pub(crate) released: Option<crate::interpreter::TileGuard>,
    pub(crate) outstanding: usize,
    pub(crate) terminal: bool,
    pub(crate) buffered: bool,
}
impl SinkDelivery {
    pub(crate) fn mark_terminal(&self) {
        if let Some(input) = self.input.upgrade() {
            input.lock().unwrap().terminal = true;
        }
    }
    pub(crate) fn buffer_answer(&self) {
        if let Some(input) = self.input.upgrade() {
            input.lock().unwrap().buffered = true;
        }
    }
    pub fn guard(&self) -> &crate::interpreter::TileGuard {
        &self.guard
    }
    /// Record persistence without calling the graph or taking a producer lock from inside a sink.
    pub fn release(self) {
        if let Some(input) = self.input.upgrade() {
            let mut state = input.lock().unwrap();
            state.released = Some(match state.released.take() {
                Some(g) => g.union(&self.guard),
                None => self.guard,
            });
            state.outstanding = state
                .outstanding
                .checked_sub(1)
                .expect("only a delivered region can be released");
        }
    }
}
