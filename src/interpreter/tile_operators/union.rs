#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ReadInPipeline as _;
use bit_set::BitSet;
use std::sync::PoisonError;

use super::*;
use crate::ccl::FieldKey;
use crate::interpreter::live_keys;
use crate::interpreter::operator_graph::value_at;
use crate::{
    ccl::TagMap,
    interpreter::{
        Consumer, Extent, Projection, SubscribeContext, UnionArm, Value, shared_consumer,
    },
};

// ---------------------------------------------------------------------------
// UnionOperator / UnionProducer
// ---------------------------------------------------------------------------

/// Merges N `DataFunction` operators into one by taking the discriminated
/// union of their domains, over a codomain its **caller declares**.
///
/// The output tiling is `DataFunction { domain: Union(d₀, …, dₙ₋₁), codomain }`.
/// The domain keeps every arm apart — which arm a row came from is what
/// `final_or_default` dispatches on. The codomain does the opposite: the arms are
/// alternative values at one row, so it is their **join** — but that join is
/// already computed, by inference, and stamped on the union node as its value
/// type. It is passed in rather than re-derived here (see [`new`](Self::new)).
pub struct UnionOperator {
    arm_domains: Option<Arc<FlatDomains>>,
    base: OperatorBase,
    /// Input operators; each must have a `DataFunction` tiling.
    inputs: Vec<Arc<dyn TileOperator>>,
    /// The tag of each input's arm of the coproduct domain, in input order: positional, or
    /// the tags the union node's type names, a channel's sites (`crate::ccl::site`).
    tags: Vec<FieldKey>,
    /// Flat-merge mode (see [`new_flat`](Self::new_flat) and
    /// [`new_flat_over`](Self::new_flat_over)): arms with disjoint keys, merged into a
    /// single flat `DataFunction` (sorted by domain key) over the domain they share or a
    /// declared bound, rather than a tagged `Tile::Union`.
    flat: bool,
    /// The level the union merges at, which leaves every level above it standing — the
    /// same parameter [`Zip::new_at`](super::Zip::new_at) takes, and for the same reason. A
    /// partition inside a nested recurrence runs once per enclosing position, so its arms
    /// agree above the level being merged and differ only below it.
    level: CurryLevel,
}

impl UnionOperator {
    /// Create a new `UnionOperator` from the given input operators.
    ///
    /// All inputs must be `DataFunction` tilings.  The output domain is
    /// `Extent::Union` of all input domains.
    ///
    /// `declared_codomain` is the merged column's value extent, read off the union
    /// node's type — the arms' join as inference computed it. Re-deriving it here
    /// ran a second join over a weaker lattice, which disagreed: `Extent` has no
    /// record rule, so arms at different record widths came out a positional sum
    /// where the type layer said `{a: Int}`.
    pub fn new(inputs: Vec<Arc<dyn TileOperator>>, declared_codomain: Extent) -> Self {
        let tags = positional(inputs.len());
        Self::new_tagged(inputs, tags, declared_codomain)
    }

    /// [`new`](Self::new), each input's arm tagged by `tags` rather than by its position.
    pub fn new_tagged(
        inputs: Vec<Arc<dyn TileOperator>>,
        tags: Vec<FieldKey>,
        declared_codomain: Extent,
    ) -> Self {
        assert_eq!(tags.len(), inputs.len(), "one tag per input of a union");
        let tiling = Self::coproduct_tiling(&inputs, &tags, declared_codomain);
        Self {
            base: OperatorBase::new(tiling),
            inputs,
            tags,
            flat: false,
            arm_domains: None,
            level: CurryLevel::OUTERMOST,
        }
    }

    /// The tiling of each input `level` levels in — what the union combines, with the
    /// levels above it left standing.
    fn inner_tilings(inputs: &[Arc<dyn TileOperator>], level: CurryLevel) -> Vec<Tiling> {
        inputs
            .iter()
            .map(|op| op.tiling().values_at(level).clone())
            .collect()
    }

    /// The tagged coproduct tiling the arms imply: one `Extent::Union` domain,
    /// and the codomain they agree on or the declared one they merge into.
    fn coproduct_tiling(
        inputs: &[Arc<dyn TileOperator>],
        tags: &[FieldKey],
        declared_codomain: Extent,
    ) -> Tiling {
        let arms = Self::inner_tilings(inputs, CurryLevel::OUTERMOST);
        Self::coproduct_of(&arms, tags, declared_codomain)
    }

    /// [`coproduct_tiling`](Self::coproduct_tiling) over the arm tilings themselves, so
    /// the same rule applies at a standing level as at the top.
    fn coproduct_of(arms: &[Tiling], tags: &[FieldKey], declared_codomain: Extent) -> Tiling {
        assert!(
            !arms.is_empty(),
            "UnionOperator requires at least one input"
        );
        let domains: Vec<Extent> = arms
            .iter()
            .map(|t| match t {
                Tiling::DataFunction { domain, .. } => domain.clone(),
                other => panic!("UnionOperator: expected a function tiling, got {other}"),
            })
            .collect();
        let codomains: Vec<&Tiling> = arms
            .iter()
            .map(|t| match t {
                Tiling::DataFunction { codomain, .. } => codomain.as_ref(),
                _ => unreachable!(),
            })
            .collect();

        // Agreeing arms keep their shared tiling: a `Tiling` carries layout an
        // `Extent` cannot (a record column is struct-of-arrays), and that is the
        // one thing the operands know that the type does not.
        // Rows the type bounds as a sum's are merged at that bound even where the arms' keys
        // happen to agree: which keys a row has is its value's, carried in its own tiling.
        let sum_rows = matches!(&declared_codomain, Extent::Function { .. })
            && codomains[0].extent() != declared_codomain;
        let codomain = if codomains.windows(2).all(|w| w[0] == w[1]) && !sum_rows {
            debug_assert_eq!(
                codomains[0].extent(),
                declared_codomain,
                "the arms agree on a codomain the node's type does not declare"
            );
            codomains[0].clone()
        } else if let Some(joined) = Self::joined(&codomains, &declared_codomain) {
            debug_assert_eq!(
                joined.extent(),
                declared_codomain,
                "the arms join at a codomain the node's type does not declare"
            );
            joined
        } else {
            // Arms whose tilings differ merge into one column at the declared codomain, so
            // each must fit in one: `Tiling::is_scalar`, a `Scalar` or a `Record` of such
            // tilings at any depth. A record that `MakeRecord` or a `Zip` builds arrives as a
            // record of tiles, and a literal list, the map an element-wise chain fuses into,
            // or a compound mutable variable's carried value as one column of records.
            // `flat_merge` and `UnionProducer::get_impl` rebuild each arm as one column,
            // keeping its own record fields. An arm holding a level, an `Aggregation` or a
            // `Store` has no column to go in, so it is rejected here, where the shape is known.
            for t in &codomains {
                assert!(
                    t.is_scalar(),
                    "UnionOperator: arms with differing codomains merge into one column, so \
                     each must be a `Scalar` or a `Record` of them at any depth; got {t}"
                );
            }
            Tiling::cells(declared_codomain)
        };

        Tiling::data_function(
            Extent::Union(TagMap::from_arms(
                tags.iter().cloned().zip(domains).collect(),
            )),
            codomain,
        )
    }

    /// The tiling `tilings` join at, the node's `declared` codomain: the one they agree on,
    /// or, where they are collections differing only in which keys their rows have, the
    /// tiling they agree on beneath their domains over `declared`'s domain. Unions and records
    /// join component by component. `None` where the tilings differ otherwise.
    ///
    /// **Rows of a jagged collection** differ in their domains: each arm's value is a
    /// collection over its own domain, and the node's type bounds them all — a sum, whose
    /// witness each row's value carries in its own keys
    /// (`OpConversionContext::witness_domain_extent`). The merged level is that bound, as a
    /// list literal of boxed rows has it. The same difference sits inside a variant: the arm a
    /// [`VariantWrap`](super::scalar::VariantWrap) wraps keeps its payload's own tiling, and
    /// its siblings state the declared bound.
    fn joined(tilings: &[&Tiling], declared: &Extent) -> Option<Tiling> {
        if tilings.is_empty() {
            return Some(Tiling::from_extent(declared));
        }
        // Agreeing parts keep their shared tiling where it is the declared one; rows a sum's
        // bound declares are merged at that bound, as at the top ([`Self::coproduct_of`]).
        if tilings.windows(2).all(|w| w[0] == w[1]) && tilings[0].extent() == *declared {
            return Some(tilings[0].clone());
        }
        // Value-shaped parts that differ, one arm's a column and another's a record of
        // columns, merge into one column, as the arms do at the top ([`Self::new`]).
        if tilings.iter().all(|t| t.is_scalar())
            && !(matches!(declared, Extent::Union(_)) && declared.holds_a_collection())
        {
            return Some(Tiling::cells(declared.clone()));
        }
        match declared {
            Extent::Function { domain, codomain } => {
                let beneath = tilings
                    .iter()
                    .map(|t| match t {
                        Tiling::DataFunction {
                            domain: own,
                            codomain,
                        } => {
                            debug_assert!(
                                domain.includes(own),
                                "a jagged arm's domain {own:?} lies outside the declared bound \
                                 {domain:?}"
                            );
                            Some(codomain.as_ref())
                        }
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                Some(Tiling::DataFunction {
                    domain: (**domain).clone(),
                    codomain: Box::new(Self::joined(&beneath, codomain)?),
                })
            }
            Extent::Union(arms) => {
                let joined = arms
                    .iter()
                    .map(|(tag, extent)| {
                        let mut at = Vec::new();
                        for tiling in tilings {
                            match tiling {
                                Tiling::Union(ts) => {
                                    if let Some(t) = ts.get(tag) {
                                        at.push(t.clone());
                                    }
                                }
                                _ => return None,
                            }
                        }
                        let refs: Vec<_> = at.iter().collect();
                        Some((tag.clone(), Self::joined(&refs, extent)?))
                    })
                    .collect::<Option<Vec<_>>>()?;
                Some(Tiling::Union(TagMap::from_arms(joined)))
            }
            Extent::Record(fields) => {
                let joined = fields
                    .iter()
                    .map(|(name, extent)| {
                        let at = tilings
                            .iter()
                            .map(|t| match t {
                                Tiling::Record(ts) => ts.get(name),
                                _ => None,
                            })
                            .collect::<Option<Vec<_>>>()?;
                        Some((name.clone(), Self::joined(&at, extent)?))
                    })
                    .collect::<Option<_>>()?;
                Some(Tiling::Record(joined))
            }
            _ => None,
        }
    }

    /// Collapse the coproduct domain [`new`](Self::new) built back to one extent: the one
    /// the arms share, or `declared_domain` where one is given.
    ///
    /// With no declared domain, sharing one is the precondition — the arms are disjoint
    /// slices of one collection, which is what makes the merge a reassembly rather than a
    /// concatenation — so this is a check, not a reconciliation. Arms that genuinely differ
    /// are a copairing, and [`new`](Self::new) is the constructor for those.
    ///
    /// A `declared_domain` is the bound the arms' keys range over where their domains
    /// differ, the legs of a realized sum ([`new_flat_over`](Self::new_flat_over)). The
    /// check is then that the bound includes every arm's domain. The legs are disjoint
    /// only by their gates, which [`flat_merge`] checks as it merges.
    fn flatten_domain(tiling: Tiling, declared_domain: Option<Extent>) -> Tiling {
        let (domain, codomain) = match tiling {
            Tiling::DataFunction { domain, codomain } => (domain, codomain),
            other => return other,
        };
        let mut arms = match domain {
            Extent::Union(ds) => ds.into_values(),
            other => vec![other],
        }
        .into_iter();
        if let Some(domain) = declared_domain {
            for arm in arms {
                assert!(
                    domain.includes(&arm),
                    "a flat merge over a declared domain keys every arm's rows in it, but the \
                     declared {domain:?} does not include an arm's {arm:?}"
                );
            }
            return Tiling::DataFunction { domain, codomain };
        }
        let domain = arms.next().expect("at least one arm");
        for other in arms {
            assert_eq!(
                other, domain,
                "a flat merge reassembles one domain, but the arms carry different \
                 extents; arms over distinct index sets are a copairing"
            );
        }
        Tiling::DataFunction { domain, codomain }
    }

    /// A **flat-merge** union: arms over the *same* base extent (disjoint runtime
    /// subsets of one domain) merge back to that base rather than a tagged
    /// `Extent::Union`, so the result co-iterates with a sibling field. This is the
    /// writer-body value-`Case` fan-out `⧺ᵢ filter_values(π̂ᵢ) ≫ eᵢ`: every arm
    /// filters the *same* fed element stream, so their domains share one extent and
    /// their positions are disjoint by first-match. Arms over different domains that are
    /// disjoint by their gates merge under a declared bound instead
    /// ([`new_flat_over`](Self::new_flat_over)). (The tagged [`new`](Self::new)
    /// is for a sourceless union whose arms have genuinely distinct extents — a Σ /
    /// C-form dispatch read by `final_or_default`.)
    pub fn new_flat(inputs: Vec<Arc<dyn TileOperator>>, declared_codomain: Extent) -> Self {
        Self::new_flat_at(inputs, declared_codomain, CurryLevel::OUTERMOST)
    }

    /// [`new_flat`](Self::new_flat) at `level`, leaving every level above it standing.
    ///
    /// `level` is the caller's to state, exactly as it is for
    /// [`Zip::new_at`](super::Zip::new_at): the arms of a partition agree below the
    /// merged level just as readily as at it, so their own shapes cannot say where the
    /// merge belongs.
    pub fn new_flat_at(
        inputs: Vec<Arc<dyn TileOperator>>,
        declared_codomain: Extent,
        level: CurryLevel,
    ) -> Self {
        Self::new_flat_over(inputs, None, declared_codomain, level)
    }

    /// [`new_flat_at`](Self::new_flat_at) whose merged keys range over `declared_domain`
    /// where one is given, rather than over the one domain the arms share.
    ///
    /// The legs of a realized sum are the case: each is over its own arm's domain, at most
    /// one holds rows (their first-match gates are disjoint), and the merged collection is
    /// keyed as that leg is, under the bound the sum's type declares
    /// (`src/ccl/design/collections.md`, "Compiling a conditional collection").
    pub fn new_flat_over(
        inputs: Vec<Arc<dyn TileOperator>>,
        declared_domain: Option<Extent>,
        declared_codomain: Extent,
        level: CurryLevel,
    ) -> Self {
        // Narrow before minting, so the identity an operator is born with carries
        // the tiling it keeps. Reaching into `base.tiling` afterwards would leave
        // the shape recorded at construction stale.
        let arms = Self::inner_tilings(&inputs, level);
        let merged = Self::flatten_domain(
            Self::coproduct_of(&arms, &positional(arms.len()), declared_codomain),
            declared_domain,
        );
        let tiling = with_values_at(inputs[0].tiling(), level, merged);
        Self {
            arm_domains: FlatDomains::new(&tiling, &inputs).map(Arc::new),
            base: OperatorBase::new(tiling),
            tags: positional(inputs.len()),
            inputs,
            flat: true,
            level,
        }
    }
}

/// `tile` laid out as `tiling`, the join of its siblings' tilings ([`UnionOperator::joined`]):
/// each value-shaped part that `tiling` holds as one column is restated as that column, and a
/// level, a variant or a record holding one keeps its shape with its parts restated beneath.
fn restated_in(tile: Tile, tiling: &Tiling) -> Tile {
    if !tile.holds_a_level() && !tiling.holds_a_level() {
        // An arm may have wider records than the join, including inside a variant.
        // Project here so every arm has the same fields when their rows are appended.
        return column_value_to_tile(tile, tiling);
    }
    match (tile, tiling) {
        (
            Tile::DataFunction {
                row_starts,
                domain,
                codomain,
                domain_predicate,
                deleted,
                keys_follow_beneath,
            },
            Tiling::DataFunction {
                codomain: beneath, ..
            },
        ) => Tile::DataFunction {
            row_starts,
            domain,
            codomain: Box::new(restated_in(*codomain, beneath)),
            domain_predicate,
            deleted,
            keys_follow_beneath,
        },
        (column @ Tile::Scalar(_), tiling) if tiling.holds_a_level() => {
            restated_in(open_collections(&column, &tiling.extent()), tiling)
        }
        (Tile::Union(arms), Tiling::Union(tilings)) => {
            let mut arms: std::collections::BTreeMap<_, _> = arms.into_iter().collect();
            Tile::Union(tilings.map(|tag, t| match arms.remove(tag) {
                Some(arm) => UnionArm {
                    tile: restated_in(arm.tile, t),
                    ..arm
                },
                None => UnionArm {
                    rows: Vec::new(),
                    tile: t.empty_at_no_rows(),
                },
            }))
        }
        (Tile::Record { fields, absent }, Tiling::Record(tilings)) => Tile::Record {
            fields: fields
                .into_iter()
                .map(|(name, field)| {
                    let field = match tilings.get(&name) {
                        Some(t) => restated_in(field, t),
                        None => field,
                    };
                    (name, field)
                })
                .collect(),
            absent,
        },
        (tile, _) => tile,
    }
}

/// Merge disjoint data-function arms in domain-key order. Duplicate keys fail the merge.
/// Keys use `Value`'s total order, including coproduct domains. The arm holding a row can
/// complete it alone. Absence needs every arm. Levels beneath a key retain the predicates
/// of the arm holding it.
///
/// Writer-body and match fan-outs reconstruct sibling decision fields in their source order.
/// Realized sum arms use the same merge after first-match predicates select their rows.
fn flat_merge(tiles: Vec<Tile>, domain_extent: &Extent, codomain_tiling: &Tiling) -> Tile {
    // The arms' codomains are concatenated and then gathered in key order, rather than
    // reassembled as a list of `Value` pairs. A gather is shape-agnostic, so an arm whose
    // codomain carries a level — a collection-valued mutable variable's write — travels like
    // any other; materializing each row into a value could not carry one.
    let mut pairs: Vec<(Value, usize)> = Vec::new();
    let mut codomains: Option<Tile> = None;
    // Only the arm holding a row can add to it. Absence needs every arm.
    let mut domain_predicate = tiles.iter().fold(Predicate::True, |all, arm| {
        all.intersect(&arm.level_statement())
    });
    let mut offset = 0usize;
    for tile in tiles {
        let complete = (!domain_predicate.is_true()).then(|| tile.complete_keys());
        let Tile::DataFunction {
            domain,
            codomain,
            deleted,
            ..
        } = tile
        else {
            panic!("flat_merge: expected a collection arm, got {tile:?}");
        };
        let pairs_before = pairs.len();
        let live: Vec<usize> = live_keys(&domain, &deleted).map(|(row, _)| row).collect();
        for &row in &live {
            pairs.push((domain.index_at(row), offset + row));
        }
        // An arm contributing no row is skipped rather than concatenated: it carries an
        // empty column whose kind is whatever its producer happened to build, and
        // concatenating that against a sibling's is a mismatch over nothing.
        if pairs.len() == pairs_before {
            continue;
        }
        offset += domain.len();
        // Arms disagree on whether a compound value rides materialized (`Scalar(Records)`)
        // or as a struct-of-arrays `Record`, so each arm is restated in the declared shape
        // before being concatenated ([`restated_in`]). An arm carrying a level keeps it, with
        // only the value-shaped parts around and beneath it restated: materializing a level
        // is what has no column to go in.
        let mut codomain = restated_in(*codomain, codomain_tiling);
        let held = std::cell::LazyCell::new(|| {
            Predicate::from_column_value(&domain.select_indices(live.iter().copied(), live.len()))
        });
        if let Some(complete) = complete {
            domain_predicate = domain_predicate.union(&held.intersect(&complete));
        }
        if codomain.holds_a_level() {
            // What an arm states beneath a key is the arm's to say only for the keys it holds
            // live: a key it deleted or never held is a sibling's, whose own statement is the
            // one that counts there.
            codomain.map_level_predicates(&mut |depth, stated| {
                stated.intersect(&Predicate::True.qualified_by(&held, depth))
            });
        }
        match &mut codomains {
            Some(acc) => acc.merge_rows(codomain),
            None => codomains = Some(codomain),
        }
    }
    // Disjoint by first-match, so a stable sort by key reassembles the full column
    // in the fed order — matching the domain of the decision record's sibling fields.
    //
    // The keys come from one collection's domain, so they are one `Extent`'s
    // values and mutually comparable. An incomparable pair means two arms were fed
    // *different* domains, which is not a disjoint join at all — the caller built
    // the wrong node — so say that rather than ordering them arbitrarily.
    pairs.sort_by(|(a, _), (b, _)| {
        a.partial_cmp(b).unwrap_or_else(|| {
            panic!(
                "flat_merge: domain keys {a:?} and {b:?} are not comparable, so these \
                 arms are not slices of one domain — a disjoint join requires that, \
                 and a copairing (whose arms deliberately live over distinct index \
                 sets) is the node for arms that do not"
            )
        })
    });
    // Disjointness is a *precondition*, not something the merge can repair: two
    // arms claiming one position put two values at one domain key, which the tile
    // contract forbids ("known data inside a Tile is immutable" — see the
    // interpreter's module docs) and which no type checks. It would fail
    // *silently*: the sort just leaves the duplicates adjacent, and a column one
    // row too long flows on downstream. The guard fan-out gets disjointness from
    // first-match and the tag fan-out from the tags; neither is enforced. Check it
    // where the arms are actually side by side rather than trusting the caller: a
    // value-`Case` whose first-match gates overlap, and a tag fan-out that lost a
    // `variant_project` to const-reduction, both land here. The scan is free
    // beside the sort above, so this is a hard assert rather than a debug one.
    if let Some(w) = pairs.windows(2).find(|w| w[0].0 == w[1].0) {
        panic!(
            "flat_merge: arms are not disjoint — domain key {} is claimed by more \
             than one arm, so the merge would place two values at that key",
            w[0].0
        );
    }
    let keys: Vec<Value> = pairs.iter().map(|(k, _)| k.clone()).collect();
    let picked: Vec<usize> = pairs.iter().map(|(_, row)| *row).collect();
    let codomain = match codomains {
        Some(all) => all.select_rows(&picked),
        None => codomain_tiling.empty_at_no_rows(),
    };
    Tile::data_function(
        Tile::from_values(keys, domain_extent),
        Box::new(codomain),
        domain_predicate,
        BitSet::new(),
    )
}

/// `0..n`, each input's arm tagged by its position.
fn positional(n: usize) -> Vec<FieldKey> {
    (0..n).map(FieldKey::Index).collect()
}

impl TileOperator for UnionOperator {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        for (i, input) in self.inputs.iter().enumerate() {
            visit(value_at(i, &**input));
        }
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let shared = shared_consumer(consumer);
        let input_producers = self
            .inputs
            .iter()
            .zip(&self.tags)
            .map(|(op, tag)| {
                let consumer = if self.flat {
                    forwarding_consumer_keeping_keys(&shared)
                } else {
                    crate::interpreter::forwarding_consumer_tagging(&shared, tag.clone())
                };
                let guard = op.tiling().universal_guard();
                op.clone().subscribe(guard, consumer, cx)
            })
            .collect();
        forwarding_subscription(UnionProducer {
            base: ProducerBase::new(UnionProducer::alloc_id(), self.tiling(), self.clone(), cx),
            inputs: input_producers,
            tags: self.tags.clone(),
            flat: self.flat,
            arm_domains: self.arm_domains.clone(),
            level: self.level,
        })
    }
}

/// Producer for [`UnionOperator`]: concatenates all input `DataFunction` tiles
/// into a single tile with a `Tile::Union` domain and interleaved codomain.
struct UnionProducer {
    base: ProducerBase,
    arm_domains: Option<Arc<FlatDomains>>,
    /// The level the union merges at — see [`UnionOperator::new_flat_at`].
    level: CurryLevel,
    inputs: Vec<Box<dyn TileProducer>>,
    /// Each input's arm's tag ([`UnionOperator::new_tagged`]).
    tags: Vec<FieldKey>,
    /// Flat-merge mode (see [`UnionOperator::new_flat`]).
    flat: bool,
}

/// For each collection level, the paths that can occur in an arm and in any arm.
struct FlatDomains {
    levels: Vec<ArmDomains>,
}

struct ArmDomains {
    arms: Vec<Predicate>,
    covered: Predicate,
}

impl FlatDomains {
    fn new(output: &Tiling, inputs: &[Arc<dyn TileOperator>]) -> Option<Self> {
        fn domain(tiling: &Tiling, depth: usize) -> &Extent {
            let Tiling::DataFunction { domain, .. } = tiling.values_at(CurryLevel::new(depth))
            else {
                unreachable!("a shared collection level has a domain")
            };
            domain
        }
        let depths = 0..output.levels();
        if depths.clone().all(|d| {
            inputs
                .iter()
                .all(|op| domain(op.tiling(), d) == domain(output, d))
        }) {
            return None;
        }
        let mut paths = vec![Predicate::True; inputs.len()];
        let levels = depths
            .map(|depth| {
                let bound = domain(output, depth);
                for (path, input) in paths.iter_mut().zip(inputs) {
                    *path = Predicate::qualified(
                        path.clone(),
                        Self::keys(domain(input.tiling(), depth), bound),
                    );
                }
                ArmDomains {
                    covered: Self::covered(&paths, bound),
                    arms: paths.clone(),
                }
            })
            .collect();
        Some(Self { levels })
    }

    /// Combine tagged masks by tag so a release covering every declared tag can close.
    /// Paths qualified by an enclosing key must keep that qualification.
    fn covered(paths: &[Predicate], bound: &Extent) -> Predicate {
        if paths.iter().any(Predicate::is_true) {
            return Predicate::True;
        }
        if let Extent::Union(tags) = bound {
            let per_tag = tags
                .keys()
                .map(|tag| {
                    let under = paths
                        .iter()
                        .map(|path| path.under_tag(tag))
                        .collect::<Option<Predicate>>()?;
                    Some((tag.clone(), under))
                })
                .collect::<Option<_>>();
            if let Some(per_tag) = per_tag {
                // Keep the tag boundary when subtracting unreleased paths. The final guard
                // closes over the output tiling once those paths have been subtracted.
                return Predicate::tagged(per_tag, false);
            }
        }
        paths.iter().cloned().collect()
    }

    /// The arm's static key space inside the declared bound. Dynamic sources and
    /// restrictions can change membership while the subscription lives.
    fn keys(arm: &Extent, bound: &Extent) -> Predicate {
        use intervalsets::{Bounding, Interval, IntervalSet, Side};
        if arm == bound {
            return Predicate::True;
        }
        match (arm, bound) {
            (Extent::Union(arms), Extent::Union(bounds)) => Predicate::tagged(
                arms.map(|tag, ty| Self::keys(ty, bounds.get(tag).expect("bound includes arm"))),
                false,
            ),
            (Extent::Record(fields), Extent::Record(bounds)) => Predicate::record(
                fields
                    .iter()
                    .map(|(key, ty)| (key.clone(), Self::keys(ty, &bounds[key])))
                    .collect(),
            ),
            (Extent::UIntRange(values), _) => {
                Predicate::intervals(IntervalSet::from_iter(values.intervals().iter().map(|i| {
                    let value = |x: &u64| Value::UInt(*x);
                    match (
                        i.left().map(|b| b.map(value)),
                        i.right().map(|b| b.map(value)),
                    ) {
                        (Some(lo), Some(hi)) => Interval::new_finite(lo, hi),
                        (Some(lo), None) => Interval::new_half_bounded(Side::Left, lo),
                        (None, Some(hi)) => Interval::new_half_bounded(Side::Right, hi),
                        (None, None) => Interval::unbounded(),
                    }
                })))
            }
            (_, Extent::Restricted { base, .. }) => Self::keys(arm, base),
            (Extent::Restricted { base, .. }, _) => Self::keys(base, bound),
            (Extent::DataSourceDomain(source), _) => Self::keys(
                &source
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .element_extent(),
                bound,
            ),
            _ => Predicate::True,
        }
    }
}

impl UnionProducer {
    fn common_release(&self) -> TileGuard {
        let releases = self
            .inputs
            .iter()
            .map(|input| self.whole_positions(input.obsolete_guard()));
        let Some(domains) = &self.arm_domains else {
            return releases
                .reduce(|a, b| a.intersect(&b))
                .unwrap_or_else(|| self.tiling().empty_guard());
        };
        // At a key shared by several arms every one must have released it. A key
        // belonging to no arm can only have a release in the union's local record.
        let releases: Vec<_> = releases.collect();
        TileGuard::flatten_or(
            domains
                .levels
                .iter()
                .enumerate()
                .map(|(depth, level)| {
                    let missing: Predicate = level
                        .arms
                        .iter()
                        .zip(&releases)
                        .map(|(arm, release)| arm.minus(&released_at(release, &[], depth)))
                        .collect();
                    Projection::keys_at(CurryLevel::new(depth), level.covered.minus(&missing))
                        .guard(self.tiling())
                })
                .collect(),
        )
        .closed_over(self.tiling())
    }

    fn whole_positions(&self, guard: TileGuard) -> TileGuard {
        crate::interpreter::tiling::through_shared_levels(
            guard,
            self.tiling().levels(),
            self.tiling(),
        )
    }

    fn release_flat(&self, guard: TileGuard) {
        let whole = self.whole_positions(guard.clone());
        let positions = if whole == guard {
            whole
        } else {
            let mut local = self
                .base
                .release_record()
                .write()
                .unwrap_or_else(PoisonError::into_inner);
            let before = self.whole_positions(local.clone());
            *local = local.union(&guard).closed_over(self.tiling());
            guard_minus(&self.whole_positions(local.clone()), &before)
        };
        for (arm, input) in self.inputs.iter().enumerate() {
            let release = self.arm_positions(&positions, arm);
            input.release(release);
        }
        if positions.is_empty() {
            return;
        }
        // Each synchronous release has now taken responsibility for this callback's
        // positions in its own domain. Other callbacks can still be in flight.
        let represented = match &self.arm_domains {
            Some(domains) => {
                let outside = positions
                    .map_level_predicates(&mut |depth, keys| {
                        keys.minus(&domains.levels[depth].covered)
                    })
                    .closed_over(self.tiling());
                if !outside.is_empty() {
                    let mut local = self
                        .base
                        .release_record()
                        .write()
                        .unwrap_or_else(PoisonError::into_inner);
                    *local = local.union(&outside);
                }
                positions.map_level_predicates(&mut |depth, keys| {
                    keys.intersect(&domains.levels[depth].covered)
                })
            }
            None => positions,
        };
        if let Some(record) = self.base.local_release.get() {
            let keep = Projection::Everything
                .minus(&represented.projection_for(self))
                .guard(self.tiling());
            let mut local = record.write().unwrap_or_else(PoisonError::into_inner);
            *local = local.intersect(&keep);
        }
    }

    fn arm_positions(&self, positions: &TileGuard, arm: usize) -> TileGuard {
        match &self.arm_domains {
            Some(domains) if !positions.is_universal() => {
                positions.map_level_predicates(&mut |depth, keys| {
                    keys.intersect(&domains.levels[depth].arms[arm])
                })
            }
            _ => positions.clone(),
        }
    }

    /// [`flat_merge`] once per row of the standing levels, reassembled beneath them.
    ///
    /// A row's group is a collection in its own right, so retaining it leaves exactly the
    /// flat tile the merge already knows how to handle — which is why the standing case
    /// needs no second merge, only [`Tile::regroup_beneath`]. At level zero there are no
    /// standing levels, and the whole tile goes to [`flat_merge`] directly.
    fn merged(
        &self,
        mut tiles: Vec<Tile>,
        domain_extent: &Extent,
        codomain_tiling: &Tiling,
    ) -> Tile {
        tiles.retain(Tile::is_data_function);
        if tiles.is_empty() {
            return self.tiling().empty_tile();
        }
        let Some(enclosing) = self.level.enclosing() else {
            return flat_merge(tiles, domain_extent, codomain_tiling);
        };
        // The arms are one collection's disjoint slices over the same standing levels. Each
        // is pulled through its own branch and holds the rows it has reached and not
        // released, so the standing rows are the arms' together: every arm's standing
        // levels with nothing beneath, merged by key.
        let empty_group = self.tiling().values_at(self.level).empty_tile();
        let mut standing = tiles
            .iter()
            .map(|tile| tile.per_group(self.tiling(), self.level, &mut |_| empty_group.clone()))
            .reduce(|mut all, one| {
                // The meet below accounts for every arm's share of a standing row.
                all.merge(one);
                all
            })
            .expect("at least one arm is a collection");
        // A standing row is complete once every arm calls it complete, since each holds its
        // own share of what lies beneath: the statements meet, as `flat_merge` meets them at
        // the level it merges. An arm released whole states `True` and constrains nothing.
        for depth in (0..self.level.index()).map(CurryLevel::new) {
            // Each arm's completion at the depth counts what the levels above it state: a merge
            // drops a statement beneath a path an enclosing level states.
            let met = tiles
                .iter()
                .filter(|tile| matches!(tile.values_at(depth), Tile::DataFunction { .. }))
                .map(|tile| tile.complete_paths_at(depth))
                .fold(Predicate::True, |all, one| all.intersect(&one));
            if let Tile::DataFunction {
                domain_predicate, ..
            } = standing.values_at_mut(depth)
            {
                *domain_predicate = met;
            }
        }
        let arms: Vec<_> = tiles
            .iter()
            .map(|tile| {
                (
                    tile.values_at(self.level),
                    tile.rows_by_path(enclosing),
                    tile.complete_paths_at(enclosing),
                )
            })
            .collect();
        standing.regroup_paths(
            self.level,
            self.tiling().values_at(self.level).empty_at_no_rows(),
            &mut |_, path| {
                // An arm that has not reached this row holds nothing of it, but still says
                // whether more may come: complete where the arm calls the row complete, and not
                // otherwise. The arms are disjoint slices of one collection, so its keys are an
                // absence the merge takes as none, and its statement is one the merged row's
                // has to meet.
                let per_arm: Vec<Tile> = arms
                    .iter()
                    .map(|(groups, rows, complete)| {
                        let parent_complete = complete.contains_path(path);
                        if let Some(&at) = rows.get(path) {
                            return groups.group_under(at, path, parent_complete);
                        }
                        let mut group = empty_group.clone();
                        if let Tile::DataFunction {
                            domain_predicate, ..
                        } = &mut group
                        {
                            *domain_predicate = match parent_complete {
                                true => Predicate::True,
                                false => Predicate::False,
                            };
                        }
                        group
                    })
                    .collect();
                flat_merge(per_arm, domain_extent, codomain_tiling)
            },
        )
    }

    /// The arms' tiles as one tile of the union's tiling.
    fn combine(&self, tiles: Vec<Tile>) -> Tile {
        if self.flat {
            // The merged column is described by the operator's *declared* tiling at
            // both ends: the merged domain, the one the arms share or the declared bound,
            // and the codomain shape the decision field carries. Under a standing level the same description sits
            // `level` levels in, and the merge runs once per row of the level above.
            let merged_at = self.tiling().values_at(self.level);
            let (domain_extent, codomain_tiling) = match merged_at {
                Tiling::DataFunction { domain, codomain } => (domain.clone(), (**codomain).clone()),
                other => panic!("a flat union tiling is a function, got {other}"),
            };
            return self.merged(tiles, &domain_extent, &codomain_tiling);
        }

        let mut domains: Vec<Tile> = Vec::new();
        let mut codomains: Vec<Tile> = Vec::new();
        let mut domain_predicates: Vec<Predicate> = Vec::new();
        let mut combined_deleted = BitSet::new();
        let mut domain_offset: usize = 0;

        for (tile, tag) in tiles.into_iter().zip(&self.tags) {
            match tile {
                Tile::DataFunction {
                    domain,
                    codomain,
                    domain_predicate: dp,
                    deleted,
                    ..
                } => {
                    // Shift each deleted index into the combined domain's position space.
                    for idx in deleted.iter() {
                        combined_deleted.insert(idx + domain_offset);
                    }
                    domain_offset += domain.len();
                    let mut codomain = *codomain;
                    if codomain.holds_a_level() {
                        // Nested statements name paths through this arm's outer keys. Tag
                        // those keys and confine unqualified statements to this arm's rows.
                        let live: Vec<_> = (0..domain.len())
                            .filter(|i| !deleted.contains(*i))
                            .collect();
                        let held = Predicate::tagged(
                            TagMap::from_arms(vec![(
                                tag.clone(),
                                Predicate::from_column_value(
                                    &domain.select_indices(live.iter().copied(), live.len()),
                                ),
                            )]),
                            false,
                        );
                        codomain.map_level_predicates(&mut |depth, stated| {
                            stated
                                .with_component_restated(depth + 1, 0, &|key| match key {
                                    Predicate::True | Predicate::False => key.clone(),
                                    _ => Predicate::tagged(
                                        TagMap::from_arms(vec![(tag.clone(), key.clone())]),
                                        false,
                                    ),
                                })
                                .intersect(&Predicate::True.qualified_by(&held, depth))
                        });
                    }
                    domains.push(*domain);
                    codomains.push(codomain);
                    domain_predicates.push(dp);
                }
                other => panic!("UnionProducer: expected a collection tile, got {other:?}"),
            }
        }

        // One predicate per arm, and the arms are every tag of the union's domain.
        let domain_predicate = Predicate::over_every_tag(TagMap::from_arms(
            self.tags.iter().cloned().zip(domain_predicates).collect(),
        ));

        // Build the discriminated-union domain column. Each arm occupies a
        // contiguous run of rows, in arm order.
        let mut next_row = 0usize;
        let union_domain = Tile::Union(TagMap::from_arms(
            self.tags
                .iter()
                .cloned()
                .zip(domains)
                .map(|(tag, d)| {
                    let rows: Vec<usize> = (next_row..next_row + d.len()).collect();
                    next_row += d.len();
                    (tag, UnionArm::new(rows, d))
                })
                .collect(),
        ));
        union_domain.debug_assert_union_invariants();

        // The arms' values stand one after another over the concatenated keys, in arm order
        // — which is what [`Tile::merge_rows`] appends, whatever the values are. A column
        // appends; a collection appends its rows with each run shifted past the keys already
        // there, so an arm holding a collection per key keeps its own grouping.
        //
        // The arms always agree on shape, because two alternative value spaces at one
        // position can only be *tagged* — the solver won't infer an untagged sum from a
        // collision — so differing arms are both `Tile::Union` and appending merges
        // their tag maps.
        //
        // Arms whose codomain tilings differ merge at their join ([`Self::new`]), so each arm
        // is restated in that shape first ([`restated_in`]), as [`flat_merge`] restates its
        // arms: a product arm may arrive as a record of columns, at the top or beneath a level.
        let Tiling::DataFunction {
            codomain: codomain_tiling,
            ..
        } = self.tiling()
        else {
            panic!("a union tiling is a function, got {}", self.tiling())
        };
        let codomain_tiling = (**codomain_tiling).clone();
        let restated = |arm: Tile| restated_in(arm, &codomain_tiling);
        let codomain_tile: Tile = {
            let mut arms = codomains.into_iter().map(restated);
            let mut combined = arms.next().expect("at least one arm");
            for arm in arms {
                combined.merge_rows(arm);
            }
            combined
        };

        Tile::data_function(
            union_domain,
            Box::new(codomain_tile),
            domain_predicate,
            combined_deleted,
        )
    }
}

/// What `keys`, admitting paths whose last key stands at `depth` beneath a tagged union, names of
/// the arm tagged `tag`: each path's outermost key under that tag, and nothing of a path headed
/// by another arm's key.
fn under_arm(keys: &Predicate, depth: usize, tag: &FieldKey) -> Predicate {
    match keys {
        Predicate::Or(arms) => Predicate::union_all(
            arms.iter()
                .map(|admitted| under_arm(admitted, depth, tag))
                .collect(),
        ),
        Predicate::Qualified { enclosing, here } if depth > 0 => {
            Predicate::qualified(under_arm(enclosing, depth - 1, tag), (**here).clone())
        }
        unqualified if depth > 0 => unqualified.clone(),
        Predicate::True | Predicate::False => keys.clone(),
        tagged @ Predicate::Union { .. } => tagged
            .under_tag(tag)
            .unwrap_or_else(|| unreachable!("matched as a union predicate")),
        other => panic!("a tagged union's outermost keys are named by tag, not {other:?}"),
    }
}

impl TileProducer for UnionProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        for (i, p) in self.inputs.iter().enumerate() {
            visit(&format!("_{i}"), &**p);
        }
    }

    /// It restates every level: a flat union's arms share its keys at each level, and beneath a
    /// tagged union's outermost keys each arm's keys stand under the arm's tag
    /// ([`under_arm`]).
    fn restates(&self) -> Restates {
        Restates::Every
    }

    /// A flat union's arms are disjoint slices of one collection, so each is pulled at the
    /// projection and the merge is cut to it. A tagged union's keys carry the arm's tag: a
    /// projection reaches each arm as what it names under that arm's tag, as a release does, and
    /// an arm it names nothing of is not pulled.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        // Closed over the tags first, so a pull of every arm reads as the pull of everything it
        // is. The levels stay open, so a pull of a row's keys past its last position reaches the
        // arms, which state those keys complete. Closing over the levels would drop that pull, and
        // the keys would stay open.
        let projection_guard = projection_guard.closed_over_tags(self.tiling());
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        if let (false, Projection::Keys { level, keys }) = (self.flat, &projection)
            && *level != CurryLevel::OUTERMOST
        {
            let tiles: Vec<Tile> = self
                .inputs
                .iter()
                .zip(&self.tags)
                .map(|(p, tag)| match under_arm(keys, level.index(), tag) {
                    under if under.is_false() => p.tiling().empty_tile(),
                    under => p.get(Projection::keys_at(*level, under).guard(p.tiling())),
                })
                .collect();
            let mut merged = self.combine(tiles);
            merged.restrict_to(&projection, self.tiling());
            return merged;
        }
        let tags = match (&projection_guard, self.flat) {
            (_, true) => None,
            (_, false) if projection == Projection::Everything => None,
            (TileGuard::Function(FunctionGuard::Domain(pred @ Predicate::Union { .. })), false) => {
                debug_assert_eq!(
                    self.level,
                    CurryLevel::OUTERMOST,
                    "a tagged union merges at the outermost level"
                );
                Some(pred.clone())
            }
            _ => panic!(
                "{} keys its rows by arm, and a projection reaches an arm only as a guard of its \
                 outermost keys by tag: {projection_guard:?}",
                self.name()
            ),
        };
        // A release can move from the local record to the inputs during a pull.
        // Snapshot the local side first so an earlier arm snapshot cannot resurrect a field.
        let local = self.base.local_release.get().map(|record| {
            record
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .clone()
        });
        let tiles: Vec<Tile> = self
            .inputs
            .iter()
            .enumerate()
            .map(|(arm, p)| {
                // An arm the consumer has fully released contributes nothing.
                // `release_impl` below splits a per-variant guard, so one arm can be
                // universally released while its siblings are still producing — and
                // released positions must never reappear in this operator's output.
                // The arm still has to *appear* here, since the arms are
                // positional, so it contributes an empty but **decided** tile: empty
                // because its positions are released, decided because nothing more
                // will ever arrive from it (the default `empty_tile` reads as "not
                // ready", which would hold the union non-terminal forever).
                if p.obsolete_guard().is_universal() {
                    let mut released = p.tiling().empty_tile();
                    if let Tile::DataFunction {
                        domain_predicate, ..
                    } = &mut released
                    {
                        *domain_predicate = Predicate::True;
                    }
                    return released;
                }
                match &tags {
                    None if let Some(domains) = &self.arm_domains => {
                        let mut tile =
                            p.get(self.arm_positions(&projection.guard(p.tiling()), arm));
                        // Outside this arm's domain the absence of a row is already decided.
                        tile.map_level_predicates(&mut |depth, stated| match domains
                            .levels
                            .get(depth)
                        {
                            Some(level) => stated.union(&Predicate::True.minus(&level.arms[arm])),
                            None => stated.clone(),
                        });
                        tile
                    }
                    None => p.get(projection.guard(p.tiling())),
                    Some(pred) => {
                        let under = pred
                            .under_tag(&self.tags[arm])
                            .unwrap_or_else(|| unreachable!("matched as a union predicate"));
                        match under.is_false() {
                            // The arms are positional, so an arm the guard names nothing of
                            // still appears, as an empty tile that states nothing complete.
                            true => p.tiling().empty_tile(),
                            false => p.get(TileGuard::Function(FunctionGuard::Domain(under))),
                        }
                    }
                }
            })
            .collect();
        let mut merged = self.combine(tiles);
        if let Some(local) = local
            && !local.is_empty()
        {
            merged.remove_guarded(local);
        }
        merged.restrict_to(&projection, self.tiling());
        merged
    }

    fn obsolete_guard(&self) -> TileGuard {
        if self.flat {
            // A flat domain is shared: a key can still arrive from any one of the inputs.
            let local = self.base.recorded_release();
            return local
                .union(&self.common_release())
                .closed_over(self.tiling());
        }
        let mut released = self.tiling().empty_guard();
        for (tag, input) in self.tags.iter().zip(&self.inputs) {
            let at_tag =
                |keys| Predicate::tagged(TagMap::from_arms(vec![(tag.clone(), keys)]), false);
            let tagged = input
                .obsolete_guard()
                .map_level_predicates(&mut |depth, keys| {
                    keys.with_component_restated(depth, 0, &|outer| at_tag(outer.clone()))
                        .intersect(&at_tag(Predicate::True).descend(depth))
                });
            released = released.union(&tagged);
        }
        released.closed_over(self.tiling())
    }

    fn forward_release(&self, guard: TileGuard) {
        assert!(guard.check_from(self.tiling()));
        self.release_impl(TileGuard::flatten_or(vec![guard]));
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        if self.flat {
            return self.release_flat(obsolete_guard);
        }
        match obsolete_guard {
            g if g.is_empty() => {}
            g if g.is_universal() => {
                for input in &self.inputs {
                    input.release(input.tiling().universal_guard());
                }
            }
            // Strip the outer arm tag from every qualified path, including releases
            // beneath the outermost keys and inside record fields.
            g => {
                for (tag, input) in self.tags.iter().zip(self.inputs.iter()) {
                    input.release(
                        g.map_level_predicates(&mut |depth, pred| under_arm(pred, depth, tag)),
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::FieldKey;
    use crate::interpreter::tile_operators::test_helpers::{GuardLog, ProjectionSpy};
    use crate::interpreter::{BaseType, ColumnValue, Extent};
    use std::sync::Arc;
    use std::sync::RwLock;

    // ── under_arm ────────────────────────────────────────────────────────────

    /// Beneath a tagged union, key 5 under arm 1's key 2 names key 5 under key 2 of arm 1 and
    /// nothing of arm 0; key 5 under every outer key names it under every key of each arm.
    #[test]
    fn a_path_beneath_a_tagged_union_reaches_the_arm_its_outer_key_is_tagged_with() {
        let point = |k: u64| Predicate::point(Value::UInt(k));
        let tagged = Predicate::tagged(
            TagMap::from_positional(vec![Predicate::False, point(2)]),
            false,
        );
        let path = Predicate::qualified(tagged, point(5));
        assert!(under_arm(&path, 1, &FieldKey::Index(0)).is_false());
        assert_eq!(
            under_arm(&path, 1, &FieldKey::Index(1)),
            Predicate::qualified(point(2), point(5))
        );
        assert_eq!(under_arm(&point(5), 1, &FieldKey::Index(0)), point(5));
    }

    /// Tagging a region of an arm and reading the union's region back under the arm's tag gives
    /// the region again, at the outermost level and beneath it; under another tag it names
    /// nothing.
    #[test]
    fn tagging_a_region_and_reading_it_under_the_tag_round_trips() {
        let point = |k: u64| Predicate::point(Value::UInt(k));
        let record = |a: u64, b: u64| {
            Predicate::point(Value::Record(HashMap::from([
                ("a".into(), Value::UInt(a)),
                ("b".into(), Value::UInt(b)),
            ])))
        };
        // Two record points differing in both fields, which no componentwise join merges.
        let records = record(1, 1).union(&record(2, 2));
        let union_key = Predicate::tagged(
            TagMap::from_arms(vec![(FieldKey::Index(3), point(1))]),
            false,
        );
        let (tag, other) = (FieldKey::Index(1), FieldKey::Index(0));
        let regions = [
            (0, point(2)),
            (0, Predicate::True),
            (1, point(5)),
            (1, Predicate::qualified(point(2), point(5))),
            (2, point(7)),
            (
                2,
                Predicate::qualified(Predicate::qualified(point(2), point(5)), point(7)),
            ),
            (2, Predicate::qualified(point(5), point(7))),
            (0, records.clone()),
            (0, union_key),
            (1, Predicate::qualified(point(2), records)),
            (1, Predicate::qualified(point(2), point(5)).union(&point(6))),
            (
                1,
                Predicate::qualified(point(2), Predicate::True)
                    .union(&Predicate::qualified(point(0), point(9))),
            ),
        ];
        for (depth, keys) in regions {
            let tagged =
                match Projection::keys_at(CurryLevel::new(depth), keys.clone()).tagged(&tag) {
                    part @ (Projection::Within { .. } | Projection::Or(_)) => {
                        Projection::refuse_part_of_values("the round trip through a tag", &part)
                    }
                    Projection::Keys { keys, .. } => keys,
                    Projection::Everything => Predicate::True,
                    Projection::Nothing => Predicate::False,
                    Projection::Fields { .. } | Projection::Arms(_) => {
                        unreachable!("a tagged region names keys")
                    }
                };
            assert_eq!(under_arm(&tagged, depth, &tag), keys, "{depth}: {tagged:?}");
            // A tagged union reads its outermost keys as one union predicate.
            if depth == 0 {
                assert!(matches!(tagged, Predicate::Union { .. }), "{tagged:?}");
            }
            assert!(
                under_arm(&tagged, depth, &other).is_false(),
                "{depth}: {tagged:?}"
            );
        }
    }

    /// A pull of a row's keys past the last position of a finite range reaches the arms, which
    /// state those keys complete; the union's answer states them complete too, so a reader closing
    /// the row learns it has ended.
    #[test]
    fn a_pull_past_a_rows_last_position_answers_it_complete() {
        let positions = Extent::uint_range(3);
        let arm_tiling = Tiling::data_function(
            Extent::UInt,
            Tiling::data_function(
                positions.clone(),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        let arm = |values: Vec<i64>| {
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(vec![0])),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::from_indices(vec![0, 1, 2]),
                    Box::new(Tile::Scalar(ColumnValue::ints(values))),
                    Predicate::True,
                    BitSet::new(),
                )),
                Predicate::True,
                BitSet::new(),
            )
        };
        let (input, _, _) = ProjectionSpy::new(arm(vec![1, 2, 3]), arm_tiling.clone());
        let (sibling, _, _) = ProjectionSpy::new(arm(vec![4, 5, 6]), arm_tiling.clone());
        let mut union = UnionProducer {
            arm_domains: None,
            base: ProducerBase::unowned(UnionProducer::alloc_id(), &arm_tiling),
            inputs: vec![Box::new(input), Box::new(sibling)],
            tags: positional(2),
            flat: true,
            level: CurryLevel::new(1),
        };
        let past_the_end = Predicate::qualified(
            Predicate::point(Value::UInt(0)),
            Predicate::True.minus(&Predicate::at_or_below(Value::index(2))),
        );
        let guard = Projection::keys_at(CurryLevel::new(1), past_the_end).guard(&arm_tiling);
        let answer = union.read_in_pipeline(guard);
        assert!(
            answer
                .completion_at(CurryLevel::new(1))
                .contains_path(&[Value::UInt(0), Value::index(3)]),
            "{answer:?}"
        );
    }

    #[rstest::rstest]
    #[case::flat(true)]
    #[case::tagged(false)]
    fn a_nested_projection_widens_only_the_arm_read(#[case] flat: bool) {
        struct OuterOnly {
            base: ProducerBase,
            input: ProjectionSpy,
        }

        impl TileProducer for OuterOnly {
            impl_producer_base!();

            fn get_impl(&self, guard: TileGuard) -> Tile {
                self.input.get(guard)
            }

            fn release_impl(&self, guard: TileGuard) {
                self.input.release(guard);
            }
        }

        let uint = Extent::UInt;
        let inner = Tiling::data_function(uint.clone(), Tiling::cells(uint.clone()));
        let arm_tiling = Tiling::data_function(uint.clone(), inner.clone());
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::Scalar(ColumnValue::UInts(vec![0, 1, 0, 1])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![10, 11, 20, 21]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let mut sibling = tile.clone();
        if flat && let Tile::DataFunction { domain, .. } = &mut sibling {
            **domain = Tile::Scalar(ColumnValue::UInts(vec![2, 3]));
        }
        let (sibling, sibling_pulled, _) = ProjectionSpy::new(sibling, arm_tiling.clone());
        let (input, pulled, _) = ProjectionSpy::new(tile, arm_tiling.clone());
        let tiling = Tiling::data_function(
            if flat {
                uint
            } else {
                Extent::Union(TagMap::from_positional(vec![uint.clone(), uint]))
            },
            inner,
        );
        let mut union = UnionProducer {
            arm_domains: None,
            base: ProducerBase::unowned(UnionProducer::alloc_id(), &tiling),
            inputs: vec![
                Box::new(OuterOnly {
                    base: ProducerBase::unowned(OuterOnly::alloc_id(), &arm_tiling),
                    input,
                }),
                Box::new(OuterOnly {
                    base: ProducerBase::unowned(OuterOnly::alloc_id(), &arm_tiling),
                    input: sibling,
                }),
            ],
            tags: positional(2),
            flat,
            level: CurryLevel::OUTERMOST,
        };
        let outer = |key| {
            if flat {
                Value::UInt(key)
            } else {
                Value::Union {
                    tag: FieldKey::Index(0),
                    inner: Box::new(Value::UInt(key)),
                }
            }
        };
        for key in [0, 1] {
            let path = vec![outer(0), Value::UInt(key)];
            let projection = Projection::keys_at(CurryLevel::new(1), Predicate::exactly(&path));
            let guard = projection.guard(&tiling);
            let answer = union.read_in_pipeline(guard.clone());
            assert_eq!(
                answer.paths_at(CurryLevel::new(1)),
                std::slice::from_ref(&path)
            );
            assert_eq!(
                answer.deepest_values(),
                &Tile::Scalar(ColumnValue::UInts(vec![10 + key]))
            );
            let complete = answer.completion_at(CurryLevel::new(1));
            assert!(complete.contains_path(&path));
            assert!(!complete.contains_path(&[outer(0), Value::UInt(1 - key)]));
            assert!(!complete.contains_path(&[outer(1), Value::UInt(key)]));
            assert_eq!(
                pulled.read().unwrap_or_else(PoisonError::into_inner).last(),
                Some(
                    &Projection::keys_at(CurryLevel::OUTERMOST, Predicate::point(Value::UInt(0)))
                        .guard(&arm_tiling)
                ),
            );
            // The arm is declared at the level the union is pulled at, and widens its own pull to
            // its outermost keys, the only ones it restates (`TileProducer::get`).
            assert_eq!(
                union.input_level("_0", CurryLevel::new(1)),
                Some(CurryLevel::new(1))
            );
            union.release(guard);
        }
        assert_eq!(
            pulled.read().unwrap_or_else(PoisonError::into_inner).len(),
            2
        );
        if !flat {
            assert!(
                sibling_pulled
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .is_empty()
            );
            let path = vec![
                Value::Union {
                    tag: FieldKey::Index(1),
                    inner: Box::new(Value::UInt(0)),
                },
                Value::UInt(0),
            ];
            let projection = Projection::keys_at(CurryLevel::new(1), Predicate::exactly(&path));
            let answer = union.read_in_pipeline(projection.guard(&tiling));
            assert_eq!(answer.paths_at(CurryLevel::new(1)), [path]);
            assert_eq!(
                answer.deepest_values(),
                &Tile::Scalar(ColumnValue::UInts(vec![10]))
            );
            assert!(
                !answer
                    .completion_at(CurryLevel::new(1))
                    .contains_path(&[outer(0), Value::UInt(0)])
            );
            assert_eq!(
                pulled.read().unwrap_or_else(PoisonError::into_inner).len(),
                2,
                "the first arm is not read for its sibling"
            );
        }
    }

    // ── UnionProducer::release_impl ───────────────────────────────────────────

    fn int_function_tiling() -> Tiling {
        Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        )
    }

    fn int_function_tile() -> Tile {
        Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20]))),
            Predicate::True,
            BitSet::new(),
        )
    }

    /// A `DataFunction` operator with a chosen tiling, for asserting on what
    /// [`UnionOperator::new`] *declares* (the tiling), independent of any data.
    struct TilingOnly(Tiling);

    impl TileOperator for TilingOnly {
        // A test double holds no operator, and no session walks one.
        fn visit_inputs(&self, _visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {}
        fn tiling(&self) -> &Tiling {
            &self.0
        }
        fn subscribe(
            self: std::sync::Arc<Self>,
            _intent_guard: TileGuard,
            _consumer: Box<dyn Consumer>,
            _cx: &mut SubscribeContext,
        ) -> Box<dyn TileProducer> {
            unimplemented!("tiling-only stub is never pulled")
        }
    }

    fn named_variant(arms: &[(&str, Extent)]) -> Extent {
        Extent::Union(TagMap::from_arms(
            arms.iter()
                .map(|(t, e)| (FieldKey::Name((*t).into()), e.clone()))
                .collect(),
        ))
    }

    #[test]
    fn a_join_appends_row_oriented_and_columnar_records_at_its_declared_width() {
        let extent = Extent::Record([("a".into(), Extent::Base(BaseType::Int))].into());
        let tiling = Tiling::cells(extent);
        let wide = Value::Record([("a".into(), Value::int(7)), ("w".into(), Value::int(8))].into());
        let mut result = restated_in(Tile::Scalar(ColumnValue::Variants(vec![wide])), &tiling);
        let narrow = Tile::record([("a".into(), Tile::Scalar(ColumnValue::ints(vec![9])))].into());
        result.merge_rows(restated_in(narrow, &tiling));
        assert_eq!(
            result,
            Tile::record([("a".into(), Tile::Scalar(ColumnValue::ints(vec![7, 9])))].into())
        );
    }

    fn function_with_codomain(codomain: Extent) -> std::sync::Arc<dyn TileOperator> {
        std::sync::Arc::new(TilingOnly(Tiling::data_function(
            Extent::UInt,
            Tiling::cells(codomain),
        )))
    }

    fn union_codomain(op: &UnionOperator) -> Tiling {
        let Tiling::DataFunction { codomain, .. } = op.tiling() else {
            panic!("a union of functions is a function");
        };
        (**codomain).clone()
    }

    /// **The declared codomain is used, not one derived from the arms.**
    ///
    /// The two cases that used to be told apart by whether the arms' extents had
    /// a join — differently-tagged variants merging into one tag set, and
    /// unrelated extents staying a positional sum — are now one case: whatever
    /// the node's type says. Both are exercised here at a declaration the old
    /// derivation would *not* have reached from these arms, so the test fails if
    /// anything starts re-deriving.
    #[test]
    fn codomain_of_differing_arms_is_the_declared_one() {
        // Differently-tagged variant arms, declared as the merged tag set —
        // the column the union actually builds, with the arm that did not occur
        // left empty.
        let merged = named_variant(&[
            ("neg", Extent::Base(BaseType::Int)),
            ("pos", Extent::Base(BaseType::Int)),
        ]);
        let op = UnionOperator::new(
            vec![
                function_with_codomain(named_variant(&[("pos", Extent::Base(BaseType::Int))])),
                function_with_codomain(named_variant(&[("neg", Extent::Base(BaseType::Int))])),
            ],
            merged.clone(),
        );
        assert_eq!(union_codomain(&op), Tiling::cells(merged));

        // Unrelated arm extents, declared as the positional sum a `++` of two
        // differently-typed collections is typed at.
        let positional = Extent::Union(TagMap::from_positional(vec![
            Extent::Base(BaseType::Int),
            Extent::Base(BaseType::String),
        ]));
        let op = UnionOperator::new(
            vec![
                function_with_codomain(Extent::Base(BaseType::Int)),
                function_with_codomain(Extent::Base(BaseType::String)),
            ],
            positional.clone(),
        );
        assert_eq!(union_codomain(&op), Tiling::cells(positional));

        // And a declaration *narrower* than either arm — the record-width join
        // the type layer computes and `Extent` has no rule for. The old
        // derivation answered a positional sum here, which nothing downstream
        // could project.
        let rec = |fields: &[(&str, Extent)]| {
            Extent::record(
                fields
                    .iter()
                    .map(|(n, e)| ((*n).into(), e.clone()))
                    .collect(),
            )
        };
        let narrow = rec(&[("a", Extent::Base(BaseType::Int))]);
        let op = UnionOperator::new(
            vec![
                function_with_codomain(rec(&[
                    ("a", Extent::Base(BaseType::Int)),
                    ("b", Extent::Base(BaseType::Int)),
                ])),
                function_with_codomain(narrow.clone()),
            ],
            narrow.clone(),
        );
        assert_eq!(union_codomain(&op), Tiling::cells(narrow));
    }

    /// Agreeing arms keep their shared **tiling**, which is the one thing the
    /// operands know that the declared extent does not: a `Tiling::Record` is
    /// struct-of-arrays, and an `Extent::Record` cannot say which of the two
    /// column representations is meant.
    #[test]
    fn codomain_of_agreeing_arms_keeps_their_tiling() {
        let op = UnionOperator::new(
            vec![
                function_with_codomain(Extent::Base(BaseType::Int)),
                function_with_codomain(Extent::Base(BaseType::Int)),
            ],
            Extent::Base(BaseType::Int),
        );
        assert_eq!(
            union_codomain(&op),
            Tiling::Scalar(Extent::Base(BaseType::Int))
        );
    }

    /// Differing arms merge into one column, which is also the only codomain shape
    /// `UnionProducer` can build. An arm holding a level is rejected at construction. Declaring
    /// it a scalar column of functions would describe a tile the producer cannot emit, and the
    /// program would fail at the first `get`.
    #[test]
    #[should_panic(expected = "arms with differing codomains merge into one column")]
    fn differing_non_scalar_codomains_are_rejected_at_construction() {
        let nested = std::sync::Arc::new(TilingOnly(Tiling::data_function(
            Extent::UInt,
            int_function_tiling(),
        ))) as std::sync::Arc<dyn TileOperator>;
        let _ = UnionOperator::new(
            vec![function_with_codomain(Extent::Base(BaseType::Int)), nested],
            Extent::Base(BaseType::Int),
        );
    }

    /// `{a: Int, n: {c: Int, d: Int}}`, a record holding a record.
    fn nested_record() -> Extent {
        let int = || Extent::Base(BaseType::Int);
        let inner = Extent::record(HashMap::from([("c".into(), int()), ("d".into(), int())]));
        Extent::record(HashMap::from([("a".into(), int()), ("n".into(), inner)]))
    }

    /// The tiling of [`nested_record`] as a record of tiles, field by field.
    fn nested_record_of_tiles() -> Tiling {
        let int = || Tiling::cells(Extent::Base(BaseType::Int));
        Tiling::Record(HashMap::from([
            ("a".into(), int()),
            (
                "n".into(),
                Tiling::Record(HashMap::from([("c".into(), int()), ("d".into(), int())])),
            ),
        ]))
    }

    /// A nested record arrives as a record of tiles from `MakeRecord` or a `Zip`, and as one
    /// column of records from a literal list or a fused element-wise map. The two layouts hold
    /// the same values, so the union takes both and declares one column of records.
    #[test]
    fn arms_that_lay_out_a_nested_record_differently_merge_into_one_column() {
        let tiles = std::sync::Arc::new(TilingOnly(Tiling::data_function(
            Extent::UInt,
            nested_record_of_tiles(),
        ))) as std::sync::Arc<dyn TileOperator>;
        let op = UnionOperator::new(
            vec![function_with_codomain(nested_record()), tiles],
            nested_record(),
        );
        assert_eq!(union_codomain(&op), Tiling::cells(nested_record()));
    }

    /// A record holding a level at any depth has no column to go in, so an arm that is one is
    /// rejected at construction, as a bare level is.
    #[test]
    #[should_panic(expected = "arms with differing codomains merge into one column")]
    fn a_record_holding_a_level_at_any_depth_is_rejected_at_construction() {
        let int = || Tiling::cells(Extent::Base(BaseType::Int));
        let holding = Tiling::Record(HashMap::from([
            ("a".into(), int()),
            (
                "n".into(),
                Tiling::Record(HashMap::from([("c".into(), int_function_tiling())])),
            ),
        ]));
        let arm = std::sync::Arc::new(TilingOnly(Tiling::data_function(Extent::UInt, holding)))
            as std::sync::Arc<dyn TileOperator>;
        let _ = UnionOperator::new(
            vec![function_with_codomain(nested_record()), arm],
            nested_record(),
        );
    }

    /// The values of the two layouts merge into one column of records, in key order.
    #[test]
    fn flat_merge_restates_a_nested_record_of_tiles_as_a_column() {
        let ints = |v: &[i64]| Tile::Scalar(ColumnValue::ints(v.to_vec()));
        let column = Tile::data_function(
            Tile::from_indices(vec![0]),
            Box::new(Tile::record(HashMap::from([
                ("a".into(), ints(&[1])),
                (
                    "n".into(),
                    Tile::record(HashMap::from([
                        ("c".into(), ints(&[2])),
                        ("d".into(), ints(&[3])),
                    ])),
                ),
            ]))),
            Predicate::True,
            BitSet::new(),
        );
        let tiles = Tile::data_function(
            Tile::from_indices(vec![1]),
            Box::new(Tile::record(HashMap::from([
                ("a".into(), ints(&[4])),
                (
                    "n".into(),
                    Tile::record(HashMap::from([
                        ("c".into(), ints(&[5])),
                        ("d".into(), ints(&[6])),
                    ])),
                ),
            ]))),
            Predicate::True,
            BitSet::new(),
        );
        let out = flat_merge(
            vec![tiles, column],
            &Extent::uint_range(2),
            &Tiling::cells(nested_record()),
        );
        let Tile::DataFunction { codomain, .. } = out else {
            panic!("flat merge yields a Function");
        };
        let want = Tile::record(HashMap::from([
            ("a".into(), ints(&[1, 4])),
            (
                "n".into(),
                Tile::record(HashMap::from([
                    ("c".into(), ints(&[2, 5])),
                    ("d".into(), ints(&[3, 6])),
                ])),
            ),
        ]));
        assert_eq!(*codomain, want);
    }

    // ── flat_merge: the arms' domains must partition, not overlap ─────────────

    /// A `DataFunction` arm holding `(key, value)` pairs — one slice of the
    /// fed element stream, as a tag fan-out or a first-match value-`Case` produces.
    fn flat_arm(pairs: &[(u64, i64)]) -> Tile {
        Tile::data_function(
            Tile::from_indices(pairs.iter().map(|(k, _)| *k)),
            Box::new(Tile::Scalar(ColumnValue::ints(
                pairs.iter().map(|(_, v)| *v).collect(),
            ))),
            Predicate::True,
            BitSet::new(),
        )
    }

    /// An arm over `[0, 𝑛)` holding `Int`s, for the tiling a flat merge declares.
    fn uint_range_arm(n: u64) -> std::sync::Arc<dyn TileOperator> {
        std::sync::Arc::new(TilingOnly(Tiling::data_function(
            Extent::uint_range(n),
            Tiling::cells(Extent::Base(BaseType::Int)),
        )))
    }

    /// The legs of a realized sum are each over their own arm's domain, and merge under the
    /// bound the sum's type declares.
    #[test]
    fn a_flat_merge_over_a_declared_domain_keys_arms_over_different_domains() {
        let op = UnionOperator::new_flat_over(
            vec![uint_range_arm(2), uint_range_arm(3)],
            Some(Extent::all_indices()),
            Extent::Base(BaseType::Int),
            CurryLevel::OUTERMOST,
        );
        assert_eq!(
            *op.tiling(),
            Tiling::data_function(
                Extent::all_indices(),
                Tiling::Scalar(Extent::Base(BaseType::Int)),
            )
        );
    }

    /// A declared domain that leaves out an arm's keys cannot key that arm's rows.
    #[test]
    #[should_panic(expected = "does not include an arm's")]
    fn a_flat_merge_over_a_declared_domain_refuses_an_arm_outside_it() {
        let _ = UnionOperator::new_flat_over(
            vec![uint_range_arm(2), uint_range_arm(3)],
            Some(Extent::uint_range(2)),
            Extent::Base(BaseType::Int),
            CurryLevel::OUTERMOST,
        );
    }

    /// The precondition holding: disjoint arms reassemble into the full column,
    /// sorted by position, whatever order the arms arrive in.
    #[test]
    fn flat_merge_reassembles_disjoint_arms_by_position() {
        let out = flat_merge(
            vec![flat_arm(&[(1, 20), (3, 40)]), flat_arm(&[(0, 10), (2, 30)])],
            &Extent::uint_range(4),
            &Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let Tile::DataFunction {
            domain, codomain, ..
        } = out
        else {
            panic!("flat merge yields a Function");
        };
        assert_eq!(domain, Box::new(Tile::from_indices(vec![0, 1, 2, 3])));
        assert_eq!(
            *codomain,
            Tile::Scalar(ColumnValue::ints(vec![10, 20, 30, 40]))
        );
    }

    /// A fed stream whose own index set is a **coproduct** keys its rows
    /// `Union { tag, inner }`, not `UInt` — the shape a `match` over a
    /// conditional-element comprehension merges. Reassembly needs nothing new: the
    /// order on a tagged pair is lexicographic by tag then payload, so the arms
    /// interleave back into the fed order across both tags.
    #[test]
    fn flat_merge_reassembles_coproduct_keyed_arms() {
        let key = |tag: usize, inner: u64| Value::Union {
            tag: FieldKey::Index(tag),
            inner: Box::new(Value::index(inner)),
        };
        let arm = |pairs: Vec<(Value, i64)>| {
            Tile::data_function(
                Tile::from_values(
                    pairs.iter().map(|(k, _)| k.clone()).collect(),
                    &coproduct_extent(),
                ),
                Box::new(Tile::Scalar(ColumnValue::ints(
                    pairs.iter().map(|(_, v)| *v).collect(),
                ))),
                Predicate::True,
                BitSet::new(),
            )
        };
        // Arms arrive out of order and each straddles both tags.
        let out = flat_merge(
            vec![
                arm(vec![(key(0, 1), 20), (key(1, 0), 30)]),
                arm(vec![(key(0, 0), 10), (key(1, 1), 40)]),
            ],
            &coproduct_extent(),
            &Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let Tile::DataFunction {
            domain, codomain, ..
        } = out
        else {
            panic!("flat merge yields a Function");
        };
        assert_eq!(
            (0..domain.len())
                .map(|i| domain.index_at(i))
                .collect::<Vec<_>>(),
            vec![key(0, 0), key(0, 1), key(1, 0), key(1, 1)],
            "tagged keys reassemble by tag then payload"
        );
        assert_eq!(
            *codomain,
            Tile::Scalar(ColumnValue::ints(vec![10, 20, 30, 40]))
        );
    }

    /// Two `[0, 1]` halves under a positional sum — the extent a conditional-element
    /// comprehension gives its result.
    fn coproduct_extent() -> Extent {
        Extent::Union(TagMap::from_positional(vec![
            Extent::uint_range(2),
            Extent::uint_range(2),
        ]))
    }

    /// The precondition violated. Overlapping arms are a **caller** bug — a
    /// value-`Case` whose first-match gates are not actually exclusive, or a tag
    /// fan-out that lost a `variant_project` — and the merge cannot repair it:
    /// two values at one domain key violate monotonic merge however it picks.
    /// Left unchecked it is silent, since the sort just leaves the duplicates
    /// adjacent and a column one row too long flows on downstream.
    #[test]
    #[should_panic(expected = "domain key 1 is claimed by more than one arm")]
    fn flat_merge_rejects_arms_that_claim_one_position_twice() {
        let _ = flat_merge(
            vec![flat_arm(&[(0, 10), (1, 20)]), flat_arm(&[(1, 99)])],
            &Extent::uint_range(2),
            &Tiling::cells(Extent::Base(BaseType::Int)),
        );
    }

    /// `release_impl` splits a per-variant guard, so one arm can be fully released
    /// while its siblings still produce. That arm must not be pulled again — the
    /// release promised never to request those positions, and re-delivering
    /// released data is exactly what a consumer that has moved on must not see.
    ///
    /// Both arms here hold data, so a pull that ignored the release would show arm
    /// 0's rows in the output. (In a debug build the central pull-after-release
    /// assertion in `TileProducer::get` catches it too.)
    #[test]
    fn a_fully_released_arm_is_not_pulled_again() {
        use crate::interpreter::tile_operators::test_helpers::TestTileProducer;

        let arm_tiling = int_function_tiling();
        let inputs: Vec<Box<dyn TileProducer>> = (0..2)
            .map(|_| {
                Box::new(TestTileProducer::new(
                    int_function_tile(),
                    arm_tiling.clone(),
                )) as Box<dyn TileProducer>
            })
            .collect();
        let union_tiling = Tiling::data_function(
            Extent::Union(TagMap::from_positional(vec![
                Extent::Base(BaseType::Int),
                Extent::Base(BaseType::Int),
            ])),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let mut producer = UnionProducer {
            arm_domains: None,
            base: ProducerBase::unowned(UnionProducer::alloc_id(), &union_tiling),
            inputs,
            // Tagged, not flat-merged: the assertions below read per-arm
            // variants off a `Tile::Union` domain.
            tags: positional(2),
            flat: false,
            level: CurryLevel::OUTERMOST,
        };

        // Release arm 0 in full, leaving arm 1 live.
        producer.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::over_every_tag(TagMap::from_positional(vec![
                Predicate::True,
                Predicate::False,
            ])),
        )));
        let tile = producer.read_in_pipeline(union_tiling.universal_guard());

        let Tile::DataFunction { domain, .. } = tile else {
            panic!("a union of functions is a function");
        };
        let Tile::Union(arms) = *domain else {
            panic!("the union domain is a discriminated union, got {domain:?}");
        };
        let variants = arms.into_values();
        assert_eq!(
            variants[0].len(),
            0,
            "the released arm contributes nothing; it was not re-pulled"
        );
        assert_eq!(
            variants[1].len(),
            2,
            "the live arm still contributes its rows"
        );
    }

    /// Build a `UnionProducer` with two spy inputs that record what guard they receive.
    ///
    /// Returns the producer plus `Arc<RwLock<Vec<TileGuard>>>` for each input.
    #[allow(clippy::type_complexity)]
    fn make_union_producer_with_spies() -> (
        UnionProducer,
        Arc<RwLock<Vec<TileGuard>>>,
        Arc<RwLock<Vec<TileGuard>>>,
    ) {
        struct SpyProducer {
            base: ProducerBase,
            tile: Tile,
            log: Arc<RwLock<Vec<TileGuard>>>,
        }

        impl TileProducer for SpyProducer {
            impl_producer_base!();
            fn add_inspect_children(
                &self,
                node: InspectNode,
                _walk: &mut Inspection<'_>,
            ) -> InspectNode {
                node
            }
            fn get_impl(&self, _: TileGuard) -> Tile {
                self.tile.clone()
            }
            fn release_impl(&self, obsolete_guard: TileGuard) {
                self.log
                    .write()
                    .unwrap_or_else(PoisonError::into_inner)
                    .push(obsolete_guard);
            }
        }

        let log0: Arc<RwLock<Vec<TileGuard>>> = Arc::new(RwLock::new(Vec::new()));
        let log1: Arc<RwLock<Vec<TileGuard>>> = Arc::new(RwLock::new(Vec::new()));

        let union_tiling = Tiling::data_function(
            Extent::Union(TagMap::from_positional(vec![
                Extent::Base(BaseType::Int),
                Extent::Base(BaseType::Int),
            ])),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );

        let producer = UnionProducer {
            arm_domains: None,
            level: CurryLevel::OUTERMOST,
            base: ProducerBase::unowned(UnionProducer::alloc_id(), &union_tiling),
            inputs: vec![
                Box::new(SpyProducer {
                    base: ProducerBase::unowned(0, &int_function_tiling()),
                    tile: int_function_tile(),
                    log: log0.clone(),
                }),
                Box::new(SpyProducer {
                    base: ProducerBase::unowned(1, &int_function_tiling()),
                    tile: int_function_tile(),
                    log: log1.clone(),
                }),
            ],
            tags: positional(2),
            flat: false,
        };

        (producer, log0, log1)
    }

    /// An empty guard is a no-op: no release signal reaches any input.
    #[test]
    fn union_producer_release_empty_is_noop() {
        let (producer, log0, log1) = make_union_producer_with_spies();
        producer.release(producer.tiling().empty_guard());
        assert!(
            log0.read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty(),
            "input 0 should receive no release"
        );
        assert!(
            log1.read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty(),
            "input 1 should receive no release"
        );
    }

    /// A universal guard forwards a universal guard to every input.
    #[test]
    fn union_producer_release_universal_forwards_to_all_inputs() {
        let (producer, log0, log1) = make_union_producer_with_spies();
        producer.release(producer.tiling().universal_guard());
        let l0 = log0.read().unwrap_or_else(PoisonError::into_inner);
        let l1 = log1.read().unwrap_or_else(PoisonError::into_inner);
        assert_eq!(l0.len(), 1, "input 0 should receive exactly one release");
        assert_eq!(l1.len(), 1, "input 1 should receive exactly one release");
        assert!(
            l0[0].is_universal(),
            "input 0 should receive a universal guard"
        );
        assert!(
            l1[0].is_universal(),
            "input 1 should receive a universal guard"
        );
    }

    /// A `Predicate::Union` guard splits per-variant predicates to the correct inputs.
    #[test]
    fn union_producer_release_union_pred_routes_to_correct_inputs() {
        let (producer, log0, log1) = make_union_producer_with_spies();

        let pred0 = Predicate::from_column_value(&Tile::Scalar(ColumnValue::ints(vec![1, 2])));
        let pred1 = Predicate::from_column_value(&Tile::Scalar(ColumnValue::ints(vec![3, 4])));
        let guard = TileGuard::Function(FunctionGuard::Domain(Predicate::tagged(
            TagMap::from_positional(vec![pred0.clone(), pred1.clone()]),
            false,
        )));

        producer.release(guard);

        let l0 = log0.read().unwrap_or_else(PoisonError::into_inner);
        let l1 = log1.read().unwrap_or_else(PoisonError::into_inner);
        assert_eq!(l0.len(), 1, "input 0 should receive exactly one release");
        assert_eq!(l1.len(), 1, "input 1 should receive exactly one release");
        assert_eq!(
            l0[0],
            TileGuard::Function(FunctionGuard::Domain(pred0)),
            "input 0 should receive pred0"
        );
        assert_eq!(
            l1[0],
            TileGuard::Function(FunctionGuard::Domain(pred1)),
            "input 1 should receive pred1"
        );
    }

    // ── UnionProducer::get_impl at a tagged guard ─────────────────────────────

    /// A tagged union of two arms over `{1 ↦ 10, 2 ↦ 20}` whose arms log the guards they are
    /// pulled with, answer at each, and log the guards released to them.
    fn union_logging_pulls() -> (UnionProducer, [GuardLog; 2], [GuardLog; 2]) {
        let union_tiling = Tiling::data_function(
            Extent::Union(TagMap::from_positional(vec![
                Extent::Base(BaseType::Int),
                Extent::Base(BaseType::Int),
            ])),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let spy = || ProjectionSpy::new(int_function_tile(), int_function_tiling());
        let ((arm0, pulled0, released0), (arm1, pulled1, released1)) = (spy(), spy());
        let producer = UnionProducer {
            arm_domains: None,
            level: CurryLevel::OUTERMOST,
            base: ProducerBase::unowned(UnionProducer::alloc_id(), &union_tiling),
            inputs: vec![Box::new(arm0), Box::new(arm1)],
            tags: positional(2),
            flat: false,
        };
        (producer, [pulled0, pulled1], [released0, released1])
    }

    fn tagged_guard(arms: Vec<Predicate>) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::tagged(
            TagMap::from_positional(arms),
            false,
        )))
    }

    fn keys_of(tile: &Tile) -> Vec<Value> {
        entries_of(tile).into_iter().map(|(key, _)| key).collect()
    }

    /// Each key of a union of `Int ⤇ Int` arms with the value at it.
    fn entries_of(tile: &Tile) -> Vec<(Value, Value)> {
        let Tile::DataFunction {
            domain, codomain, ..
        } = tile
        else {
            panic!("a union answers a collection: {tile:?}")
        };
        let values @ Tile::Scalar(_) = codomain.as_ref() else {
            panic!("a union of `Int ⤇ Int` arms answers scalar values: {codomain:?}")
        };
        (0..domain.len())
            .map(|i| (domain.index_at(i), values.index_at(i)))
            .collect()
    }

    fn tagged_int(arm: usize, key: i64) -> Value {
        Value::Union {
            tag: FieldKey::Index(arm),
            inner: Box::new(Value::int(key)),
        }
    }

    /// A pull naming keys of one arm pulls that arm at what it names there, and not the other.
    #[test]
    fn a_tagged_pull_reaches_only_the_arm_it_names() {
        let (producer, logs, _) = union_logging_pulls();
        let only_two = Predicate::from_column_value(&Tile::Scalar(ColumnValue::ints(vec![2])));
        let tile = producer.get(tagged_guard(vec![Predicate::False, only_two.clone()]));
        assert!(
            logs[0]
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty(),
            "arm 0 is named nothing of"
        );
        assert_eq!(
            *logs[1].read().unwrap_or_else(PoisonError::into_inner),
            vec![TileGuard::Function(FunctionGuard::Domain(only_two))]
        );
        assert_eq!(keys_of(&tile), vec![tagged_int(1, 2)]);
        let Tile::DataFunction {
            domain_predicate, ..
        } = &tile
        else {
            panic!("a collection")
        };
        let under_zero = domain_predicate.under_tag(&FieldKey::Index(0));
        assert_eq!(under_zero, Some(Predicate::False), "arm 0 states nothing");
    }

    /// A pull naming keys of both arms pulls each at what it names under its own tag.
    #[test]
    fn a_tagged_pull_reaches_each_arm_at_its_own_keys() {
        let (producer, logs, _) = union_logging_pulls();
        let one = Predicate::from_column_value(&Tile::Scalar(ColumnValue::ints(vec![1])));
        let two = Predicate::from_column_value(&Tile::Scalar(ColumnValue::ints(vec![2])));
        let tile = producer.get(tagged_guard(vec![one.clone(), two.clone()]));
        assert_eq!(
            *logs[0].read().unwrap_or_else(PoisonError::into_inner),
            vec![TileGuard::Function(FunctionGuard::Domain(one))]
        );
        assert_eq!(
            *logs[1].read().unwrap_or_else(PoisonError::into_inner),
            vec![TileGuard::Function(FunctionGuard::Domain(two))]
        );
        assert_eq!(keys_of(&tile), vec![tagged_int(0, 1), tagged_int(1, 2)]);
    }

    /// Tagged pulls add up, arm by arm, to the pull of everything: the same keys, at the same
    /// values.
    #[test]
    fn tagged_pulls_of_each_arm_answer_what_everything_does() {
        let (mut whole, _, _) = union_logging_pulls();
        let everything = whole.read_in_pipeline(whole.tiling().universal_guard());
        let (by_arm, _, _) = union_logging_pulls();
        let mut entries =
            entries_of(&by_arm.get(tagged_guard(vec![Predicate::True, Predicate::False])));
        entries.extend(entries_of(
            &by_arm.get(tagged_guard(vec![Predicate::False, Predicate::True])),
        ));
        assert_eq!(entries, entries_of(&everything));
    }

    /// A tagged pull of every arm is the pull of everything, and its answer is terminal.
    #[test]
    fn a_tagged_pull_of_every_arm_answers_everything() {
        let (producer, pulled, _) = union_logging_pulls();
        let tile = producer.get(tagged_guard(vec![Predicate::True, Predicate::True]));
        for log in &pulled {
            assert!(
                log.read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .iter()
                    .all(TileGuard::is_universal),
                "{log:?}"
            );
        }
        assert!(tile.is_terminal(), "{tile:?}");
    }

    /// A tagged pull naming an arm released whole answers nothing of it, and states it decided.
    #[test]
    fn a_tagged_pull_of_a_released_arm_answers_it_decided_and_empty() {
        let (producer, pulled, _) = union_logging_pulls();
        producer.release(tagged_guard(vec![Predicate::True, Predicate::False]));
        let tile = producer.get(tagged_guard(vec![Predicate::True, Predicate::False]));
        assert!(
            pulled[0]
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty(),
            "{:?}",
            pulled[0]
        );
        assert!(keys_of(&tile).is_empty(), "{tile:?}");
        let Tile::DataFunction {
            domain_predicate, ..
        } = &tile
        else {
            panic!("a collection")
        };
        let under_zero = domain_predicate.under_tag(&FieldKey::Index(0));
        assert_eq!(under_zero, Some(Predicate::True), "arm 0 is decided");
    }

    /// Releases of each arm add up to the whole union whichever comes first, and release each
    /// arm whole. An arm and the rest add up to the literal `True`; two arms add up to it once
    /// the accumulated release is closed over the union's arms.
    #[test]
    fn an_arm_and_the_rest_release_everything_in_either_order() {
        let arm_zero = tagged_guard(vec![Predicate::True, Predicate::False]);
        let rest = TileGuard::Function(FunctionGuard::Domain(Predicate::True.minus(
            &Predicate::tagged(TagMap::from_positional(vec![Predicate::True]), false),
        )));
        let arm_one = tagged_guard(vec![Predicate::False, Predicate::True]);
        for order in [
            [arm_zero.clone(), rest.clone()],
            [rest.clone(), arm_zero.clone()],
            [arm_zero.clone(), arm_one.clone()],
            [arm_one.clone(), arm_zero.clone()],
        ] {
            let (mut producer, _, _) = union_logging_pulls();
            for guard in &order {
                let answered = producer.read_in_pipeline(guard.clone()).to_guard();
                producer.release(answered);
                assert!(producer.base().local_release.get().is_none());
            }
            assert!(
                producer.obsolete_guard().is_universal(),
                "{order:?}: {:?}",
                producer.obsolete_guard()
            );
            for input in &producer.inputs {
                assert!(input.obsolete_guard().is_universal(), "{order:?}");
            }
        }
    }

    /// A release that closes the accumulated guard over the arms reaches `release_impl` as the
    /// universal guard, so a producer that reclaims everything only on a universal release does.
    /// A repeated release changes no guard and still reaches `release_impl`.
    #[test]
    fn a_release_closing_the_guard_reaches_release_impl_whole() {
        let (union, _, _) = union_logging_pulls();
        let (spy, _, released) =
            ProjectionSpy::new(union.tiling().empty_tile(), union.tiling().clone());
        spy.release(tagged_guard(vec![Predicate::True, Predicate::False]));
        spy.release(tagged_guard(vec![Predicate::False, Predicate::True]));
        spy.release(spy.tiling().universal_guard());
        let released = released.read().unwrap_or_else(PoisonError::into_inner);
        assert_eq!(released.len(), 3, "{released:?}");
        assert!(released[1].is_universal(), "{released:?}");
        assert!(released[2].is_universal(), "{released:?}");
    }

    /// A guard of a union's keys that is no tagged guard of its outermost keys is refused.
    #[test]
    #[should_panic(expected = "a projection reaches an arm only as a guard of its outermost keys")]
    fn a_pull_at_keys_no_tag_names_is_refused() {
        let (mut producer, _, _) = union_logging_pulls();
        producer.read_in_pipeline(TileGuard::Function(FunctionGuard::Domain(
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::ints(vec![1]))),
        )));
    }

    /// Beneath each key, a flat merge states what the arm holding that key says, not what
    /// a sibling arm says of keys it does not hold.
    #[test]
    fn flat_merge_states_beneath_each_key_what_its_own_arm_does() {
        use bit_set::BitSet;
        let uint = || Extent::UInt;
        let arm = |key: u64, inner: u64, inner_pred: Predicate, outer: Predicate| {
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(vec![key])),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::Scalar(ColumnValue::UInts(vec![inner])),
                    Box::new(Tile::Scalar(ColumnValue::UInts(vec![inner]))),
                    inner_pred,
                    BitSet::new(),
                )),
                outer,
                BitSet::new(),
            )
        };
        let a = arm(0, 7, Predicate::True, Predicate::True);
        let b = arm(1, 8, Predicate::False, Predicate::False);
        let merged = flat_merge(
            vec![a, b],
            &uint(),
            &Tiling::data_function(uint(), Tiling::cells(uint())),
        );
        assert!(merged.level_statement().contains(&Value::UInt(0)));
        assert!(!merged.level_statement().contains(&Value::UInt(1)));
        let Tile::DataFunction { codomain, .. } = &merged else {
            panic!("expected a collection")
        };
        let Tile::DataFunction {
            domain_predicate, ..
        } = &**codomain
        else {
            panic!("expected a nested collection")
        };
        assert!(
            !domain_predicate.contains_path(&[Value::UInt(1), Value::UInt(8)]),
            "arm B's row 1 is open, yet the merged inner level calls [1, 8] complete: {merged:?}"
        );
    }

    /// A key one arm holds and states is complete in the merge, with every path beneath it,
    /// while a sibling arm is open: the arms are disjoint, so no sibling can add to it. The arm's
    /// level beneath states nothing of its own (a merge drops a statement beneath a path an
    /// enclosing level states).
    #[test]
    fn flat_merge_keeps_the_paths_beneath_a_key_its_arm_states() {
        use bit_set::BitSet;
        let uint = || Extent::UInt;
        let arm = |key: u64, inner: u64, outer: Predicate| {
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(vec![key])),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::Scalar(ColumnValue::UInts(vec![inner])),
                    Box::new(Tile::Scalar(ColumnValue::UInts(vec![inner]))),
                    Predicate::False,
                    BitSet::new(),
                )),
                outer,
                BitSet::new(),
            )
        };
        let a = arm(0, 7, Predicate::point(Value::UInt(0)));
        let b = arm(1, 8, Predicate::False);
        let merged = flat_merge(
            vec![a, b],
            &uint(),
            &Tiling::data_function(uint(), Tiling::cells(uint())),
        );
        assert!(
            merged.level_statement().contains(&Value::UInt(0)),
            "key 0 is arm A's alone, so A's statement of it is the merged one: {merged:?}"
        );
        assert_eq!(merged.unstated_complete_paths(), None, "{merged:?}");
        let beneath = merged.completion_at(CurryLevel::new(1));
        assert!(
            beneath.contains_path(&[Value::UInt(0), Value::UInt(7)])
                && beneath.contains_path(&[Value::UInt(0), Value::UInt(9)]),
            "arm A states key 0, so its held and absent paths stay complete: {merged:?}"
        );
        assert!(
            !beneath.contains_path(&[Value::UInt(1), Value::UInt(8)]),
            "arm B's key 1 is open: {merged:?}"
        );
    }

    #[test]
    fn a_tagged_union_restates_nested_completion_under_its_site_tag() {
        use crate::interpreter::tile_operators::test_helpers::TestTileProducer;

        let uint = Extent::UInt;
        let tag = FieldKey::Name("site".into());
        let nested = Tiling::data_function(uint.clone(), Tiling::cells(uint.clone()));
        let input_tiling = Tiling::data_function(uint.clone(), nested.clone());
        let output_tiling = Tiling::data_function(
            Extent::Union(TagMap::from_arms(vec![(tag.clone(), uint)])),
            nested,
        );
        let input = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![7])),
            Box::new(Tile::grouped(
                vec![0],
                Tile::Scalar(ColumnValue::UInts(vec![8])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![8]))),
                Predicate::exactly(&[Value::UInt(7), Value::UInt(8)]),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let producer = UnionProducer {
            arm_domains: None,
            base: ProducerBase::unowned(UnionProducer::alloc_id(), &output_tiling),
            level: CurryLevel::OUTERMOST,
            inputs: vec![Box::new(TestTileProducer::new(input, input_tiling))],
            tags: vec![tag.clone()],
            flat: false,
        };
        let output = producer.get(output_tiling.universal_guard());
        let Tile::DataFunction {
            domain_predicate, ..
        } = output.values_at(CurryLevel::new(1))
        else {
            panic!("the union holds a nested collection: {output:?}")
        };
        let outer = Value::Union {
            tag,
            inner: Box::new(Value::UInt(7)),
        };
        assert!(domain_predicate.contains_path(&[outer.clone(), Value::UInt(8)]));
        assert!(!domain_predicate.contains_path(&[outer, Value::UInt(9)]));
    }

    #[test]
    fn flat_release_oracle_tracks_each_cell_and_arm_callback() {
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpyOp;
        let uint = Extent::Base(BaseType::UInt);
        let tag_domain = |tags: &[usize]| {
            Extent::Union(TagMap::from_arms(
                tags.iter()
                    .map(|&tag| (FieldKey::Index(tag), uint.clone()))
                    .collect(),
            ))
        };
        let record = Extent::Record(["a", "b"].map(|name| (name.into(), uint.clone())).into());
        let key = |tag: usize| Value::Union {
            tag: FieldKey::Index(tag),
            inner: Box::new(Value::UInt(7)),
        };
        // Both arms can represent tag 1. Only the first holds its row. Tag 3 is
        // in the declared domain but belongs to neither arm.
        for order in [[0, 1, 2, 3], [3, 2, 1, 0], [1, 3, 0, 2]] {
            let mut logs = Vec::new();
            let inputs = [(&[0, 1][..], &[0, 1][..]), (&[1, 2][..], &[2][..])]
                .into_iter()
                .map(|(domain, rows)| {
                    let extent = tag_domain(domain);
                    let layout =
                        Tiling::data_function(extent.clone(), Tiling::cells(record.clone()));
                    let values = Tile::record(
                        ["a", "b"]
                            .map(|name| (name.into(), Tile::from_uints(vec![7; rows.len()])))
                            .into(),
                    );
                    let tile = Tile::data_function(
                        Tile::from_values(rows.iter().copied().map(key).collect(), &extent),
                        Box::new(values),
                        Predicate::True,
                        BitSet::new(),
                    );
                    let (op, _, log) = ProjectionSpyOp::new(tile, layout);
                    logs.push(log);
                    Arc::new(op) as Arc<dyn TileOperator>
                })
                .collect();
            let op = Arc::new(UnionOperator::new_flat_over(
                inputs,
                Some(tag_domain(&[0, 1, 2, 3])),
                record.clone(),
                CurryLevel::OUTERMOST,
            ));
            let all = op.tiling().universal_guard();
            let reader = op.subscribe(all.clone(), Box::new(|| {}), &mut SubscribeContext::new());
            for tag in 0..4 {
                let wanted =
                    Projection::admitting(Predicate::point(key(tag))).guard(reader.tiling());
                let answer = reader.get(wanted);
                assert!(
                    answer.level_statement().contains(&key(tag)),
                    "tag {tag} must be decided"
                );
                assert_eq!(
                    answer.paths_at(CurryLevel::OUTERMOST),
                    if tag < 3 {
                        vec![vec![key(tag)]]
                    } else {
                        vec![]
                    }
                );
            }
            let mut released = [[false; 2]; 4];
            let field = |tag, column| {
                TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
                    ["a", "b"]
                        .into_iter()
                        .enumerate()
                        .map(|(i, name)| {
                            (
                                name.into(),
                                TileGuard::Scalar(if i == column {
                                    Predicate::qualified(
                                        Predicate::point(key(tag)),
                                        Predicate::True,
                                    )
                                } else {
                                    Predicate::False
                                }),
                            )
                        })
                        .collect(),
                ))))
            };
            for column in 0..2 {
                for &tag in &order {
                    reader.release(field(tag, column));
                    released[tag][column] = true;
                    for (arm, log) in logs.iter().enumerate() {
                        let log = log.read().unwrap();
                        let forwarded = log.last().unwrap();
                        let expected = column == 1 && [0..=1, 1..=2][arm].contains(&tag);
                        assert_eq!(forwarded.covers_path(&[key(tag)]), expected);
                        if !expected {
                            assert!(forwarded.is_empty());
                        }
                    }
                    let reported = reader.obsolete_guard();
                    let answer = reader.get(all.clone());
                    for (k, row) in released.iter().enumerate() {
                        assert_eq!(reported.covers_path(&[key(k)]), row.iter().all(|&x| x));
                        for (c, &gone) in row.iter().enumerate() {
                            assert_eq!(answer.contains_guarded(&field(k, c)), k < 3 && !gone);
                        }
                        if k < 3 && row.iter().all(|&x| x) {
                            assert!(!reader.base().recorded_release().covers_path(&[key(k)]));
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn each_sparse_union_row_is_forwarded_only_when_its_second_field_is_released() {
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpyOp;
        let uint = Extent::Base(BaseType::UInt);
        let record =
            Extent::Record([("a".into(), uint.clone()), ("b".into(), uint.clone())].into());
        let layout = Tiling::data_function(uint, Tiling::cells(record.clone()));
        let mut logs = Vec::new();
        let inputs = [vec![7, 101], vec![39]]
            .into_iter()
            .map(|keys| {
                let values = Tile::record(
                    ["a", "b"]
                        .into_iter()
                        .map(|name| (name.into(), Tile::from_uints(keys.clone())))
                        .collect(),
                );
                let tile = Tile::data_function(
                    Tile::from_uints(keys),
                    Box::new(values),
                    Predicate::True,
                    BitSet::new(),
                );
                let (op, _, releases) = ProjectionSpyOp::new(tile, layout.clone());
                logs.push(releases);
                Arc::new(op) as Arc<dyn TileOperator>
            })
            .collect();
        let op = Arc::new(UnionOperator::new_flat(inputs, record));
        let all = op.tiling().universal_guard();
        let reader = op.subscribe(all.clone(), Box::new(|| {}), &mut SubscribeContext::new());
        let mut expected = Vec::new();
        for key in [7, 39, 101] {
            let keys = Predicate::point(Value::UInt(key));
            let field = |name| {
                TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
                    ["a", "b"]
                        .into_iter()
                        .map(|n| {
                            (
                                n.into(),
                                TileGuard::Scalar(if name == n {
                                    Predicate::qualified(keys.clone(), Predicate::True)
                                } else {
                                    Predicate::False
                                }),
                            )
                        })
                        .collect(),
                ))))
            };
            reader.release(field("a"));
            let partial = reader.get(all.clone());
            assert!(!partial.contains_guarded(&field("a")));
            assert!(partial.contains_guarded(&field("b")));
            reader.release(field("b"));
            expected.extend([
                layout.empty_guard(),
                TileGuard::Function(FunctionGuard::Domain(keys)),
            ]);
            for log in &logs {
                assert_eq!(*log.read().unwrap(), expected);
            }
            assert!(reader.base().recorded_release().is_empty());
        }
    }

    #[test]
    fn nested_flat_release_oracle_restricts_each_component_of_a_path() {
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpyOp;
        let uint = Extent::Base(BaseType::UInt);
        let tags = |indices: &[usize]| {
            Extent::Union(TagMap::from_arms(
                indices
                    .iter()
                    .map(|&i| (FieldKey::Index(i), uint.clone()))
                    .collect(),
            ))
        };
        let outer = |i| Value::Union {
            tag: FieldKey::Index(i),
            inner: Box::new(Value::UInt(17)),
        };
        let inner = |extent| Tiling::data_function(extent, Tiling::cells(uint.clone()));
        let mut logs = Vec::new();
        let inputs = [(&[0, 1][..], 2), (&[1, 2][..], 3)]
            .into_iter()
            .map(|(indices, limit)| {
                let layout = Tiling::data_function(tags(indices), inner(Extent::uint_range(limit)));
                let (op, _, log) = ProjectionSpyOp::new(layout.empty_tile(), layout);
                logs.push(log);
                Arc::new(op) as Arc<dyn TileOperator>
            })
            .collect();
        let op = Arc::new(UnionOperator::new_flat_over(
            inputs,
            Some(tags(&[0, 1, 2])),
            inner(Extent::uint_range(3)).extent(),
            CurryLevel::OUTERMOST,
        ));
        let layout = op.tiling().clone();
        let reader = op.subscribe(
            layout.universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        let mut expected = [[false; 3]; 3];
        for (tag, child) in [
            (0, Some(2)),
            (2, Some(2)),
            (1, Some(1)),
            (0, None),
            (1, None),
            (2, None),
        ] {
            let path = match child {
                Some(c) => vec![outer(tag), Value::UInt(c)],
                None => vec![outer(tag)],
            };
            reader.release(Projection::of_path(&path).guard(&layout));
            for (i, log) in logs.iter().enumerate() {
                let allowed =
                    [0..=1, 1..=2][i].contains(&tag) && child.is_none_or(|c| c < [2, 3][i]);
                assert_eq!(
                    log.read().unwrap().last().unwrap().covers_path(&path),
                    allowed
                );
            }
            for (c, done) in expected[tag].iter_mut().enumerate() {
                *done |= child.is_none_or(|key| key == c as u64);
            }
            let reported = reader.obsolete_guard();
            for (t, row) in expected.iter().enumerate() {
                for (c, done) in row.iter().enumerate() {
                    assert_eq!(
                        reported.covers_path(&[outer(t), Value::UInt(c as u64)]),
                        *done
                    );
                }
            }
        }
    }

    #[test]
    fn concurrent_flat_release_oracle_only_retires_the_finished_callback() {
        use std::sync::{
            Barrier,
            atomic::{AtomicUsize, Ordering},
        };
        struct Arm {
            base: ProducerBase,
            entered: Arc<Barrier>,
            resume: Arc<Barrier>,
            snapshots: Arc<AtomicUsize>,
        }
        impl TileProducer for Arm {
            impl_producer_base!();
            fn get_impl(&self, _: TileGuard) -> Tile {
                self.tiling().empty_tile()
            }
            fn obsolete_guard(&self) -> TileGuard {
                self.snapshots.fetch_add(1, Ordering::Relaxed);
                self.base.recorded_release()
            }
            fn forward_release(&self, guard: TileGuard) {
                if guard.covers_path(&[Value::UInt(1)]) {
                    self.entered.wait();
                    self.resume.wait();
                }
                accumulate_release(self, guard);
            }
            fn release_impl(&self, _: TileGuard) {}
        }
        let uint = Extent::Base(BaseType::UInt);
        let record = Extent::Record(["a", "b"].map(|n| (n.into(), uint.clone())).into());
        let layout = Tiling::data_function(uint, Tiling::cells(record));
        let entered = Arc::new(Barrier::new(2));
        let resume = Arc::new(Barrier::new(2));
        let snapshots = Arc::new(AtomicUsize::new(0));
        let reader = UnionProducer {
            base: ProducerBase::unowned(UnionProducer::alloc_id(), &layout),
            level: CurryLevel::OUTERMOST,
            flat: true,
            arm_domains: None,
            tags: vec![],
            inputs: vec![Box::new(Arm {
                base: ProducerBase::unowned(Arm::alloc_id(), &layout),
                entered: entered.clone(),
                resume: resume.clone(),
                snapshots: snapshots.clone(),
            })],
        };
        let field = |key, col| {
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
                ["a", "b"]
                    .into_iter()
                    .enumerate()
                    .map(|(i, n)| {
                        (
                            n.into(),
                            TileGuard::Scalar(if i == col {
                                Predicate::qualified(
                                    Predicate::point(Value::UInt(key)),
                                    Predicate::True,
                                )
                            } else {
                                Predicate::False
                            }),
                        )
                    })
                    .collect(),
            ))))
        };
        // Call the forwarding hook directly so the counter isolates handoff reads
        // from the public wrapper's debug-only check of the union's reported guard.
        reader.forward_release(field(1, 0));
        std::thread::scope(|scope| {
            let first = scope.spawn(|| reader.forward_release(field(1, 1)));
            entered.wait();
            for key in (3..35).step_by(2) {
                reader.forward_release(field(key, 0));
                reader.forward_release(field(key, 1));
            }
            let pending = reader.base.recorded_release();
            resume.wait();
            first.join().unwrap();
            assert!(pending.covers_path(&[Value::UInt(1)]));
            for key in (3..35).step_by(2) {
                assert!(!pending.covers_path(&[Value::UInt(key)]));
            }
        });
        assert!(reader.base.recorded_release().is_empty());
        // The arm's own public release checks its report once per call in debug builds.
        assert_eq!(
            snapshots.load(Ordering::Relaxed),
            if cfg!(debug_assertions) { 34 } else { 0 }
        );
    }

    #[test]
    fn an_arm_snapshot_during_handoff_keeps_the_previously_released_field_hidden() {
        use std::sync::Barrier;
        struct PausedArm {
            base: ProducerBase,
            snapshot: Arc<Barrier>,
            resume: Arc<Barrier>,
            tile: Tile,
        }
        impl TileProducer for PausedArm {
            impl_producer_base!();
            fn get_impl(&self, _: TileGuard) -> Tile {
                let mut tile = self.tile.clone();
                tile.remove_guarded(self.obsolete_guard());
                self.snapshot.wait();
                self.resume.wait();
                tile
            }
            fn release_impl(&self, _: TileGuard) {}
        }
        let uint = Extent::Base(BaseType::UInt);
        let record =
            Extent::Record([("a".into(), uint.clone()), ("b".into(), uint.clone())].into());
        let layout = Tiling::data_function(uint, Tiling::cells(record));
        let snapshot = Arc::new(Barrier::new(2));
        let resume = Arc::new(Barrier::new(2));
        let arm = PausedArm {
            base: ProducerBase::unowned(PausedArm::alloc_id(), &layout),
            snapshot: snapshot.clone(),
            resume: resume.clone(),
            tile: Tile::data_function(
                Tile::from_uints(vec![7]),
                Box::new(Tile::record(
                    ["a", "b"]
                        .into_iter()
                        .map(|n| (n.into(), Tile::from_uints(vec![5])))
                        .collect(),
                )),
                Predicate::True,
                BitSet::new(),
            ),
        };
        let empty = ProjectionSpy::new(layout.empty_tile(), layout.clone()).0;
        let reader = UnionProducer {
            arm_domains: None,
            base: ProducerBase::unowned(UnionProducer::alloc_id(), &layout),
            level: CurryLevel::OUTERMOST,
            inputs: vec![Box::new(arm), Box::new(empty)],
            tags: vec![],
            flat: true,
        };
        let field = |name| {
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
                ["a", "b"]
                    .into_iter()
                    .map(|n| {
                        (
                            n.into(),
                            TileGuard::Scalar(if n == name {
                                Predicate::qualified(
                                    Predicate::point(Value::UInt(7)),
                                    Predicate::True,
                                )
                            } else {
                                Predicate::False
                            }),
                        )
                    })
                    .collect(),
            ))))
        };
        reader.release(field("a"));
        std::thread::scope(|scope| {
            let pull = scope.spawn(|| {
                crate::interpreter::dispatcher::in_a_run(|| reader.get(layout.universal_guard()))
            });
            snapshot.wait();
            reader.release(field("b"));
            resume.wait();
            assert!(!pull.join().unwrap().contains_guarded(&field("a")));
        });
    }

    #[rstest::rstest]
    fn complementary_field_releases_retire_a_flat_union_row_on_each_arm(
        #[values(false, true)] copied_key: bool,
    ) {
        let uint = Extent::Base(BaseType::UInt);
        let record = Extent::Record([("a".into(), uint.clone()), ("b".into(), uint)].into());
        let keys = |a, b| {
            Tile::record(
                [
                    ("a".into(), Tile::from_uints(vec![a])),
                    ("b".into(), Tile::from_uints(vec![b])),
                ]
                .into(),
            )
        };
        let arm = |a, b| -> Arc<dyn TileOperator> {
            if !copied_key {
                return Arc::new(Constant::collection(
                    Tile::data_function(
                        Tile::from_uints(vec![a]),
                        Box::new(keys(a, b)),
                        Predicate::True,
                        BitSet::new(),
                    ),
                    Tiling::data_function(
                        Extent::Base(BaseType::UInt),
                        Tiling::cells(record.clone()),
                    ),
                ));
            }
            // MapDomain copies the key. Its output has the union's layout,
            // but releasing one of that key's fields upstream is invalid.
            Arc::new(MapDomain::new(Arc::new(Constant::collection(
                Tile::data_function(
                    keys(a, b),
                    Box::new(Tile::from_ints(vec![1])),
                    Predicate::True,
                    BitSet::new(),
                ),
                Tiling::data_function(record.clone(), Tiling::cells(Extent::Base(BaseType::Int))),
            ))))
        };
        let union = Arc::new(UnionOperator::new_flat(vec![arm(7, 3), arm(9, 4)], record));
        let all = union.tiling().universal_guard();
        let mut reader =
            union.subscribe(all.clone(), Box::new(|| {}), &mut SubscribeContext::new());
        let key = |a, b| {
            if copied_key {
                keys(a, b).index_at(0)
            } else {
                Value::UInt(a)
            }
        };
        let first = key(7, 3);
        let second = key(9, 4);
        let field = |name| {
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
                ["a", "b"]
                    .into_iter()
                    .map(|n| {
                        (
                            n.into(),
                            TileGuard::Scalar(if n == name {
                                Predicate::qualified(
                                    Predicate::point(first.clone()),
                                    Predicate::True,
                                )
                            } else {
                                Predicate::False
                            }),
                        )
                    })
                    .collect(),
            ))))
        };
        reader.release(field("a"));
        let answer = reader.read_in_pipeline(all.clone());
        assert!(!answer.contains_guarded(&field("a")));
        assert!(answer.contains_guarded(&field("b")));
        reader.release(field("b"));
        reader.visit_input_producers(&mut |_, arm| {
            assert!(
                arm.obsolete_guard()
                    .covers_path(std::slice::from_ref(&first))
            );
            assert!(
                !arm.obsolete_guard()
                    .covers_path(std::slice::from_ref(&second))
            );
        });
        let mut answer = reader.read_in_pipeline(all);
        answer.compact();
        assert_eq!(answer.paths_at(CurryLevel::OUTERMOST), [vec![second]]);
    }

    #[test]
    fn a_flat_union_restates_a_scalar_arm_beside_a_collection_payload() {
        let none = FieldKey::Name("none".into());
        let some = FieldKey::Name("some".into());
        let extents = TagMap::from_arms(vec![
            (none.clone(), Extent::Base(BaseType::Unit)),
            (
                some.clone(),
                Extent::Function {
                    domain: Box::new(Extent::uint_range(1)),
                    codomain: Box::new(Extent::Base(BaseType::Int)),
                },
            ),
        ]);
        let value_tiling = Tiling::from_extent(&Extent::Union(extents));
        let arm = |key, value| {
            Tile::data_function(
                Tile::from_indices(vec![key]),
                Box::new(value),
                Predicate::True,
                BitSet::new(),
            )
        };
        let empty = Tile::Union(TagMap::from_arms(vec![(
            none.clone(),
            UnionArm::new(vec![0], Tile::Scalar(ColumnValue::Units(1))),
        )]));
        let payload = Tile::grouped(
            vec![0],
            Tile::from_indices(vec![0]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![7]))),
            Predicate::True,
            BitSet::new(),
        );
        let present = Tile::Union(TagMap::from_arms(vec![(
            some.clone(),
            UnionArm {
                rows: vec![0],
                tile: payload,
            },
        )]));
        let output = flat_merge(
            vec![arm(0, empty), arm(1, present)],
            &Extent::uint_range(2),
            &value_tiling,
        );
        assert!(output.check_from(&Tiling::data_function(Extent::uint_range(2), value_tiling)));
        let values = output.values_at(CurryLevel::new(1));
        assert_eq!(values.union_arm_at(0).map(|(tag, _, _)| tag), Some(&none));
        assert_eq!(values.union_arm_at(1).map(|(tag, _, _)| tag), Some(&some));
        assert!(output.is_terminal());
    }

    /// The merge of the arms' standing rows can state row 0 whole on one arm's share alone, but
    /// row 0 is complete only once every arm calls it complete: the meet over the arms replaces
    /// what the merge stated.
    #[test]
    fn a_standing_row_one_arm_completes_stays_open_until_every_arm_does() {
        use crate::interpreter::tile_operators::test_helpers::TestTileProducer;
        let uint = || Extent::UInt;
        let tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(
                uint(),
                Tiling::data_function(uint(), Tiling::cells(Extent::Base(BaseType::Int))),
            ),
        );
        // Row 0 holds J key 0 with L key `l` beneath it. A closed arm states that row 0 gains no
        // other J key and that (0, 0) gains no other L key; an open arm states nothing.
        let arm = |l: u64, closed: bool| {
            let (row, cell) = match closed {
                true => (
                    Predicate::qualified(Predicate::point(Value::UInt(0)), Predicate::True),
                    Predicate::qualified(
                        Predicate::exactly(&[Value::UInt(0), Value::UInt(0)]),
                        Predicate::True,
                    ),
                ),
                false => (Predicate::False, Predicate::False),
            };
            Tile::data_function(
                Tile::from_uints(vec![0]),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::from_uints(vec![0]),
                    Box::new(Tile::grouped(
                        vec![0],
                        Tile::from_uints(vec![l]),
                        Box::new(Tile::Scalar(ColumnValue::ints(vec![1]))),
                        cell,
                        BitSet::new(),
                    )),
                    row,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )
        };
        let union_of = |second_closed: bool| {
            let mut producer = UnionProducer {
                base: ProducerBase::unowned(UnionProducer::alloc_id(), &tiling),
                level: CurryLevel::new(2),
                inputs: vec![
                    Box::new(TestTileProducer::new(arm(7, true), tiling.clone())),
                    Box::new(TestTileProducer::new(arm(8, second_closed), tiling.clone())),
                ],
                tags: positional(2),
                flat: true,
            };
            producer.read_in_pipeline(tiling.universal_guard())
        };
        let one = union_of(false);
        assert!(
            !one.complete_keys().contains(&Value::UInt(0)),
            "the second arm can still add to row 0: {one:?}"
        );
        let both = union_of(true);
        assert!(
            both.complete_keys().contains(&Value::UInt(0)),
            "both arms close row 0: {both:?}"
        );
    }

    #[test]
    fn a_missing_union_group_is_complete_only_where_its_arm_closes_the_parent() {
        use crate::interpreter::tile_operators::test_helpers::TestTileProducer;
        let uint = || Extent::UInt;
        let tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(uint(), Tiling::cells(Extent::Base(BaseType::Int))),
        );
        // Arm 0 holds key 0 under each parent and calls both parents complete.
        let arm0 = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::from_uints(vec![0, 0]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 11]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        // Arm 1 holds neither parent. It has closed parent 1 and can still add to parent 0.
        let arm1 = Tile::data_function(
            Tile::from_uints(vec![]),
            Box::new(tiling.values_at(CurryLevel::new(1)).empty_at_no_rows()),
            Predicate::point(Value::UInt(1)),
            BitSet::new(),
        );
        let mut producer = UnionProducer {
            arm_domains: None,
            base: ProducerBase::unowned(UnionProducer::alloc_id(), &tiling),
            level: CurryLevel::new(1),
            inputs: vec![
                Box::new(TestTileProducer::new(arm0, tiling.clone())),
                Box::new(TestTileProducer::new(arm1, tiling.clone())),
            ],
            tags: positional(2),
            flat: true,
        };
        let out = producer.read_in_pipeline(tiling.universal_guard());
        let Tile::DataFunction {
            domain_predicate: rows,
            codomain,
            ..
        } = &out
        else {
            panic!("a flat union tiles as a collection, got {out:?}")
        };
        assert!(
            !rows.contains(&Value::UInt(0)),
            "row 0 is open while arm 1 has not reached it: {rows:?}"
        );
        let Tile::DataFunction {
            domain_predicate: keys,
            ..
        } = codomain.as_ref()
        else {
            panic!("the merged level is a collection, got {codomain:?}")
        };
        assert!(
            !keys.contains_path(&[Value::UInt(0), Value::UInt(5)]),
            "arm 1 may still deliver key 5 under row 0, so (0, 5) is not complete: {keys:?}"
        );
        assert!(rows.contains(&Value::UInt(1)));
        assert!(
            keys.contains_path(&[Value::UInt(1), Value::UInt(5)]),
            "arm 1 closed parent 1 without an item, so key 5 is decided there"
        );
        assert_eq!(
            out.paths_at(CurryLevel::new(1)),
            vec![
                vec![Value::UInt(0), Value::UInt(0)],
                vec![Value::UInt(1), Value::UInt(0)]
            ]
        );
    }
}

#[cfg(test)]
mod projection_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, ProjectionSpy, ScriptedOp, ScriptedProducer, assert_conforms, indices_between,
        int_entries, int_list_column,
    };
    use crate::interpreter::{BaseType, ColumnValue, Extent};

    const ROWS: u64 = 8;

    fn stream_tiling() -> Tiling {
        Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::cells(Extent::Base(BaseType::Int)),
        )
    }

    /// One arm of a split stream: the rows `keys` of `0..ROWS`, stated complete.
    fn arm(
        keys: impl Iterator<Item = u64>,
        value: impl Fn(u64) -> i64,
    ) -> (ProjectionSpy, GuardLog) {
        let keys: Vec<u64> = keys.collect();
        let values = keys.iter().map(|&key| value(key)).collect();
        let tile = Tile::data_function(
            Tile::from_indices(keys),
            Box::new(Tile::Scalar(ColumnValue::ints(values))),
            Predicate::True,
            BitSet::new(),
        );
        let (spy, pulled, _) = ProjectionSpy::new(tile, stream_tiling());
        (spy, pulled)
    }

    /// What a collection tile states complete.
    fn stated(tile: &Tile) -> Predicate {
        let Tile::DataFunction {
            domain_predicate, ..
        } = tile
        else {
            panic!("a collection, got {tile:?}")
        };
        domain_predicate.clone()
    }

    /// `[if even(x) then x * 10 else x for x in xs]`: a case splits a stream into an arm per
    /// branch, and the branches merge back into one flat stream.
    fn merged_branches(flat: bool) -> (UnionProducer, GuardLog, GuardLog) {
        let (even, even_pulled) = arm((0..ROWS).filter(|k| k % 2 == 0), |k| k as i64 * 10);
        let (odd, odd_pulled) = arm((0..ROWS).filter(|k| k % 2 == 1), |k| k as i64);
        let producer = UnionProducer {
            arm_domains: None,
            base: ProducerBase::unowned(UnionProducer::alloc_id(), &stream_tiling()),
            level: CurryLevel::OUTERMOST,
            inputs: vec![Box::new(even), Box::new(odd)],
            tags: positional(2),
            flat,
        };
        (producer, even_pulled, odd_pulled)
    }

    /// A morsel of the merged stream pulls every branch at that morsel and answers the
    /// morsel's rows in key order, each from the branch that produced it.
    #[test]
    fn a_morsel_of_merged_branches_pulls_each_branch_at_the_morsel() {
        let (mut union, even_pulled, odd_pulled) = merged_branches(true);
        let morsel = union.read_in_pipeline(indices_between(2, 5));
        assert_eq!(int_entries(&morsel), vec![(2, 20), (3, 3), (4, 40), (5, 5)]);
        assert_eq!(
            *even_pulled.read().unwrap_or_else(PoisonError::into_inner),
            vec![indices_between(2, 5)]
        );
        assert_eq!(
            *odd_pulled.read().unwrap_or_else(PoisonError::into_inner),
            vec![indices_between(2, 5)]
        );
    }

    /// The consumer releases a morsel before taking the next, and the branches are released
    /// with it, so the next morsel is pulled at its own rows.
    #[test]
    fn successive_morsels_of_merged_branches_are_disjoint() {
        let (mut union, even_pulled, _) = merged_branches(true);
        union.read_in_pipeline(indices_between(0, 3));
        union.release(indices_between(0, 3));
        let next = union.read_in_pipeline(indices_between(4, 7));
        assert_eq!(int_entries(&next), vec![(4, 40), (5, 5), (6, 60), (7, 7)]);
        assert_eq!(
            even_pulled.read().unwrap_or_else(PoisonError::into_inner)[1],
            indices_between(4, 7)
        );
    }

    #[test]
    fn the_morsels_together_are_the_whole_pull() {
        for guard in [
            indices_between(0, 3),
            indices_between(2, 5),
            indices_between(5, 5),
        ] {
            assert_conforms(|| Box::new(merged_branches(true).0), guard);
        }
    }

    /// A released arm contributes an empty tile that states every key decided. Once every arm is
    /// released, a morsel is the empty merge and states completeness over the morsel only.
    #[test]
    fn a_morsel_after_every_arm_is_released_states_completeness_over_the_morsel() {
        let (mut union, _, _) = merged_branches(true);
        union.read_in_pipeline(indices_between(0, 3));
        union.release(stream_tiling().universal_guard());
        let next = union.read_in_pipeline(indices_between(4, 7));
        let Tile::DataFunction {
            domain_predicate, ..
        } = &next
        else {
            panic!("a collection, got {next:?}")
        };
        let TileGuard::Function(FunctionGuard::Domain(asked)) = indices_between(4, 7) else {
            unreachable!("keys_between names a key region")
        };
        assert_eq!(*domain_predicate, asked);
    }

    /// The odd arm has decided only `0..=3`. The even arm already holds complete rows at 4 and 6.
    /// Only 5 and 7 remain open until the odd arm supplies them on the next pull.
    #[test]
    fn an_arm_that_grows_after_the_ask_is_merged_on_the_next_pull() {
        let TileGuard::Function(FunctionGuard::Domain(through_3)) = indices_between(0, 3) else {
            unreachable!("keys_between names a key region")
        };
        let (even, _) = ScriptedProducer::new(
            int_list_column(vec![0, 2, 4, 6], Predicate::True),
            stream_tiling(),
        );
        let (odd, odd_cell) = ScriptedProducer::new(
            int_list_column(vec![1, 3], through_3.clone()),
            stream_tiling(),
        );
        let mut union = UnionProducer {
            arm_domains: None,
            base: ProducerBase::unowned(UnionProducer::alloc_id(), &stream_tiling()),
            level: CurryLevel::OUTERMOST,
            inputs: vec![Box::new(even), Box::new(odd)],
            tags: positional(2),
            flat: true,
        };

        let first = union.read_in_pipeline(indices_between(0, 7));
        assert_eq!(
            int_entries(&first),
            vec![(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6)]
        );
        let Tile::DataFunction {
            domain_predicate, ..
        } = &first
        else {
            panic!("a collection, got {first:?}")
        };
        // The odd arm's decided prefix, and the keys the even arm holds: the arms are disjoint,
        // so the odd arm can add nothing at an even key. `5` and `7` stay open.
        assert_eq!(
            *domain_predicate,
            through_3
                .union(&Predicate::point(Value::index(4)))
                .union(&Predicate::point(Value::index(6))),
            "the even arm settles its complete rows while the odd arm can still supply 5 and 7"
        );

        *odd_cell.write().unwrap_or_else(PoisonError::into_inner) =
            int_list_column(vec![1, 3, 5, 7], Predicate::True);
        let second = union.read_in_pipeline(indices_between(0, 7));
        assert_eq!(
            int_entries(&second),
            (0..8).map(|k| (k, k as i64)).collect::<Vec<_>>()
        );
        let Tile::DataFunction {
            domain_predicate, ..
        } = &second
        else {
            panic!("a collection, got {second:?}")
        };
        let TileGuard::Function(FunctionGuard::Domain(asked)) = indices_between(0, 7) else {
            unreachable!("keys_between names a key region")
        };
        assert_eq!(
            *domain_predicate, asked,
            "every arm has now decided the whole ask"
        );
    }

    /// A consumer that takes the merged stream more than once, releasing what it holds each
    /// time, sees every row once: a row it released does not come back from either arm, however
    /// often the union is pulled while an arm is still delivering.
    #[test]
    fn a_union_pulled_repeatedly_delivers_each_row_once() {
        let TileGuard::Function(FunctionGuard::Domain(through_3)) = indices_between(0, 3) else {
            unreachable!("keys_between names a key region")
        };
        let (mut union, odd_cell) = scripted_union(int_list_column(vec![1, 3], through_3.clone()));

        let first = union.read_in_pipeline(indices_between(0, ROWS - 1));
        assert_eq!(
            int_entries(&first),
            vec![(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6)]
        );
        union.release(first.to_guard());

        // Nothing new has arrived, so nothing comes back, and the statement is still the odd
        // arm's decided prefix.
        let idle = union.read_in_pipeline(indices_between(0, ROWS - 1));
        assert!(int_entries(&idle).is_empty());
        assert_eq!(stated(&idle), through_3);

        // The odd arm delivers some of what is left without finishing: row 5 arrives, the
        // range stays open, and row 5 is the only row delivered.
        *odd_cell.write().unwrap_or_else(PoisonError::into_inner) =
            int_list_column(vec![1, 3, 5], Predicate::exactly(&[Value::index(5)]));
        let partial = union.read_in_pipeline(indices_between(0, ROWS - 1));
        assert_eq!(int_entries(&partial), vec![(5, 5)]);
        union.release(partial.to_guard());

        *odd_cell.write().unwrap_or_else(PoisonError::into_inner) =
            int_list_column(vec![1, 3, 5, 7], Predicate::True);
        let last = union.read_in_pipeline(indices_between(0, ROWS - 1));
        assert_eq!(int_entries(&last), vec![(7, 7)]);
        let TileGuard::Function(FunctionGuard::Domain(asked)) = indices_between(0, ROWS - 1) else {
            unreachable!("keys_between names a key region")
        };
        assert_eq!(stated(&last), asked, "both arms have decided the whole ask");
    }

    #[test]
    fn a_flat_union_wakes_a_filter_without_releasing_an_undecided_key() {
        use crate::interpreter::tile_operators::combinators::Filter;
        use crate::interpreter::tile_operators::test_helpers::{
            NotifyingOp, RegionLog, notify_input,
        };
        for (first_present, second_present) in [(true, false), (false, true), (false, false)] {
            let key = Predicate::point(Value::index(5));
            let region = Projection::keys_at(CurryLevel::OUTERMOST, key.clone());
            let first_keys = if first_present { vec![5] } else { vec![] };
            let (left, a) =
                NotifyingOp::new(int_list_column(first_keys, key.clone()), stream_tiling());
            let (right, b, cell, _) =
                NotifyingOp::scripted(int_list_column(vec![], Predicate::False), stream_tiling());
            let union = Arc::new(UnionOperator::new_flat(
                vec![Arc::new(left), Arc::new(right)],
                Extent::Base(BaseType::Int),
            ));
            let mask_keys = if first_present || second_present {
                vec![5]
            } else {
                vec![]
            };
            let (mask, m) = NotifyingOp::new(
                Tile::data_function(
                    Tile::from_indices(mask_keys.clone()),
                    Box::new(Tile::Scalar(ColumnValue::Bools(vec![
                        true;
                        mask_keys.len()
                    ]))),
                    key.clone(),
                    BitSet::new(),
                ),
                Tiling::data_function(
                    Extent::uint_range(ROWS),
                    Tiling::cells(Extent::Base(BaseType::Bool)),
                ),
            );
            let filter = Arc::new(Filter::new_at(union, Arc::new(mask), CurryLevel::OUTERMOST));
            let (log, arrivals) = RegionLog::new();
            let mut reader = filter.clone().subscribe(
                filter.tiling().universal_guard(),
                Box::new(log),
                &mut SubscribeContext::new(),
            );
            notify_input(&m, &region);
            assert_eq!(
                std::mem::take(&mut *arrivals.write().unwrap()),
                std::slice::from_ref(&region)
            );
            notify_input(&a, &region);
            assert_eq!(*arrivals.read().unwrap(), vec![region.clone()]);
            let first = reader.read_in_pipeline(indices_between(5, 5));
            assert_eq!(
                int_entries(&first),
                if first_present { vec![(5, 5)] } else { vec![] }
            );
            assert_eq!(
                first.level_statement().contains(&Value::index(5)),
                first_present
            );
            let release = first.to_guard();
            assert_eq!(release.subsumes(&indices_between(5, 5)), first_present);
            reader.release(release);
            *cell.write().unwrap() =
                int_list_column(if second_present { vec![5] } else { vec![] }, key);
            notify_input(&b, &region);
            assert_eq!(*arrivals.read().unwrap(), vec![region.clone(), region]);
            let second = reader.read_in_pipeline(indices_between(5, 5));
            assert_eq!(
                int_entries(&second),
                if second_present { vec![(5, 5)] } else { vec![] }
            );
            assert!(second.to_guard().subsumes(&indices_between(5, 5)));
        }
    }

    /// A flat union over two scripted arms, subscribed at the universal guard. The even arm
    /// holds `[0, 2, 4, 6]` and the odd arm `odd`, each with its own statement.
    fn scripted_union(odd: Tile) -> (Box<dyn TileProducer>, Arc<RwLock<Tile>>) {
        let (even, _) = ScriptedOp::new(
            int_list_column(vec![0, 2, 4, 6], Predicate::True),
            stream_tiling(),
        );
        let (odd, odd_cell) = ScriptedOp::new(odd, stream_tiling());
        let operator = Arc::new(UnionOperator::new_flat(
            vec![Arc::new(even), Arc::new(odd)],
            Extent::Base(BaseType::Int),
        ));
        let union = operator.clone().subscribe(
            operator.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        (union, odd_cell)
    }

    /// Two arms that hold one key in the same pull are not disjoint. The merge rejects them
    /// when the union is pulled at a projection, as `flat_merge_rejects_overlapping_arms` does
    /// for the merge alone.
    #[test]
    #[should_panic(expected = "claimed by more than one arm")]
    fn arms_that_deliver_one_key_in_the_same_pull_are_rejected() {
        let (mut union, _) = scripted_union(int_list_column(vec![1, 3, 6], Predicate::True));
        union.read_in_pipeline(indices_between(0, ROWS - 1));
    }

    /// An arm that delivers a key a sibling delivered earlier, after the consumer released it,
    /// loses the row without an error. The union forwards the consumer's release to every arm,
    /// so the key is already released from the arm when the arm holds it. The arm's answer
    /// drops the key before the merge compares keys, and only the sibling's value reached the
    /// consumer. Disjoint arms never reach this. A debug build checks the shape of a flat
    /// union's legs at operator conversion (`ccl_utils::disjoint_join_gap`): first-match gates,
    /// or distinct tags of one scrutinee. The test records what overlapping arms do and is not
    /// a contract.
    #[test]
    fn a_key_a_sibling_already_delivered_is_dropped_from_the_arm_after_release() {
        let (mut union, odd_cell) = scripted_union(int_list_column(vec![1, 3], Predicate::True));
        let first = union.read_in_pipeline(indices_between(0, ROWS - 1));
        assert_eq!(
            int_entries(&first),
            vec![(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6)]
        );
        union.release(first.to_guard());

        // The odd arm now holds key 6 with a value of its own, which the even arm delivered
        // as 6 in the first pull.
        let mut tile = int_list_column(vec![1, 3, 6], Predicate::True);
        if let Tile::DataFunction { codomain, .. } = &mut tile {
            **codomain = Tile::Scalar(ColumnValue::ints(vec![1, 3, 600]));
        }
        *odd_cell.write().unwrap_or_else(PoisonError::into_inner) = tile;
        let second = union.read_in_pipeline(indices_between(0, ROWS - 1));
        assert!(
            int_entries(&second).is_empty(),
            "neither the odd arm's 6 nor anything released comes back"
        );
    }

    #[test]
    fn merged_branches_asked_for_nothing_pull_nothing() {
        let (union, even_pulled, odd_pulled) = merged_branches(true);
        let tile = union.get(stream_tiling().empty_guard());
        assert!(int_entries(&tile).is_empty());
        assert!(
            even_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
                && odd_pulled
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .is_empty()
        );
    }

    /// A tagged union keys its rows by arm, which a projection over plain keys does not
    /// name, so a morsel pull fails rather than answering a different region.
    #[test]
    #[should_panic(expected = "keys its rows by arm")]
    fn a_tagged_union_rejects_a_key_projection() {
        let (mut union, _, _) = merged_branches(false);
        union.read_in_pipeline(indices_between(0, 3));
    }
}
