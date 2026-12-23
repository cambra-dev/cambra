mod record_keys;

use crate::interpreter::scalar_expr::ScalarProgram;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ReadInPipeline as _;
use crate::interpreter::{Tile, TileRows};
use bit_set::BitSet;
use log::trace;
use std::collections::HashMap;
use std::iter::repeat_n;
use std::sync::{Arc, Mutex, PoisonError};

use crate::interpreter::tiling::KeysFollow;

use super::*;
use crate::interpreter::operator_graph::value;
use crate::interpreter::{
    ColumnValue, Consumer, Extent, Projection, SubscribeContext, Value, live_keys, shared_consumer,
    tuple_field,
};

/// Inverts a function operator, producing a lookup-function from codomain to domain.
///
/// For an input `domain → codomain`, `Converse` produces a
/// `DataFunction { domain: codomain, codomain: domain }`.  Each codomain
/// value maps to the list of domain values that produce it.
pub struct Converse {
    /// Output tiling: `DataFunction { domain: input.codomain, codomain: input.domain }`,
    /// beneath the standing levels above `level`.
    base: OperatorBase,
    /// The function input to invert.
    input: Arc<dyn TileOperator>,
    /// The level inverted — see [`Converse::new_at`].
    level: CurryLevel,
}

impl Converse {
    /// Create a `Converse` operator that inverts `input`.
    pub fn new(input: Arc<dyn TileOperator>) -> Self {
        Self::new_at(input, CurryLevel::OUTERMOST)
    }

    /// [`Converse::new`] at `level`, leaving every level above it standing: each enclosing
    /// row's collection is inverted on its own. A group-by whose source varies per row of
    /// an enclosing collection is this.
    pub fn new_at(input: Arc<dyn TileOperator>, level: CurryLevel) -> Self {
        let input = MaterializeValue::when_needed(input, CurryLevel::new(level.index() + 1));
        let (domain, codomain) = input
            .tiling()
            .values_at(level)
            .split_function_extent()
            .unwrap_or_else(|| {
                panic!(
                    "Converse expected a function at {level}, got {:?}",
                    input.tiling()
                )
            });
        let inverted = Tiling::DataFunction {
            domain: codomain,
            codomain: Box::new(Tiling::DataFunction {
                domain: domain.clone(),
                codomain: Box::new(Tiling::cells(domain.as_values())),
            }),
        };
        Self {
            base: OperatorBase::new(with_values_at(input.tiling(), level, inverted)),
            input,
            level,
        }
    }
}

impl TileOperator for Converse {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("input", &*self.input));
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        // Inverting a level puts the input's keys there one level in, beneath the values, so a
        // region of them restates exactly there and the inverse reads only the rows it names. It
        // keeps of earlier pulls only what a release and the absent keys rest on
        // (`ConverseProducer::held`, `read`, `seen`).
        let shared = shared_consumer(consumer);

        let input = self.input.clone().subscribe(
            self.input.tiling().universal_guard(),
            crate::interpreter::notifications::one_level_in(
                self.level,
                forwarding_consumer_keeping_keys(&shared),
            ),
            cx,
        );
        Box::new(ConverseProducer::new(
            ProducerBase::new(
                ConverseProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            input,
            self.level,
            self.tiling().values_at(self.level).empty_at_no_rows(),
        ))
    }

    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        Some(vec![TilePathStep::Codomain])
    }
}

/// Producer for [`Converse`]: inverts a collection into a collection of collections.
///
/// The groups released are the subscription’s obsolete guard, a region of output paths named by value. A
/// release names that region exactly and is forwarded upstream in two parts: the held input rows
/// it covers at once (`release_impl`), and each later row of a released group on the next
/// release after a read first holds it. An input guard names rows by key, so it cannot name a
/// group before its rows are read (`src/interpreter/design-operators.md`, "A release of a converse
/// group").
struct ConverseProducer {
    base: ProducerBase,
    /// The upstream producer whose output is inverted.
    input: Box<dyn TileProducer>,
    /// Each input row read and not released, as the output path it stands at and its own input
    /// path, by the last read of it. A row with input path `[𝑠…, key]`, the standing keys `𝑠…`
    /// then its key, stands at `[𝑠…, value, key]`. A release names output paths, and an input
    /// row is released once the path it stands at is, which takes its value to read. A pull reads
    /// only the rows a region names, so the rows of earlier pulls are kept: a release of a group
    /// names rows no later pull may read again.
    // shared-state-ok: this producer's own state, which `get` and `release` change through `&self`
    // while several workers pull its pipeline; no other operator holds it.
    held: Mutex<Vec<HeldRow>>,
    /// The level inverted — see [`Converse::new_at`].
    level: CurryLevel,
    /// The inverted level to answer with where no enclosing row has been reached.
    empty_level: Tile,
}

/// An input row as [`ConverseProducer::held`] records it: the output path it stands at, then
/// its input path.
type HeldRow = (Vec<Value>, Vec<Value>);

impl ConverseProducer {
    fn new(
        base: ProducerBase,
        input: Box<dyn TileProducer>,
        level: CurryLevel,
        empty_level: Tile,
    ) -> Self {
        Self {
            base,
            input,
            held: Mutex::new(Vec::new()),
            level,
            empty_level,
        }
    }

    /// The input guard naming exactly the input rows at `paths`, each a path through the
    /// standing levels to a key of the inverted level.
    fn input_rows(&self, paths: Vec<Vec<Value>>) -> TileGuard {
        debug_assert!(
            paths
                .iter()
                .all(|path| path.len() == self.level.index() + 1),
            "an input row's path runs through the standing levels to its key: {paths:?}"
        );
        let rows =
            Predicate::union_all(paths.iter().map(|path| Predicate::exactly(path)).collect());
        beneath_standing(self.level, TileGuard::Function(FunctionGuard::Domain(rows)))
    }

    /// The input rows of `input` inverted at [`Self::level`], with the rows read: each
    /// enclosing row's group is inverted on its own, as it is for `Uncurry`.
    fn invert(&self, input: Tile) -> (Tile, Vec<HeldRow>) {
        if self.level == CurryLevel::OUTERMOST {
            debug_assert!(
                matches!(&input, Tile::DataFunction { row_starts, .. } if row_starts.len() == 1),
                "converse inverts one mapping, so its input is one collection: {input:?}"
            );
            let (out, held) = converse_collection(input);
            let held = held
                .into_iter()
                .map(|(value, key)| (vec![value, key.clone()], vec![key]))
                .collect();
            return (out, held);
        }
        let mut held = Vec::new();
        let out = input.map_groups(self.level, self.empty_level.clone(), &mut |path, group| {
            let (out, rows) = converse_collection(group.into_owned());
            held.extend(rows.into_iter().map(|(value, key)| {
                let mut out = path.to_vec();
                out.extend([value, key.clone()]);
                let mut input = path.to_vec();
                input.push(key);
                (out, input)
            }));
            out
        });
        (out, held)
    }

    /// Keep `read`, the rows a pull read, in place of what the same input rows held before: a
    /// row read again stands at the path its value now gives.
    fn remember(&self, read: Vec<HeldRow>) {
        let again: std::collections::HashSet<&Vec<Value>> =
            read.iter().map(|(_, input)| input).collect();
        // One lock across both steps: a pull on another thread that reads the same rows would
        // otherwise drop them before this one adds them, and both would add them.
        let mut held = self.held.lock().unwrap_or_else(PoisonError::into_inner);
        held.retain(|(_, input)| !again.contains(input));
        held.extend(read);
    }
}

/// `guard`, a guard of the inverted level, beneath the `Codomain` steps of the standing levels
/// above `level`.
fn beneath_standing(level: CurryLevel, guard: TileGuard) -> TileGuard {
    (0..level.index()).fold(guard, |inner, _| {
        TileGuard::Function(FunctionGuard::Codomain(Box::new(inner)))
    })
}

/// Sort row indices by typed key, detect group boundaries, and assemble the nested tile
/// for [`ConverseProducer`].
///
/// `K` is the native element type of the codomain column; using it directly
/// avoids boxing to [`Value`] for most column types. `codomain` and `domain`
/// are re-indexed via [`Tile::select_indices`].
fn converse_group_by_key<K: PartialOrd>(
    keys: &[K],
    codomain: &Tile,
    domain: &Tile,
    domain_predicate: Predicate,
    input_deleted: &BitSet,
) -> Tile {
    let n = keys.len();
    // Sort row indices by codomain key; equal keys will be adjacent.
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_unstable_by(|&a, &b| keys[a].partial_cmp(&keys[b]).expect("Type mismatch"));
    // Identify group boundaries: a new group starts wherever the sorted key changes.
    let mut group_starts: Vec<usize> = Vec::new();
    for i in 0..n {
        if i == 0 || keys[order[i]] != keys[order[i - 1]] {
            group_starts.push(i);
        }
    }
    let num_groups = group_starts.len();
    // The outer keys: one value per group, which is what the inversion keys on.
    let domain1_col = codomain.select_indices(group_starts.iter().map(|&s| order[s]), num_groups);
    // Remap deleted bits: output position j corresponds to input row order[j].
    let output_deleted: BitSet = order
        .iter()
        .enumerate()
        .filter(|(_, src)| input_deleted.contains(**src))
        .map(|(j, _)| j)
        .collect();
    // The inner keys: the original keys, reordered to match the sorted groups.
    let domain2_col = domain.select_indices(order.into_iter(), n);
    // A decided input row never moves to another group, so `[k, d]` is final under every
    // `k` once `d` is: the inner level carries the input's predicate unqualified. A group
    // is final only when no undecided row remains that could still join it.
    let outer_predicate = if domain_predicate.is_true() {
        Predicate::True
    } else {
        Predicate::False
    };
    Tile::data_function(
        domain1_col,
        Box::new(Tile::grouped(
            group_starts,
            domain2_col.clone(),
            Box::new(domain2_col),
            domain_predicate,
            output_deleted,
        )),
        outer_predicate,
        BitSet::new(),
    )
}

/// Invert one collection `𝐷 ⤇ 𝐾` into `𝐾 ⤇ (𝐷 ⤇ 𝐷)`, with the rows it read as the paths
/// `[value, key]` they stand at in the output. A group [`Tile::group_at`] takes out of a
/// nest is such a collection, with the other enclosing rows emptied, so the row runs are
/// not read.
fn converse_collection(input_tile: Tile) -> (Tile, Vec<(Value, Value)>) {
    let held: Vec<(Value, Value)>;
    let out = match input_tile {
        Tile::DataFunction {
            domain,
            codomain,
            domain_predicate,
            deleted,
            ..
        } => {
            held = match &*codomain {
                values if values.is_complete_column() => live_keys(&domain, &deleted)
                    .map(|(row, key)| (values.index_at(row), key))
                    .collect(),
                _ => Vec::new(),
            };

            match *codomain {
                codomain if codomain.is_complete_column() => {
                    // Dispatch on the native element type of the codomain column so that
                    // sorting uses typed comparison (PartialOrd) and avoids boxing to Value
                    // wherever the inner type is already ordered natively.
                    match &codomain {
                        Tile::Scalar(ColumnValue::Units(n)) => {
                            // All codomains are unit; create one group with all rows in order.
                            let keys = vec![(); *n];
                            converse_group_by_key(
                                &keys,
                                &codomain,
                                &domain,
                                domain_predicate,
                                &deleted,
                            )
                        }
                        Tile::Scalar(ColumnValue::Ints(v)) => {
                            use crate::interpreter::IntView;
                            use crate::view::View;
                            match v.view() {
                                IntView::Small(View::Slice(values)) => converse_group_by_key(
                                    values,
                                    &codomain,
                                    &domain,
                                    domain_predicate,
                                    &deleted,
                                ),
                                IntView::Exact(View::Slice(values)) => converse_group_by_key(
                                    values,
                                    &codomain,
                                    &domain,
                                    domain_predicate,
                                    &deleted,
                                ),
                                _ => unreachable!("an owned integer column lends a slice"),
                            }
                        }
                        Tile::Scalar(ColumnValue::UInts(v)) => {
                            converse_group_by_key(v, &codomain, &domain, domain_predicate, &deleted)
                        }
                        Tile::Scalar(ColumnValue::Strings(v)) => {
                            converse_group_by_key(v, &codomain, &domain, domain_predicate, &deleted)
                        }
                        Tile::Scalar(ColumnValue::Bools(bv)) => converse_group_by_key(
                            bv,
                            &codomain,
                            &domain,
                            domain_predicate,
                            &deleted,
                        ),
                        Tile::Scalar(ColumnValue::Variants(v)) => {
                            // Value is PartialOrd; pass the inner vec directly.
                            converse_group_by_key(v, &codomain, &domain, domain_predicate, &deleted)
                        }
                        Tile::Record { .. } => {
                            // No native slice to borrow; materialise one Value per row for sorting.
                            // TODO: benchmark this and figure out a way to avoid if needed.
                            let n = codomain.len();
                            let keys: Vec<Value> = (0..n).map(|i| codomain.index_at(i)).collect();
                            converse_group_by_key(
                                &keys,
                                &codomain,
                                &domain,
                                domain_predicate,
                                &deleted,
                            )
                        }
                        Tile::Union { .. } => {
                            // Materialise one tagged Value per row for sorting.
                            let n = codomain.len();
                            let keys: Vec<Value> = (0..n).map(|i| codomain.index_at(i)).collect();
                            converse_group_by_key(
                                &keys,
                                &codomain,
                                &domain,
                                domain_predicate,
                                &deleted,
                            )
                        }
                        _ => unreachable!("converse keys must be materialized"),
                    }
                }
                _ => panic!("Can only converse functions with scalar codomains"),
            }
        }
        _ => panic!("Can only converse functions"),
    };
    (out, held)
}

impl TileProducer for ConverseProducer {
    fn state_info(&self) -> ProducerStateInfo {
        ProducerStateInfo::holding(
            2 * self
                .held
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .len(),
        )
    }

    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    /// The answer is cut to the projection at any level, so every level is restated: the
    /// standing levels name the input's keys, and the inverted level and those beneath it are cut
    /// from the groups.
    fn restates(&self) -> Restates {
        Restates::Every
    }

    /// A pull at the inverted level reads the input at the level enclosing it, or whole where
    /// the inverted level is the outermost. A pull beneath it can name the input's keys at the
    /// inverted level, and reads no deeper.
    fn input_level(&self, _role: &str, level: CurryLevel) -> Option<CurryLevel> {
        match level.cmp(&self.level) {
            std::cmp::Ordering::Less => Some(level),
            std::cmp::Ordering::Equal => self.level.enclosing(),
            std::cmp::Ordering::Greater => Some(self.level),
        }
    }

    /// A projection of the input's keys one level beneath the inverted level, under every value,
    /// pulls the input at those keys ([`Predicate::without_open_level`]). Any other projection
    /// names groups by value, and which rows carry which value is known only once the rows are
    /// read: beneath standing levels the input is pulled at the standing keys the projection
    /// names ([`Projection::above`]), and at the outermost level it is read whole. Either way the
    /// groups are cut to the projection, and the rows a cut group does not name stay unreleased
    /// at the input, so a later pull reads them again.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        // The input's keys at the inverted level stand one level in, beneath every value: a
        // projection that admits any value there pulls the input at the same paths without it.
        let beneath = self.level.index() + 1;
        let at_input_keys = match &projection {
            Projection::Keys { level, keys } if level.index() == beneath => keys
                .without_open_level(beneath, self.level.index())
                .map(|keys| Projection::keys_at(self.level, keys)),
            _ => None,
        };
        let input_guard = match (at_input_keys, self.level.enclosing()) {
            (Some(keys), _) => keys.guard(self.input.tiling()),
            (None, None) => self.input.tiling().universal_guard(),
            (None, Some(_)) => projection.above(self.level).guard(self.input.tiling()),
        };
        let input_tile = self.input.get(input_guard);
        let (mut out, read) = self.invert(input_tile);
        self.remember(read);
        // `release_impl` frees the rows held, the standing keys named, and the input keys
        // named under every group, so a group can be released while the input still grows. A
        // row arriving later with a released value would put the group back into a region the
        // consumer has let go; it is released upstream on the pull that first holds it, since
        // the release reached `release_impl` before the row arrived.
        let released = self.obsolete_guard();
        if !released.is_empty() {
            out.remove_guarded(released);
        }
        out.restrict_to(&projection, self.tiling());
        // A group is the input rows whose value is its key, and each input key stands beneath
        // one value, so the groups' keys follow the input keys beneath them: once a reader holds
        // every input key complete, a value no row carried has no group.
        if self.level == CurryLevel::OUTERMOST
            && let Tile::DataFunction {
                keys_follow_beneath,
                ..
            } = &mut out
        {
            *keys_follow_beneath = KeysFollow::Follows;
        }
        out
    }

    /// The levels above the inverted one stand, so a guard naming their keys names the same
    /// input rows. Beneath them a guard names groups by value, and an input row is released
    /// where the output path it stands at is: the rows held now, and a row arriving later
    /// on a later release delivery, once a read identifies which group it joins.
    fn release_impl(&self, _obsolete_guard: TileGuard) {
        let obsolete_guard = self.obsolete_guard().clone();
        if obsolete_guard.is_universal() {
            self.held
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .clear();
            return self.input.release(self.input.tiling().universal_guard());
        }
        // A member `[𝑠…, value, key]` is the smallest region an input row stands at, so a guard
        // naming a strict part of one covers no held path: releasing it would forward nothing,
        // a smaller guard than named (`src/interpreter/design-operators.md`, "Guard operations
        // are exact"). A member's value is a scalar, so a scalar leaf names members' values
        // whole ([`TileGuard::leaf_rows`]) and covers their paths.
        fn names_beneath_a_member(guard: &TileGuard) -> bool {
            match guard {
                TileGuard::Or(arms) => arms.iter().any(names_beneath_a_member),
                TileGuard::Function(FunctionGuard::Codomain(inner)) => {
                    names_beneath_a_member(inner)
                }
                TileGuard::Function(FunctionGuard::Domain(_)) => false,
                TileGuard::Scalar(_) => false,
                TileGuard::Record(_) | TileGuard::Union(_) | TileGuard::Aggregation(_) => true,
            }
        }
        assert!(
            !names_beneath_a_member(&obsolete_guard),
            "{}: a release names whole members or regions above them; one beneath a member \
             names no input row exactly: {obsolete_guard:?}",
            self.name()
        );
        // This adds the rows a guard names without waiting for their values: a statement
        // beneath the groups that names no group, and no enclosing path, says the same under
        // every group of every enclosing row, so it names those input keys whatever group they
        // land in, arrived or not. Every other shape beneath the standing levels names an
        // input row only through its group, so `False` here leaves it to the `held` release
        // on the next release delivery rather than dropping it.
        fn under_every_group(guard: &TileGuard) -> Predicate {
            match guard {
                TileGuard::Or(arms) => arms.iter().map(under_every_group).collect::<Predicate>(),
                TileGuard::Function(FunctionGuard::Codomain(inner)) => match inner.as_ref() {
                    TileGuard::Function(FunctionGuard::Domain(keys)) => keys.unqualified_arms(),
                    _ => Predicate::False,
                },
                _ => Predicate::False,
            }
        }
        let standing = crate::interpreter::tiling::through_standing_levels(
            obsolete_guard.clone(),
            self.level.index(),
            self.input.tiling(),
            &mut |inverted| {
                TileGuard::Function(FunctionGuard::Domain(under_every_group(&inverted)))
            },
        );
        // The rows released are the rows taken out, under one lock, so a row a concurrent pull
        // adds is either released here or kept for the next release.
        let covered = {
            let mut rows = self.held.lock().unwrap_or_else(PoisonError::into_inner);
            rows.extract_if(.., |(output, _)| obsolete_guard.covers_path(output))
                .map(|(_, input)| input)
                .collect()
        };
        let held = self.input_rows(covered);
        self.input
            .release(TileGuard::flatten_or(vec![standing, held]));
    }
}

/// Replaces the codomain of a function with the domain values themselves,
/// creating an identity mapping where the codomain is a copy of the domain.
///
/// Takes a `DataFunction(domain → codomain)` and produces `DataFunction(domain → Scalar(domain))`.
/// The output domain is unchanged. The codomain holds the same keys, with the extent of the keys
/// read as values ([`Extent::as_values`]), which is `Int` for a list index.
pub struct MapDomain {
    /// Output tiling: `DataFunction { domain, codomain: Scalar(domain) }`, beneath the
    /// standing levels above `level`.
    base: OperatorBase,
    /// The function input.
    input: Arc<dyn TileOperator>,
    /// The level whose values are replaced — see [`MapDomain::new_at`].
    level: CurryLevel,
}

impl MapDomain {
    /// Create a `MapDomain` operator that replaces the codomain with the domain values.
    pub fn new(input: Arc<dyn TileOperator>) -> Self {
        Self::new_at(input, CurryLevel::OUTERMOST)
    }

    /// [`MapDomain::new`] at `level`, leaving every level above it standing: each enclosing
    /// row's collection is re-viewed at its own keys.
    pub fn new_at(input: Arc<dyn TileOperator>, level: CurryLevel) -> Self {
        let Tiling::DataFunction { domain, .. } = input.tiling().values_at(level) else {
            panic!(
                "MapDomain expected a function tiling at {level}, got {:?}",
                input.tiling()
            )
        };
        let domain = domain.clone();
        let tiling = with_values_at(
            input.tiling(),
            level,
            Tiling::data_function(domain.clone(), Tiling::cells(domain.as_values())),
        );
        Self {
            base: OperatorBase::new(tiling),
            input,
            level,
        }
    }
}

impl TileOperator for MapDomain {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("input", &*self.input));
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        // Every level's keys stand.
        forwarding_subscription(MapDomainProducer {
            base: ProducerBase::new(
                MapDomainProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            input: self
                .input
                .clone()
                .subscribe(self.tiling().universal_guard(), consumer, cx),
            level: self.level,
        })
    }

    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        Some(Vec::new())
    }
}

/// Producer for [`MapDomain`]: replaces a function's codomain with its domain.
struct MapDomainProducer {
    base: ProducerBase,
    /// The upstream producer whose codomain is replaced.
    input: Box<dyn TileProducer>,
    /// The level whose values are replaced — see [`MapDomain::new_at`].
    level: CurryLevel,
}

impl TileProducer for MapDomainProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    /// It restates every level: the keys at and above the level it rewrites are its input's, and
    /// its output holds no level beneath that one.
    fn restates(&self) -> Restates {
        Restates::Every
    }

    /// Every level's keys stand, so the input is pulled at the projection.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let mut tile = self.input.get(projection.guard(self.input.tiling()));
        // The keys stand, so only the values at the level are replaced, in place. They are no
        // collection afterwards, so the level's keys follow none.
        tile.unfollow_values_at(CurryLevel::new(self.level.index() + 1));
        let Tile::DataFunction {
            domain, codomain, ..
        } = tile.values_at_mut(self.level)
        else {
            panic!("MapDomain expected a collection at {}", self.level)
        };
        **codomain = *domain.clone();
        tile
    }

    fn obsolete_guard(&self) -> TileGuard {
        crate::interpreter::tiling::through_shared_levels(
            self.input.obsolete_guard(),
            self.level.index() + 1,
            self.tiling(),
        )
    }

    fn forward_release(&self, guard: TileGuard) {
        self.release_impl(guard);
    }

    fn release_impl(&self, guard: TileGuard) {
        release_key_positions(guard, self.tiling(), self.level.index() + 1, &*self.input);
    }
}

/// A value copied from a key can be retired at the position that supplied it.
/// Validate the entire release before forwarding any arm to the input.
fn release_key_positions(
    guard: TileGuard,
    output: &Tiling,
    levels: usize,
    input: &dyn TileProducer,
) {
    fn names_positions(guard: &TileGuard, levels: usize) -> bool {
        match guard {
            TileGuard::Function(FunctionGuard::Domain(_)) => levels > 0,
            TileGuard::Function(FunctionGuard::Codomain(inner)) if levels > 1 => {
                names_positions(inner, levels - 1)
            }
            TileGuard::Or(arms) => arms.iter().all(|arm| names_positions(arm, levels)),
            _ => false,
        }
    }

    assert!(guard.check_from(output), "{guard:?} vs {output:?}");
    if matches!(guard, TileGuard::Function(FunctionGuard::Domain(_))) {
        input.release(guard);
        return;
    }
    let guard = TileGuard::flatten_or(vec![guard]);
    let positions = if guard.is_empty() {
        input.tiling().empty_guard()
    } else if guard.is_universal() {
        input.tiling().universal_guard()
    } else {
        assert!(
            names_positions(&guard, levels),
            "copied keys require whole-position releases: {guard:?}"
        );
        guard
    };
    input.release(positions);
}

/// Flattens a collection of collections into one collection keyed by pairs.
///
/// Takes `A ⤇ B ⤇ C` and produces `{_0: A, _1: B} ⤇ C`: the two key extents are packed
/// into a record key, and the values stand as they were.
pub struct Uncurry {
    /// Output tiling: `DataFunction { domain: Record { _0: A, _1: B }, codomain: Scalar(C) }`,
    /// beneath the standing levels above `level`.
    base: OperatorBase,
    /// The two-level input.
    input: Arc<dyn TileOperator>,
    /// The level the pair is formed at — see [`Uncurry::new_at`].
    level: CurryLevel,
    /// The ordered dimension names when flattening a record extent's identity.
    record_fields: Option<Arc<[Vec<SmolStr>]>>,
}

impl Uncurry {
    /// Create an `Uncurry` operator that flattens two collection levels into one.
    pub fn new(input: Arc<dyn TileOperator>) -> Self {
        Self::new_at(input, CurryLevel::OUTERMOST)
    }

    /// [`Uncurry::new`] at `level`, leaving every level above it standing.
    ///
    /// A nest three deep pairs the innermost loop's positions with the loop around them,
    /// under the outermost as a standing level — so which two levels pair is the caller's
    /// to say, not always the top two.
    pub fn new_at(input: Arc<dyn TileOperator>, level: CurryLevel) -> Self {
        // Flattening pairs a collection with the one inside it, so it takes exactly that:
        // a collection whose values are a collection. A deeper one flattens a level at a
        // time.
        let Tiling::DataFunction {
            domain: outer,
            codomain: inner,
        } = input.tiling().values_at(level)
        else {
            panic!(
                "Uncurry expected a collection at {level}, got {:?}",
                input.tiling()
            )
        };
        let Tiling::DataFunction {
            domain: inner_keys,
            codomain,
        } = inner.as_ref()
        else {
            panic!("Uncurry flattens two collections, got {:?}", input.tiling())
        };
        let pair_extent = Extent::Record(HashMap::from([
            (tuple_field(0), outer.clone()),
            (tuple_field(1), inner_keys.clone()),
        ]));
        let paired = Tiling::DataFunction {
            domain: pair_extent,
            codomain: codomain.clone(),
        };
        Self {
            base: OperatorBase::new(with_values_at(input.tiling(), level, paired)),
            input,
            level,
            record_fields: None,
        }
    }
}

impl TileOperator for Uncurry {
    impl_operator_base!();

    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        self.record_fields.as_ref().map(|_| Vec::new())
    }

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("input", &*self.input));
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        if let Some(fields) = self.record_fields.clone() {
            return self.subscribe_record(fields, consumer, cx);
        }
        // Above the paired level the input's keys are the result's, and a region at or beneath it
        // names the pairs it heads, the outermost level's included: a change of outer keys is a
        // change of the pairs whose first field they are, and a decided region decides them.
        let level = self.level;
        let consumer = crate::interpreter::notifications::restating(
            Box::new(move |region| paired(region, level)),
            consumer,
        );
        forwarding_subscription(UncurryProducer {
            base: ProducerBase::new(UncurryProducer::alloc_id(), self.tiling(), self.clone(), cx),
            input: self
                .input
                .clone()
                .subscribe(self.tiling().universal_guard(), consumer, cx),
            level: self.level,
            empty_pair: self.tiling().values_at(self.level).empty_at_no_rows(),
        })
    }
}

/// The region of an `Uncurry`'s output that `region`, a region of its input, names, where the
/// `Uncurry` pairs the keys at `pairs` with the keys beneath them: keys above `pairs` stand as they
/// are, an outer key at `pairs` heads every pair whose first field it is, an inner key beneath it
/// is the pair of the two, and each key deeper stands one level higher, under its pair.
fn paired(region: &Projection, pairs: CurryLevel) -> Projection {
    match region {
        Projection::Keys { level, keys } if level.index() >= pairs.index() => {
            let at = level.index().saturating_sub(1).max(pairs.index());
            Projection::Keys {
                level: CurryLevel::new(at),
                keys: paired_keys(keys, level.index(), pairs.index()),
            }
        }
        standing_or_whole => standing_or_whole.clone(),
    }
}

/// The pair keys at the merged level, qualified by any enclosing path.
fn paired_keys(admitted: &Predicate, depth: usize, pairs: usize) -> Predicate {
    admitted.with_levels_paired(depth, pairs, (&tuple_field(0), &tuple_field(1)))
}

/// Producer for [`Uncurry`]: flattens a two-level tile into a one-level tile with pair domain.
struct UncurryProducer {
    base: ProducerBase,
    /// The upstream producer whose two levels are flattened.
    input: Box<dyn TileProducer>,
    /// The level the pair is formed at — see [`Uncurry::new_at`].
    level: CurryLevel,
    /// The paired level to answer with where no enclosing row has been reached.
    empty_pair: Tile,
}

impl TileProducer for UncurryProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    /// It restates every level: a standing level's keys are its input's, and a key at or beneath
    /// the pairs stands under a pair, which is a path of the outer and the inner key
    /// ([`Predicate::with_levels_unpaired`]).
    fn restates(&self) -> Restates {
        Restates::Every
    }

    /// At and beneath the pairs, a pair is its outer key with its inner key on the next input
    /// level, so the input is pulled at most one level deeper; above them it keeps its keys.
    fn input_level(&self, _role: &str, level: CurryLevel) -> Option<CurryLevel> {
        Some(match level.index() < self.level.index() {
            true => level,
            false => CurryLevel::new(level.index() + 1),
        })
    }

    /// Projections above the paired level keep their keys. At and beneath that level,
    /// each pair is restated as its outer key and inner key on successive input levels.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        // At and beneath the pairs, the paths the pairs spell stand one level deeper in the
        // input (`Predicate::with_levels_unpaired`). Above them the input keeps its keys.
        let pulled = match &projection {
            Projection::Keys { level, keys } if *level >= self.level => {
                let fields = (tuple_field(0), tuple_field(1));
                Projection::keys_at(
                    CurryLevel::new(level.index() + 1),
                    keys.with_levels_unpaired(
                        level.index(),
                        self.level.index(),
                        (fields.0.as_str(), fields.1.as_str()),
                    ),
                )
            }
            above_the_pairs => above_the_pairs.clone(),
        };
        let input_tile = self.input.get(pulled.guard(self.input.tiling()));
        // Pair beneath the standing levels, which stand unchanged: a row's group is a
        // curried collection in its own right, so the pairing below is the same one a
        // depth-zero `Uncurry` does to the whole tile.
        let mut result =
            input_tile.map_groups(self.level, self.empty_pair.clone(), &mut |_, group| {
                pair_two_levels(group.into_owned())
            });
        result.restrict_to(&projection, self.tiling());
        result
    }

    fn forward_release(&self, guard: TileGuard) {
        assert!(
            guard.check_from(self.tiling()),
            "{guard:?} vs {:?}",
            self.tiling()
        );
        self.release_impl(guard);
    }

    fn obsolete_guard(&self) -> TileGuard {
        let at = self.level.index();
        crate::interpreter::tiling::through_standing_levels(
            self.input.obsolete_guard(),
            at,
            self.tiling(),
            &mut |guard| match guard {
                // A released outer key covers every pair headed by it.
                TileGuard::Function(FunctionGuard::Domain(outer)) => {
                    TileGuard::Function(FunctionGuard::Domain(paired_keys(&outer, at, at)))
                }
                // The inner key and everything below it move up one level.
                TileGuard::Function(FunctionGuard::Codomain(inner)) => inner
                    .map_level_predicates(&mut |depth, keys| paired_keys(keys, at + 1 + depth, at)),
                other => unreachable!("a collection release at the paired level: {other:?}"),
            },
        )
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        let input_guard = self.split_pair_guard(obsolete_guard);
        trace!("{} releasing up with: {input_guard:?}", self.name());
        self.input.release(input_guard);
    }
}

/// Pair a curried collection's two levels into one keyed by `(outer, inner)` pairs.
///
/// The whole of what [`Uncurry`] does, on a tile that is exactly those two levels. An
/// `Uncurry` beneath standing levels applies it to each enclosing row's group, which is such
/// a tile.
fn pair_two_levels(tile: Tile) -> Tile {
    let Tile::DataFunction {
        domain: domain1,
        codomain: inner,
        domain_predicate,
        deleted: outer_deleted,
        ..
    } = tile
    else {
        panic!("Uncurry expected a collection, got {tile:?}")
    };
    let Tile::DataFunction {
        row_starts,
        domain: domain2,
        mut codomain,
        domain_predicate: inner_statement,
        deleted: inner_deleted,
        ..
    } = *inner
    else {
        panic!("Uncurry flattens two collections")
    };
    let fields = (tuple_field(0), tuple_field(1));
    let fields = (fields.0.as_str(), fields.1.as_str());
    // Everything beneath the inner level named its paths by outer and inner key apart, and
    // the pair level names them together.
    codomain.map_level_predicates(&mut |depth, pred| pred.with_levels_paired(depth + 2, 0, fields));
    let offsets_vec = &row_starts;

    // One copy of a group's key per key inside it, so the pair column lines up with the
    // flattened codomain.
    let mut expansion_indices = Vec::new();
    for i in 0..domain1.len() {
        let group_start = offsets_vec[i];
        let group_end = if i + 1 < offsets_vec.len() {
            offsets_vec[i + 1]
        } else {
            domain2.len()
        };
        for _ in group_start..group_end {
            expansion_indices.push(i);
        }
    }
    let total_rows = expansion_indices.len();
    // A pair is deleted where its inner key is, or where its outer key is: a `Restrict`
    // deletes keys rather than removing them, and a deleted key's group is deleted with it.
    let mut deleted = inner_deleted;
    deleted.extend(
        expansion_indices
            .iter()
            .enumerate()
            .filter(|&(_, outer)| outer_deleted.contains(*outer))
            .map(|(pair, _)| pair),
    );
    let expanded_domain1 = domain1.select_indices(expansion_indices.into_iter(), total_rows);

    let pair_domain = Tile::record(HashMap::from([
        (tuple_field(0), expanded_domain1),
        (tuple_field(1), *domain2),
    ]));
    // A pair is complete where its outer key is — complete beneath, by the closure — or
    // where the inner level called it complete under its outer key.
    let pair_statement = Predicate::normalized_record(HashMap::from([
        (tuple_field(0), domain_predicate),
        (tuple_field(1), Predicate::True),
    ]))
    .union(&inner_statement.with_levels_paired(1, 0, fields));
    // The values stand as they were: they are already one entry per key of the flattened
    // domain, in the same order, and materializing them into a column is what a
    // level-carrying value — a nest whose elements are collections — has nowhere to go.
    Tile::data_function(pair_domain, codomain, pair_statement, deleted)
}

impl UncurryProducer {
    /// The input guard a release of the paired level names.
    ///
    /// Standing levels are untouched by the pairing, so a guard naming one passes through
    /// and the guard beneath it is split. At the paired level itself a pair names one inner
    /// key under one outer key, so a release of pairs is exactly a release of those inner
    /// keys, under the standing rows that qualify it.
    fn split_pair_guard(&self, guard: TileGuard) -> TileGuard {
        crate::interpreter::tiling::through_standing_levels(
            guard,
            self.level.index(),
            self.input.tiling(),
            &mut |paired| self.split_pairs(paired),
        )
    }

    /// One arm of a released guard at the paired level, split back into the two levels the
    /// pairs were formed from.
    fn split_pairs(&self, guard: TileGuard) -> TileGuard {
        match guard {
            // Part of every pair's value: the same part of every inner key's value under every
            // outer key. What it names beneath the pairs names them by pair, and is split back
            // into the two components the pairs were formed from.
            TileGuard::Function(FunctionGuard::Codomain(inner)) => {
                let at = self.level.index();
                let fields = (tuple_field(0), tuple_field(1));
                let fields = (fields.0.as_str(), fields.1.as_str());
                let inner = inner.map_level_predicates(&mut |depth, pred| {
                    pred.with_levels_unpaired(at + 1 + depth, at, fields)
                });
                TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
                    FunctionGuard::Codomain(Box::new(inner)),
                ))))
            }
            // Keys of the paired level: pairs, which name the input's outer and inner keys
            // together. Split back, each names one inner key under one outer key, so the
            // region is a release of the input's inner level. One naming every inner key of
            // an outer key names that key whole, and the canonical form the release takes
            // (`TileGuard::flatten_or`) spells it as the outer key.
            TileGuard::Function(FunctionGuard::Domain(pred)) => {
                let at = self.level.index();
                let fields = (tuple_field(0), tuple_field(1));
                let pairs =
                    pred.with_levels_unpaired(at, at, (fields.0.as_str(), fields.1.as_str()));
                TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
                    FunctionGuard::Domain(pairs),
                ))))
            }
            // `TileProducer::release` checks a guard against the producer's tiling, and
            // Uncurry's tiling is a collection at the paired level, so an arm reaching it is a
            // function guard.
            g => unreachable!(
                "Uncurry's tiling is a collection at {}, released by {g:?}",
                self.level
            ),
        }
    }
}

/// Takes out a collection's level keyed by `()`: `() ⤇ 𝐶` becomes `𝐶`, and none where the level
/// holds no entry.
///
/// The level has one key at most, so the keys of `𝐶` stand for themselves beneath it, and a
/// region of the output is the same region under the `()` key. `drop_unit_level`
/// ([`crate::ccl::Builtin::DropUnitLevel`]) compiles to it.
pub struct DropUnitLevel {
    /// Output tiling: the input's with the collection at `level` replaced by its values.
    base: OperatorBase,
    /// The input, a collection keyed by `()` at `level`.
    input: Arc<dyn TileOperator>,
    /// The level taken out — see [`DropUnitLevel::new_at`].
    level: CurryLevel,
}

impl DropUnitLevel {
    /// Create a `DropUnitLevel` operator that takes out the outermost level.
    pub fn new(input: Arc<dyn TileOperator>) -> Self {
        Self::new_at(input, CurryLevel::OUTERMOST)
    }

    /// [`DropUnitLevel::new`] at `level`, leaving every level above it standing.
    pub fn new_at(input: Arc<dyn TileOperator>, level: CurryLevel) -> Self {
        let Tiling::DataFunction {
            domain: units,
            codomain: inner,
        } = input.tiling().values_at(level)
        else {
            panic!(
                "DropUnitLevel expected a collection at {level}, got {:?}",
                input.tiling()
            )
        };
        assert!(
            is_unit_extent(units),
            "DropUnitLevel takes out a level keyed by `()`, got {units:?}"
        );
        assert!(
            matches!(**inner, Tiling::DataFunction { .. }),
            "DropUnitLevel takes out a level whose values are a collection, got {inner:?}"
        );
        let tiling = with_values_at(input.tiling(), level, (**inner).clone());
        Self {
            base: OperatorBase::new(tiling),
            input,
            level,
        }
    }
}

/// Whether `extent` holds `()` alone, restricted or not.
fn is_unit_extent(extent: &Extent) -> bool {
    match extent {
        Extent::Base(crate::ccl::BaseType::Unit) => true,
        Extent::Restricted { base, .. } => is_unit_extent(base),
        _ => false,
    }
}

impl TileOperator for DropUnitLevel {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("input", &*self.input));
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        // Above the level the input's keys are the result's. A region naming the `()` key names
        // every key beneath it, and a region beneath it is the same region without it.
        let level = self.level;
        let consumer = crate::interpreter::notifications::restating(
            Box::new(move |region| unit_dropped(region, level)),
            consumer,
        );
        forwarding_subscription(DropUnitLevelProducer {
            base: ProducerBase::new(
                DropUnitLevelProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            input: self
                .input
                .clone()
                .subscribe(self.tiling().universal_guard(), consumer, cx),
            level: self.level,
            empty_level: self.tiling().values_at(self.level).empty_at_no_rows(),
        })
    }
}

/// The region of a `DropUnitLevel`'s output that `region`, a region of its input, names, where the
/// level keyed by `()` stands at `unit`: keys above it stand as they are, the `()` key heads every
/// key beneath it, and each key beneath it stands one level higher.
fn unit_dropped(region: &Projection, unit: CurryLevel) -> Projection {
    match region {
        Projection::Keys { level, keys } if *level == unit => Projection::Keys {
            level: unit,
            keys: keys.with_component_restated(unit.index(), unit.index(), &|units| match units
                .is_false()
            {
                true => Predicate::False,
                false => Predicate::True,
            }),
        },
        Projection::Keys { level, keys } if level.index() > unit.index() => Projection::Keys {
            level: CurryLevel::new(level.index() - 1),
            keys: keys.without_unit_level(level.index(), unit.index()),
        },
        standing_or_whole => standing_or_whole.clone(),
    }
}

/// Producer for [`DropUnitLevel`].
struct DropUnitLevelProducer {
    base: ProducerBase,
    /// The upstream producer whose level keyed by `()` is taken out.
    input: Box<dyn TileProducer>,
    /// The level taken out — see [`DropUnitLevel::new_at`].
    level: CurryLevel,
    /// The output level to answer with where no enclosing row has been reached.
    empty_level: Tile,
}

impl TileProducer for DropUnitLevelProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    /// It restates every level: a standing level's keys are its input's, and a key at or beneath
    /// the level taken out stands under the `()` key one input level deeper.
    fn restates(&self) -> Restates {
        Restates::Every
    }

    /// At and beneath the level taken out, the input is pulled one level deeper; above it, at the
    /// same level.
    fn input_level(&self, _role: &str, level: CurryLevel) -> Option<CurryLevel> {
        Some(match level.index() < self.level.index() {
            true => level,
            false => CurryLevel::new(level.index() + 1),
        })
    }

    /// A projection at or beneath the level taken out pulls the same keys under the `()` key
    /// ([`Predicate::with_level_inserted`]); above it the input keeps its keys.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let pulled = match &projection {
            Projection::Keys { level, keys } if *level >= self.level => Projection::keys_at(
                CurryLevel::new(level.index() + 1),
                keys.with_level_inserted(level.index(), self.level.index()),
            ),
            above => above.clone(),
        };
        let input_tile = self.input.get(pulled.guard(self.input.tiling()));
        let mut result =
            input_tile.map_groups(self.level, self.empty_level.clone(), &mut |_, group| {
                without_unit_level(group.into_owned())
            });
        result.restrict_to(&projection, self.tiling());
        result
    }

    fn forward_release(&self, guard: TileGuard) {
        assert!(
            guard.check_from(self.tiling()),
            "{guard:?} vs {:?}",
            self.tiling()
        );
        self.release_impl(guard);
    }

    fn obsolete_guard(&self) -> TileGuard {
        let at = self.level.index();
        crate::interpreter::tiling::through_standing_levels(
            self.input.obsolete_guard(),
            at,
            self.tiling(),
            &mut |guard| match guard {
                // A released `()` key covers every key beneath it.
                TileGuard::Function(FunctionGuard::Domain(units)) => TileGuard::Function(
                    FunctionGuard::Domain(units.with_component_restated(at, at, &|units| {
                        match units.is_false() {
                            true => Predicate::False,
                            false => Predicate::True,
                        }
                    })),
                ),
                // The keys beneath the `()` key, and everything below them, move up one level.
                TileGuard::Function(FunctionGuard::Codomain(inner)) => {
                    inner.map_level_predicates(&mut |depth, keys| {
                        keys.without_unit_level(at + 1 + depth, at)
                    })
                }
                other => unreachable!("a collection release at the unit level: {other:?}"),
            },
        )
    }

    /// A region of the output is the same region under the `()` key.
    fn release_impl(&self, obsolete_guard: TileGuard) {
        let at = self.level.index();
        let input_guard = crate::interpreter::tiling::through_standing_levels(
            obsolete_guard,
            at,
            self.input.tiling(),
            &mut |guard| match guard {
                TileGuard::Function(FunctionGuard::Codomain(inner)) => {
                    let inner = inner.map_level_predicates(&mut |depth, pred| {
                        pred.with_level_inserted(at + 1 + depth, at)
                    });
                    TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
                        FunctionGuard::Codomain(Box::new(inner)),
                    ))))
                }
                TileGuard::Function(FunctionGuard::Domain(keys)) => {
                    TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
                        FunctionGuard::Domain(keys.with_level_inserted(at, at)),
                    ))))
                }
                g => unreachable!(
                    "DropUnitLevel's tiling is a collection at {}, released by {g:?}",
                    self.level
                ),
            },
        );
        trace!("{} releasing up with: {input_guard:?}", self.name());
        self.input.release(input_guard);
    }
}

/// A collection keyed by `()` taken out: the collection its one entry holds, or an empty one
/// where it holds none.
///
/// The whole of what [`DropUnitLevel`] does to a tile that is exactly that level. Beneath
/// standing levels it is done to each enclosing row's group.
fn without_unit_level(tile: Tile) -> Tile {
    let Tile::DataFunction {
        domain: units,
        codomain: inner,
        domain_predicate: unit_statement,
        deleted: unit_deleted,
        ..
    } = tile
    else {
        panic!("DropUnitLevel expected a collection, got {tile:?}")
    };
    let Tile::DataFunction {
        domain,
        mut codomain,
        domain_predicate: inner_statement,
        deleted: inner_deleted,
        ..
    } = *inner
    else {
        panic!("DropUnitLevel takes out a level whose values are a collection")
    };
    assert!(
        units.len() <= 1,
        "a level keyed by `()` holds one entry at most, got {}",
        units.len()
    );
    // Everything beneath the inner level named its paths through the `()` key.
    codomain.map_level_predicates(&mut |depth, pred| pred.without_unit_level(depth + 2, 0));
    // The keys beneath the `()` key are complete where it is, complete beneath by the closure,
    // or where the inner level called them complete under it.
    let statement = match unit_statement.contains(&Value::Unit) {
        true => Predicate::True,
        false => inner_statement.without_unit_level(1, 0),
    };
    // A deleted `()` key deletes its group with it.
    let deleted = match units.len() == 1 && unit_deleted.contains(0) {
        true => (0..domain.len()).collect(),
        false => inner_deleted,
    };
    Tile::data_function(*domain, codomain, statement, deleted)
}

/// Filters a collection by a predicate over its keys, keeping the entries the predicate
/// maps to `true` together with their values.
///
/// The filter masks the keys at one level, which the caller states from where it is in the
/// program: an entry's own values may be collections too, so the level to filter is not the
/// innermost one. A `filter_values` masks the keys its elements stand at, and under `map`
/// those are the keys of each element collection, one level further in. The predicate takes
/// one of three forms.
///
/// - **A scalar program over the input's own values** ([`Filter::over_values`]). The values
///   beneath the masked level are a column, and the program maps it to one boolean per key
///   there, so the filter reads its input once and needs no second stream.
/// - **A function value**, at the outermost level. It is applied to the input's keys, and
///   the answer is the mask over them.
/// - **A collection over the input's levels down to the masked one, with `Bool` beneath.**
///   Its innermost values are one boolean per key of the masked level, so they are the mask
///   over it: [`Tile::retain_keys`] drops entries from each row's group and leaves every
///   level above standing. Beneath the outermost level the survivors differ from row to
///   row, which is what a correlated filter and a per-group filter
///   (`sum([s.amount for s in g if s.qty > 2])` over a `groupby`) need.
///
/// TODO we should replace the function-value form with a Restrict node that filters based
/// on a function of the domain, rather than this which filters based on a function of the
/// codomain.
pub struct Filter {
    /// Output tiling, equal to the input tiling (filtering preserves the type).
    base: OperatorBase,
    /// The function input to filter.
    input: Arc<dyn TileOperator>,
    /// The boolean predicate applied to each domain element.
    predicate: FilterPredicate<Arc<dyn TileOperator>>,
    /// The level whose keys the mask names.
    level: CurryLevel,
}

/// What a [`Filter`] decides its keys by. `S` is the second stream: the predicate operator
/// in a [`Filter`], and its producer once subscribed.
enum FilterPredicate<S> {
    /// A second stream: a function value, or a collection with `Bool` beneath.
    Stream(S),
    /// A program over the column of the input's values beneath the masked level.
    Program(ScalarProgram),
}

impl<S> FilterPredicate<S> {
    /// A copy of this predicate over the stream type `T`. Panics on a stream: only a predicate
    /// that reads the input's own values carries over unchanged.
    fn without_stream<T>(&self) -> FilterPredicate<T> {
        match self {
            FilterPredicate::Stream(_) => {
                unreachable!("a stream predicate is subscribed, not copied")
            }
            FilterPredicate::Program(program) => FilterPredicate::Program(program.clone()),
        }
    }

    /// Keep a key aligned with its predicate operands as fields arrive independently.
    /// Missing operands leave the input's completion statement in force.
    fn filter_keys(&self, collection: &mut Tile) {
        let Tile::DataFunction {
            domain, codomain, ..
        } = collection
        else {
            unreachable!("a filter masks the keys of a collection")
        };
        let keys = domain.len();
        if keys == 0 {
            return;
        }
        // A whole column can still be empty while its keys are already present.
        if codomain.rows() == 0 {
            collection.retain_keys(&vec![false; keys]);
            return;
        }
        if !codomain.is_complete_column() {
            let mut ready = vec![false; keys];
            match self {
                Self::Program(program) => {
                    TileRows::select_readable_paths(codomain, program.input_paths(), &mut ready)
                }
                Self::Stream(_) => unreachable!("a stream predicate answers on its own"),
            }
            if ready.contains(&false) {
                collection.retain_keys(&ready);
                if !ready.contains(&true) {
                    return;
                }
            }
        }
        let mask = self.mask(collection.deepest_values());
        collection.retain_keys(&mask);
    }

    /// One answer per row of `column`, the input's values beneath the masked level. Panics on
    /// a stream, whose answers come from its own producer.
    fn mask(&self, column: &Tile) -> Vec<bool> {
        match self {
            FilterPredicate::Stream(_) => unreachable!("a stream predicate answers on its own"),
            FilterPredicate::Program(program) => match program.eval(column) {
                Tile::Scalar(ColumnValue::Bools(answers)) => answers,
                other => panic!("a filter's program answers booleans: {other:?}"),
            },
        }
    }
}

impl Filter {
    /// Retain the keys of `input` at `level` where `predicate` holds.
    ///
    /// Panics unless `predicate` answers exactly the keys at `level`: a function value only
    /// at the outermost level, and a collection whose innermost level is `level`, of an
    /// input that holds it.
    pub fn new_at(
        input: Arc<dyn TileOperator>,
        predicate: Arc<dyn TileOperator>,
        level: CurryLevel,
    ) -> Self {
        let tiling = input.tiling().clone();
        assert!(
            level.index() < tiling.levels(),
            "a filter masks the keys at {level}, which its input does not hold: {tiling}"
        );
        match predicate.tiling() {
            Tiling::DataFunction { .. } => assert_eq!(
                CurryLevel::innermost_of(predicate.tiling()),
                Some(level),
                "a filter's predicate answers each key at {level}, so that is its innermost \
                 level: {}",
                predicate.tiling(),
            ),
            _ => assert_eq!(
                level,
                CurryLevel::OUTERMOST,
                "a filter applies a function-valued predicate to its input's own keys, not to \
                 the keys at {level}",
            ),
        }
        Self {
            base: OperatorBase::new(tiling),
            input,
            predicate: FilterPredicate::Stream(predicate),
            level,
        }
    }

    /// Retain the keys of `input` at `level` where `program`, applied to the column of
    /// values beneath `level`, answers `true`.
    ///
    /// Panics unless `input` holds a collection at `level` whose values are a column, holding
    /// no level of their own.
    pub fn over_values(
        input: Arc<dyn TileOperator>,
        program: ScalarProgram,
        level: CurryLevel,
    ) -> Self {
        let tiling = input.tiling().clone();
        assert!(
            level.index() < tiling.levels()
                && !tiling
                    .values_at(CurryLevel::new(level.index() + 1))
                    .holds_a_level(),
            "a filter over values masks the keys at {level}, whose values must be a column: \
             {tiling}"
        );
        Self {
            base: OperatorBase::new(tiling),
            input,
            predicate: FilterPredicate::Program(program),
            level,
        }
    }
}

impl TileOperator for Filter {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("input", &*self.input));
        if let FilterPredicate::Stream(predicate) = &self.predicate {
            visit(value("predicate", &**predicate));
        }
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let predicate = match &self.predicate {
            FilterPredicate::Stream(predicate) => predicate,
            values => {
                // One input, so its notifications are the filter's.
                let input = self.input.clone().subscribe(
                    self.input.tiling().universal_guard(),
                    forwarding_consumer_keeping_keys(&shared_consumer(consumer)),
                    cx,
                );
                return forwarding_subscription(FilterProducer {
                    base: ProducerBase::new(
                        FilterProducer::alloc_id(),
                        self.tiling(),
                        self.clone(),
                        cx,
                    ),
                    input,
                    predicate: values.without_stream(),
                    level: self.level,
                });
            }
        };
        let shared = shared_consumer(consumer);
        let mut side = |op: &Arc<dyn TileOperator>| {
            op.clone().subscribe(
                op.tiling().universal_guard(),
                consumer_keeping_keys_if(
                    op.tiling().is_data_function(),
                    forwarding_consumer_keeping_keys(&shared),
                ),
                cx,
            )
        };
        let input_producer = side(&self.input);
        let predicate_producer = side(predicate);
        forwarding_subscription(FilterProducer {
            base: ProducerBase::new(FilterProducer::alloc_id(), self.tiling(), self.clone(), cx),
            input: input_producer,
            predicate: FilterPredicate::Stream(predicate_producer),
            level: self.level,
        })
    }

    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        self.input.result_correlation()
    }
}

struct FilterProducer {
    base: ProducerBase,
    input: Box<dyn TileProducer>,
    predicate: FilterPredicate<Box<dyn TileProducer>>,
    level: CurryLevel,
}

impl TileProducer for FilterProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
        if let FilterPredicate::Stream(predicate) = &self.predicate {
            visit("predicate", &**predicate);
        }
    }

    /// The levels down to the masked one with a collection predicate or one over the input's
    /// values, and every level with a function predicate. A collection predicate holds no level
    /// beneath the masked one, so it cannot be pulled at a projection there; a function predicate
    /// masks the outermost keys and is read whole. A predicate over the values answers each key
    /// from the value under that key.
    fn restates(&self) -> Restates {
        let predicate = match &self.predicate {
            FilterPredicate::Stream(predicate) => predicate,
            _ => return Restates::Above(CurryLevel::new(self.level.index() + 1)),
        };
        match predicate.tiling().is_data_function() {
            true => {
                debug_assert_eq!(
                    CurryLevel::innermost_of(predicate.tiling()),
                    Some(self.level),
                    "a filter's collection predicate answers each key at its masked level"
                );
                Restates::Above(CurryLevel::new(self.level.index() + 1))
            }
            false => Restates::Every,
        }
    }

    /// A collection predicate is pulled at the projection the input is pulled at; a function
    /// predicate is read whole.
    fn input_level(&self, role: &str, level: CurryLevel) -> Option<CurryLevel> {
        match role {
            "input" => Some(level),
            "predicate" => match &self.predicate {
                FilterPredicate::Stream(predicate) => {
                    predicate.tiling().is_data_function().then_some(level)
                }
                _ => unreachable!("a filter's predicate over its input's values is no input"),
            },
            other => unreachable!("a filter's inputs are `input` and `predicate`, not `{other}`"),
        }
    }

    /// The input, and a predicate that is a collection, share the keys of the level the mask
    /// names, so both are pulled at the projection; a function predicate is read whole.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        match &self.predicate {
            FilterPredicate::Stream(predicate) => self.filtered(&**predicate, &projection),
            values => {
                let mut out = self.filtered_by_values(values, &projection);
                // A field released here stays in the input until its row is released whole
                // (`release_impl`), so it is taken back out of the answer.
                self.base.remove_locally_released(&mut out);
                out
            }
        }
    }

    fn obsolete_guard(&self) -> TileGuard {
        match &self.predicate {
            FilterPredicate::Stream(_) => self.input.obsolete_guard(),
            _ => released_over_keys(self, &*self.input, self.values_level().index()),
        }
    }

    fn forward_release(&self, guard: TileGuard) {
        match &self.predicate {
            // Our tiling is the data input's, so its release checks and records this guard.
            FilterPredicate::Stream(_) => self.release_impl(guard),
            // A release of whole rows goes to the input as it is. A part of a row is recorded
            // here, and `release_impl` forwards the rows the record completes.
            _ => release_over_keys(self, guard, self.values_level().index()),
        }
    }

    fn release_impl(&self, guard: TileGuard) {
        let predicate = match &self.predicate {
            FilterPredicate::Stream(predicate) if predicate.tiling().is_data_function() => {
                predicate
            }
            // A function predicate is read whole. Only its data input has rows to release.
            FilterPredicate::Stream(_) => {
                self.input.release(guard);
                return;
            }
            FilterPredicate::Program(_) => {
                // A later pull still reads the predicate's operands in every row the consumer
                // has not released whole, so the input releases only rows released whole. A
                // release that names whole rows passes through; after a release of part of a
                // row, the keys the accumulated record covers, however many releases completed
                // them.
                let levels = self.values_level().index();
                let lift = |g: TileGuard| {
                    crate::interpreter::tiling::through_shared_levels(
                        g,
                        levels,
                        self.input.tiling(),
                    )
                };
                let whole = match lift(guard.clone()) {
                    keys if keys == guard => keys,
                    _ => lift(self.base.recorded_release()),
                };
                if !whole.is_empty() {
                    self.input.release(whole);
                }
                return;
            }
        };
        // A whole outer key has the same meaning on both inputs. Send just the increment.
        if matches!(guard, TileGuard::Function(FunctionGuard::Domain(_))) {
            self.input.release(guard.clone());
            predicate.release(guard);
            return;
        }
        // Complementary field releases can finish a row. Its mask is needed until the
        // data input's accumulated release covers that row, regardless of delivery order.
        self.input.release(guard);
        predicate.release(predicate_release(
            self.input.obsolete_guard(),
            predicate.tiling(),
        ));
    }
}

impl FilterProducer {
    /// The level of the values beneath the masked keys, which a predicate over the input's values
    /// reads.
    fn values_level(&self) -> CurryLevel {
        CurryLevel::new(self.level.index() + 1)
    }

    /// The input's rows `predicate`, which reads the input's own values, keeps for the keys
    /// `projection` names.
    fn filtered_by_values(
        &self,
        predicate: &FilterPredicate<Box<dyn TileProducer>>,
        projection: &Projection,
    ) -> Tile {
        let mut input = self.input.get(projection.guard(self.input.tiling()));
        compact_answer(&mut input, || self.input.withheld_guard());
        predicate.filter_keys(input.values_at_mut(self.level));
        input
    }

    /// The input's rows the stream `predicate` keeps, for the keys `projection` names.
    fn filtered(&self, predicate: &dyn TileProducer, projection: &Projection) -> Tile {
        let guard_for = |tiling: &Tiling| match tiling.is_data_function() {
            true => projection.guard(tiling),
            false => tiling.universal_guard(),
        };
        let pred_guard = guard_for(predicate.tiling());
        let i_guard = guard_for(self.input.tiling());
        let predicate_result = predicate.get(pred_guard);
        let input_result = self.input.get(i_guard);

        match (predicate_result, input_result) {
            // Scalar predicate applied element-wise to a collection's keys.
            (pred @ Tile::Scalar(_), mut input @ Tile::DataFunction { .. }) => {
                if matches!(&pred, Tile::Scalar(values) if values.is_empty()) {
                    let paths = input.row_paths_at(self.level.index() + 1);
                    retain_answered(&mut input, self.level, &paths, &[], &[]);
                    return input;
                }
                let Some(Value::ComputableFunction(f)) = pred.as_single() else {
                    panic!("Filter predicate is not a function");
                };
                let Tile::DataFunction { ref domain, .. } = input else {
                    unreachable!("matched above")
                };
                let Tiling::Scalar(Extent::Function {
                    domain: argument_extent,
                    ..
                }) = predicate.tiling()
                else {
                    unreachable!("a computable predicate has a function extent")
                };
                let func_result = f.apply_at(*domain.clone(), &argument_extent.as_values());
                let mask = func_result
                    .as_bools()
                    .unwrap_or_else(|| panic!("Expected boolean mask"));
                input.reject_keys(mask);
                input
            }
            // The predicate is a collection over the input's levels down to the masked one,
            // so its innermost values are one boolean per key there, in key order — the mask
            // `retain_keys` takes, which re-offsets the groups a filter shortens.
            (pred @ Tile::DataFunction { .. }, mut input @ Tile::DataFunction { .. }) => {
                let Tile::DataFunction {
                    domain: pred_keys, ..
                } = pred.values_at(self.level)
                else {
                    unreachable!(
                        "the predicate's tiling holds a collection at {}",
                        self.level
                    )
                };
                let Tile::DataFunction { domain: keys, .. } = input.values_at(self.level) else {
                    unreachable!("the input's tiling holds a collection at {}", self.level)
                };
                // An input with nothing in it is already filtered — the predicate keeps
                // answering for entries whose rows have been handed on. A fast path:
                // `retain_answered` hands an empty input back unchanged too.
                if keys.is_empty() {
                    return input;
                }
                let pred_column = pred.deepest_values();
                let answers = pred_column
                    .as_bools()
                    .unwrap_or_else(|| panic!("Expected bools"));
                debug_assert_eq!(
                    pred_keys.len(),
                    answers.len(),
                    "one answer per predicate entry"
                );
                // **The mask is positional while the two sides hold the same entries.** A
                // cartesian product gives every row the same inner keys, so the masked level's
                // column alone would pass a predicate one row ahead of the input; the levels
                // down to it, groups and keys, do not. Equal levels hold equal paths, and
                // unequal levels over equal paths fall to `retain_answered`, which masks them
                // alike, so the paths are built only when the levels differ.
                let depth = self.level.index() + 1;
                let same_levels = (input.key_levels().into_iter().take(depth))
                    .eq(pred.key_levels().into_iter().take(depth));
                if same_levels {
                    input.values_at_mut(self.level).retain_keys(answers);
                    return input;
                }
                let input_paths = input.row_paths_at(depth);
                let pred_paths = pred.row_paths_at(depth);
                retain_answered(&mut input, self.level, &input_paths, &pred_paths, answers);
                input
            }
            _ => panic!("Invalid Filter input tiles"),
        }
    }
}

/// Mask `input`'s entries at `level` by the predicate's answer at the same path, where the
/// two sides hold different entries.
///
/// Each side is pulled from its own branch of the pairs, so either may have reached entries
/// the other has not. An answered entry keeps or drops by its own answer. An entry the
/// predicate has not answered yet is withheld ([`Tile::withhold`]): it arrives beneath the
/// same row once answered.
/// An answer for an entry the input has not reached waits in the predicate, which the filter
/// releases only by what its output hands on (`predicate_release`).
///
/// Each input path looks its answer up by path, so a pull is linear in the two sides however
/// many entries are undecided.
fn retain_answered(
    input: &mut Tile,
    level: CurryLevel,
    input_paths: &[Vec<Value>],
    pred_paths: &[Vec<Value>],
    answers: &[bool],
) {
    let answer_at: HashMap<&[Value], bool> = pred_paths
        .iter()
        .enumerate()
        .map(|(j, path)| (path.as_slice(), answers[j]))
        .collect();
    let Tile::DataFunction { deleted, .. } = input.values_at(level) else {
        unreachable!("the masked level is a collection")
    };
    let deleted = deleted.clone();
    let mut keep = vec![false; input_paths.len()];
    let mut withheld: Vec<&[Value]> = Vec::new();
    for (i, path) in input_paths.iter().enumerate() {
        match answer_at.get(path.as_slice()) {
            Some(&answer) => keep[i] = answer,
            // The predicate and input are read separately. A deleted input row
            // can already be gone from the predicate and has no value to wait for.
            None if !deleted.contains(i) => withheld.push(path),
            None => {}
        }
    }
    input.withhold(level, &keep, &withheld);
}

/// What a filter's predicate no longer needs, given the release `guard` of the filter's
/// output: the keys the predicate shares with the input pass through, and beneath them only
/// a whole value does.
///
/// The predicate's cell at a key decides every part of that key's value, so the filter needs
/// it until the key's value is released whole. Part of a value names no part of the cell.
fn predicate_release(guard: TileGuard, predicate: &Tiling) -> TileGuard {
    match guard {
        g if g.is_universal() => predicate.universal_guard(),
        g if g.is_empty() => predicate.empty_guard(),
        TileGuard::Or(arms) => TileGuard::flatten_or(
            arms.into_iter()
                .map(|arm| predicate_release(arm, predicate))
                .collect(),
        ),
        keys @ TileGuard::Function(FunctionGuard::Domain(_)) => keys,
        TileGuard::Function(FunctionGuard::Codomain(inner)) => match predicate {
            Tiling::DataFunction { codomain, .. } if codomain.is_data_function() => {
                TileGuard::Function(FunctionGuard::Codomain(Box::new(predicate_release(
                    *inner, codomain,
                ))))
            }
            _ => predicate.empty_guard(),
        },
        other => unreachable!(
            "a filter's output is a collection, so its guard is a function guard, got {other:?}"
        ),
    }
}

/// Applies a boolean predicate function to its own domain, producing an identity
/// function over the surviving elements.
///
/// Unlike [`Filter`], which requires a separately-provided input stream and predicate
/// stream that must share the same domain, `Restrict` derives the identity input
/// directly from the predicate's domain. This avoids domain-mismatch panics when the
/// predicate itself contains inner [`Filter`] operators that narrow the domain before
/// the boolean values are produced.
///
/// The predicate operator must produce a `DataFunction { domain: D, codomain: Bool }`.
/// `Restrict` returns `DataFunction { domain: D', codomain: D' }` where D' ⊆ D is the
/// subset of domain elements for which the predicate is `true`.
pub struct Restrict {
    /// Output tiling — `DataFunction(D, D)` mirroring an [`IterateExtent`] over D.
    base: OperatorBase,
    /// The boolean predicate over the domain to restrict.
    predicate: Arc<dyn TileOperator>,
}

impl Restrict {
    /// Create a `Restrict` from a predicate operator.
    ///
    /// Panics unless `predicate` has a one-level `DataFunction` tiling.
    pub fn new(predicate: Arc<dyn TileOperator>) -> Self {
        let domain_extent = match predicate.tiling() {
            Tiling::DataFunction { domain, codomain } if !codomain.holds_a_level() => {
                domain.clone()
            }
            other => panic!("Restrict expects a one-level DataFunction predicate, got {other:?}"),
        };
        let tiling = Tiling::data_function(
            domain_extent.clone(),
            Tiling::cells(domain_extent.as_values()),
        );
        Self {
            base: OperatorBase::new(tiling),
            predicate,
        }
    }
}

impl TileOperator for Restrict {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("predicate", &*self.predicate));
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        // The restricted domain is the predicate's keys that pass, so a region of them is a region of the result's.
        let predicate_producer = self.predicate.clone().subscribe(
            self.predicate.tiling().universal_guard(),
            consumer,
            cx,
        );
        forwarding_subscription(RestrictProducer {
            base: ProducerBase::new(
                RestrictProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            predicate: predicate_producer,
        })
    }

    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        Some(Vec::new())
    }
}

struct RestrictProducer {
    base: ProducerBase,
    predicate: Box<dyn TileProducer>,
}

impl TileProducer for RestrictProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("predicate", &*self.predicate);
    }

    /// A restricted domain is the predicate's keys that pass, so the predicate is pulled at the
    /// projection.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection(&self.name());
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let pred_result = self
            .predicate
            .get(projection.guard(self.predicate.tiling()));

        match pred_result {
            Tile::DataFunction {
                row_starts,
                domain,
                codomain,
                domain_predicate,
                deleted,
                ..
            } => {
                let pred_bools = codomain;
                let mask = pred_bools
                    .as_bools()
                    .unwrap_or_else(|| panic!("Restrict: expected boolean predicate values"));
                // Build identity: each surviving key maps to itself.
                let as_data = domain.as_ref().clone();
                let mut output = Tile::grouped(
                    row_starts,
                    *domain,
                    Box::new(as_data),
                    domain_predicate,
                    deleted,
                );
                output.reject_keys(mask);
                output
            }
            _ => panic!("Restrict: predicate must produce a DataFunction tile"),
        }
    }

    fn obsolete_guard(&self) -> TileGuard {
        crate::interpreter::tiling::through_shared_levels(
            self.predicate.obsolete_guard(),
            1,
            self.tiling(),
        )
    }

    fn forward_release(&self, guard: TileGuard) {
        self.release_impl(guard);
    }

    fn release_impl(&self, guard: TileGuard) {
        release_key_positions(guard, self.tiling(), 1, &*self.predicate);
    }
}

/// Pair each key of `outer` with the keys of the collection `inner` holds for it, at one
/// level: the shape [`Product`] produces beneath whatever standing levels both sides
/// carry. `second` says whether a pair's second component is the key or the value under it.
///
/// Both sides are pulled from their own branch and need not have reached the same rows, so
/// only the rows *both* have carry a group. A row the inner side has not delivered has no
/// domain yet. A row whose collection is still arriving is paired with the keys it holds so
/// far and left open, so a later tile adds to its group
/// ([`Tile::append_open_level_beneath`]). The pairs state what the inner side states of the
/// keys under each paired row.
fn pair_one_level(outer: &Tile, inner: &Tile, second: Paired) -> Tile {
    let (
        Tile::DataFunction {
            domain: outer_keys,
            codomain: outer_values,
            ..
        },
        Tile::DataFunction {
            domain: inner_rows,
            codomain: groups,
            ..
        },
    ) = (outer, inner)
    else {
        unreachable!(
            "Product's constructor requires both operands to tile as collections; \
             got {outer:?} and {inner:?}"
        )
    };
    let Tile::DataFunction {
        domain: group_keys,
        codomain: group_values,
        ..
    } = &**groups
    else {
        unreachable!(
            "Product's constructor requires an inner side holding a collection per \
             row; got {groups:?}"
        )
    };
    let mut row_of_inner: HashMap<Value, usize> = HashMap::with_capacity(inner_rows.len());
    for i in 0..inner_rows.len() {
        row_of_inner.insert(inner_rows.index_at(i), i);
    }
    let paired: Vec<usize> = (0..outer_keys.len())
        .filter(|r| row_of_inner.contains_key(&outer_keys.index_at(*r)))
        .collect();
    let runs: Vec<(usize, usize)> = paired
        .iter()
        .map(|r| {
            let i = row_of_inner[&outer_keys.index_at(*r)];
            groups.row_run(i)
        })
        .collect();
    let mut kept = vec![false; outer_keys.len()];
    for r in &paired {
        kept[*r] = true;
    }
    let mut emitted = outer.clone();
    emitted.retain_keys(&kept);
    // A row is complete once nothing more arrives beneath it, which takes both sides: the
    // enclosing row, and that row's collection on the inner side. The outer side's
    // statement alone calls a row complete whose inner collection has not arrived, and a
    // consumer releases what a statement calls complete, so that row's pairs are released
    // before they exist and never delivered. So the level is appended open: it calls
    // complete what both sides do and nothing more.
    let outer_complete = outer.complete_keys();
    if let Tile::DataFunction {
        domain_predicate, ..
    } = &mut emitted
    {
        *domain_predicate = outer_complete.intersect(&inner.complete_keys());
    }
    // A pair is complete where the inner side calls its key complete under the row, by the
    // group's statement or the row's (`Tile::completion_at`), and the outer row's value is whole.
    // A scalar value is whole once its row is there. A value holding a level is whole where the
    // outer side calls its row complete. A statement about a row this side has not paired would
    // release pairs before they exist, so it is cut to the paired rows.
    let mut rows = Predicate::from_column_value(
        &outer_keys.select_indices(paired.iter().copied(), paired.len()),
    );
    if outer_values.holds_a_level() {
        rows = rows.intersect(&outer_complete);
    }
    let paired_rows = Predicate::qualified(rows, Predicate::True);
    let stated = inner
        .completion_at(CurryLevel::new(1))
        .intersect(&paired_rows);
    let total: usize = runs.iter().map(|(a, b)| b - a).sum();
    emitted.append_open_level_beneath(CurryLevel::OUTERMOST, stated, |codomain| {
        let key_indices: Vec<usize> = runs.iter().flat_map(|(a, b)| *a..*b).collect();
        let keys = group_keys.select_indices(key_indices.iter().copied(), total);
        let outer_is_leaf_expanded =
            matches!(second, Paired::Value { depth } if depth > 1) && scalar_only(&codomain);
        let mut outer_values = match second {
            Paired::Value { depth } if outer_is_leaf_expanded => {
                repeat_beneath(&codomain, &runs, group_values, depth - 1)
            }
            _ => {
                let row_indices: Vec<usize> = runs
                    .iter()
                    .enumerate()
                    .flat_map(|(r, (a, b))| repeat_n(r, b - a))
                    .collect();
                codomain.select_rows(&row_indices)
            }
        };
        // A value's statements gain the paired key as a path component.
        if !outer_is_leaf_expanded {
            outer_values
                .map_level_predicates(&mut |depth, pred| pred.with_level_inserted(depth + 1, 1));
        }
        let pairs = match second {
            Paired::Key => Tile::tuple(vec![outer_values, keys.clone()]),
            Paired::Value { depth } => paired_beneath(
                outer_values,
                group_values.select_rows(&key_indices),
                &paired_rows,
                depth - 1,
                outer_is_leaf_expanded,
            ),
        };
        let mut starts = Vec::with_capacity(runs.len());
        let mut at = 0;
        for (a, b) in &runs {
            starts.push(at);
            at += b - a;
        }
        Tile::grouped(
            starts,
            keys,
            Box::new(pairs),
            Predicate::False,
            BitSet::new(),
        )
    })
}

fn scalar_only(tile: &Tile) -> bool {
    match tile {
        Tile::Scalar(_) => true,
        Tile::Record { fields, .. } => fields.values().all(scalar_only),
        _ => false,
    }
}

/// Repeat each row directly over the descendants of its run at the paired level.
/// Contiguous runs stay contiguous under the next level's offsets, including empty runs.
fn repeat_beneath(outer: &Tile, runs: &[(usize, usize)], mut values: &Tile, levels: usize) -> Tile {
    if outer.rows() == 0 {
        return outer.clone();
    }
    let mut runs = runs.to_vec();
    for _ in 0..levels {
        let Tile::DataFunction {
            row_starts,
            domain,
            codomain,
            ..
        } = values
        else {
            unreachable!("each paired level holds a collection");
        };
        let at = |row| match row == row_starts.len() {
            true => domain.len(),
            false => row_starts[row],
        };
        for (start, end) in &mut runs {
            (*start, *end) = (at(*start), at(*end));
        }
        values = codomain;
    }
    let len = runs.iter().map(|(start, end)| end - start).sum();
    let indices = runs
        .into_iter()
        .enumerate()
        .flat_map(|(row, (start, end))| repeat_n(row, end - start));
    outer.select_indices(indices, len)
}

/// Pair each value `levels` levels down in `values` with its outer value, keeping every level.
/// If `outer_is_leaf_expanded`, `outer` has one row per pair. Otherwise it has one row per
/// enclosing row of `values`.
///
/// For an outer value without a collection level, a pair is complete where `values` states it
/// complete under a paired row. `paired` restricts those statements to rows the Product has
/// paired. A value holding a collection level becomes complete with its enclosing row, so
/// completion beneath it comes from that row (`Tile::completion_at`).
fn paired_beneath(
    outer: Tile,
    values: Tile,
    paired: &Predicate,
    levels: usize,
    outer_is_leaf_expanded: bool,
) -> Tile {
    if levels == 0 {
        return Tile::tuple(vec![outer, values]);
    }
    let outer_holds_level = !outer_is_leaf_expanded && outer.holds_a_level();
    let outer = if outer_is_leaf_expanded {
        outer
    } else {
        let positions: Vec<usize> = values
            .row_runs()
            .enumerate()
            .flat_map(|(row, (a, b))| repeat_n(row, b - a))
            .collect();
        let mut outer = outer.select_rows(&positions);
        // The gather adds a key to the path of any nested predicate.
        outer.map_level_predicates(&mut |depth, pred| pred.with_level_inserted(depth + 1, 1));
        outer
    };
    let Tile::DataFunction {
        row_starts,
        domain,
        codomain,
        domain_predicate,
        deleted,
        ..
    } = values
    else {
        unreachable!("a strength over a nested collection reads a collection per key")
    };
    // The paths one level further down, beneath the paired rows.
    let paired = Predicate::qualified(paired.clone(), Predicate::True);
    let domain_predicate = match outer_holds_level {
        true => Predicate::False,
        false => domain_predicate.intersect(&paired),
    };
    Tile::grouped(
        row_starts,
        *domain,
        Box::new(paired_beneath(
            outer,
            *codomain,
            &paired,
            levels - 1,
            outer_is_leaf_expanded,
        )),
        domain_predicate,
        deleted,
    )
}

/// What a [`Product`] pair holds beside the outer row's value: the key of the row's inner
/// collection, or the values that collection holds `depth` levels down, `depth ≥ 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Paired {
    Key,
    Value { depth: usize },
}

/// How the inner collection is supplied to a product.
#[derive(Clone, Copy)]
pub enum InnerSide {
    RowAligned,
    CrossProduct,
}

/// Pairs each outer row with the keys or values of its inner collection.
/// Row-aligned inputs match at the outer row's path. A cross product pairs every outer
/// row with one shared collection, whose keys form the paired level under each row.
/// At value depth `n` the pair stands beneath all `n` levels of the inner collection.
/// A live row stays open while its collection can gain keys. A partial release under one
/// row keeps the shared collection available to the other rows.
pub struct Product {
    /// Output tiling: the outer's levels down to its rows, the inner domain beneath them,
    /// then the pairs.
    base: OperatorBase,
    /// The level the pairing adds ([`Product::per_row_at`]).
    paired: CurryLevel,
    /// The outer collection, one row per group.
    outer: Arc<dyn TileOperator>,
    /// The collection or collections supplying the second component.
    inner: Arc<dyn TileOperator>,
    /// What each pair holds beside the outer row's value.
    second: Paired,
    side: InnerSide,
}

impl Product {
    /// Pair every row of `outer` at `paired`'s enclosing level with the keys of the
    /// collection `inner` holds for it, at `paired`: the level the iteration being entered
    /// adds, which the caller states from where the pairing sits in the program.
    ///
    /// Not read off `outer`'s tiling: a row's value may be a collection of its own — a
    /// binding holding one per row, lifted into the loop beneath — so `outer` can carry
    /// levels below the row that the pairing does not go beneath.
    pub fn per_row_at(
        outer: Arc<dyn TileOperator>,
        inner: Arc<dyn TileOperator>,
        paired: CurryLevel,
    ) -> Self {
        Self::keys_at(outer, inner, paired, InnerSide::RowAligned)
    }

    /// Pair each row with the keys of its own or the shared collection.
    pub fn keys_at(
        outer: Arc<dyn TileOperator>,
        inner: Arc<dyn TileOperator>,
        paired: CurryLevel,
        side: InnerSide,
    ) -> Self {
        Self::build(outer, inner, paired, side, Paired::Key)
    }

    /// Pairs each row with the values `depth` levels down in its inner collection.
    /// The output preserves each of those levels and its keys.
    pub fn values_at(
        outer: Arc<dyn TileOperator>,
        inner: Arc<dyn TileOperator>,
        paired: CurryLevel,
        depth: usize,
        side: InnerSide,
    ) -> Self {
        assert!(
            depth >= 1,
            "a strength pairs the values at least one level down"
        );
        Self::build(outer, inner, paired, side, Paired::Value { depth })
    }

    fn build(
        outer: Arc<dyn TileOperator>,
        inner: Arc<dyn TileOperator>,
        paired: CurryLevel,
        side: InnerSide,
        second: Paired,
    ) -> Self {
        let outer_tiling = outer.tiling();
        assert!(
            outer_tiling.is_data_function() && paired.index() >= 1,
            "Product pairs the rows of a collection, got {outer_tiling:?} at {paired}"
        );
        let element = outer_tiling.values_at(paired).clone();
        let collection = match side {
            InnerSide::RowAligned => inner.tiling().values_at(paired),
            InnerSide::CrossProduct => inner.tiling(),
        };
        let Tiling::DataFunction { domain, codomain } = collection else {
            panic!("Product requires a collection at its inner pairing level, got {collection}");
        };
        let pair = match second {
            Paired::Key => Tiling::tuple(&[element, Tiling::cells(domain.clone())]),
            Paired::Value { depth } => paired_tiling_beneath(element, codomain, depth - 1),
        };
        let tiling = level_beneath(outer_tiling, paired.index() - 1, domain.clone(), pair);
        Self {
            base: OperatorBase::new(tiling),
            outer,
            inner,
            paired,
            side,
            second,
        }
    }
}

/// The tiling of [`paired_beneath`]: `values` with each value `levels` levels down paired with
/// `element`.
fn paired_tiling_beneath(element: Tiling, values: &Tiling, levels: usize) -> Tiling {
    if levels == 0 {
        return Tiling::tuple(&[element, values.clone()]);
    }
    let Tiling::DataFunction { domain, codomain } = values else {
        panic!("a strength over a nested collection reads a collection per key, got {values}")
    };
    Tiling::DataFunction {
        domain: domain.clone(),
        codomain: Box::new(paired_tiling_beneath(element, codomain, levels - 1)),
    }
}

/// `tiling` with a level over `domain` put beneath level `at`, holding `codomain` in place of
/// the values `at` held.
fn level_beneath(tiling: &Tiling, at: usize, domain: Extent, codomain: Tiling) -> Tiling {
    let Tiling::DataFunction {
        domain: outer,
        codomain: inner,
    } = tiling
    else {
        panic!("level_beneath reaches a collection's level {at}, got {tiling}")
    };
    let codomain = match at {
        0 => Tiling::DataFunction {
            domain,
            codomain: Box::new(codomain),
        },
        _ => level_beneath(inner, at - 1, domain, codomain),
    };
    Tiling::DataFunction {
        domain: outer.clone(),
        codomain: Box::new(codomain),
    }
}

impl TileOperator for Product {
    impl_operator_base!();

    /// A pair's second field holds the key it pairs, or the inner side's value under it, which
    /// equals what the inner side's values equal: the inner side is aligned with the pairs.
    fn field_correlation(&self, field: &str) -> Option<Vec<TilePathStep>> {
        if field != tuple_field(1).as_str() {
            return None;
        }
        match self.second {
            Paired::Key => Some(vec![TilePathStep::Codomain; self.paired.index()]),
            Paired::Value { depth: 1 } => {
                let mut path = match self.side {
                    InnerSide::RowAligned => Vec::new(),
                    InnerSide::CrossProduct => vec![TilePathStep::Codomain; self.paired.index()],
                };
                path.extend(self.inner.result_correlation()?);
                Some(path)
            }
            // A value deeper down is not the inner side's result at the paired level.
            Paired::Value { .. } => None,
        }
    }

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("outer", &*self.outer));
        visit(value("inner", &*self.inner));
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let shared = shared_consumer(consumer);
        let level = self
            .paired
            .enclosing()
            .unwrap_or_else(|| unreachable!("the paired level is beneath a row"));
        let empty_level = self.tiling().values_at(level).empty_at_no_rows();
        use crate::interpreter::notifications::{
            PairingSide, Partners, nothing_delivered, pairing, product_rows,
        };
        let delivered = nothing_delivered();
        let paired = CurryLevel::new(level.index() + 1);
        let (partners, inner_side) = match self.side {
            InnerSide::RowAligned => (Partners::Paths, PairingSide::Paths),
            InnerSide::CrossProduct => (Partners::ConstantKeys, PairingSide::ConstantKeys),
        };
        let outer = self.outer.clone().subscribe(
            self.outer.tiling().universal_guard(),
            product_rows(
                paired,
                delivered.clone(),
                forwarding_consumer_keeping_keys(&shared),
            ),
            cx,
        );
        let downstream = forwarding_consumer_keeping_keys(&shared);
        let inner_consumer = match self.second {
            Paired::Key if matches!(self.side, InnerSide::CrossProduct) => {
                // A delivery inside an inner value reaches the key holding it. The
                // key-pair output has no level for that value's own items.
                crate::interpreter::notifications::restating(
                    Box::new(|region| region.above(CurryLevel::new(1))),
                    pairing(inner_side, paired, delivered, downstream),
                )
            }
            Paired::Key => pairing(inner_side, paired, delivered, downstream),
            Paired::Value { depth } => crate::interpreter::notifications::product_values(
                partners,
                paired,
                depth,
                self.inner.tiling(),
                delivered,
                downstream,
            ),
        };
        let inner =
            self.inner
                .clone()
                .subscribe(self.inner.tiling().universal_guard(), inner_consumer, cx);
        Box::new(ProductProducer {
            base: ProducerBase::new(ProductProducer::alloc_id(), self.tiling(), self.clone(), cx),
            outer,
            inner,
            level,
            empty_level,
            second: self.second,
            side: self.side,
        })
    }
}

/// Producer for [`Product`].
struct ProductProducer {
    base: ProducerBase,
    outer: Box<dyn TileProducer>,
    inner: Box<dyn TileProducer>,
    /// The outer row level, one above the level the product adds.
    level: CurryLevel,
    /// The paired level, empty — what an enclosing row that neither side has reached
    /// contributes to the regrouped result.
    empty_level: Tile,
    /// What each pair holds beside the outer row's value.
    second: Paired,
    side: InnerSide,
}

impl ProductProducer {
    fn pair_row_aligned(&self, outer_tile: Tile, pulled: &Projection) -> Tile {
        let mut inner_tile = self.inner.get(pulled.guard(self.inner.tiling()));
        inner_tile.compact();
        // A side can close a path at any ancestor. Carry that statement down once per
        // level, keeping both sides separate until the matched groups have used them.
        let mut outer_parents = Vec::with_capacity(self.level.index());
        let mut inner_parents = Vec::with_capacity(self.level.index());
        let outer_complete = outer_tile.completions_through(self.level, |p| outer_parents.push(p));
        let inner_complete = inner_tile.completions_through(self.level, |p| inner_parents.push(p));
        let mut tile = if let Some(enclosing) = self.level.enclosing() {
            let outer_parent = &outer_parents[enclosing.index()];
            let inner_parent = &inner_parents[enclosing.index()];
            let inner_rows = inner_tile.rows_by_path(enclosing);
            let outer_groups = outer_tile.values_at(self.level);
            let inner_groups = inner_tile.values_at(self.level);
            outer_tile.regroup_paths(self.level, self.empty_level.clone(), &mut |row, path| {
                let Some(&at) = inner_rows.get(path) else {
                    return self.empty_level.clone();
                };
                let outer = outer_groups.group_under(row, path, outer_parent.contains_path(path));
                let inner = inner_groups.group_under(at, path, inner_parent.contains_path(path));
                pair_one_level(&outer, &inner, self.second)
            })
        } else {
            pair_one_level(&outer_tile, &inner_tile, self.second)
        };
        // A standing row is complete only where both sides are complete.
        for (depth, (outer, inner)) in outer_parents.into_iter().zip(inner_parents).enumerate() {
            let Tile::DataFunction {
                domain_predicate, ..
            } = tile.values_at_mut(CurryLevel::new(depth))
            else {
                unreachable!("the levels above the pair are collections")
            };
            *domain_predicate = outer.intersect(&inner);
        }
        // `regroup_beneath` states the paired level's completeness only under the enclosing rows
        // the outer side holds. A row both sides state complete and neither holds is complete
        // and empty.
        let rows_complete = outer_complete.intersect(&inner_complete);
        if let Tile::DataFunction {
            domain_predicate, ..
        } = tile.values_at_mut(self.level)
        {
            *domain_predicate = domain_predicate.union(&rows_complete);
        }
        tile
    }

    fn pair_cross_product(&self, mut outer: Tile, projection: &Projection) -> Tile {
        let paired = CurryLevel::new(self.level.index() + 1);
        outer.unfollow_values_at(paired);
        // An empty driver may guard a partial expression on the inner side.
        if outer.values_at(self.level).is_empty() {
            *outer.values_at_mut(paired) = self.tiling().values_at(paired).empty_at_no_rows();
            return outer;
        }
        let guard = match self.second {
            Paired::Key => Projection::admitting(cross_product_keys(projection, paired, false))
                .guard(self.inner.tiling()),
            Paired::Value { .. } => self.inner.tiling().universal_guard(),
        };
        let mut inner = self.inner.get(guard);
        inner.compact();
        let held = outer.paths_predicate(self.level);
        let Tile::DataFunction { domain, .. } = outer.values_at(self.level) else {
            unreachable!("Product pairs the keys of a collection");
        };
        let count = domain.len();
        let whole_rows = outer.whole_held_paths(self.level, &held);
        if inner.is_terminal() {
            let Tile::DataFunction {
                domain_predicate, ..
            } = outer.values_at_mut(self.level)
            else {
                unreachable!("Product pairs the keys of a collection");
            };
            *domain_predicate = domain_predicate.union(&whole_rows);
        } else {
            // Only ancestors of paired rows depend on the growing collection. A closed
            // empty sibling stays closed when another sibling gains a row.
            let parents: Vec<_> = outer
                .row_paths_at(self.level.index())
                .into_iter()
                .zip(outer.values_at(self.level).row_runs())
                .filter_map(|(path, (start, end))| (start < end).then_some(path))
                .collect();
            let mut statements = Vec::with_capacity(paired.index());
            let last = outer.completions_through(self.level, |p| statements.push(p));
            statements.push(last);
            for (depth, statement) in statements.into_iter().enumerate() {
                let live = if depth == self.level.index() {
                    held.clone()
                } else {
                    Predicate::union_all(
                        parents
                            .iter()
                            .map(|path| Predicate::exactly(&path[..=depth]))
                            .collect(),
                    )
                };
                let Tile::DataFunction {
                    domain_predicate,
                    keys_follow_beneath,
                    ..
                } = outer.values_at_mut(CurryLevel::new(depth))
                else {
                    unreachable!("every level above the pairs is a collection");
                };
                *domain_predicate = statement.minus(&live);
                *keys_follow_beneath = KeysFollow::DoesNot;
            }
        }
        let stated = Predicate::qualified(whole_rows.clone(), inner.level_statement());
        let paths = Predicate::qualified(whole_rows, Predicate::True);
        match self.second {
            Paired::Key => {
                // Only the keys repeat. Keep the row count while dropping the payload
                // before repeating the groups, including any collections it carries.
                let Tile::DataFunction {
                    domain, codomain, ..
                } = &mut inner
                else {
                    unreachable!("a cross product repeats a collection under each outer row")
                };
                **codomain = Tile::Scalar(ColumnValue::Units(domain.len()));
            }
            Paired::Value { .. } => {
                inner.state_derived();
                inner.qualify_under_rows(&std::cell::LazyCell::new(|| held));
            }
        }
        let Tile::DataFunction {
            row_starts,
            domain,
            codomain,
            deleted,
            ..
        } = repeat_tile(inner, count)
        else {
            unreachable!("a cross product repeats a collection under each outer row")
        };
        let outer_values = outer.values_at(paired);
        let outer_is_leaf_expanded = matches!(self.second, Paired::Value { depth } if depth > 1)
            && scalar_only(outer_values);
        let mut left = match self.second {
            Paired::Value { depth } if outer_is_leaf_expanded => {
                let starts = row_starts.iter().copied();
                let ends = starts.clone().skip(1).chain(std::iter::once(domain.len()));
                let runs: Vec<_> = starts.zip(ends).collect();
                repeat_beneath(outer_values, &runs, &codomain, depth - 1)
            }
            _ => {
                let width = domain.len() / count;
                let positions: Vec<_> = (0..count).flat_map(|row| repeat_n(row, width)).collect();
                outer_values.select_rows(&positions)
            }
        };
        if !outer_is_leaf_expanded {
            left.map_level_predicates(&mut |depth, pred| {
                pred.with_level_inserted(depth + paired.index(), paired.index())
            });
        }
        let pairs = match self.second {
            Paired::Key => Tile::tuple(vec![left, (*domain).clone()]),
            Paired::Value { depth } => {
                paired_beneath(left, *codomain, &paths, depth - 1, outer_is_leaf_expanded)
            }
        };
        *outer.values_at_mut(paired) =
            Tile::grouped(row_starts, *domain, Box::new(pairs), stated, deleted);
        outer
    }
}

impl TileProducer for ProductProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("outer", &*self.outer);
        visit("inner", &*self.inner);
    }

    fn restates(&self) -> Restates {
        Restates::Every
    }

    /// Row-aligned inputs are pulled at the rows a projection passes through.
    /// A shared key input can be cut to the admitted inner keys.
    fn input_level(&self, role: &str, level: CurryLevel) -> Option<CurryLevel> {
        if role == "inner" && matches!(self.side, InnerSide::CrossProduct) {
            return matches!(self.second, Paired::Key).then_some(CurryLevel::OUTERMOST);
        }
        Some(CurryLevel::new(level.index().min(self.level.index())))
    }

    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        // The outer side has no paired level. A projection beneath it cuts the paired tile.
        let pulled = projection.above(CurryLevel::new(self.level.index() + 1));
        let mut outer_tile = self.outer.get(pulled.guard(self.outer.tiling()));
        outer_tile.compact();
        let mut tile = match self.side {
            InnerSide::RowAligned => self.pair_row_aligned(outer_tile, &pulled),
            InnerSide::CrossProduct => self.pair_cross_product(outer_tile, &projection),
        };
        tile.remove_guarded(self.obsolete_guard().clone());
        // The completeness intersected above is each side's, which a side states over the region
        // it was pulled at and the pairing restates over the product's keys, so it is cut to the
        // projection whether or not the sides were pulled at more.
        tile.restrict_to(&projection, self.tiling());
        tile
    }

    /// A partial release beneath a row can reclaim its own inner keys. Every remaining
    /// row can still read every key of a shared collection.
    fn release_impl(&self, guard: TileGuard) {
        use crate::interpreter::tiling::through_shared_levels;
        let shared = self.level.index() + 1;
        let guard = if matches!(
            (self.side, self.second),
            (InnerSide::CrossProduct, Paired::Key)
        ) {
            self.obsolete_guard()
        } else {
            guard
        };
        let outer = through_shared_levels(guard.clone(), shared, self.outer.tiling());
        match self.side {
            InnerSide::RowAligned => {
                let beneath = match self.second {
                    Paired::Key => 1,
                    Paired::Value { depth } => depth,
                };
                self.inner.release(through_shared_levels(
                    guard,
                    shared + beneath,
                    self.inner.tiling(),
                ));
            }
            InnerSide::CrossProduct if outer.is_universal() => {
                self.inner.release(self.inner.tiling().universal_guard());
            }
            InnerSide::CrossProduct if matches!(self.second, Paired::Key) => {
                let level = CurryLevel::new(shared);
                let keys = cross_product_keys(&guard.projection_for(self), level, true);
                if !keys.is_false() {
                    self.inner
                        .release(Projection::admitting(keys).guard(self.inner.tiling()));
                }
            }
            InnerSide::CrossProduct => {}
        }
        self.outer.release(outer);
    }
}

/// A pull needs inner keys under any admitted row. A release frees them only under every row.
fn cross_product_keys(region: &Projection, paired: CurryLevel, release: bool) -> Predicate {
    match region {
        Projection::Or(arms) => arms
            .iter()
            .map(|arm| cross_product_keys(arm, paired, release))
            .collect(),
        Projection::Keys { level, keys } if *level == paired => {
            if release {
                keys.unqualified_arms()
            } else {
                fn inner_keys(keys: &Predicate) -> Predicate {
                    match keys {
                        Predicate::Or(arms) => arms.iter().map(inner_keys).collect(),
                        _ => keys.split_qualification().1.clone(),
                    }
                }
                inner_keys(keys)
            }
        }
        Projection::Nothing => Predicate::False,
        _ if release => Predicate::False,
        _ => Predicate::True,
    }
}

#[cfg(test)]
mod nested_projection_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{
        ProjectionSpyOp, assert_conforms_beneath, ints_by_position, paths_guard, two_levels_of_ints,
    };
    use crate::interpreter::{BaseType, Extent, FunctionGuard, Predicate, Value};

    /// Two rows of the keys `0..3`, each valued by a `UInt`, for a `Converse` to group by value
    /// beneath the rows.
    fn rows_of_uint_values() -> (Tile, Tiling) {
        let uints = || Tiling::cells(Extent::UInt);
        let tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::data_function(Extent::uint_range(3), uints()),
        );
        let tile = Tile::data_function(
            Tile::from_indices(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 3],
                Tile::from_indices(vec![0, 1, 2, 0, 1, 2]),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![0, 1, 1, 1, 1, 0]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        (tile, tiling)
    }

    /// A converse beneath a standing level pulled at a path of its groups pulls its input at the
    /// standing row the path runs through, and answers the whole answer cut to the path.
    #[test]
    fn a_converse_beneath_a_level_pulls_a_path_of_its_groups_at_its_row() {
        use crate::interpreter::tile_operators::test_helpers::assert_conforms;
        // Row 0's group of the value 1.
        let at_one = paths_guard(Predicate::qualified(
            Predicate::point(Value::index(0)),
            Predicate::point(Value::UInt(1)),
        ));
        let make = || {
            let (tile, tiling) = rows_of_uint_values();
            let (spy, pulled, _) = ProjectionSpyOp::new(tile, tiling);
            let converse = Arc::new(Converse::new_at(Arc::new(spy), CurryLevel::new(1)));
            let guard = converse.tiling().universal_guard();
            (
                converse
                    .clone()
                    .subscribe(guard, Box::new(|| {}), &mut SubscribeContext::new()),
                pulled,
            )
        };
        let (producer, pulled) = make();
        producer.get(at_one.clone());
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [TileGuard::Function(FunctionGuard::Domain(
                Predicate::point(Value::index(0))
            ))]
        );
        assert_eq!(
            producer.input_level("input", CurryLevel::new(1)),
            Some(CurryLevel::OUTERMOST),
            "it declares the level it pulls its input at"
        );
        assert_conforms(|| make().0, at_one);
    }

    /// The outer side of a product has no paired level, so a projection of the pairs pulls both
    /// sides at the rows its paths run through and cuts the pairs.
    #[test]
    fn a_product_pulls_a_projection_of_its_pairs_at_their_rows() {
        let outer_tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (outer, outer_pulled, _) =
            ProjectionSpyOp::new(ints_by_position(&[5, 6], true), outer_tiling);
        let (tile, tiling) = two_levels_of_ints();
        let product = Arc::new(Product::per_row_at(
            Arc::new(outer),
            Arc::new(ProjectionSpyOp::new(tile, tiling).0),
            CurryLevel::new(1),
        ));
        let guard = product.tiling().universal_guard();
        let producer =
            product
                .clone()
                .subscribe(guard, Box::new(|| {}), &mut SubscribeContext::new());
        producer.get(paths_guard(Predicate::qualified(
            Predicate::point(Value::index(0)),
            Predicate::point(Value::index(1)),
        )));
        assert_eq!(
            *outer_pulled.read().unwrap_or_else(PoisonError::into_inner),
            [TileGuard::Function(FunctionGuard::Domain(
                Predicate::point(Value::index(0))
            ))]
        );
        for side in ["outer", "inner"] {
            assert_eq!(
                producer.input_level(side, CurryLevel::new(1)),
                Some(CurryLevel::OUTERMOST),
                "it declares the level it pulls its {side} side at"
            );
        }
    }

    #[test]
    fn a_product_answers_a_projection_of_its_pairs() {
        assert_conforms_beneath(|| {
            let outer_tiling = Tiling::data_function(
                Extent::uint_range(2),
                Tiling::cells(Extent::Base(BaseType::Int)),
            );
            let outer = ProjectionSpyOp::new(ints_by_position(&[5, 6], true), outer_tiling).0;
            let (tile, tiling) = two_levels_of_ints();
            Arc::new(Product::per_row_at(
                Arc::new(outer),
                Arc::new(ProjectionSpyOp::new(tile, tiling).0),
                CurryLevel::new(1),
            ))
        });
    }
}

#[cfg(test)]
mod correlation_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{
        ProjectionSpyOp, ints_by_position, two_levels_of_ints,
    };
    use crate::interpreter::tile_operators::{
        Constant, FanOut, IterateExtent, MapResult, MapResultToConst, MapResultToConstMode, Memo,
    };
    use crate::interpreter::{BaseType, Extent, FunctionDef, Value};

    /// Two rows of `Int`, the outer side of a product.
    fn rows() -> Arc<dyn TileOperator> {
        let tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        Arc::new(ProjectionSpyOp::new(ints_by_position(&[5, 6], true), tiling).0)
    }

    /// Two levels of `Int`, a collection per row, the inner side of a product of keys.
    fn groups() -> Arc<dyn TileOperator> {
        let (tile, tiling) = two_levels_of_ints();
        Arc::new(ProjectionSpyOp::new(tile, tiling).0)
    }

    /// Each row's collection of positions `0..2`, whose values are its own keys: a constant
    /// collection placed beneath the rows.
    fn positions_beneath_rows() -> Arc<dyn TileOperator> {
        Arc::new(MapResultToConst::new_at(
            rows(),
            Arc::new(IterateExtent::new(Extent::uint_range(2))),
            MapResultToConstMode::Replace,
            CurryLevel::new(1),
        ))
    }

    /// A pair of keys holds the key it pairs in its second field, the key at the pairing's
    /// level, and the outer row's value, which equals no key, in its first.
    #[test]
    fn a_pair_of_keys_states_its_second_field_as_the_paired_key() {
        let product = Product::per_row_at(rows(), groups(), CurryLevel::new(1));
        assert_eq!(
            product.field_correlation("_1"),
            Some(vec![TilePathStep::Codomain])
        );
        assert_eq!(product.field_correlation("_0"), None);
    }

    /// A constant whose values are its own keys, placed as the collection at a level, states
    /// its values as the keys of that level.
    #[test]
    fn a_constant_of_positions_beneath_rows_states_its_values_as_their_keys() {
        assert_eq!(
            positions_beneath_rows().result_correlation(),
            Some(vec![TilePathStep::Codomain])
        );
    }

    /// A pair of values holds the inner side's value in its second field, which equals what the
    /// inner side's values equal.
    #[test]
    fn a_pair_of_values_states_its_second_field_as_the_inner_values() {
        let product = Product::values_at(
            rows(),
            positions_beneath_rows(),
            CurryLevel::new(1),
            1,
            InnerSide::RowAligned,
        );
        assert_eq!(
            product.field_correlation("_1"),
            Some(vec![TilePathStep::Codomain])
        );
    }

    /// A memo and a fan-out slot answer what their input answers, field by field.
    #[test]
    fn a_memo_and_a_slot_pass_a_field_correlation_through() {
        let product: Arc<dyn TileOperator> =
            Arc::new(Product::per_row_at(rows(), groups(), CurryLevel::new(1)));
        let memo: Arc<dyn TileOperator> = Arc::new(Memo::new(product));
        assert_eq!(
            memo.field_correlation("_1"),
            Some(vec![TilePathStep::Codomain])
        );
        let slot = FanOut::new(memo).slot();
        assert_eq!(
            slot.field_correlation("_1"),
            Some(vec![TilePathStep::Codomain])
        );
    }

    /// A function selecting a field of the input's record values answers what that field
    /// equals: `.1` of a product of keys is the paired key, which a lookup at a row's own key
    /// reads (`MapResult`, `looked_up_at_keys`).
    #[test]
    fn a_selected_field_states_what_the_field_equals() {
        let product: Arc<dyn TileOperator> =
            Arc::new(Product::per_row_at(rows(), groups(), CurryLevel::new(1)));
        let record = Extent::Record(
            [
                ("_0".into(), Extent::Base(BaseType::Int)),
                ("_1".into(), Extent::uint_range(3)),
            ]
            .into_iter()
            .collect(),
        );
        let select = Constant::new(
            Value::ComputableFunction(FunctionDef::RecordField("_1".into())),
            Extent::Function {
                domain: Box::new(record),
                codomain: Box::new(Extent::uint_range(3)),
            },
        );
        let second = MapResult::new_at(product, Arc::new(select), CurryLevel::new(2));
        assert_eq!(
            second.result_correlation(),
            Some(vec![TilePathStep::Codomain])
        );
    }
}

#[cfg(test)]
mod drop_unit_level_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::TestTileProducer;
    use crate::interpreter::{BaseType, ColumnValue, Extent, FunctionGuard, Predicate, Value};

    fn uint() -> Extent {
        Extent::UInt
    }

    /// A collection of `UInt` keys holding `UInt`s.
    fn collection() -> Tiling {
        Tiling::data_function(uint(), Tiling::cells(uint()))
    }

    /// A level keyed by `()` holding `units` entries, each the keys `0..3`, with `statement` the
    /// level's own and `deleted` its deleted entries.
    fn unit_level(units: usize, statement: Predicate, deleted: BitSet) -> Tile {
        Tile::data_function(
            Tile::Scalar(ColumnValue::Units(units)),
            Box::new(Tile::grouped(
                vec![0; units],
                Tile::Scalar(ColumnValue::UInts([0, 1, 2].repeat(units))),
                Box::new(Tile::Scalar(ColumnValue::UInts([10, 11, 12].repeat(units)))),
                Predicate::False,
                BitSet::new(),
            )),
            statement,
            deleted,
        )
    }

    fn rows_and_statement(tile: &Tile) -> (usize, &Predicate) {
        let Tile::DataFunction {
            domain,
            domain_predicate,
            ..
        } = tile
        else {
            panic!("a collection, got {tile:?}")
        };
        (domain.len(), domain_predicate)
    }

    /// A `()` level with no entry holds no rows: all of them where it states that `()` has none,
    /// and none known yet where it does not.
    #[test]
    fn a_unit_level_with_no_entry_holds_no_rows() {
        let complete = without_unit_level(unit_level(0, Predicate::True, BitSet::new()));
        let (rows, statement) = rows_and_statement(&complete);
        assert_eq!(rows, 0, "{complete:?}");
        assert!(statement.is_true(), "{complete:?}");
        let undecided = without_unit_level(unit_level(0, Predicate::False, BitSet::new()));
        let (rows, statement) = rows_and_statement(&undecided);
        assert_eq!(rows, 0, "{undecided:?}");
        assert!(statement.is_false(), "{undecided:?}");
    }

    /// A deleted `()` key deletes every key beneath it.
    #[test]
    fn a_deleted_unit_key_deletes_its_group() {
        let out = without_unit_level(unit_level(1, Predicate::True, BitSet::from_iter([0])));
        let Tile::DataFunction { deleted, .. } = &out else {
            panic!("a collection, got {out:?}")
        };
        assert_eq!(*deleted, BitSet::from_iter(0..3), "{out:?}");
        let kept = without_unit_level(unit_level(1, Predicate::True, BitSet::new()));
        let Tile::DataFunction { deleted, .. } = &kept else {
            panic!("a collection, got {kept:?}")
        };
        assert!(deleted.is_empty(), "{kept:?}");
    }

    /// A `DropUnitLevel` taking out the `()` level beneath a standing level of rows: its input is
    /// `UInt ⤇ () ⤇ UInt ⤇ UInt`, and its output `UInt ⤇ UInt ⤇ UInt`.
    fn beneath_a_row() -> DropUnitLevelProducer {
        let input_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(Extent::Base(BaseType::Unit), collection()),
        );
        let output_tiling = Tiling::data_function(uint(), collection());
        let level = CurryLevel::new(1);
        DropUnitLevelProducer {
            base: ProducerBase::unowned(DropUnitLevelProducer::alloc_id(), &output_tiling),
            input: Box::new(TestTileProducer::new(
                input_tiling.empty_at_no_rows(),
                input_tiling,
            )),
            level,
            empty_level: output_tiling.values_at(level).empty_at_no_rows(),
        }
    }

    fn under_a_row(guard: TileGuard) -> TileGuard {
        TileGuard::Function(FunctionGuard::Codomain(Box::new(guard)))
    }

    /// Keys released beneath a standing row reach the input as the same keys under that row's
    /// `()` key, and the input's obsolete guard restates back to exactly the release.
    #[test]
    fn a_release_beneath_a_standing_level_reaches_the_input_under_the_unit_key() {
        let producer = beneath_a_row();
        let released = under_a_row(TileGuard::Function(FunctionGuard::Domain(
            Predicate::exactly(&[Value::UInt(1), Value::UInt(2)]),
        )));
        producer.release(released.clone());
        let upstream = producer.input.obsolete_guard();
        let at = |row: u64, key: u64| {
            upstream.covers_path(&[Value::UInt(row), Value::Unit, Value::UInt(key)])
        };
        assert!(at(1, 2), "{upstream:?}");
        assert!(!at(1, 1) && !at(2, 2), "{upstream:?}");
        let reported = producer.obsolete_guard();
        assert!(
            reported.subsumes(&released) && released.subsumes(&reported),
            "{reported:?} vs {released:?}"
        );
    }

    /// A `()` key its input released beneath a standing row covers every key beneath it, under
    /// that row alone.
    #[test]
    fn a_released_unit_key_beneath_a_standing_level_obsoletes_its_group() {
        let producer = beneath_a_row();
        producer
            .input
            .release(under_a_row(TileGuard::Function(FunctionGuard::Domain(
                Predicate::exactly(&[Value::UInt(1), Value::Unit]),
            ))));
        let obsolete = producer.obsolete_guard();
        let at = |row: u64, key: u64| obsolete.covers_path(&[Value::UInt(row), Value::UInt(key)]);
        assert!(at(1, 0) && at(1, 7), "{obsolete:?}");
        assert!(!at(2, 0), "{obsolete:?}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::TestTileProducer;
    use crate::interpreter::{BaseType, ColumnValue, Extent, domain_prefix};

    /// Keys standing over values that are no longer a collection follow nothing: `MapDomain`
    /// states that the keys of the level whose groups it replaces with their keys do not follow,
    /// and keeps what the level stated through the flag.
    #[test]
    fn map_domain_keeps_what_a_following_level_stated_and_clears_the_flag() {
        let uint = || Extent::UInt;
        let input_tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(uint())));
        let mut groups = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::Scalar(ColumnValue::UInts(vec![3, 4])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![30, 40]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let Tile::DataFunction {
            keys_follow_beneath,
            ..
        } = &mut groups
        else {
            unreachable!("a collection")
        };
        *keys_follow_beneath = KeysFollow::Follows;
        let output_tiling = Tiling::data_function(uint(), Tiling::cells(uint()));
        let map_domain = MapDomainProducer {
            base: ProducerBase::unowned(MapDomainProducer::alloc_id(), &output_tiling),
            input: Box::new(TestTileProducer::new(groups, input_tiling)),
            level: CurryLevel::OUTERMOST,
        };
        let out = crate::interpreter::dispatcher::in_a_run(|| {
            map_domain.get(output_tiling.universal_guard())
        });
        let Tile::DataFunction {
            domain_predicate,
            keys_follow_beneath,
            ..
        } = &out
        else {
            panic!("a collection of keys, got {out:?}")
        };
        assert_ne!(*keys_follow_beneath, KeysFollow::Follows, "{out:?}");
        assert!(domain_predicate.is_true(), "{out:?}");
    }

    /// A release of the paired level beneath a standing level arrives as a path prefix
    /// (`domain_prefix`): the standing rows before the running one whole, and under the
    /// running one a staircase over the pair's fields. Each arm splits on its own, and a
    /// pair arm qualified by its standing row releases under that row only: outer keys whose
    /// inner collection it covers whole, and the inner keys it names of the outer key it
    /// does not.
    #[test]
    fn uncurry_splits_a_pair_prefix_beneath_a_standing_level() {
        let uint = || Extent::UInt;
        let input_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(uint()))),
        );
        let pair_extent = Extent::Record(
            [(tuple_field(0), uint()), (tuple_field(1), uint())]
                .into_iter()
                .collect(),
        );
        let output_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(pair_extent, Tiling::cells(uint())),
        );
        let uncurry = UncurryProducer {
            base: ProducerBase::unowned(UncurryProducer::alloc_id(), &output_tiling),
            input: Box::new(TestTileProducer::new(
                input_tiling.empty_at_no_rows(),
                input_tiling,
            )),
            level: CurryLevel::new(1),
            empty_pair: output_tiling.empty_at_no_rows(),
        };
        let pair = Value::Record(HashMap::from([
            (tuple_field(0), Value::UInt(2)),
            (tuple_field(1), Value::UInt(0)),
        ]));
        let released = domain_prefix(vec![Value::UInt(1), pair]);
        let domain = |p: Predicate| TileGuard::Function(FunctionGuard::Domain(p));
        let codomain = |g: TileGuard| TileGuard::Function(FunctionGuard::Codomain(Box::new(g)));
        // Rows before 1 whole; under row 1, outer keys before 2 whole, and under outer key 2
        // the inner keys through 0.
        let expected = TileGuard::flatten_or(vec![
            domain(Predicate::below(Value::UInt(1))),
            codomain(domain(Predicate::qualified(
                Predicate::point(Value::UInt(1)),
                Predicate::below(Value::UInt(2)),
            ))),
            codomain(codomain(domain(Predicate::qualified(
                Predicate::qualified(
                    Predicate::point(Value::UInt(1)),
                    Predicate::point(Value::UInt(2)),
                ),
                Predicate::at_or_below(Value::UInt(0)),
            )))),
        ]);
        uncurry.release(released.clone());
        assert_eq!(uncurry.input.obsolete_guard(), expected);
        let reported = uncurry.obsolete_guard();
        assert!(
            reported.subsumes(&released) && released.subsumes(&reported),
            "{reported:?} vs {released:?}"
        );
    }

    fn uints(values: &[u64]) -> Tile {
        Tile::Scalar(ColumnValue::UInts(values.to_vec()))
    }

    /// One level of `keys` grouped by `starts`, over `codomain`.
    fn level(starts: &[usize], keys: &[u64], codomain: Tile) -> Tile {
        Tile::grouped(
            starts.to_vec(),
            uints(keys),
            Box::new(codomain),
            Predicate::False,
            BitSet::new(),
        )
    }

    /// A collection keyed `1` and `2` over `codomain`.
    fn outer(codomain: Tile) -> Tile {
        Tile::data_function(
            uints(&[1, 2]),
            Box::new(codomain),
            Predicate::True,
            BitSet::new(),
        )
    }

    /// `levels` collections of `UInt` keys over `UInt` values.
    fn uint_tiling(levels: usize) -> Tiling {
        (0..levels).fold(Tiling::cells(Extent::UInt), |codomain, _| {
            Tiling::data_function(Extent::UInt, codomain)
        })
    }

    /// The predicate both cases filter by: two levels over the keys `1 ↦ [10, 20]` and
    /// `2 ↦ [10, 30]`, keeping `(1, 10)` and `(2, 30)`.
    fn per_row_predicate() -> TestTileProducer {
        let mask: Vec<bool> = [true, false, false, true].into_iter().collect();
        TestTileProducer::new(
            outer(level(
                &[0, 2],
                &[10, 20, 10, 30],
                Tile::Scalar(ColumnValue::Bools(mask)),
            )),
            Tiling::data_function(
                Extent::UInt,
                Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(BaseType::Bool))),
            ),
        )
    }

    fn filter(input: Tile, levels: usize) -> Tile {
        filter_by(per_row_predicate(), input, levels)
    }

    fn filter_by(predicate: TestTileProducer, input: Tile, levels: usize) -> Tile {
        let tiling = uint_tiling(levels);
        let mut filter = FilterProducer {
            base: ProducerBase::unowned(FilterProducer::alloc_id(), &tiling),
            input: Box::new(TestTileProducer::new(input, tiling.clone())),
            predicate: FilterPredicate::Stream(Box::new(predicate)),
            level: CurryLevel::new(1),
        };
        filter.read_in_pipeline(filter.tiling().universal_guard())
    }

    #[test]
    fn selecting_customer_from_a_copied_key_releases_only_the_finished_order() {
        let uint = Extent::UInt;
        let key_extent =
            Extent::Record([("customer".into(), uint.clone()), ("order".into(), uint)].into());
        let keys = Tile::record(
            [
                ("customer".into(), Tile::from_uints(vec![9, 9])),
                ("order".into(), Tile::from_uints(vec![4, 5])),
            ]
            .into(),
        );
        let layout = Tiling::data_function(key_extent, Tiling::cells(Extent::Base(BaseType::Bool)));
        let table = Tile::data_function(
            keys.clone(),
            Box::new(Tile::Scalar(ColumnValue::Bools(vec![true, true]))),
            Predicate::True,
            BitSet::new(),
        );
        let source = Arc::new(Constant::collection(table, layout));
        let map = Arc::new(MapDomain::new(source));
        let select = Arc::new(SelectField::new(map, "customer"));
        let all = select.tiling().universal_guard();
        let mut reader =
            select.subscribe(all.clone(), Box::new(|| {}), &mut SubscribeContext::new());
        let before = reader.read_in_pipeline(all.clone());
        assert_eq!(before.deepest_values(), &Tile::from_uints(vec![9, 9]));
        let first = TileGuard::Function(FunctionGuard::Domain(Predicate::point(keys.index_at(0))));
        reader.release(first.clone());
        let mut after = reader.read_in_pipeline(all);
        after.compact();
        assert_eq!(
            after.paths_at(CurryLevel::OUTERMOST),
            [vec![keys.index_at(1)]]
        );
        assert_eq!(after.deepest_values(), &Tile::from_uints(vec![9]));
        reader.visit_input_producers(&mut |_, map| {
            map.visit_input_producers(&mut |_, source| {
                assert_eq!(source.obsolete_guard(), first);
            })
        });
    }

    #[test]
    fn copied_keys_forward_whole_positions_and_reject_partial_releases_atomically() {
        let uint = Extent::UInt;
        let extent =
            Extent::Record([("customer".into(), uint.clone()), ("order".into(), uint)].into());
        let keys = Tile::record(
            [
                ("customer".into(), Tile::from_uints(vec![7, 9])),
                ("order".into(), Tile::from_uints(vec![3, 4])),
            ]
            .into(),
        );
        let source = Arc::new(Constant::collection(
            Tile::data_function(
                keys.clone(),
                Box::new(Tile::Scalar(ColumnValue::Bools(vec![true, true]))),
                Predicate::True,
                BitSet::new(),
            ),
            Tiling::data_function(extent, Tiling::cells(Extent::Base(BaseType::Bool))),
        ));
        let operators: [Arc<dyn TileOperator>; 2] = [
            Arc::new(Restrict::new(source.clone())),
            Arc::new(MapDomain::new(source)),
        ];
        let first = TileGuard::Function(FunctionGuard::Domain(Predicate::point(keys.index_at(0))));
        let second_order =
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
                [
                    ("customer".into(), TileGuard::Scalar(Predicate::False)),
                    (
                        "order".into(),
                        TileGuard::Scalar(Predicate::qualified(
                            Predicate::point(keys.index_at(1)),
                            Predicate::True,
                        )),
                    ),
                ]
                .into(),
            ))));
        for op in operators {
            let all = op.tiling().universal_guard();
            let mut reader =
                op.subscribe(all.clone(), Box::new(|| {}), &mut SubscribeContext::new());
            for invalid in [second_order.clone(), first.union(&second_order)] {
                let error = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    reader.release(invalid)
                }))
                .expect_err("field-only release must fail");
                assert!(
                    error
                        .downcast_ref::<String>()
                        .unwrap()
                        .contains("copied keys require whole-position releases")
                );
                assert!(reader.obsolete_guard().is_empty());
                assert!(reader.base().local_release.get().is_none());
            }
            reader.release(first.clone());
            assert_eq!(reader.obsolete_guard(), first);
            assert!(reader.base().local_release.get().is_none());
            let mut answer = reader.read_in_pipeline(all);
            answer.compact();
            let Tile::DataFunction {
                domain, codomain, ..
            } = answer
            else {
                unreachable!()
            };
            assert_eq!(*domain, keys.select_rows(&[1]));
            assert_eq!(domain, codomain);
        }
    }

    /// `Restrict` marks each key its predicate rejects deleted and states it complete.
    #[test]
    fn restrict_states_the_keys_it_rejects_complete() {
        let int = || Extent::Base(BaseType::Int);
        let predicate = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2])),
            Box::new(Tile::Scalar(ColumnValue::Bools(vec![true, false]))),
            Predicate::False,
            BitSet::new(),
        );
        let tiling = Tiling::data_function(int(), Tiling::cells(int()));
        let restrict = RestrictProducer {
            base: ProducerBase::unowned(RestrictProducer::alloc_id(), &tiling),
            predicate: Box::new(TestTileProducer::new(
                predicate,
                Tiling::data_function(int(), Tiling::cells(Extent::Base(BaseType::Bool))),
            )),
        };
        let answer =
            crate::interpreter::dispatcher::in_a_run(|| restrict.get(tiling.universal_guard()));
        let Tile::DataFunction {
            domain_predicate,
            deleted,
            ..
        } = &answer
        else {
            panic!("a collection: {answer:?}")
        };
        assert_eq!(deleted.iter().collect::<Vec<_>>(), [1], "{answer:?}");
        assert!(domain_predicate.contains(&Value::int(2)), "{answer:?}");
        assert!(!domain_predicate.contains(&Value::int(1)), "{answer:?}");
    }

    /// A filter states the keys it rejects complete, so a terminal answer stays terminal once
    /// its marked keys are removed (`Tile::compact`). The input is a `Bool`-keyed collection of
    /// whole collections that states nothing at its own level: it is terminal because it holds
    /// both keys, and the filter rejects one of them.
    #[test]
    fn a_filtered_bool_keyed_collection_stays_terminal_once_compacted() {
        let bool_to_bool = || Extent::Function {
            domain: Box::new(Extent::Base(BaseType::Bool)),
            codomain: Box::new(Extent::Base(BaseType::Bool)),
        };
        let tiling = Tiling::data_function(Extent::Base(BaseType::Bool), uint_tiling(1));
        let input = Tile::data_function(
            Tile::Scalar(ColumnValue::Bools(vec![false, true])),
            Box::new(Tile::grouped(
                vec![0, 1],
                uints(&[10, 20]),
                Box::new(uints(&[100, 200])),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        assert!(input.is_terminal(), "both keys held whole: {input:?}");
        let keep_false = Arc::new(Constant::new(
            Value::ComputableFunction(crate::interpreter::FunctionDef::UnaryOp(
                crate::interpreter::unary_op::UnaryOpKind::Not,
            )),
            bool_to_bool(),
        ));
        let mut filter = FilterProducer {
            base: ProducerBase::unowned(FilterProducer::alloc_id(), &tiling),
            input: Box::new(TestTileProducer::new(input, tiling.clone())),
            predicate: FilterPredicate::Stream(keep_false.subscribe(
                Tiling::cells(bool_to_bool()).universal_guard(),
                Box::new(|| {}),
                &mut SubscribeContext::new(),
            )),
            level: CurryLevel::OUTERMOST,
        };
        let mut answer = filter.read_in_pipeline(tiling.universal_guard());
        assert!(answer.is_terminal(), "{answer:?}");
        answer.compact();
        assert!(
            answer.is_terminal(),
            "the rejected key is stated complete, so removing it keeps the answer terminal: \
             {answer:?}"
        );
    }

    /// A two-level predicate masks each row's inner keys, so the survivors differ by row and
    /// the outer level stands.
    #[test]
    fn a_two_level_predicate_filters_each_rows_inner_keys() {
        let input = outer(level(
            &[0, 2],
            &[10, 20, 10, 30],
            uints(&[100, 200, 300, 400]),
        ));
        assert_eq!(
            filter(input, 2),
            outer(level(&[0, 1], &[10, 30], uints(&[100, 400]))),
        );
    }

    /// An input holding a level beneath the masked one is masked at the filter's level, not
    /// its innermost: each dropped key takes its group of the level below with it.
    #[test]
    fn a_filter_masks_its_own_level_above_deeper_ones() {
        let input = outer(level(
            &[0, 2],
            &[10, 20, 10, 30],
            level(
                &[0, 2, 3, 4],
                &[5, 6, 5, 7, 8, 9],
                uints(&[1, 2, 3, 4, 5, 6]),
            ),
        ));
        assert_eq!(
            filter(input, 3),
            outer(level(
                &[0, 1],
                &[10, 30],
                level(&[0, 2], &[5, 6, 8, 9], uints(&[1, 2, 5, 6])),
            )),
        );
    }

    /// An input row the predicate has not answered yet is withheld: its entries are left out
    /// and its key out of the outer level's completeness, while the answered rows are masked
    /// by their own answers.
    #[test]
    fn a_filter_does_not_wait_for_a_deleted_rows_predicate() {
        let mut input = Tile::data_function(
            uints(&[0, 1, 2]),
            Box::new(uints(&[10, 11, 12])),
            Predicate::True,
            [0].into_iter().collect(),
        );
        let paths = input.paths_at(CurryLevel::OUTERMOST);
        retain_answered(
            &mut input,
            CurryLevel::OUTERMOST,
            &paths,
            &paths[1..2],
            &[true],
        );
        assert_eq!(
            input.paths_at(CurryLevel::OUTERMOST),
            [vec![Value::UInt(1)]]
        );
        let stated = input.level_statement();
        assert!(stated.contains(&Value::UInt(0)));
        assert!(!stated.contains(&Value::UInt(2)));
    }

    /// State at level 1 every key beneath `row` but `withheld`: what a filter keeps stated
    /// beneath a row the input stated complete while some of its entries wait.
    fn state_beneath(tile: &mut Tile, row: u64, withheld: &[u64]) {
        let Tile::DataFunction {
            domain_predicate, ..
        } = tile.values_at_mut(CurryLevel::new(1))
        else {
            unreachable!("a level beneath the rows")
        };
        let waiting = Predicate::union_all(
            withheld
                .iter()
                .map(|&key| Predicate::point(Value::UInt(key)))
                .collect(),
        );
        *domain_predicate = Predicate::qualified(
            Predicate::point(Value::UInt(row)),
            Predicate::True.minus(&waiting),
        );
    }

    #[test]
    fn a_filter_withholds_the_rows_its_predicate_has_not_answered() {
        let rows = |codomain: Tile, complete: Predicate| {
            Tile::data_function(
                uints(&[1, 2, 3]),
                Box::new(codomain),
                complete,
                BitSet::new(),
            )
        };
        let input = rows(
            level(
                &[0, 2, 4],
                &[10, 20, 10, 30, 10, 40],
                uints(&[100, 200, 300, 400, 500, 600]),
            ),
            Predicate::True,
        );
        let unanswered = Predicate::flatten_or(vec![Predicate::exactly(&[Value::UInt(3)])]);
        // The filter narrows both levels' statements, which states their keys do not follow.
        // Row 3 stays open while its entries wait, and the keys the input never held beneath
        // it stay decided absent: the outer level stated them, and the level beneath takes them.
        let mut expected = rows(
            level(&[0, 1, 2], &[10, 30], uints(&[100, 400])),
            Predicate::True.minus(&unanswered),
        )
        .with_keys_follow(CurryLevel::new(0), KeysFollow::DoesNot)
        .with_keys_follow(CurryLevel::new(1), KeysFollow::DoesNot);
        state_beneath(&mut expected, 3, &[10, 40]);
        assert_eq!(filter(input, 2), expected);
    }

    /// A predicate a row ahead of the input, over a product: both sides hold four entries
    /// with the same inner keys, `[10, 20]` under each row, but under different rows. The
    /// input's row `1` is unanswered and withheld; its row `2` takes the predicate's answers
    /// for row `2`, which keep `(2, 10)`.
    #[test]
    fn a_predicate_a_row_ahead_over_a_product_answers_by_path() {
        let product = |rows: &[u64], inner: Tile| {
            Tile::data_function(uints(rows), Box::new(inner), Predicate::True, BitSet::new())
        };
        let mask: Vec<bool> = [true, false, false, true].into_iter().collect();
        let predicate = TestTileProducer::new(
            product(
                &[2, 3],
                level(
                    &[0, 2],
                    &[10, 20, 10, 20],
                    Tile::Scalar(ColumnValue::Bools(mask)),
                ),
            ),
            Tiling::data_function(
                Extent::UInt,
                Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(BaseType::Bool))),
            ),
        );
        let input = product(
            &[1, 2],
            level(&[0, 2], &[10, 20, 10, 20], uints(&[100, 200, 300, 400])),
        );
        let row_1 = Predicate::flatten_or(vec![Predicate::exactly(&[Value::UInt(1)])]);
        let mut expected = Tile::data_function(
            uints(&[1, 2]),
            Box::new(level(&[0, 0], &[10], uints(&[300]))),
            Predicate::True.minus(&row_1),
            BitSet::new(),
        )
        .with_keys_follow(CurryLevel::new(0), KeysFollow::DoesNot)
        .with_keys_follow(CurryLevel::new(1), KeysFollow::DoesNot);
        // Row 1 waits for its entries; the keys beneath it the input never held stay absent.
        state_beneath(&mut expected, 1, &[10, 20]);
        assert_eq!(filter_by(predicate, input, 2), expected);
    }

    /// An inner level that states its own completeness stops stating the paths of the entries
    /// withheld from it, as the outer level stops stating their rows.
    #[test]
    fn a_withheld_entry_leaves_a_stated_inner_completeness() {
        let rows = |codomain: Tile| {
            Tile::data_function(
                uints(&[1, 2, 3]),
                Box::new(codomain),
                Predicate::True,
                BitSet::new(),
            )
        };
        let inner = |starts: &[usize], keys: &[u64], values: &[u64], complete: Predicate| {
            Tile::grouped(
                starts.to_vec(),
                uints(keys),
                Box::new(uints(values)),
                complete,
                BitSet::new(),
            )
        };
        let input = rows(inner(
            &[0, 2, 4],
            &[10, 20, 10, 30, 10, 40],
            &[100, 200, 300, 400, 500, 600],
            Predicate::True,
        ));
        let row_3 = Predicate::flatten_or(vec![Predicate::exactly(&[Value::UInt(3)])]);
        let entries_of_row_3 = Predicate::flatten_or(vec![
            Predicate::exactly(&[Value::UInt(3), Value::UInt(10)]),
            Predicate::exactly(&[Value::UInt(3), Value::UInt(40)]),
        ]);
        let Tile::DataFunction {
            codomain,
            domain_predicate,
            ..
        } = filter(input, 2)
        else {
            panic!("a filter keeps a collection a collection")
        };
        assert_eq!(domain_predicate, Predicate::True.minus(&row_3));
        assert_eq!(
            *codomain,
            inner(
                &[0, 1, 2],
                &[10, 30],
                &[100, 400],
                Predicate::True.minus(&entries_of_row_3),
            )
            .with_keys_follow(CurryLevel::new(0), KeysFollow::DoesNot),
        );
    }

    /// A release of some pairs under an outer key reaches the input as those inner keys under
    /// that key, and leaves the outer key live.
    #[test]
    fn uncurry_forwards_a_partial_group_release_as_its_inner_keys() {
        let uint = || Extent::UInt;
        let input_tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(uint())));
        let pair_extent = Extent::Record(
            [(tuple_field(0), uint()), (tuple_field(1), uint())]
                .into_iter()
                .collect(),
        );
        let output_tiling = Tiling::data_function(pair_extent, Tiling::cells(uint()));
        let uncurry = UncurryProducer {
            base: ProducerBase::unowned(UncurryProducer::alloc_id(), &output_tiling),
            input: Box::new(TestTileProducer::new(
                input_tiling.empty_at_no_rows(),
                input_tiling,
            )),
            level: CurryLevel::OUTERMOST,
            empty_pair: output_tiling.empty_at_no_rows(),
        };
        let pair = Value::Record(HashMap::from([
            (tuple_field(0), Value::UInt(0)),
            (tuple_field(1), Value::UInt(1)),
        ]));
        uncurry.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::point(pair),
        )));
        let upstream = uncurry.input.obsolete_guard();
        assert!(
            upstream.covers_path(&[Value::UInt(0), Value::UInt(1)]),
            "{upstream:?}"
        );
        assert!(
            !upstream.covers_path(&[Value::UInt(0), Value::UInt(0)]),
            "{upstream:?}"
        );
        assert!(!upstream.covers_path(&[Value::UInt(0)]), "{upstream:?}");
    }

    #[test]
    fn uncurry_producer_basic() {
        // Test UncurryProducer.get_impl with a simple Function
        //
        // Creates a Function with:
        // - domain1: [1, 2] (two keys)
        // - offsets: [0, 2] (key 1 has 2 items, key 2 has 1 item [implicit end at domain2.len()])
        // - domain2: [10, 20, 30] (flattened second-level domain)
        // - codomain: [100, 200, 300] (flattened codomain)
        //
        // Expected expansion_indices: [0, 0, 1] (key 0 repeated 2 times, key 1 repeated 1 time)
        // Expected expanded_domain1: [1, 1, 2]
        // Expected pair domain: Record with _0=[1,1,2] and _1=[10,20,30]

        let two_level_tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![1, 2])),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::Scalar(ColumnValue::UInts(vec![10, 20, 30])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![100, 200, 300]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );

        let two_level_tiling = Tiling::data_function(
            Extent::UInt,
            Tiling::data_function(Extent::UInt, Tiling::cells(Extent::UInt)),
        );

        let input_producer = TestTileProducer::new(two_level_tile, two_level_tiling.clone());

        // Create UncurryProducer with the test producer as input
        let output_tiling = Tiling::data_function(
            Extent::Record(
                [
                    (tuple_field(0), Extent::UInt),
                    (tuple_field(1), Extent::UInt),
                ]
                .into_iter()
                .collect(),
            ),
            Tiling::cells(Extent::UInt),
        );

        let mut uncurry = UncurryProducer {
            base: ProducerBase::unowned(UncurryProducer::alloc_id(), &output_tiling),
            input: Box::new(input_producer),
            level: CurryLevel::OUTERMOST,
            empty_pair: output_tiling.empty_at_no_rows(),
        };

        // Get the result from UncurryProducer
        let result = uncurry.read_in_pipeline(uncurry.tiling().universal_guard());

        // Verify the result is a Function
        match result {
            Tile::DataFunction {
                domain,
                codomain,
                domain_predicate,
                ..
            } => {
                // Verify the domain is a Record with fields _0 and _1
                match *domain {
                    Tile::Record { fields, .. } => {
                        assert_eq!(fields.len(), 2, "domain should have 2 fields");
                        assert!(
                            fields.contains_key(&tuple_field(0)),
                            "domain should have _0 field"
                        );
                        assert!(
                            fields.contains_key(&tuple_field(1)),
                            "domain should have _1 field"
                        );

                        // Verify expanded_domain1 (field _0): [1, 1, 2]
                        let field_0 = &fields[&tuple_field(0)];
                        if let Tile::Scalar(ColumnValue::UInts(vals)) = field_0 {
                            assert_eq!(vals, &vec![1, 1, 2], "_0 should be expanded domain1");
                        } else {
                            panic!("_0 field should be UInts");
                        }

                        // Verify domain2 (field _1): [10, 20, 30]
                        let field_1 = &fields[&tuple_field(1)];
                        if let Tile::Scalar(ColumnValue::UInts(vals)) = field_1 {
                            assert_eq!(vals, &vec![10, 20, 30], "_1 should be domain2");
                        } else {
                            panic!("_1 field should be UInts");
                        }
                    }
                    _ => panic!("domain should be a Record"),
                }

                // Verify codomain is a Scalar
                match *codomain {
                    Tile::Scalar(ColumnValue::UInts(ref vals)) => {
                        assert_eq!(vals, &vec![100, 200, 300], "codomain should match original");
                    }
                    _ => panic!("codomain should be Scalar(UInts)"),
                }

                // Verify domain_predicate is transformed appropriately
                assert_eq!(
                    domain_predicate,
                    Predicate::record(HashMap::from([
                        (tuple_field(0), Predicate::True),
                        (tuple_field(1), Predicate::True),
                    ])),
                    "domain_predicate should be preserved"
                );
            }
            _ => panic!("Expected a collection result"),
        }
    }

    #[test]
    fn uncurry_producer_with_single_elements() {
        // Test UncurryProducer with groups containing single elements
        //
        // - domain1: [A, B, C] (three keys)
        // - offsets: [0, 1, 2] (each key has exactly 1 item [last implicit end at domain2.len()])
        // - domain2: [X, Y, Z]
        // - codomain: [1, 2, 3]
        //
        // Expected expansion_indices: [0, 1, 2]
        // Expected expanded_domain1: [A, B, C]

        let two_level_tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![100, 200, 300])),
            Box::new(Tile::grouped(
                vec![0, 1, 2],
                Tile::Scalar(ColumnValue::UInts(vec![10, 20, 30])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![1, 2, 3]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );

        let two_level_tiling = Tiling::data_function(
            Extent::UInt,
            Tiling::data_function(Extent::UInt, Tiling::cells(Extent::UInt)),
        );

        let input_producer = TestTileProducer::new(two_level_tile, two_level_tiling);

        let output_tiling = Tiling::data_function(
            Extent::Record(
                [
                    (tuple_field(0), Extent::UInt),
                    (tuple_field(1), Extent::UInt),
                ]
                .into_iter()
                .collect(),
            ),
            Tiling::cells(Extent::UInt),
        );

        let mut uncurry = UncurryProducer {
            base: ProducerBase::unowned(UncurryProducer::alloc_id(), &output_tiling),
            input: Box::new(input_producer),
            level: CurryLevel::OUTERMOST,
            empty_pair: output_tiling.empty_at_no_rows(),
        };

        let result = uncurry.read_in_pipeline(uncurry.tiling().universal_guard());

        match result {
            Tile::DataFunction {
                domain,
                domain_predicate,
                ..
            } => {
                match *domain {
                    Tile::Record { fields, .. } => {
                        let field_0 = &fields[&tuple_field(0)];
                        if let Tile::Scalar(ColumnValue::UInts(vals)) = field_0 {
                            assert_eq!(
                                vals,
                                &vec![100, 200, 300],
                                "expanded domain1 should be unchanged"
                            );
                        } else {
                            panic!("_0 field should be UInts");
                        }

                        let field_1 = &fields[&tuple_field(1)];
                        if let Tile::Scalar(ColumnValue::UInts(vals)) = field_1 {
                            assert_eq!(vals, &vec![10, 20, 30], "domain2 should be unchanged");
                        } else {
                            panic!("_1 field should be UInts");
                        }
                    }
                    _ => panic!("domain should be a Record"),
                }

                // No outer key is complete and no inner level says anything, so no pair is.
                assert_eq!(domain_predicate, Predicate::False, "no pair is complete");
            }
            _ => panic!("Expected a collection result"),
        }
    }

    #[test]
    fn uncurry_domain_predicate_transformation_with_true() {
        // Test that UncurryProducer.get() transforms domain_predicate correctly
        // when the input has Predicate::True

        let two_level_tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![1, 2, 3])),
            Box::new(Tile::grouped(
                vec![0, 1, 2],
                Tile::Scalar(ColumnValue::UInts(vec![10, 20, 30])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![100, 200, 300]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );

        let two_level_tiling = Tiling::data_function(
            Extent::UInt,
            Tiling::data_function(Extent::UInt, Tiling::cells(Extent::UInt)),
        );

        let input_producer = TestTileProducer::new(two_level_tile, two_level_tiling);

        let output_tiling = Tiling::data_function(
            Extent::Record(
                [
                    (tuple_field(0), Extent::UInt),
                    (tuple_field(1), Extent::UInt),
                ]
                .into_iter()
                .collect(),
            ),
            Tiling::cells(Extent::UInt),
        );

        let mut uncurry = UncurryProducer {
            base: ProducerBase::unowned(UncurryProducer::alloc_id(), &output_tiling),
            input: Box::new(input_producer),
            level: CurryLevel::OUTERMOST,
            empty_pair: output_tiling.empty_at_no_rows(),
        };

        let result = uncurry.read_in_pipeline(uncurry.tiling().universal_guard());

        match result {
            Tile::DataFunction {
                domain_predicate, ..
            } => {
                // Verify domain_predicate is transformed into a Record with both fields True
                assert_eq!(
                    domain_predicate,
                    Predicate::record(HashMap::from([
                        (tuple_field(0), Predicate::True),
                        (tuple_field(1), Predicate::True),
                    ])),
                    "domain_predicate should be transformed into Record(_0: True, _1: True)"
                );
            }
            _ => panic!("Expected a collection result"),
        }
    }

    #[test]
    fn uncurry_domain_predicate_transformation_with_false() {
        // Test that UncurryProducer.get() transforms domain_predicate correctly
        // when the input has Predicate::False

        let two_level_tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![1, 2])),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::Scalar(ColumnValue::UInts(vec![10, 20])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![100, 200]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );

        let two_level_tiling = Tiling::data_function(
            Extent::UInt,
            Tiling::data_function(Extent::UInt, Tiling::cells(Extent::UInt)),
        );

        let input_producer = TestTileProducer::new(two_level_tile, two_level_tiling);

        let output_tiling = Tiling::data_function(
            Extent::Record(
                [
                    (tuple_field(0), Extent::UInt),
                    (tuple_field(1), Extent::UInt),
                ]
                .into_iter()
                .collect(),
            ),
            Tiling::cells(Extent::UInt),
        );

        let mut uncurry = UncurryProducer {
            base: ProducerBase::unowned(UncurryProducer::alloc_id(), &output_tiling),
            input: Box::new(input_producer),
            level: CurryLevel::OUTERMOST,
            empty_pair: output_tiling.empty_at_no_rows(),
        };

        let result = uncurry.read_in_pipeline(uncurry.tiling().universal_guard());

        match result {
            Tile::DataFunction {
                domain_predicate, ..
            } => {
                // Neither level calls anything complete, so no pair is.
                assert_eq!(domain_predicate, Predicate::False, "no pair is complete");
            }
            _ => panic!("Expected a collection result"),
        }
    }

    /// Build a `ConverseProducer` wrapping the given input tile and call `get`.
    fn run_converse(input_tile: Tile, input_tiling: Tiling) -> Tile {
        let output_tiling = {
            let (domain, codomain) = input_tiling.split_function_extent().unwrap();
            Tiling::data_function(
                codomain,
                Tiling::data_function(domain.clone(), Tiling::cells(domain)),
            )
        };
        let mut producer = ConverseProducer::new(
            ProducerBase::unowned(ConverseProducer::alloc_id(), &output_tiling),
            Box::new(TestTileProducer::new(input_tile, input_tiling)),
            CurryLevel::OUTERMOST,
            output_tiling.empty_at_no_rows(),
        );
        producer.read_in_pipeline(producer.tiling().universal_guard())
    }

    fn one_level_tiling() -> Tiling {
        Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        )
    }

    /// A released group stays released: a row the input delivers later with that group's
    /// value does not put the group back, and the input is released of that row.
    #[test]
    fn a_released_group_is_not_redelivered_when_a_row_joins_it() {
        use crate::interpreter::tile_operators::test_helpers::ScriptedProducer;
        let input_at = |keys: Vec<i64>, values: Vec<i64>| {
            Tile::data_function(
                Tile::Scalar(ColumnValue::ints(keys)),
                Box::new(Tile::Scalar(ColumnValue::ints(values))),
                Predicate::False,
                BitSet::new(),
            )
        };
        let output_tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::data_function(
                Extent::Base(BaseType::Int),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        let (input, next) = ScriptedProducer::new(input_at(vec![0], vec![10]), one_level_tiling());
        let mut producer = ConverseProducer::new(
            ProducerBase::unowned(ConverseProducer::alloc_id(), &output_tiling),
            Box::new(input),
            CurryLevel::OUTERMOST,
            output_tiling.empty_at_no_rows(),
        );
        let _ = producer.read_in_pipeline(producer.tiling().universal_guard());
        producer.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::point(Value::int(10)),
        )));
        // Row 0 was released upstream; row 1 joins group 10 and row 2 starts group 20.
        *next.write().unwrap_or_else(PoisonError::into_inner) = input_at(vec![1, 2], vec![10, 20]);
        let mut out = producer.read_in_pipeline(producer.tiling().universal_guard());
        out.compact();
        let Tile::DataFunction { domain, .. } = &out else {
            panic!("converse yields a collection: {out:?}")
        };
        assert_eq!(
            domain.as_ref(),
            &Tile::Scalar(ColumnValue::ints(vec![20])),
            "{out:?}"
        );
        // A repeated release reclaims row 1 discovered by the later read, leaving group 20 live.
        producer.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::point(Value::int(10)),
        )));
        let upstream = producer.input.obsolete_guard();
        assert!(
            upstream.covers_path(&[Value::int(1)]) && !upstream.covers_path(&[Value::int(2)]),
            "{upstream:?}"
        );
    }

    /// Rows `1 ↦ [0 ↦ 10, 1 ↦ 10, 2 ↦ 20]` and `2 ↦ [0 ↦ 10]`, both complete, over `Int`s.
    fn two_rows() -> (Tile, Tiling) {
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2])),
            Box::new(Tile::grouped(
                vec![0, 3],
                Tile::Scalar(ColumnValue::ints(vec![0, 1, 2, 0])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 10, 20, 10]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::data_function(
                Extent::Base(BaseType::Int),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        (tile, tiling)
    }

    pub(super) fn nested_converse() -> ConverseProducer {
        let (tile, tiling) = two_rows();
        let int = || Extent::Base(BaseType::Int);
        let output_tiling = Tiling::data_function(
            int(),
            Tiling::data_function(int(), Tiling::data_function(int(), Tiling::cells(int()))),
        );
        ConverseProducer::new(
            ProducerBase::unowned(ConverseProducer::alloc_id(), &output_tiling),
            Box::new(TestTileProducer::new(tile, tiling)),
            CurryLevel::new(1),
            output_tiling
                .values_at(CurryLevel::new(1))
                .empty_at_no_rows(),
        )
    }

    /// Enclosing rows `1` and `2` holding `row_1` and `row_2` at keys `0, 1, …`, over `Int`s,
    /// with nothing stated complete, so a pull may find more keys.
    pub(super) fn growing_rows(row_1: &[i64], row_2: &[i64]) -> Tile {
        let keys = (0..row_1.len()).chain(0..row_2.len()).map(|key| key as i64);
        Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2])),
            Box::new(Tile::grouped(
                vec![0, row_1.len()],
                Tile::Scalar(ColumnValue::ints(keys.collect())),
                Box::new(Tile::Scalar(ColumnValue::ints(
                    row_1.iter().chain(row_2).copied().collect(),
                ))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        )
    }

    /// A [`nested_converse`] over a [`ScriptedProducer`] answering [`growing_rows`] of rows
    /// `1 ↦ [10, 10, 20]` and `2 ↦ [10]`, and the cell its next pull's answer is written into.
    pub(super) fn growing_nested_converse() -> (ConverseProducer, Arc<RwLock<Tile>>) {
        use crate::interpreter::tile_operators::test_helpers::ScriptedProducer;
        let (input, next) = ScriptedProducer::new(growing_rows(&[10, 10, 20], &[10]), two_rows().1);
        let mut converse = nested_converse();
        converse.input = Box::new(input);
        (converse, next)
    }

    fn nested_map_domain() -> MapDomainProducer {
        let (tile, tiling) = two_rows();
        MapDomainProducer {
            base: ProducerBase::unowned(MapDomainProducer::alloc_id(), &tiling),
            input: Box::new(TestTileProducer::new(tile, tiling)),
            level: CurryLevel::new(1),
        }
    }

    /// A nested `MapDomain` replaces each row's values with that row's keys, and leaves the
    /// standing level as it was.
    #[test]
    fn a_nested_map_domain_replaces_each_rows_values_by_its_keys() {
        let mut map = nested_map_domain();
        let out = map.read_in_pipeline(map.tiling().universal_guard());
        let Tile::DataFunction {
            domain, codomain, ..
        } = &out
        else {
            panic!("expected a collection: {out:?}")
        };
        assert_eq!(
            *domain,
            Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 2])))
        );
        let Tile::DataFunction {
            row_starts,
            codomain: values,
            ..
        } = codomain.as_ref()
        else {
            panic!("expected a collection of collections: {out:?}")
        };
        assert_eq!(*row_starts, vec![0, 3]);
        assert_eq!(
            **values,
            Tile::Scalar(ColumnValue::ints(vec![0, 1, 2, 0])),
            "{out:?}"
        );
    }

    /// A nested `MapDomain` restates its own level's keys, so a pull of one row's key answers that
    /// key with itself as its value.
    #[test]
    fn a_nested_map_domain_answers_a_pull_of_its_own_level() {
        let (tile, tiling) = two_rows();
        let (input, _, _) = test_helpers::ProjectionSpy::new(tile, tiling.clone());
        let mut map = MapDomainProducer {
            base: ProducerBase::unowned(MapDomainProducer::alloc_id(), &tiling),
            input: Box::new(input),
            level: CurryLevel::new(1),
        };
        let path = [Value::int(1), Value::int(0)];
        let guard =
            Projection::keys_at(CurryLevel::new(1), Predicate::exactly(&path)).guard(map.tiling());
        let out = map.read_in_pipeline(guard);
        assert_eq!(out.paths_at(CurryLevel::new(1)), vec![path.to_vec()]);
        assert_eq!(
            out.deepest_values(),
            &Tile::Scalar(ColumnValue::ints(vec![0])),
            "{out:?}"
        );
    }

    /// A nested `MapDomain` keeps its own level's keys as well as the standing one's (two
    /// standing levels, `through_standing_levels`), so a release of inner keys reaches the
    /// input as those keys under every row.
    #[test]
    fn a_nested_map_domain_releases_its_own_keys_to_its_input() {
        let map = nested_map_domain();
        map.release(TileGuard::Function(FunctionGuard::Codomain(Box::new(
            TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::int(0)))),
        ))));
        let upstream = map.input.obsolete_guard();
        assert!(map.base().local_release.get().is_none());
        assert!(
            upstream.covers_path(&[Value::int(1), Value::int(0)]),
            "{upstream:?}"
        );
        assert!(
            upstream.covers_path(&[Value::int(2), Value::int(0)]),
            "{upstream:?}"
        );
        assert!(
            !upstream.covers_path(&[Value::int(1), Value::int(1)]),
            "{upstream:?}"
        );
    }

    /// A nested `Converse` keeps only the standing level's keys (one standing level,
    /// `through_standing_levels`): a release of a whole enclosing row reaches the input as
    /// that row.
    #[test]
    fn a_nested_converse_releases_a_whole_enclosing_row_to_its_input() {
        let converse = nested_converse();
        converse.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::point(Value::int(1)),
        )));
        let upstream = converse.input.obsolete_guard();
        assert!(upstream.covers_path(&[Value::int(1)]), "{upstream:?}");
        assert!(!upstream.covers_path(&[Value::int(2)]), "{upstream:?}");
    }

    /// `guard` beneath the standing level of [`nested_converse`].
    pub(super) fn under_a_row(guard: TileGuard) -> TileGuard {
        TileGuard::Function(FunctionGuard::Codomain(Box::new(guard)))
    }

    /// A group of one enclosing row, named by its path, releases at the input exactly the rows
    /// of that row the group holds: row 1's group 10 is input rows `[1, 0]` and `[1, 1]`, and
    /// row 2's group 10 stays.
    #[test]
    fn a_nested_converse_releases_one_rows_group_to_its_input() {
        let mut converse = nested_converse();
        converse.read_in_pipeline(converse.tiling().universal_guard());
        converse.release(under_a_row(TileGuard::Function(FunctionGuard::Domain(
            Predicate::exactly(&[Value::int(1), Value::int(10)]),
        ))));
        let upstream = converse.input.obsolete_guard();
        let released = |path: [i64; 2]| upstream.covers_path(&path.map(Value::int));
        assert!(released([1, 0]) && released([1, 1]), "{upstream:?}");
        assert!(!released([1, 2]) && !released([2, 0]), "{upstream:?}");
    }

    /// Part of one group of one enclosing row, a single member, releases that input row alone.
    #[test]
    fn a_nested_converse_releases_part_of_a_group_to_its_input() {
        let mut converse = nested_converse();
        converse.read_in_pipeline(converse.tiling().universal_guard());
        converse.release(under_a_row(under_a_row(TileGuard::Function(
            FunctionGuard::Domain(Predicate::exactly(&[
                Value::int(1),
                Value::int(10),
                Value::int(1),
            ])),
        ))));
        let upstream = converse.input.obsolete_guard();
        let released = |path: [i64; 2]| upstream.covers_path(&path.map(Value::int));
        assert!(released([1, 1]), "{upstream:?}");
        assert!(!released([1, 0]) && !released([2, 0]), "{upstream:?}");
    }

    /// A group named by its value under every enclosing row releases its rows under each.
    #[test]
    fn a_nested_converse_releases_a_group_under_every_row_to_its_input() {
        let mut converse = nested_converse();
        converse.read_in_pipeline(converse.tiling().universal_guard());
        converse.release(under_a_row(TileGuard::Function(FunctionGuard::Domain(
            Predicate::point(Value::int(10)),
        ))));
        let upstream = converse.input.obsolete_guard();
        let released = |path: [i64; 2]| upstream.covers_path(&path.map(Value::int));
        assert!(
            released([1, 0]) && released([1, 1]) && released([2, 0]),
            "{upstream:?}"
        );
        assert!(!released([1, 2]), "{upstream:?}");
    }

    /// A row that arrives after its group was released is reclaimed on the next release:
    /// row 1's key 3 joins its released group 10.
    #[test]
    fn a_nested_converse_releases_a_row_that_joins_a_released_group() {
        let (mut converse, next) = growing_nested_converse();
        converse.read_in_pipeline(converse.tiling().universal_guard());
        converse.release(under_a_row(TileGuard::Function(FunctionGuard::Domain(
            Predicate::exactly(&[Value::int(1), Value::int(10)]),
        ))));
        *next.write().unwrap_or_else(PoisonError::into_inner) =
            growing_rows(&[10, 10, 20, 10], &[10]);
        let mut out = converse.read_in_pipeline(converse.tiling().universal_guard());
        out.compact();
        assert!(
            !out.paths_at(CurryLevel::new(2))
                .contains(&[1, 10, 3].map(Value::int).to_vec()),
            "{out:?}"
        );
        converse.release(under_a_row(TileGuard::Function(FunctionGuard::Domain(
            Predicate::exactly(&[Value::int(1), Value::int(10)]),
        ))));
        let upstream = converse.input.obsolete_guard();
        let released = |path: [i64; 2]| upstream.covers_path(&path.map(Value::int));
        assert!(released([1, 3]), "{upstream:?}");
        assert!(!released([1, 2]) && !released([2, 0]), "{upstream:?}");
    }

    /// Input keys named beneath every group of every enclosing row name those input rows
    /// whatever group they land in, so the release reaches the input before any pull reads
    /// their values.
    #[test]
    fn a_nested_converse_releases_keys_beneath_every_group_before_reading_them() {
        let converse = nested_converse();
        converse.release(under_a_row(under_a_row(TileGuard::Function(
            FunctionGuard::Domain(Predicate::point(Value::int(1))),
        ))));
        let upstream = converse.input.obsolete_guard();
        let released = |path: [i64; 2]| upstream.covers_path(&path.map(Value::int));
        assert!(released([1, 1]) && released([2, 1]), "{upstream:?}");
        assert!(!released([1, 0]) && !released([2, 0]), "{upstream:?}");
    }

    /// A converse beneath a standing level inverts each enclosing row's collection on its
    /// own: row `1 = {0→10, 1→10, 2→20}` and row `2 = {0→10}` keep separate groups, though
    /// both hold the value 10. Built through [`Converse::new_at`], so the output tiling is the
    /// one it derives.
    #[test]
    fn a_nested_converse_inverts_each_row_on_its_own() {
        let input_tiling = Tiling::data_function(Extent::Base(BaseType::Int), one_level_tiling());
        let input_tile = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2])),
            Box::new(Tile::grouped(
                vec![0, 3],
                Tile::Scalar(ColumnValue::ints(vec![0, 1, 2, 0])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 10, 20, 10]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let converse = Arc::new(Converse::new_at(
            Arc::new(Constant::collection(input_tile, input_tiling)),
            CurryLevel::new(1),
        ));
        let int = || Extent::Base(BaseType::Int);
        assert_eq!(
            *converse.tiling(),
            Tiling::data_function(
                int(),
                Tiling::data_function(int(), Tiling::data_function(int(), Tiling::Scalar(int()))),
            ),
            "the standing level stays, and each row's values become its keys"
        );
        let out_tiling = converse.tiling().clone();
        let mut cx = SubscribeContext::new();
        let mut producer =
            converse
                .clone()
                .subscribe(out_tiling.universal_guard(), Box::new(|| {}), &mut cx);
        let out = producer.read_in_pipeline(out_tiling.universal_guard());
        let groups: Vec<(Value, Value, Value)> = out
            .paths_at(CurryLevel::new(2))
            .into_iter()
            .map(|p| (p[0].clone(), p[1].clone(), p[2].clone()))
            .collect();
        assert_eq!(
            groups,
            vec![
                (Value::int(1), Value::int(10), Value::int(0)),
                (Value::int(1), Value::int(10), Value::int(1)),
                (Value::int(1), Value::int(20), Value::int(2)),
                (Value::int(2), Value::int(10), Value::int(0)),
            ],
            "{out:?}"
        );
    }

    /// Basic converse: `{0→10, 1→20, 2→10}` groups by codomain value.
    /// Expected output: domain1=[10,20], each group lists the domain values that map to it.
    #[test]
    fn converse_producer_basic_grouping() {
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![0, 1, 2])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20, 10]))),
            Predicate::True,
            BitSet::new(),
        );
        let result = run_converse(tile, one_level_tiling());
        let Tile::DataFunction {
            domain,
            codomain: groups,
            domain_predicate,
            deleted,
            ..
        } = result
        else {
            panic!("expected a collection");
        };
        // Two distinct codomain values: 10 and 20.
        assert_eq!(
            domain,
            Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20])))
        );
        let Tile::DataFunction {
            row_starts,
            domain: inner_keys,
            deleted: inner_deleted,
            ..
        } = groups.as_ref()
        else {
            panic!("expected a collection of collections");
        };
        // Group for 10 starts at 0 (rows 0 and 2 map to 10); group for 20 starts at 2.
        assert_eq!(*row_starts, vec![0, 2]);
        // The inner level is sorted by codomain key: [0, 2] for key 10, then [1] for 20.
        assert_eq!(
            *inner_keys,
            Box::new(Tile::Scalar(ColumnValue::ints(vec![0, 2, 1])))
        );
        assert_eq!(domain_predicate, Predicate::True);
        assert!(
            deleted.is_empty() && inner_deleted.is_empty(),
            "no deleted entries expected"
        );
    }

    /// Converse with no deleted entries on a single-entry input is a trivial sanity check.
    #[test]
    fn converse_producer_single_entry_no_deleted() {
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![42])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![7]))),
            Predicate::True,
            BitSet::new(),
        );
        let result = run_converse(tile, one_level_tiling());
        let Tile::DataFunction {
            codomain: groups, ..
        } = result
        else {
            panic!("expected a collection");
        };
        let Tile::DataFunction { deleted, .. } = groups.as_ref() else {
            panic!("expected a collection of collections");
        };
        assert!(deleted.is_empty());
    }

    /// Deleted bit on an input row must appear at the correct remapped position in the output.
    ///
    /// Input: domain=[0,1,2], codomain=[20,10,20], deleted={0}  (row 0 is logically removed).
    /// Sort order by codomain: [1(→10), 0(→20), 2(→20)].
    /// After remapping, input row 0 lands at output position 1, so output deleted={1}.
    #[test]
    fn converse_producer_deleted_remapped_through_sort() {
        let mut input_deleted = BitSet::new();
        input_deleted.insert(0); // row 0 is logically removed
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![0, 1, 2])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![20, 10, 20]))),
            Predicate::True,
            input_deleted,
        );
        let result = run_converse(tile, one_level_tiling());
        let Tile::DataFunction {
            codomain: groups, ..
        } = result
        else {
            panic!("expected a collection");
        };
        let Tile::DataFunction {
            domain, deleted, ..
        } = groups.as_ref()
        else {
            panic!("expected a collection of collections");
        };
        // Sorted order: row 1 (key 10) first, then row 0 (key 20), then row 2 (key 20).
        // Output position 1 holds original row 0, which was deleted.
        assert_eq!(
            *domain,
            Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 0, 2])))
        );
        let mut expected = BitSet::new();
        expected.insert(1);
        assert_eq!(*deleted, expected);
    }

    /// Multiple deleted rows are all remapped correctly.
    ///
    /// Input: domain=[0,1,2,3], codomain=[30,10,20,10], deleted={1,3}.
    /// Sort order by codomain: [1(10), 3(10), 2(20), 0(30)].
    /// Input rows 1 and 3 land at output positions 0 and 1, so output deleted={0,1}.
    #[test]
    fn converse_producer_multiple_deleted_remapped() {
        let mut input_deleted = BitSet::new();
        input_deleted.insert(1);
        input_deleted.insert(3);
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![0, 1, 2, 3])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![30, 10, 20, 10]))),
            Predicate::True,
            input_deleted,
        );
        let result = run_converse(tile, one_level_tiling());
        let Tile::DataFunction {
            codomain: groups, ..
        } = result
        else {
            panic!("expected a collection");
        };
        let Tile::DataFunction { deleted, .. } = groups.as_ref() else {
            panic!("expected a collection of collections");
        };
        let mut expected = BitSet::new();
        expected.insert(0);
        expected.insert(1);
        assert_eq!(*deleted, expected);
    }
    /// [`Product`] takes each row's group from the inner tile, so rows with
    /// **different numbers of keys** pair correctly — which is the case a shared inner
    /// side cannot express, its every group being one domain.
    ///
    /// Rows `100` and `200` hold collections of two and three keys, so the output is
    /// `(100,0) (100,1) ‖ (200,0) (200,1) (200,2)`: five pairs in two groups.
    #[test]
    fn product_per_row_takes_each_row_s_own_domain() {
        let outer = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![100, 200]))),
            Predicate::True,
            BitSet::new(),
        );
        let outer_tiling =
            Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(BaseType::Int)));
        // Two rows, holding collections of two and three keys.
        let inner = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::from_uints(vec![0, 1, 0, 1, 2]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![7, 8, 9, 10, 11]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let inner_tiling = Tiling::data_function(
            Extent::UInt,
            Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(BaseType::Int))),
        );
        let out_tiling = outer_tiling.append_level(
            Extent::UInt,
            Tiling::tuple(&[
                Tiling::cells(Extent::Base(BaseType::Int)),
                Tiling::cells(Extent::UInt),
            ]),
        );
        let mut producer = ProductProducer {
            base: ProducerBase::unowned(ProductProducer::alloc_id(), &out_tiling),
            outer: Box::new(TestTileProducer::new(outer, outer_tiling)),
            inner: Box::new(TestTileProducer::new(inner, inner_tiling)),
            level: CurryLevel::OUTERMOST,
            empty_level: out_tiling.empty_at_no_rows(),
            side: InnerSide::RowAligned,
            second: Paired::Key,
        };
        let out = producer.read_in_pipeline(out_tiling.universal_guard());
        let Tile::DataFunction { codomain, .. } = &out else {
            panic!("Product tiles as a collection of collections, got {out:?}")
        };
        let Tile::DataFunction {
            row_starts,
            domain,
            codomain: pairs,
            ..
        } = codomain.as_ref()
        else {
            panic!("the paired level is a collection")
        };
        assert_eq!(
            row_starts,
            &vec![0, 2],
            "the groups are the rows' own, two keys then three"
        );
        assert_eq!(domain.as_ref(), &Tile::from_uints(vec![0, 1, 0, 1, 2]));
        let Tile::Record { fields, .. } = pairs.as_ref() else {
            panic!("a pair is a record of the row's value and its key")
        };
        assert_eq!(
            fields[&tuple_field(0)],
            Tile::Scalar(ColumnValue::ints(vec![100, 100, 200, 200, 200])),
            "each row's value repeats across its own group"
        );
        assert_eq!(
            fields[&tuple_field(1)],
            Tile::from_uints(vec![0, 1, 0, 1, 2])
        );
    }

    /// [`Product::values_at`] pairs each row with the **values** of its own
    /// collection, keyed by that collection's keys: the rows of
    /// [`product_per_row_takes_each_row_s_own_domain`] give the same five-pair groups, with
    /// the second components `7 8 ‖ 9 10 11` rather than the keys.
    #[test]
    fn product_per_row_values_pairs_each_row_with_its_own_values() {
        let outer = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![100, 200]))),
            Predicate::True,
            BitSet::new(),
        );
        let outer_tiling =
            Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(BaseType::Int)));
        let inner = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::from_uints(vec![0, 1, 0, 1, 2]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![7, 8, 9, 10, 11]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let inner_tiling = Tiling::data_function(
            Extent::UInt,
            Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(BaseType::Int))),
        );
        let product = Arc::new(Product::values_at(
            Arc::new(Constant::collection(outer, outer_tiling)),
            Arc::new(Constant::collection(inner, inner_tiling)),
            CurryLevel::new(1),
            1,
            InnerSide::RowAligned,
        ));
        let out_tiling = product.tiling().clone();
        let mut cx = SubscribeContext::new();
        let mut producer =
            product
                .clone()
                .subscribe(out_tiling.universal_guard(), Box::new(|| {}), &mut cx);
        let out = producer.read_in_pipeline(out_tiling.universal_guard());
        let Tile::DataFunction { codomain, .. } = &out else {
            panic!("Product tiles as a collection of collections, got {out:?}")
        };
        let Tile::DataFunction {
            row_starts,
            domain,
            codomain: pairs,
            ..
        } = codomain.as_ref()
        else {
            panic!("the paired level is a collection")
        };
        assert_eq!(row_starts, &vec![0, 2]);
        assert_eq!(
            domain.as_ref(),
            &Tile::from_uints(vec![0, 1, 0, 1, 2]),
            "the paired level keeps each row's own keys"
        );
        let Tile::Record { fields, .. } = pairs.as_ref() else {
            panic!("a pair is a record of the row's value and a value of its collection")
        };
        assert_eq!(
            fields[&tuple_field(0)],
            Tile::Scalar(ColumnValue::ints(vec![100, 100, 200, 200, 200]))
        );
        assert_eq!(
            fields[&tuple_field(1)],
            Tile::Scalar(ColumnValue::ints(vec![7, 8, 9, 10, 11]))
        );
    }

    #[test]
    fn product_cross_product_keys_notify_the_pair_when_an_inner_value_gains_an_item() {
        use crate::interpreter::tile_operators::test_helpers::{
            NotifyingOp, RegionLog, notify_input,
        };
        let collection = |value| Tiling::data_function(Extent::uint_range(3), value);
        let rows = collection(Tiling::cells(Extent::Base(BaseType::Int)));
        let keys = collection(rows.clone());
        let (driver, notify_rows) = NotifyingOp::new(rows.empty_tile(), rows);

        let (inner, notify_inner) = NotifyingOp::new(keys.empty_tile(), keys);

        let op = Arc::new(Product::keys_at(
            Arc::new(driver),
            Arc::new(inner),
            CurryLevel::new(1),
            InnerSide::CrossProduct,
        ));
        let (log, received) = RegionLog::new();
        let all = op.tiling().universal_guard();
        let _producer = op.subscribe(all, Box::new(log), &mut SubscribeContext::new());
        let row = Projection::of_path(&[Value::UInt(2)]);
        notify_input(&notify_rows, &row);
        assert_eq!(std::mem::take(&mut *received.write().unwrap()), [row]);
        notify_input(
            &notify_inner,
            &Projection::of_path(&[Value::UInt(1), Value::UInt(0)]),
        );
        assert_eq!(
            *received.read().unwrap(),
            [Projection::of_path(&[Value::UInt(2), Value::UInt(1)])]
        );
    }

    #[rstest::rstest]
    fn product_inner_field_delivery_reaches_the_matching_components(
        #[values(false, true)] select_outer: bool,
    ) {
        use crate::interpreter::notifications::selecting_field_beneath_keys;
        use crate::interpreter::tile_operators::test_helpers::{
            NotifyingOp, RegionLog, notify_input,
        };
        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let collection = |value| Tiling::data_function(Extent::uint_range(3), value);
        let record = Tiling::Record(HashMap::from([
            ("a".into(), int.clone()),
            ("b".into(), int.clone()),
        ]));
        for side in [InnerSide::RowAligned, InnerSide::CrossProduct] {
            for depth in [1, 2] {
                let mut shape = record.clone();
                for _ in 0..depth {
                    shape = collection(shape);
                }
                if matches!(side, InnerSide::RowAligned) {
                    shape = collection(shape);
                }
                let (inner, notify_inner) = NotifyingOp::new(shape.empty_tile(), shape);

                let rows = collection(int.clone());
                let (outer, notify_rows) = NotifyingOp::new(rows.empty_tile(), rows);

                let product = Arc::new(Product::values_at(
                    Arc::new(outer),
                    Arc::new(inner),
                    CurryLevel::new(1),
                    depth,
                    side,
                ));
                let (log, received) = RegionLog::new();
                let consumer = if select_outer {
                    selecting_field_beneath_keys(tuple_field(0), Box::new(log))
                } else {
                    selecting_field_beneath_keys(
                        tuple_field(1),
                        selecting_field_beneath_keys("b".into(), Box::new(log)),
                    )
                };
                let all = product.tiling().universal_guard();
                let _producer = product.subscribe(all, consumer, &mut SubscribeContext::new());
                let row = Value::UInt(2);
                notify_input(
                    &notify_rows,
                    &Projection::of_path(std::slice::from_ref(&row)),
                );
                assert_eq!(
                    std::mem::take(&mut *received.write().unwrap()),
                    [Projection::of_path(std::slice::from_ref(&row))]
                );
                let mut inner_path = vec![Value::UInt(1); depth];
                let mut pair_path = vec![row];
                pair_path.extend(inner_path.iter().cloned());
                if matches!(side, InnerSide::RowAligned) {
                    inner_path = pair_path.clone();
                }
                let at = CurryLevel::new(inner_path.len() - 1);
                for (leaf, field, first) in [
                    (1, "a", true),
                    (1, "b", false),
                    (2, "b", true),
                    (2, "a", false),
                ] {
                    *inner_path.last_mut().unwrap() = Value::UInt(leaf);
                    *pair_path.last_mut().unwrap() = Value::UInt(leaf);
                    notify_input(
                        &notify_inner,
                        &Projection::within(
                            at,
                            Predicate::exactly(&inner_path),
                            Projection::of_field(field, Projection::Everything),
                        ),
                    );
                    let received = std::mem::take(&mut *received.write().unwrap());
                    if (select_outer && first) || (!select_outer && field == "b") {
                        assert_eq!(received, [Projection::of_path(&pair_path)]);
                    } else {
                        assert!(received.is_empty());
                    }
                }
            }
        }
    }

    #[test]
    fn product_cross_product_pairs_every_row_with_the_shared_values_at_depth_two() {
        use crate::interpreter::tile_operators::test_helpers::{
            ints_by_position, two_levels_of_ints,
        };
        let outer = ints_by_position(&[5, 6], true);
        let tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (inner, inner_tiling) = two_levels_of_ints();
        let product = Arc::new(Product::values_at(
            Arc::new(Constant::collection(outer, tiling)),
            Arc::new(Constant::collection(inner, inner_tiling)),
            CurryLevel::new(1),
            2,
            InnerSide::CrossProduct,
        ));
        let all = product.tiling().universal_guard();
        let mut producer =
            product.subscribe(all.clone(), Box::new(|| {}), &mut SubscribeContext::new());
        let out = producer.read_in_pipeline(all);
        assert!(out.is_terminal());
        assert_eq!(
            out.values_at(CurryLevel::new(1))
                .row_runs()
                .collect::<Vec<_>>(),
            [(0, 2), (2, 4)]
        );
        assert_eq!(
            out.values_at(CurryLevel::new(2))
                .row_runs()
                .collect::<Vec<_>>(),
            [(0, 3), (3, 6), (6, 9), (9, 12)]
        );
        assert_eq!(
            out.values_at(CurryLevel::new(3)),
            &Tile::tuple(vec![
                Tile::Scalar(ColumnValue::ints(vec![5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6])),
                Tile::Scalar(ColumnValue::ints(vec![
                    0, 1, 2, 10, 11, 12, 0, 1, 2, 10, 11, 12
                ])),
            ])
        );
    }

    #[rstest::rstest]
    #[case::scalar(false)]
    #[case::record_with_absent_field(true)]
    fn product_cross_product_at_depth_three_keeps_empty_groups(#[case] record: bool) {
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpyOp;

        let int = || Tiling::cells(Extent::Base(BaseType::Int));
        let grouped = |starts, keys, values, complete| {
            Tile::grouped(
                starts,
                Tile::from_uints(keys),
                Box::new(values),
                complete,
                BitSet::new(),
            )
        };
        // Block 1 has no groups. Group 6 is closed and empty, and group 8 is open and empty.
        let closed_group = Predicate::exactly(&[Value::UInt(0), Value::UInt(6)]);
        let members = grouped(
            vec![0, 2, 2, 3],
            vec![0, 1, 0],
            Tile::Scalar(ColumnValue::ints(vec![10, 11, 20])),
            Predicate::qualified(closed_group, Predicate::True),
        );
        let groups = grouped(vec![0, 2, 2], vec![5, 6, 7, 8], members, Predicate::False);
        let inner = grouped(vec![0], vec![0, 1, 2], groups, Predicate::False);
        let inner_tiling =
            (0..3).fold(int(), |value, _| Tiling::data_function(Extent::UInt, value));
        let ints = |values| Tile::Scalar(ColumnValue::ints(values));
        let record_with_discount = |prices, discounts, absent_rows: &[usize]| Tile::Record {
            fields: [
                ("price".into(), ints(prices)),
                ("discount".into(), ints(discounts)),
            ]
            .into(),
            absent: [(
                "discount".into(),
                BitSet::from_iter(absent_rows.iter().copied()),
            )]
            .into(),
        };
        let (outer_values, outer_element, outer_complete, expected_left) = if record {
            (
                record_with_discount(vec![5, 6], vec![2], &[1]),
                Tiling::Record([("price".into(), int()), ("discount".into(), int())].into()),
                Predicate::point(Value::index(0)),
                record_with_discount(vec![5, 5, 5, 6, 6, 6], vec![2, 2, 2], &[3, 4, 5]),
            )
        } else {
            (
                ints(vec![5, 6]),
                int(),
                Predicate::True,
                ints(vec![5, 5, 5, 6, 6, 6]),
            )
        };
        let outer = Tile::data_function(
            Tile::from_indices([0, 1]),
            Box::new(outer_values),
            outer_complete,
            BitSet::new(),
        );
        let outer_tiling = Tiling::data_function(Extent::all_indices(), outer_element);
        let product = Arc::new(Product::values_at(
            Arc::new(ProjectionSpyOp::new(outer, outer_tiling).0),
            Arc::new(ProjectionSpyOp::new(inner, inner_tiling).0),
            CurryLevel::new(1),
            3,
            InnerSide::CrossProduct,
        ));
        let guard = product.tiling().universal_guard();
        let producer =
            product.subscribe(guard.clone(), Box::new(|| {}), &mut SubscribeContext::new());
        let out = producer.get(guard);
        assert!(!out.is_terminal());
        let complete = out.completion_at(CurryLevel::new(3));
        for row in [0, 1] {
            let path = |block, group| {
                [
                    Value::index(row),
                    Value::UInt(block),
                    Value::UInt(group),
                    Value::UInt(0),
                ]
            };
            assert_eq!(complete.contains_path(&path(0, 6)), !record || row == 0);
            assert!(!complete.contains_path(&path(2, 8)));
        }

        let mut level = &out;
        for (depth, (starts, keys)) in [
            (&[0][..], &[0, 1][..]),
            (&[0, 3], &[0, 1, 2, 0, 1, 2]),
            (&[0, 2, 2, 4, 6, 6], &[5, 6, 7, 8, 5, 6, 7, 8]),
            (&[0, 2, 2, 3, 3, 5, 5, 6], &[0, 1, 0, 0, 1, 0]),
        ]
        .into_iter()
        .enumerate()
        {
            let Tile::DataFunction {
                row_starts,
                domain,
                codomain,
                ..
            } = level
            else {
                panic!("each level before the pairs is a collection");
            };
            assert_eq!(row_starts, starts);
            let expected = if depth == 0 {
                Tile::from_indices(keys.iter().copied())
            } else {
                Tile::from_uints(keys.to_vec())
            };
            assert_eq!(domain.as_ref(), &expected);
            level = codomain;
        }
        assert_eq!(
            level,
            &Tile::tuple(vec![
                expected_left,
                Tile::Scalar(ColumnValue::ints(vec![10, 11, 20, 10, 11, 20])),
            ])
        );
    }

    #[test]
    fn product_cross_product_retains_nested_completion_derived_from_the_child() {
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpyOp;
        let uint = Tiling::cells(Extent::UInt);
        let collection = |value| Tiling::data_function(Extent::uint_range(3), value);
        let one = |key, value, stated| {
            Tile::data_function(
                Tile::from_indices([key]),
                Box::new(value),
                stated,
                BitSet::new(),
            )
        };
        let rows = one(2, Tile::from_uints(vec![7]), Predicate::False);
        let child = one(0, Tile::from_uints(vec![9]), Predicate::True);
        let mut nested = one(1, child, Predicate::False);
        let Tile::DataFunction {
            keys_follow_beneath,
            ..
        } = &mut nested
        else {
            unreachable!()
        };
        *keys_follow_beneath = KeysFollow::Follows;
        let inner = one(0, nested, Predicate::False);
        let product = Arc::new(Product::values_at(
            Arc::new(ProjectionSpyOp::new(rows, collection(uint.clone())).0),
            Arc::new(ProjectionSpyOp::new(inner, collection(collection(collection(uint)))).0),
            CurryLevel::new(1),
            2,
            InnerSide::CrossProduct,
        ));
        let all = product.tiling().universal_guard();
        let producer =
            product.subscribe(all.clone(), Box::new(|| {}), &mut SubscribeContext::new());
        let tile = producer.get(all);
        let nested = tile.values_at(CurryLevel::new(2)).level_statement();
        assert!(nested.contains_path(&[Value::index(2), Value::index(0), Value::index(1)]));
        assert!(!nested.contains_path(&[Value::index(1), Value::index(0), Value::index(1)]));
    }

    #[test]
    fn product_cross_product_keeps_pairs_open_while_a_row_value_is_absent() {
        use crate::interpreter::tile_operators::test_helpers::{ProjectionSpyOp, ints_by_position};
        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let collection = |value| Tiling::data_function(Extent::uint_range(1), value);
        let pending = Tile::Scalar(ColumnValue::ints(Vec::new()));
        for (value, shape) in [
            (pending.clone(), int.clone()),
            (
                Tile::tuple(vec![pending, Tile::Scalar(ColumnValue::ints(vec![3]))]),
                Tiling::tuple(&[int.clone(), int.clone()]),
            ),
        ] {
            let outer = Tile::data_function(
                Tile::from_indices([0]),
                Box::new(value.clone()),
                Predicate::False,
                BitSet::new(),
            );
            let product = Arc::new(Product::values_at(
                Arc::new(ProjectionSpyOp::new(outer, collection(shape)).0),
                Arc::new(
                    ProjectionSpyOp::new(ints_by_position(&[7], true), collection(int.clone())).0,
                ),
                CurryLevel::new(1),
                1,
                InnerSide::CrossProduct,
            ));
            let all = product.tiling().universal_guard();
            let producer =
                product.subscribe(all.clone(), Box::new(|| {}), &mut SubscribeContext::new());
            let tile = producer.get(all);
            assert!(tile.completion_at(CurryLevel::new(1)).is_false());
            assert_eq!(
                tile.values_at(CurryLevel::new(2)),
                &Tile::tuple(vec![value, Tile::Scalar(ColumnValue::ints(vec![7])),])
            );
        }
    }

    #[test]
    fn product_cross_product_keeps_a_complete_record_paired_when_a_partial_record_arrives() {
        use crate::interpreter::tile_operators::test_helpers::{ProjectionSpy, ints_by_position};
        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let collection = |value| Tiling::data_function(Extent::uint_range(2), value);
        let outer = |partial: bool| {
            let keys = if partial { vec![0, 1] } else { vec![0] };
            let mut value = Tile::tuple(vec![
                Tile::from_uints(vec![5]),
                Tile::from_uints(keys.clone()),
            ]);
            if partial && let Tile::Record { absent, .. } = &mut value {
                absent.insert(tuple_field(0), [1].into_iter().collect());
            }
            Tile::data_function(
                Tile::from_indices(keys),
                Box::new(value),
                Predicate::False,
                BitSet::new(),
            )
        };
        let uint = Tiling::cells(Extent::UInt);
        let value_shape = Tiling::tuple(&[uint.clone(), uint]);
        let (rows, driver) = ProjectionSpy::scripted(outer(false), collection(value_shape.clone()));
        let (inner, _, _) =
            ProjectionSpy::new(ints_by_position(&[7], true), collection(int.clone()));
        let output = collection(collection(Tiling::tuple(&[value_shape, int])));
        let product = ProductProducer {
            base: ProducerBase::unowned(ProductProducer::alloc_id(), &output),
            outer: Box::new(rows),
            inner: Box::new(inner),
            level: CurryLevel::OUTERMOST,
            empty_level: output.empty_at_no_rows(),
            second: Paired::Value { depth: 1 },
            side: InnerSide::CrossProduct,
        };
        for partial in [false, true] {
            *driver.write().unwrap() = outer(partial);
            let tile = product.get(output.universal_guard());
            let complete = tile.completion_at(CurryLevel::new(1));
            assert!(complete.contains_path(&[Value::index(0), Value::index(0)]));
            assert!(!complete.contains_path(&[Value::index(1), Value::index(0)]));
        }
    }

    #[test]
    fn product_cross_product_keeps_a_closed_empty_parent_complete_as_another_gains_rows() {
        use crate::interpreter::tile_operators::test_helpers::{ProjectionSpy, ints_by_position};
        let point = |key| Predicate::point(Value::index(key));
        let ints = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let nested = Tiling::data_function(Extent::uint_range(2), ints.clone());
        let outer = |keys: Vec<u64>, values| {
            Tile::data_function(
                Tile::from_indices(vec![0, 1]),
                Box::new(Tile::grouped(
                    vec![0, 0],
                    Tile::from_indices(keys),
                    Box::new(Tile::Scalar(ColumnValue::ints(values))),
                    Predicate::False,
                    BitSet::new(),
                )),
                point(0),
                BitSet::new(),
            )
        };
        let (rows, driver) = ProjectionSpy::scripted(outer(vec![], vec![]), nested.clone());
        let (inner, _, _) = ProjectionSpy::new(ints_by_position(&[7], false), ints.clone());
        let output = nested.append_level(
            Extent::uint_range(2),
            Tiling::tuple(&[
                Tiling::cells(Extent::Base(BaseType::Int)),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ]),
        );
        let product = ProductProducer {
            base: ProducerBase::unowned(ProductProducer::alloc_id(), &output),
            outer: Box::new(rows),
            inner: Box::new(inner),
            level: CurryLevel::new(1),
            empty_level: output.values_at(CurryLevel::new(1)).empty_at_no_rows(),
            second: Paired::Value { depth: 1 },
            side: InnerSide::CrossProduct,
        };
        for values in [None, Some(5)] {
            if let Some(value) = values {
                *driver.write().unwrap() = outer(vec![0], vec![value]);
            }
            let tile = product.get(output.universal_guard());
            assert!(
                tile.completion_at(CurryLevel::OUTERMOST)
                    .contains(&Value::index(0))
            );
            assert!(
                !tile
                    .completion_at(CurryLevel::OUTERMOST)
                    .contains(&Value::index(1))
            );
        }
    }

    #[test]
    fn a_cross_product_key_projection_reads_only_the_requested_inner_keys() {
        use crate::interpreter::tile_operators::test_helpers::{ProjectionSpyOp, ints_by_position};
        let tiling = Tiling::data_function(
            Extent::uint_range(3),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (outer, _, _) = ProjectionSpyOp::new(ints_by_position(&[5, 6], true), tiling.clone());
        let (inner, pulls, _) =
            ProjectionSpyOp::new(ints_by_position(&[7, 8, 9], true), tiling.clone());
        let paired = CurryLevel::new(1);
        let op = Arc::new(Product::keys_at(
            Arc::new(outer),
            Arc::new(inner),
            paired,
            InnerSide::CrossProduct,
        ));
        let p = op.clone().subscribe(
            op.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        let key = Predicate::point(Value::index(1));
        let rows = p.get(Projection::keys_at(paired, key.clone()).guard(op.tiling()));
        assert_eq!(rows.row_paths_at(2).len(), 2);
        assert_eq!(
            *pulls.read().unwrap(),
            [Projection::admitting(key).guard(&tiling)]
        );
    }

    #[test]
    fn separate_outer_releases_free_a_shared_key_in_a_direct_product() {
        use crate::interpreter::tile_operators::test_helpers::{ProjectionSpyOp, ints_by_position};
        let tiling = Tiling::data_function(
            Extent::all_indices(),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (outer, _, _) = ProjectionSpyOp::new(ints_by_position(&[5, 6], true), tiling.clone());
        let (inner, _, releases) =
            ProjectionSpyOp::new(ints_by_position(&[7, 8, 9], true), tiling.clone());
        let paired = CurryLevel::new(1);
        let op = Arc::new(Product::keys_at(
            Arc::new(outer),
            Arc::new(inner),
            paired,
            InnerSide::CrossProduct,
        ));
        let p = op.clone().subscribe(
            op.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        let first = Predicate::at_or_below(Value::index(0));
        let key = Predicate::point(Value::index(1));
        for rows in [first.clone(), Predicate::True.minus(&first)] {
            p.release(
                Projection::keys_at(paired, Predicate::qualified(rows, key.clone()))
                    .guard(op.tiling()),
            );
        }
        assert_eq!(
            *releases.read().unwrap(),
            [Projection::admitting(key).guard(&tiling)]
        );
    }

    #[test]
    fn product_cross_product_reads_once_and_keeps_shared_keys_after_partial_release() {
        use crate::interpreter::tile_operators::test_helpers::{
            ProjectionSpyOp, ints_by_position, paths_guard,
        };
        let point = |k| Predicate::point(Value::index(k));
        let tiling = Tiling::data_function(
            Extent::all_indices(),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let outer = ProjectionSpyOp::new(ints_by_position(&[5, 6], true), tiling.clone()).0;
        let mut inner = ints_by_position(&[10, 20], false);
        let Tile::DataFunction {
            domain_predicate, ..
        } = &mut inner
        else {
            unreachable!()
        };
        *domain_predicate = point(0);
        let (inner, pulls, releases) = ProjectionSpyOp::new(inner, tiling.clone());
        let product = Arc::new(Product::values_at(
            Arc::new(outer),
            Arc::new(inner),
            CurryLevel::new(1),
            1,
            InnerSide::CrossProduct,
        ));
        let all = product.tiling().universal_guard();
        let producer =
            product.subscribe(all.clone(), Box::new(|| {}), &mut SubscribeContext::new());
        let out = producer.get(all.clone());
        assert_eq!(*pulls.read().unwrap(), [tiling.universal_guard()]);
        assert_eq!(
            out.values_at(CurryLevel::new(2)),
            &Tile::tuple(vec![
                Tile::Scalar(ColumnValue::ints(vec![5, 5, 6, 6])),
                Tile::Scalar(ColumnValue::ints(vec![10, 20, 10, 20])),
            ])
        );
        let whole = out.completion_at(CurryLevel::OUTERMOST);
        let complete = out.completion_at(CurryLevel::new(1));
        for row in [0, 1] {
            assert!(!whole.contains(&Value::index(row)));
            assert!(complete.contains_path(&[Value::index(row), Value::index(0)]));
            assert!(!complete.contains_path(&[Value::index(row), Value::index(1)]));
        }
        let first = paths_guard(Predicate::qualified(point(0), point(0)));
        producer.release(first);
        let mut after = producer.get(all.clone());
        after.compact();
        let paths = after.paths_predicate(CurryLevel::new(1));
        assert!(!paths.contains_path(&[Value::index(0), Value::index(0)]));
        assert!(paths.contains_path(&[Value::index(1), Value::index(0)]));
        producer.release(TileGuard::Function(FunctionGuard::Domain(point(0))));
        assert!(releases.read().unwrap().is_empty());
        producer.release(all);
        assert_eq!(*releases.read().unwrap(), [tiling.universal_guard()]);
    }

    /// At depth two each row pairs with every value of every collection its own collection holds,
    /// and both inner levels keep their keys.
    #[test]
    fn product_per_row_values_at_depth_two_pairs_each_row_beneath_two_levels() {
        let uint = || Extent::UInt;
        let int = || Extent::Base(BaseType::Int);
        let outer = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![100, 200]))),
            Predicate::True,
            BitSet::new(),
        );
        let outer_tiling = Tiling::data_function(uint(), Tiling::cells(int()));
        // The input delivers row 1 first. Row 0 has an empty group between its two nonempty groups.
        let inner = Tile::data_function(
            Tile::from_uints(vec![1, 0]),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::from_uints(vec![0, 0, 1, 2]),
                Box::new(Tile::grouped(
                    vec![0, 2, 4, 4],
                    Tile::from_uints(vec![0, 1, 0, 1, 0]),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 11, 7, 8, 9]))),
                    Predicate::True,
                    BitSet::new(),
                )),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let inner_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int()))),
        );
        let product = Arc::new(Product::values_at(
            Arc::new(Constant::collection(outer, outer_tiling)),
            Arc::new(Constant::collection(inner, inner_tiling)),
            CurryLevel::new(1),
            2,
            InnerSide::RowAligned,
        ));
        let out_tiling = product.tiling().clone();
        let mut cx = SubscribeContext::new();
        let mut producer =
            product
                .clone()
                .subscribe(out_tiling.universal_guard(), Box::new(|| {}), &mut cx);
        let out = producer.read_in_pipeline(out_tiling.universal_guard());
        let Tile::DataFunction { codomain, .. } = &out else {
            panic!("Product tiles as a collection of collections, got {out:?}")
        };
        let Tile::DataFunction {
            row_starts: key_starts,
            domain: keys,
            codomain: collections,
            ..
        } = codomain.as_ref()
        else {
            panic!("the first paired level is a collection")
        };
        assert_eq!(key_starts, &vec![0, 3]);
        assert_eq!(keys.as_ref(), &Tile::from_uints(vec![0, 1, 2, 0]));
        let Tile::DataFunction {
            row_starts: position_starts,
            domain: positions,
            codomain: pairs,
            ..
        } = collections.as_ref()
        else {
            panic!("the second paired level is a collection")
        };
        assert_eq!(position_starts, &vec![0, 2, 2, 3]);
        assert_eq!(
            positions.as_ref(),
            &Tile::from_uints(vec![0, 1, 0, 0, 1]),
            "the second level keeps each collection's own keys"
        );
        let Tile::Record { fields, .. } = pairs.as_ref() else {
            panic!("a pair is a record of the row's value and a value two levels down")
        };
        assert_eq!(
            fields[&tuple_field(0)],
            Tile::Scalar(ColumnValue::ints(vec![100, 100, 100, 200, 200]))
        );
        assert_eq!(
            fields[&tuple_field(1)],
            Tile::Scalar(ColumnValue::ints(vec![7, 8, 9, 10, 11]))
        );
    }

    #[rstest::rstest]
    #[case::scalar(false)]
    #[case::record_with_tuple(true)]
    fn product_per_row_values_at_depth_three_keeps_empty_groups(#[case] record: bool) {
        let uint = || Extent::UInt;
        let int = || Extent::Base(BaseType::Int);
        let ints = |values| Tile::Scalar(ColumnValue::ints(values));
        let with_price_and_details = |prices, details| Tile::Record {
            fields: [("price".into(), prices), ("details".into(), details)].into(),
            absent: HashMap::new(),
        };
        let details = |values, quantities, absent_rows: &[usize]| Tile::Record {
            fields: [
                (tuple_field(0), ints(values)),
                (tuple_field(1), Tile::from_uints(quantities)),
            ]
            .into(),
            absent: [(
                tuple_field(0),
                BitSet::from_iter(absent_rows.iter().copied()),
            )]
            .into(),
        };
        let (outer_values, element) = if record {
            (
                with_price_and_details(
                    ints(vec![100, 200, 300]),
                    details(vec![20, 30], vec![1, 2, 3], &[0]),
                ),
                Tiling::Record(
                    [
                        ("price".into(), Tiling::cells(int())),
                        (
                            "details".into(),
                            Tiling::tuple(&[Tiling::cells(int()), Tiling::cells(uint())]),
                        ),
                    ]
                    .into(),
                ),
            )
        } else {
            (ints(vec![100, 200, 300]), Tiling::cells(int()))
        };
        let outer = Tile::data_function(
            Tile::from_uints(vec![0, 1, 2]),
            Box::new(outer_values),
            Predicate::True,
            BitSet::new(),
        );
        let outer_tiling = Tiling::data_function(uint(), element);
        // Row 1 has no groups, group 1 has no subgroups, and subgroup 6 has no members.
        // Deliver the input rows in reverse order to exercise the per-row lookup.
        let grouped = |starts, keys, values| {
            Tile::grouped(
                starts,
                Tile::from_uints(keys),
                Box::new(values),
                Predicate::True,
                BitSet::new(),
            )
        };
        let members = grouped(
            vec![0, 2, 4, 4],
            vec![40, 41, 0, 1, 3],
            Tile::Scalar(ColumnValue::ints(vec![10, 11, 7, 8, 9])),
        );
        let subgroups = grouped(vec![0, 1, 3, 3], vec![30, 5, 6, 7], members);
        let groups = grouped(vec![0, 1, 1], vec![20, 0, 1, 2], subgroups);
        let inner = Tile::data_function(
            Tile::from_uints(vec![2, 1, 0]),
            Box::new(groups),
            Predicate::True,
            BitSet::new(),
        );
        let inner_tiling = (0..4).fold(Tiling::cells(int()), |value, _| {
            Tiling::data_function(uint(), value)
        });
        let product = Arc::new(Product::values_at(
            Arc::new(Constant::collection(outer, outer_tiling)),
            Arc::new(Constant::collection(inner, inner_tiling)),
            CurryLevel::new(1),
            3,
            InnerSide::RowAligned,
        ));
        let guard = product.tiling().universal_guard();
        let mut cx = SubscribeContext::new();
        let mut producer = product.subscribe(guard.clone(), Box::new(|| {}), &mut cx);
        let out = producer.read_in_pipeline(guard);
        let mut level = &out;
        for (starts, keys) in [
            (&[0][..], &[0, 1, 2][..]),
            (&[0, 3, 3], &[0, 1, 2, 20]),
            (&[0, 2, 2, 3], &[5, 6, 7, 30]),
            (&[0, 2, 2, 3], &[0, 1, 3, 40, 41]),
        ] {
            let Tile::DataFunction {
                row_starts,
                domain,
                codomain,
                ..
            } = level
            else {
                panic!("each level before the pairs is a collection");
            };
            assert_eq!(row_starts, starts);
            assert_eq!(domain.as_ref(), &Tile::from_uints(keys.to_vec()));
            level = codomain;
        }
        let Tile::Record { fields, .. } = level else {
            panic!("each leaf pairs the row's value and the collection's member");
        };
        let prices = ints(vec![100, 100, 100, 300, 300]);
        let expected = if record {
            with_price_and_details(
                prices,
                details(vec![30, 30], vec![1, 1, 1, 3, 3], &[0, 1, 2]),
            )
        } else {
            prices
        };
        assert_eq!(fields[&tuple_field(0)], expected);
        assert_eq!(
            fields[&tuple_field(1)],
            Tile::Scalar(ColumnValue::ints(vec![7, 8, 9, 10, 11]))
        );
    }

    /// A release of some of a row's pairs names keys of that row's inner collection, so it
    /// reaches the inner side, and leaves the outer row standing.
    #[test]
    fn product_per_row_releases_part_of_a_row_to_the_inner_side() {
        let uint = || Extent::UInt;
        let int = || Extent::Base(BaseType::Int);
        let outer_tiling = Tiling::data_function(uint(), Tiling::cells(int()));
        let outer = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![100]))),
            Predicate::True,
            BitSet::new(),
        );
        let inner_tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int())));
        let inner = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![0, 1]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![7, 8]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let out_tiling = outer_tiling.append_level(
            uint(),
            Tiling::tuple(&[Tiling::cells(int()), Tiling::cells(uint())]),
        );
        let mut producer = ProductProducer {
            base: ProducerBase::unowned(ProductProducer::alloc_id(), &out_tiling),
            outer: Box::new(TestTileProducer::new(outer, outer_tiling)),
            inner: Box::new(TestTileProducer::new(inner, inner_tiling)),
            level: CurryLevel::OUTERMOST,
            empty_level: out_tiling.empty_at_no_rows(),
            side: InnerSide::RowAligned,
            second: Paired::Key,
        };
        let _ = producer.read_in_pipeline(out_tiling.universal_guard());
        let first_pair = TileGuard::Function(FunctionGuard::Codomain(Box::new(
            TileGuard::Function(FunctionGuard::Domain(Predicate::qualified(
                Predicate::point(Value::UInt(0)),
                Predicate::point(Value::UInt(0)),
            ))),
        )));
        producer.release(first_pair.clone());
        assert_eq!(producer.inner.obsolete_guard(), first_pair);
        assert!(
            producer.outer.obsolete_guard().is_empty(),
            "the row still has a pair: {:?}",
            producer.outer.obsolete_guard()
        );
    }

    /// At depth two a release of one pair names a row, a key and a position, all of which the
    /// inner side holds, so the release reaches the inner side whole.
    #[test]
    fn product_per_row_at_depth_two_releases_one_pair_to_the_inner_side() {
        let uint = || Extent::UInt;
        let int = || Extent::Base(BaseType::Int);
        let outer_tiling = Tiling::data_function(uint(), Tiling::cells(int()));
        let outer = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![100]))),
            Predicate::True,
            BitSet::new(),
        );
        let inner_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int()))),
        );
        let inner = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![0]),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::from_uints(vec![0, 1]),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![7, 8]))),
                    Predicate::True,
                    BitSet::new(),
                )),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let out_tiling = outer_tiling.append_level(
            uint(),
            Tiling::data_function(
                uint(),
                Tiling::tuple(&[Tiling::cells(int()), Tiling::cells(int())]),
            ),
        );
        let mut producer = ProductProducer {
            base: ProducerBase::unowned(ProductProducer::alloc_id(), &out_tiling),
            outer: Box::new(TestTileProducer::new(outer, outer_tiling)),
            inner: Box::new(TestTileProducer::new(inner, inner_tiling)),
            level: CurryLevel::OUTERMOST,
            empty_level: out_tiling.empty_at_no_rows(),
            side: InnerSide::RowAligned,
            second: Paired::Value { depth: 2 },
        };
        let _ = producer.read_in_pipeline(out_tiling.universal_guard());
        let first_pair = TileGuard::Function(FunctionGuard::Codomain(Box::new(
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
                FunctionGuard::Domain(Predicate::qualified(
                    Predicate::qualified(
                        Predicate::point(Value::UInt(0)),
                        Predicate::point(Value::UInt(0)),
                    ),
                    Predicate::point(Value::UInt(0)),
                )),
            )))),
        )));
        producer.release(first_pair.clone());
        assert_eq!(producer.inner.obsolete_guard(), first_pair);
        assert!(
            producer.outer.obsolete_guard().is_empty(),
            "the row still has a pair: {:?}",
            producer.outer.obsolete_guard()
        );
    }

    /// At depth two the levels beneath the paired one state nothing of a row the outer side has
    /// not paired: the inner side's statement of row 2's positions would release pairs before
    /// they exist.
    #[test]
    fn product_per_row_at_depth_two_states_only_paired_rows_beneath() {
        let outer = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![100]))),
            Predicate::True,
            BitSet::new(),
        );
        let row_two = Predicate::qualified(
            Predicate::qualified(Predicate::point(Value::UInt(2)), Predicate::True),
            Predicate::True,
        );
        let inner = Tile::data_function(
            Tile::from_uints(vec![0, 2]),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::from_uints(vec![0, 0]),
                Box::new(Tile::grouped(
                    vec![0, 1],
                    Tile::from_uints(vec![0, 0]),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![7, 9]))),
                    row_two.clone(),
                    BitSet::new(),
                )),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let out = pair_one_level(&outer, &inner, Paired::Value { depth: 2 });
        let Tile::DataFunction { codomain, .. } = &out else {
            panic!("Product tiles as a collection of collections, got {out:?}")
        };
        let Tile::DataFunction {
            codomain: collections,
            ..
        } = codomain.as_ref()
        else {
            panic!("the paired level is a collection")
        };
        let Tile::DataFunction {
            domain_predicate, ..
        } = collections.as_ref()
        else {
            panic!("the level beneath it is a collection")
        };
        assert!(
            domain_predicate.intersect(&row_two).is_false(),
            "nothing beneath an unpaired row is stated complete: {domain_predicate:?}"
        );
    }

    /// Beneath standing levels a path is complete where both sides call it complete, each
    /// counting what the levels above say. The outer side settles the standing key 0 at the
    /// outermost level and states nothing one level down; the inner side settles `[0, 0]` one
    /// level down. Both are complete at `[0, 0]`, so the output says so there.
    #[test]
    fn product_beneath_standing_levels_reads_each_sides_closure() {
        let uint = || Extent::UInt;
        let int = || Extent::Base(BaseType::Int);
        let single = |codomain: Tile, stated: Predicate| {
            Tile::grouped(
                vec![0],
                Tile::from_uints(vec![0]),
                Box::new(codomain),
                stated,
                BitSet::new(),
            )
        };
        let outer_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int()))),
        );
        let outer = single(
            single(
                single(Tile::Scalar(ColumnValue::ints(vec![100])), Predicate::True),
                Predicate::False,
            ),
            Predicate::True,
        );
        let inner_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(
                uint(),
                Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int()))),
            ),
        );
        let inner = single(
            single(
                single(
                    single(Tile::Scalar(ColumnValue::ints(vec![7])), Predicate::True),
                    Predicate::True,
                ),
                Predicate::True,
            ),
            Predicate::False,
        );
        let out_tiling = outer_tiling.append_level(
            uint(),
            Tiling::tuple(&[Tiling::cells(int()), Tiling::cells(uint())]),
        );
        let mut producer = ProductProducer {
            base: ProducerBase::unowned(ProductProducer::alloc_id(), &out_tiling),
            outer: Box::new(TestTileProducer::new(outer, outer_tiling)),
            inner: Box::new(TestTileProducer::new(inner, inner_tiling)),
            level: CurryLevel::new(2),
            empty_level: out_tiling.values_at(CurryLevel::new(2)).empty_at_no_rows(),
            side: InnerSide::RowAligned,
            second: Paired::Key,
        };
        let out = producer.read_in_pipeline(out_tiling.universal_guard());
        let Tile::DataFunction {
            domain_predicate, ..
        } = out.values_at(CurryLevel::new(1))
        else {
            panic!("a standing level, got {out:?}")
        };
        assert!(
            domain_predicate.contains_path(&[Value::UInt(0), Value::UInt(0)]),
            "both sides are complete at [0, 0]: {out:?}"
        );
    }

    #[test]
    fn nested_product_pairs_only_shared_parents_and_preserves_partial_outer_values() {
        let uint = Extent::UInt;
        let collection = |values| Tiling::data_function(uint.clone(), values);
        let value = collection(Tiling::cells(uint.clone()));
        let input_tiling = collection(collection(value.clone()));
        let level = CurryLevel::new(1);
        let output = level_beneath(
            &input_tiling,
            level.index(),
            uint.clone(),
            Tiling::tuple(&[value, Tiling::cells(uint.clone())]),
        );

        // Each parent has row 7. Its collection contains an item whose key is the parent.
        let input = |parents: &[u64], complete| {
            let group = |keys, values| {
                Tile::grouped(
                    (0..parents.len()).collect(),
                    Tile::from_uints(keys),
                    Box::new(values),
                    Predicate::False,
                    BitSet::new(),
                )
            };
            Tile::data_function(
                Tile::from_uints(parents.to_vec()),
                Box::new(group(
                    vec![7; parents.len()],
                    group(parents.to_vec(), Tile::from_uints(parents.to_vec())),
                )),
                complete,
                BitSet::new(),
            )
        };
        let read = |inner_parents: &[u64]| {
            let outer = input(&[0, 1, 2], Predicate::point(Value::UInt(1)));
            let inner = input(inner_parents, Predicate::True);
            let mut product = ProductProducer {
                base: ProducerBase::unowned(ProductProducer::alloc_id(), &output),
                outer: Box::new(TestTileProducer::new(outer, input_tiling.clone())),
                inner: Box::new(TestTileProducer::new(inner, input_tiling.clone())),
                level,
                empty_level: output.values_at(level).empty_at_no_rows(),
                side: InnerSide::RowAligned,
                second: Paired::Key,
            };
            product.read_in_pipeline(output.universal_guard())
        };
        let pairs = CurryLevel::new(2);
        let path = |parent, item| vec![Value::UInt(parent), Value::UInt(7), Value::UInt(item)];
        // Parent 1 occurs at different positions in the two inputs. Its outer value is
        // closed; parent 2's outer collection may grow, even though its inner side is closed.
        let overlap = read(&[1, 2, 3]);
        assert_eq!(overlap.paths_at(pairs), vec![path(1, 1), path(2, 2)]);
        let complete = overlap.completion_at(pairs);
        assert!(complete.contains_path(&path(1, 99)));
        assert!(!complete.contains_path(&path(2, 2)));

        let disjoint = read(&[3, 4, 5]);
        assert!(disjoint.paths_at(pairs).is_empty());
        let complete = disjoint.completion_at(pairs);
        assert!(complete.contains_path(&path(1, 99)));
        assert!(!complete.contains_path(&path(2, 99)));
    }

    /// A row whose inner collection is still arriving is paired with what it holds and not
    /// called complete: the outer side calls row 0 complete, but the inner side has delivered
    /// one key of row 0's collection and calls nothing complete, so more of it may follow.
    #[test]
    fn product_per_row_keeps_a_row_open_while_its_inner_collection_grows() {
        let uint = || Extent::UInt;
        let int = || Extent::Base(BaseType::Int);
        let outer_tiling = Tiling::data_function(uint(), Tiling::cells(int()));
        let outer = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![100]))),
            Predicate::True,
            BitSet::new(),
        );
        let inner_tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int())));
        let inner = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![0]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![7]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let out_tiling = outer_tiling.append_level(
            uint(),
            Tiling::tuple(&[Tiling::cells(int()), Tiling::cells(uint())]),
        );
        let mut producer = ProductProducer {
            base: ProducerBase::unowned(ProductProducer::alloc_id(), &out_tiling),
            outer: Box::new(TestTileProducer::new(outer, outer_tiling)),
            inner: Box::new(TestTileProducer::new(inner, inner_tiling)),
            level: CurryLevel::OUTERMOST,
            empty_level: out_tiling.empty_at_no_rows(),
            side: InnerSide::RowAligned,
            second: Paired::Key,
        };
        let out = producer.read_in_pipeline(out_tiling.universal_guard());
        assert!(
            !out.is_empty(),
            "the key row 0 holds is paired already: {out:?}"
        );
        let Tile::DataFunction {
            domain_predicate, ..
        } = &out
        else {
            panic!("Product tiles as a collection, got {out:?}")
        };
        assert!(
            !domain_predicate.contains(&Value::UInt(0)),
            "row 0's inner collection is still arriving, so row 0 is not complete: \
             {domain_predicate:?}"
        );
    }

    /// Both sides state row 0 complete under every enclosing row and hold it under enclosing row
    /// 0 alone. The product states row 0 complete under every enclosing row too, including those
    /// neither side holds, so a pull at row 0 is released whole.
    #[test]
    fn product_states_rows_complete_under_enclosing_rows_neither_side_holds() {
        let uint = || Extent::UInt;
        let int = || Extent::Base(BaseType::Int);
        let outer_tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int())));
        let outer = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![0]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![1]))),
                Predicate::point(Value::UInt(0)),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let inner_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int()))),
        );
        let inner = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![0]),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::from_uints(vec![0]),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![7]))),
                    Predicate::True,
                    BitSet::new(),
                )),
                Predicate::point(Value::UInt(0)),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let out_tiling = outer_tiling.append_level(
            uint(),
            Tiling::tuple(&[Tiling::cells(int()), Tiling::cells(uint())]),
        );
        let mut producer = ProductProducer {
            base: ProducerBase::unowned(ProductProducer::alloc_id(), &out_tiling),
            outer: Box::new(TestTileProducer::new(outer, outer_tiling)),
            inner: Box::new(TestTileProducer::new(inner, inner_tiling)),
            level: CurryLevel::new(1),
            empty_level: out_tiling.empty_at_no_rows(),
            side: InnerSide::RowAligned,
            second: Paired::Key,
        };
        let row_zero = TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
            FunctionGuard::Domain(Predicate::point(Value::UInt(0))),
        ))));
        let out = producer.read_in_pipeline(row_zero.clone());
        assert!(
            guard_covers(&out.to_guard(), &row_zero),
            "both sides state row 0 complete under every enclosing row: {out:?}"
        );
    }

    /// A row is complete only where its inner side calls the row complete, not where it calls
    /// the keys it holds complete: the inner side has settled the one key of row 0's collection
    /// it delivered, and row 0 may still gain another.
    #[test]
    fn product_per_row_keeps_a_row_open_whose_delivered_keys_are_settled() {
        let uint = || Extent::UInt;
        let int = || Extent::Base(BaseType::Int);
        let outer_tiling = Tiling::data_function(uint(), Tiling::cells(int()));
        let outer = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![100]))),
            Predicate::True,
            BitSet::new(),
        );
        let inner_tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int())));
        let inner = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![0]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![7]))),
                Predicate::qualified(
                    Predicate::point(Value::UInt(0)),
                    Predicate::point(Value::UInt(0)),
                ),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let out_tiling = outer_tiling.append_level(
            uint(),
            Tiling::tuple(&[Tiling::cells(int()), Tiling::cells(uint())]),
        );
        let mut producer = ProductProducer {
            base: ProducerBase::unowned(ProductProducer::alloc_id(), &out_tiling),
            outer: Box::new(TestTileProducer::new(outer, outer_tiling)),
            inner: Box::new(TestTileProducer::new(inner, inner_tiling)),
            level: CurryLevel::OUTERMOST,
            empty_level: out_tiling.empty_at_no_rows(),
            side: InnerSide::RowAligned,
            second: Paired::Key,
        };
        let out = producer.read_in_pipeline(out_tiling.universal_guard());
        assert!(
            !out.is_empty(),
            "the key row 0 holds is paired already: {out:?}"
        );
        let Tile::DataFunction {
            domain_predicate, ..
        } = &out
        else {
            panic!("Product tiles as a collection, got {out:?}")
        };
        assert!(
            !domain_predicate.contains(&Value::UInt(0)),
            "row 0's inner collection is still arriving, so row 0 is not complete: \
             {domain_predicate:?}"
        );
    }
}

/// `Filter` as a comprehension's guard uses it: `[x for x in xs if p(x)]` keeps the rows of the
/// stream whose boolean answer, read from a predicate stream over the same keys, is true. A
/// worker pulls both at one morsel.
#[cfg(test)]
mod filter_projection_tests {
    use super::*;
    use crate::interpreter::BaseType;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, ProjectionSpy, assert_conforms, indices_between, int_entries, ints_by_position,
        paths_guard,
    };
    use bit_set::BitSet;

    const ROWS: u64 = 8;

    /// `[x for x in xs if x % 2 == 0]` over `xs = [0, 10, 20, …]`, the predicate stream holding
    /// the answer at each position: even positions pass.
    fn keep_even_positions() -> (FilterProducer, GuardLog, GuardLog) {
        let values: Vec<i64> = (0..ROWS as i64).map(|i| 10 * i).collect();
        let in_tiling = Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let answers = Tile::data_function(
            Tile::from_indices(0..ROWS),
            Box::new(Tile::Scalar(ColumnValue::Bools(
                (0..ROWS).map(|i| i % 2 == 0).collect(),
            ))),
            Predicate::True,
            BitSet::new(),
        );
        let pred_tiling = Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::cells(Extent::Base(BaseType::Bool)),
        );
        let (input, input_pulled, _) =
            ProjectionSpy::new(ints_by_position(&values, true), in_tiling.clone());
        let (predicate, predicate_pulled, _) = ProjectionSpy::new(answers, pred_tiling);
        (
            FilterProducer {
                base: ProducerBase::unowned(FilterProducer::alloc_id(), &in_tiling),
                input: Box::new(input),
                predicate: FilterPredicate::Stream(Box::new(predicate)),
                level: CurryLevel::OUTERMOST,
            },
            input_pulled,
            predicate_pulled,
        )
    }

    #[test]
    fn fused_filter_forwards_a_row_once_its_fields_are_released_whole() {
        let keys = Extent::UInt;
        let row_tiling = Tiling::Record(
            [
                ("ok".into(), Tiling::cells(Extent::Base(BaseType::Bool))),
                ("n".into(), Tiling::cells(Extent::Base(BaseType::Int))),
            ]
            .into(),
        );
        let tiling = Tiling::data_function(keys.clone(), Tiling::data_function(keys, row_tiling));
        let row = Predicate::exactly(&[Value::UInt(1), Value::UInt(2)]);
        let cell = TileGuard::Scalar(Predicate::qualified(row.clone(), Predicate::True));
        let none = || TileGuard::Scalar(Predicate::False);
        let fields = |ok: TileGuard, n: TileGuard| {
            CurryLevel::new(2).wrap_guard(TileGuard::Record(
                [("ok".into(), ok), ("n".into(), n)].into(),
            ))
        };
        let key = CurryLevel::new(1).wrap_guard(TileGuard::Function(FunctionGuard::Domain(row)));
        let row_extent = Extent::Record(
            [
                ("ok".into(), Extent::Base(BaseType::Bool)),
                ("n".into(), Extent::Base(BaseType::Int)),
            ]
            .into(),
        );
        let reads_ok = crate::interpreter::scalar_expr::fuse_predicate(
            &[crate::ccl::Expr::proj_field("ok")],
            &row_extent,
            &|_| None,
        )
        .expect("a read of a `Bool` is a predicate program")
        .program;
        let filter_over_spy = || {
            let (input, _, released) = ProjectionSpy::new(tiling.empty_tile(), tiling.clone());
            let filter = FilterProducer {
                base: ProducerBase::unowned(FilterProducer::alloc_id(), &tiling),
                input: Box::new(input),
                predicate: FilterPredicate::Program(reads_ok.clone()),
                level: CurryLevel::new(1),
            };
            (filter, released)
        };
        // Either field alone: the predicate still reads `ok` on a later pull, so nothing is
        // forwarded until the other field completes the row, in either order.
        for (first, second) in [
            (fields(cell.clone(), none()), fields(none(), cell.clone())),
            (fields(none(), cell.clone()), fields(cell.clone(), none())),
        ] {
            let (filter, released) = filter_over_spy();
            filter.release(first);
            assert!(released.read().unwrap().is_empty());
            filter.release(second);
            assert_eq!(*released.read().unwrap(), std::slice::from_ref(&key));
        }
        // A release of the whole row goes to the input at once.
        let (filter, released) = filter_over_spy();
        filter.release(key.clone());
        assert_eq!(*released.read().unwrap(), [key]);
    }

    /// A predicate that reads a `Bool` two fields deep is the program of that read, and a deleted
    /// row whose operand has no cell is not read: of keys 0, 1 and 2, key 1 is deleted with no
    /// `f.ok` cell, key 0 holds `true` and key 2 `false`, so only key 0 is kept.
    #[test]
    fn a_fused_filter_reads_a_nested_field_and_skips_a_deleted_row() {
        use crate::ccl::Expr;
        use crate::interpreter::scalar_expr::fuse_predicate;
        use crate::interpreter::tile_operators::test_helpers::ScriptedProducer;

        let inner = Extent::Record([("ok".into(), Extent::Base(BaseType::Bool))].into());
        let extent = Extent::Record(
            [
                ("f".into(), inner),
                ("n".into(), Extent::Base(BaseType::Int)),
            ]
            .into(),
        );
        let tiling = Tiling::data_function(Extent::uint_range(3), Tiling::cells(extent.clone()));
        let reads_f_ok = fuse_predicate(
            &[Expr::proj_field("f"), Expr::proj_field("ok")],
            &extent,
            &|_| None,
        )
        .expect("a read of a nested `Bool` is a predicate program")
        .program;
        let rows = Tile::Record {
            fields: [
                (
                    "f".into(),
                    Tile::Record {
                        fields: [(
                            "ok".into(),
                            Tile::Scalar(ColumnValue::Bools(vec![true, false])),
                        )]
                        .into(),
                        absent: [("ok".into(), [1].into_iter().collect())].into(),
                    },
                ),
                ("n".into(), Tile::from_ints(vec![10, 20, 30])),
            ]
            .into(),
            absent: Default::default(),
        };
        let input = Tile::data_function(
            Tile::from_indices(vec![0, 1, 2]),
            Box::new(rows),
            Predicate::True,
            [1].into_iter().collect(),
        );
        let (input, _) = ScriptedProducer::new(input, tiling.clone());
        let mut filter = FilterProducer {
            base: ProducerBase::unowned(FilterProducer::alloc_id(), &tiling),
            input: Box::new(input),
            predicate: FilterPredicate::Program(reads_f_ok),
            level: CurryLevel::OUTERMOST,
        };
        let answer = filter.read_in_pipeline(tiling.universal_guard());
        assert_eq!(
            answer.row_paths_at(1),
            [vec![Value::index(0)]],
            "{answer:?}"
        );
    }

    #[test]
    fn fused_filters_wait_for_their_operands_at_each_key() {
        use crate::ccl::{Builtin, Expr};
        use crate::interpreter::scalar_expr::{fuse_predicate, fuse_prefix};
        use crate::interpreter::tile_operators::test_helpers::ScriptedProducer;

        let extent = Extent::Record(
            [
                ("ok".into(), Extent::Base(BaseType::Bool)),
                ("n".into(), Extent::Base(BaseType::Int)),
            ]
            .into(),
        );
        let tiling = Tiling::data_function(Extent::uint_range(3), Tiling::cells(extent.clone()));
        let program = fuse_prefix(
            &[Expr::proj_field("ok"), Expr::builtin(Builtin::NotFn)],
            &extent,
            &|_| None,
        )
        .unwrap()
        .program;
        let reads_ok = fuse_predicate(&[Expr::proj_field("ok")], &extent, &|_| None)
            .expect("a read of a `Bool` is a predicate program")
            .program;
        for (predicate, pass) in [
            (FilterPredicate::Program(reads_ok), true),
            (FilterPredicate::Program(program), false),
        ] {
            let input_at = |arrived| {
                let rows = Tile::Record {
                    fields: [
                        (
                            "ok".into(),
                            Tile::Scalar(ColumnValue::Bools(if arrived {
                                vec![pass, pass, !pass]
                            } else {
                                vec![pass, !pass]
                            })),
                        ),
                        ("n".into(), Tile::from_ints(vec![10, 30])),
                    ]
                    .into(),
                    // Key 0 receives its predicate later. Key 1 can pass even without n.
                    absent: if arrived {
                        [("n".into(), [1].into_iter().collect())].into()
                    } else {
                        [
                            ("ok".into(), [0].into_iter().collect()),
                            ("n".into(), [1].into_iter().collect()),
                        ]
                        .into()
                    },
                };
                Tile::data_function(
                    Tile::from_indices(vec![0, 1, 2]),
                    Box::new(rows),
                    Predicate::False,
                    BitSet::new(),
                )
            };
            let waiting = Tile::data_function(
                Tile::from_indices(vec![0, 1, 2]),
                Box::new(Tiling::cells(extent.clone()).empty_at_no_rows()),
                Predicate::False,
                BitSet::new(),
            );
            let (input, next) = ScriptedProducer::new(waiting, tiling.clone());
            let mut filter = FilterProducer {
                base: ProducerBase::unowned(FilterProducer::alloc_id(), &tiling),
                input: Box::new(input),
                predicate,
                level: CurryLevel::OUTERMOST,
            };
            let waiting = filter.read_in_pipeline(tiling.universal_guard());
            assert!(waiting.row_paths_at(1).is_empty());
            assert!(waiting.complete_keys().is_false());
            *next.write().unwrap() = input_at(false);
            let first = filter.read_in_pipeline(tiling.universal_guard());
            assert_eq!(first.row_paths_at(1), [vec![Value::index(1)]]);
            assert!(!first.complete_keys().contains(&Value::index(0)));
            *next.write().unwrap() = input_at(true);
            let later = filter.read_in_pipeline(tiling.universal_guard());
            assert_eq!(
                later.row_paths_at(1),
                [vec![Value::index(0)], vec![Value::index(1)]]
            );
        }
    }

    #[test]
    fn a_fused_predicate_skips_deleted_keys_at_every_level_before_division() {
        use crate::ccl::{ArithmeticKind, BinOpKind, Builtin, CompareKind, Expr, Lit};
        use crate::interpreter::scalar_expr::fuse_prefix;
        use crate::interpreter::tile_operators::test_helpers::TestTileProducer;

        let int = Extent::Base(BaseType::Int);
        let constant = |n: i64| Expr::apply(Expr::lit(Lit::int(n)), Expr::builtin(Builtin::Const));
        let zip = |arms| Expr::apply(Expr::tuple(arms), Expr::builtin(Builtin::Zip));
        let id = || Expr::builtin(Builtin::Id);
        // 10 // d > 1
        let chain = [
            zip(vec![constant(10), id()]),
            Expr::builtin(Builtin::from(BinOpKind::Arithmetic(
                ArithmeticKind::FloorDiv,
            ))),
            zip(vec![id(), constant(1)]),
            Expr::builtin(Builtin::from(BinOpKind::Compare(CompareKind::Greater))),
        ];
        let program = fuse_prefix(&chain, &int, &|_| None).unwrap().program;
        let keys = Extent::UInt;
        let tiling = Tiling::data_function(
            keys.clone(),
            Tiling::data_function(keys, Tiling::cells(int)),
        );
        // The first zero belongs to a deleted parent, the second is itself deleted.
        let inner = Tile::grouped(
            vec![0, 1],
            Tile::from_uints(vec![0, 0, 1, 2]),
            Box::new(Tile::from_ints(vec![0, 0, 2, 20])),
            Predicate::True,
            [1].into_iter().collect(),
        );
        let input = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(inner),
            Predicate::True,
            [0].into_iter().collect(),
        );
        let mut filter = FilterProducer {
            base: ProducerBase::unowned(FilterProducer::alloc_id(), &tiling),
            input: Box::new(TestTileProducer::new(input, tiling.clone())),
            predicate: FilterPredicate::Program(program),
            level: CurryLevel::new(1),
        };
        let answer = filter.read_in_pipeline(tiling.universal_guard());
        assert_eq!(
            answer.row_paths_at(2),
            [vec![Value::UInt(1), Value::UInt(1)]]
        );
        assert_eq!(*answer.deepest_values(), Tile::from_ints(vec![2]));
    }

    #[test]
    fn a_filtered_morsel_keeps_the_passing_rows_and_pulls_both_sides_at_it() {
        let (mut filter, input_pulled, predicate_pulled) = keep_even_positions();
        let morsel = filter.read_in_pipeline(indices_between(2, 5));
        assert_eq!(int_entries(&morsel), [(2, 20), (4, 40)]);
        assert_eq!(
            *input_pulled.read().unwrap_or_else(PoisonError::into_inner),
            [indices_between(2, 5)]
        );
        assert_eq!(
            *predicate_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner),
            [indices_between(2, 5)]
        );
        let Tile::DataFunction {
            domain_predicate, ..
        } = &morsel
        else {
            panic!("a collection")
        };
        let TileGuard::Function(FunctionGuard::Domain(stated)) = indices_between(2, 5) else {
            unreachable!("a morsel is a domain guard")
        };
        assert_eq!(*domain_predicate, stated, "complete over the morsel");
    }

    #[test]
    fn a_filtered_morsel_is_the_whole_pull_cut_to_it() {
        for guard in [indices_between(0, 3), indices_between(5, 40)] {
            assert_conforms(|| Box::new(keep_even_positions().0), guard);
        }
    }

    /// A rejected row is in no consumer's tile, so no guard of the consumer's names it. The
    /// tile states the region it decided, rejected rows included, and a consumer releases that
    /// region, so the input and the predicate both release the rejected positions with it.
    #[test]
    fn releasing_the_stated_region_releases_the_rejected_rows() {
        let values: Vec<i64> = (0..ROWS as i64).map(|i| 10 * i).collect();
        let (mut filter, _, _) = keep_even_positions();
        let (input, _, input_released) = ProjectionSpy::new(
            ints_by_position(&values, true),
            filter.input.tiling().clone(),
        );
        let answers = Tile::data_function(
            Tile::from_indices(0..ROWS),
            Box::new(Tile::Scalar(ColumnValue::Bools(
                (0..ROWS).map(|i| i % 2 == 0).collect(),
            ))),
            Predicate::True,
            BitSet::new(),
        );
        let FilterPredicate::Stream(stream) = &filter.predicate else {
            unreachable!("built with a stream predicate")
        };
        let (predicate, _, predicate_released) =
            ProjectionSpy::new(answers, stream.tiling().clone());
        filter.input = Box::new(input);
        filter.predicate = FilterPredicate::Stream(Box::new(predicate));
        let kept = filter.read_in_pipeline(indices_between(0, ROWS - 1));
        assert_eq!(int_entries(&kept), [(0, 0), (2, 20), (4, 40), (6, 60)]);
        filter.release(kept.to_guard());
        let everything = || indices_between(0, ROWS - 1);
        assert_eq!(
            *input_released
                .read()
                .unwrap_or_else(PoisonError::into_inner),
            [everything()]
        );
        assert_eq!(
            *predicate_released
                .read()
                .unwrap_or_else(PoisonError::into_inner),
            [everything()]
        );
    }

    /// `[x for x in (evens ++ odds) if p(x)]` while the odd arm has decided only `0..=3`: the
    /// union's tile holds the even rows and the odd rows so far, and states `0..=3` complete.
    /// The predicate answers every position. The filter answers for the rows held and states
    /// only `0..=3` complete. The consumer releases what it holds, `0..=3` and row 6, and the
    /// rows that arrive afterwards are filtered by the predicate's answers for them.
    #[test]
    fn rows_a_union_delivers_late_are_filtered_and_complete_only_where_the_input_is() {
        use crate::interpreter::tile_operators::test_helpers::ScriptedProducer;

        let column = |keys: Vec<u64>, decided: Predicate, value: fn(u64) -> Value| {
            let values = keys.iter().map(|&key| value(key)).collect::<Vec<_>>();
            let codomain = match values.first() {
                Some(Value::Bool(_)) => Tile::Scalar(ColumnValue::Bools(
                    values
                        .iter()
                        .map(|v| matches!(v, Value::Bool(true)))
                        .collect(),
                )),
                _ => Tile::Scalar(ColumnValue::from_int_values(
                    values
                        .iter()
                        .map(|v| match v {
                            Value::Int(i) => i.clone(),
                            other => panic!("an int or a bool, got {other:?}"),
                        })
                        .collect(),
                )),
            };
            Tile::data_function(
                Tile::from_indices(keys),
                Box::new(codomain),
                decided,
                BitSet::new(),
            )
        };
        let value = |key: u64| Value::int(10 * key as i64);
        // Positions 1, 4 and 7 fail.
        let answer = |key: u64| Value::Bool(key % 3 != 1);
        let TileGuard::Function(FunctionGuard::Domain(through_3)) = indices_between(0, 3) else {
            unreachable!("keys_between names a key region")
        };
        let TileGuard::Function(FunctionGuard::Domain(from_4)) = indices_between(4, ROWS - 1)
        else {
            unreachable!("keys_between names a key region")
        };

        let in_tiling = Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let pred_tiling = Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::cells(Extent::Base(BaseType::Bool)),
        );
        let (input, input_cell) = ScriptedProducer::new(
            column(vec![0, 1, 2, 3, 4, 6], through_3.clone(), value),
            in_tiling.clone(),
        );
        let (predicate, predicate_cell) = ScriptedProducer::new(
            column((0..ROWS).collect(), Predicate::True, answer),
            pred_tiling,
        );
        let mut filter = FilterProducer {
            base: ProducerBase::unowned(FilterProducer::alloc_id(), &in_tiling),
            input: Box::new(input),
            predicate: FilterPredicate::Stream(Box::new(predicate)),
            level: CurryLevel::OUTERMOST,
        };

        let first = filter.read_in_pipeline(indices_between(0, ROWS - 1));
        assert_eq!(int_entries(&first), [(0, 0), (2, 20), (3, 30), (6, 60)]);
        let Tile::DataFunction {
            domain_predicate, ..
        } = &first
        else {
            panic!("a collection, got {first:?}")
        };
        assert_eq!(
            *domain_predicate, through_3,
            "positions 5 and 7 have not arrived, so only the input's decided prefix is complete"
        );

        filter.release(first.to_guard());
        *input_cell.write().unwrap_or_else(PoisonError::into_inner) =
            column(vec![4, 5, 7], from_4.clone(), value);
        *predicate_cell
            .write()
            .unwrap_or_else(PoisonError::into_inner) =
            column(vec![4, 5, 7], Predicate::True, answer);
        let second = filter.read_in_pipeline(indices_between(0, ROWS - 1));
        assert_eq!(int_entries(&second), [(5, 50)]);
        let Tile::DataFunction {
            domain_predicate, ..
        } = &second
        else {
            panic!("a collection, got {second:?}")
        };
        assert_eq!(*domain_predicate, from_4);
    }

    #[test]
    fn nothing_filters_nothing() {
        let (filter, input_pulled, predicate_pulled) = keep_even_positions();
        let nothing = filter.tiling().empty_guard();
        assert_eq!(filter.get(nothing), filter.tiling().empty_tile());
        assert!(
            input_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
                && predicate_pulled
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .is_empty()
        );
    }

    /// The keys `1 ↦ [10, 20]` and `2 ↦ [10, 30]` over `values`, both levels stated complete.
    fn two_levels(values: Tile) -> Tile {
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![1, 2])),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::Scalar(ColumnValue::UInts(vec![10, 20, 10, 30])),
                Box::new(values),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        )
    }

    fn two_level_tiling(values: BaseType) -> Tiling {
        Tiling::data_function(
            Extent::UInt,
            Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(values))),
        )
    }

    /// A filter at the inner keys of [`two_levels`], valued `100` to `400`, keeping `(1, 10)` and
    /// `(2, 30)`: a loop body's condition over each position of a nested loop.
    fn keep_two_paths() -> FilterProducer {
        let tiling = two_level_tiling(BaseType::Int);
        let (input, _, _) = ProjectionSpy::new(
            two_levels(Tile::Scalar(ColumnValue::ints(vec![100, 200, 300, 400]))),
            tiling.clone(),
        );
        let (predicate, _, _) = ProjectionSpy::new(
            two_levels(Tile::Scalar(ColumnValue::Bools(vec![
                true, false, false, true,
            ]))),
            two_level_tiling(BaseType::Bool),
        );
        FilterProducer {
            base: ProducerBase::unowned(FilterProducer::alloc_id(), &tiling),
            input: Box::new(input),
            predicate: FilterPredicate::Stream(Box::new(predicate)),
            level: CurryLevel::new(1),
        }
    }

    /// A filter pulled at paths of its masked level answers what the whole answer cut to them
    /// answers: one path it keeps, and paths of two rows, one kept and one dropped.
    #[test]
    fn a_filter_pulled_at_paths_of_its_level_answers_a_projection_of_them() {
        let point = |k: u64| Predicate::point(Value::UInt(k));
        for paths in [
            Predicate::qualified(point(1), point(10)),
            Predicate::qualified(point(1), point(20))
                .union(&Predicate::qualified(point(2), point(30))),
        ] {
            assert_conforms(|| Box::new(keep_two_paths()), paths_guard(paths));
        }
    }

    /// [`two_levels`] with the positions `0` and `1` beneath each of its paths, over `values`.
    fn three_levels(values: Tile) -> Tile {
        two_levels(Tile::grouped(
            vec![0, 2, 4, 6],
            Tile::Scalar(ColumnValue::UInts(vec![0, 1, 0, 1, 0, 1, 0, 1])),
            Box::new(values),
            Predicate::True,
            BitSet::new(),
        ))
    }

    /// A filter at the innermost level of [`three_levels`] pulled at paths of the level above it:
    /// both sides are pulled there, and each path's positions are masked.
    #[test]
    fn a_filter_pulled_at_paths_above_its_level_answers_a_projection_of_them() {
        let level = |inner: Tiling| Tiling::data_function(Extent::UInt, inner);
        let tiling = level(level(level(Tiling::cells(Extent::UInt))));
        let make = || {
            let (input, _, _) = ProjectionSpy::new(
                three_levels(Tile::Scalar(ColumnValue::UInts((1..=8).collect()))),
                tiling.clone(),
            );
            let (predicate, _, _) = ProjectionSpy::new(
                three_levels(Tile::Scalar(ColumnValue::Bools(
                    [true, false, false, true, true, true, false, false].to_vec(),
                ))),
                level(level(level(Tiling::cells(Extent::Base(BaseType::Bool))))),
            );
            Box::new(FilterProducer {
                base: ProducerBase::unowned(FilterProducer::alloc_id(), &tiling),
                input: Box::new(input),
                predicate: FilterPredicate::Stream(Box::new(predicate)),
                level: CurryLevel::new(2),
            }) as Box<dyn TileProducer>
        };
        let point = |k: u64| Predicate::point(Value::UInt(k));
        let paths = Predicate::qualified(point(1), point(20))
            .union(&Predicate::qualified(point(2), point(30)));
        assert!(!make().restates().refuses(CurryLevel::new(1)));
        assert_conforms(make, paths_guard(paths));
    }

    /// A collection predicate holds no level beneath the masked one, so the filter refuses a
    /// projection there; a function predicate masks the outermost keys and keeps every level.
    #[test]
    fn a_filter_restates_the_levels_its_predicate_holds() {
        let filter = keep_two_paths();
        assert!(!filter.restates().refuses(CurryLevel::new(1)));
        assert!(filter.restates().refuses(CurryLevel::new(2)));
        assert_eq!(
            filter.input_level("predicate", CurryLevel::new(1)),
            Some(CurryLevel::new(1))
        );
        let tiling = two_level_tiling(BaseType::Int);
        let (input, _, _) = ProjectionSpy::new(tiling.empty_tile(), tiling.clone());
        let (predicate, _, _) = ProjectionSpy::new(
            Tile::Scalar(ColumnValue::Bools(vec![true])),
            Tiling::cells(Extent::Base(BaseType::Bool)),
        );
        let by_function = FilterProducer {
            base: ProducerBase::unowned(FilterProducer::alloc_id(), &tiling),
            input: Box::new(input),
            predicate: FilterPredicate::Stream(Box::new(predicate)),
            level: CurryLevel::OUTERMOST,
        };
        assert!(matches!(by_function.restates(), Restates::Every));
        assert_eq!(
            by_function.input_level("predicate", CurryLevel::new(1)),
            None
        );
        assert_eq!(
            by_function.input_level("input", CurryLevel::new(1)),
            Some(CurryLevel::new(1))
        );
    }
}

/// `Restrict` as the head of a filtered iteration uses it: `iterate ▷ (p ▷ restrict)` keeps the
/// positions a predicate stream passes, and a worker pulls the predicate at one morsel.
#[cfg(test)]
mod restrict_projection_tests {
    use super::*;
    use crate::interpreter::BaseType;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, ProjectionSpy, assert_conforms, indices_between,
    };
    use bit_set::BitSet;

    const ROWS: u64 = 8;

    /// The positions whose predicate answer is true: every third position.
    fn every_third() -> (RestrictProducer, GuardLog) {
        let answers = Tile::data_function(
            Tile::from_indices(0..ROWS),
            Box::new(Tile::Scalar(ColumnValue::Bools(
                (0..ROWS).map(|i| i % 3 == 0).collect(),
            ))),
            Predicate::True,
            BitSet::new(),
        );
        let pred_tiling = Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::cells(Extent::Base(BaseType::Bool)),
        );
        let out = Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (predicate, pulled, _) = ProjectionSpy::new(answers, pred_tiling);
        (
            RestrictProducer {
                base: ProducerBase::unowned(RestrictProducer::alloc_id(), &out),
                predicate: Box::new(predicate),
            },
            pulled,
        )
    }

    /// The keys a consumer sees: those the tile does not mark deleted.
    fn live_keys(tile: &Tile) -> Vec<u64> {
        let Tile::DataFunction {
            domain, deleted, ..
        } = tile
        else {
            panic!("a collection of positions, got {tile:?}")
        };
        test_helpers::key_positions(domain)
            .into_iter()
            .enumerate()
            .filter(|(row, _)| !deleted.contains(*row))
            .map(|(_, key)| key)
            .collect()
    }

    #[test]
    fn a_restricted_morsel_keeps_the_passing_positions_and_pulls_the_predicate_at_it() {
        let (mut restrict, pulled) = every_third();
        let morsel = restrict.read_in_pipeline(indices_between(2, 7));
        assert_eq!(live_keys(&morsel), [3, 6]);
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [indices_between(2, 7)]
        );
    }

    #[test]
    fn a_restricted_morsel_is_the_whole_pull_cut_to_it() {
        for guard in [indices_between(0, 3), indices_between(4, 30)] {
            assert_conforms(|| Box::new(every_third().0), guard);
        }
    }

    #[test]
    fn nothing_restricts_nothing() {
        let (restrict, pulled) = every_third();
        let nothing = restrict.tiling().empty_guard();
        assert_eq!(restrict.get(nothing), restrict.tiling().empty_tile());
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }
}

/// `MapDomain` as a loop over a grouping reads it: the values of a collection are replaced by its
/// keys, at the level the loop iterates, while the keys above stand. A worker pulls the groups
/// it owns.
#[cfg(test)]
mod map_domain_projection_tests {
    use super::*;
    use crate::interpreter::BaseType;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, ProjectionSpy, assert_conforms, indices_between, ints_by_position,
    };
    use bit_set::BitSet;

    const ROWS: u64 = 6;

    /// The list `[0, 10, 20, …]`, whose values are replaced by its indices.
    fn keys_of_a_list() -> (MapDomainProducer, GuardLog) {
        let values: Vec<i64> = (0..ROWS as i64).map(|i| 10 * i).collect();
        let tiling = Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let out = Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (input, pulled, _) = ProjectionSpy::new(ints_by_position(&values, true), tiling);
        (
            MapDomainProducer {
                base: ProducerBase::unowned(MapDomainProducer::alloc_id(), &out),
                input: Box::new(input),
                level: CurryLevel::OUTERMOST,
            },
            pulled,
        )
    }

    #[test]
    fn a_list_keeps_its_morsel_and_takes_its_keys_as_values() {
        let (mut keys, pulled) = keys_of_a_list();
        let morsel = keys.read_in_pipeline(indices_between(1, 3));
        let Tile::DataFunction {
            domain, codomain, ..
        } = &morsel
        else {
            panic!("a collection")
        };
        assert_eq!(*domain, Box::new(Tile::from_indices(vec![1, 2, 3])));
        assert_eq!(**codomain, Tile::Scalar(ColumnValue::ints(vec![1, 2, 3])));
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [indices_between(1, 3)]
        );
    }

    /// The groups a `Converse` makes, each member listed by the key it stands at: the outer keys
    /// are the groups, which the projection names, and the inner values become the inner keys.
    fn members_of_groups() -> (MapDomainProducer, GuardLog) {
        let groups = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2, 3])),
            Box::new(Tile::grouped(
                vec![0, 2, 3],
                Tile::from_indices(vec![0, 2, 1, 3]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![5, 6, 7, 8]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let in_tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::data_function(
                Extent::uint_range(4),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        let out = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::data_function(
                Extent::uint_range(4),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        let (input, pulled, _) = ProjectionSpy::new(groups, in_tiling);
        (
            MapDomainProducer {
                base: ProducerBase::unowned(MapDomainProducer::alloc_id(), &out),
                input: Box::new(input),
                level: CurryLevel::new(1),
            },
            pulled,
        )
    }

    fn groups_one_and_three() -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(
            Predicate::point(Value::int(1)).union(&Predicate::point(Value::int(3))),
        ))
    }

    #[test]
    fn a_projection_of_groups_reaches_the_groups() {
        let (members, pulled) = members_of_groups();
        let answer = members.get(groups_one_and_three());
        let Tile::DataFunction { domain, .. } = &answer else {
            panic!("a collection")
        };
        assert_eq!(
            *domain,
            Box::new(Tile::Scalar(ColumnValue::ints(vec![1, 3])))
        );
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [groups_one_and_three()]
        );
    }

    #[test]
    fn the_projections_are_the_whole_pull_cut_to_them() {
        assert_conforms(|| Box::new(keys_of_a_list().0), indices_between(2, 4));
        assert_conforms(|| Box::new(members_of_groups().0), groups_one_and_three());
    }

    #[test]
    fn nothing_maps_nothing() {
        let (keys, pulled) = keys_of_a_list();
        let nothing = keys.tiling().empty_guard();
        assert_eq!(keys.get(nothing), keys.tiling().empty_tile());
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }
}

/// `Uncurry` as a join reads a grouping: `K ⤇ (D ⤇ V)` becomes a collection keyed by the pairs
/// `(k, d)`. A worker's morsel names pairs, and the first component of each is a key of the
/// grouping.
#[cfg(test)]
mod uncurry_projection_tests {
    use super::*;
    use crate::interpreter::BaseType;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, ProjectionSpy, assert_conforms,
    };
    use bit_set::BitSet;

    /// Groups 1, 2 and 3 holding members `{0, 2}`, `{1}` and `{3}` with values 10 to 40.
    fn paired_groups() -> (UncurryProducer, GuardLog) {
        let (groups, in_tiling, out) = groups();
        let (input, pulled, _) = ProjectionSpy::new(groups, in_tiling);
        (
            UncurryProducer {
                base: ProducerBase::unowned(UncurryProducer::alloc_id(), &out),
                input: Box::new(input),
                level: CurryLevel::OUTERMOST,
                empty_pair: out.empty_at_no_rows(),
            },
            pulled,
        )
    }

    /// The pairs whose first component `first` admits and whose second `second` admits.
    fn pairs(first: Predicate, second: Predicate) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::record(
            [(tuple_field(0), first), (tuple_field(1), second)]
                .into_iter()
                .collect(),
        )))
    }

    fn groups_one_and_three() -> Predicate {
        Predicate::point(Value::int(1)).union(&Predicate::point(Value::int(3)))
    }

    fn pair_count(tile: &Tile) -> usize {
        let Tile::DataFunction { domain, .. } = tile else {
            panic!("a collection, got {tile:?}")
        };
        domain.len()
    }

    /// Groups 1 and 2 holding members `{0}` and `{1}`, each member holding keys `{5, 6}`, paired
    /// at the outermost level: three levels in, two out.
    fn paired_groups_of_collections() -> (UncurryProducer, GuardLog) {
        let leaves = Tile::grouped(
            vec![0, 2],
            Tile::Scalar(ColumnValue::UInts(vec![5, 6, 5, 6])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 20, 30, 40]))),
            Predicate::True,
            BitSet::new(),
        );
        let groups = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![1, 2])),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
                Box::new(leaves),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let uint = || Extent::UInt;
        let leaf = || Tiling::data_function(uint(), Tiling::cells(Extent::Base(BaseType::Int)));
        let in_tiling = Tiling::data_function(uint(), Tiling::data_function(uint(), leaf()));
        let out = Tiling::data_function(
            Extent::Record(
                [(tuple_field(0), uint()), (tuple_field(1), uint())]
                    .into_iter()
                    .collect(),
            ),
            leaf(),
        );
        let (input, pulled, _) = ProjectionSpy::new(groups, in_tiling);
        (
            UncurryProducer {
                base: ProducerBase::unowned(UncurryProducer::alloc_id(), &out),
                input: Box::new(input),
                level: CurryLevel::OUTERMOST,
                empty_pair: out.empty_at_no_rows(),
            },
            pulled,
        )
    }

    /// A projection beneath the pairs names keys under a pair, which is the path of the pair's
    /// outer key and its inner key: key 5 under the pair `(2, 1)` pulls key 5 under group 2's
    /// member 1, and answers what a whole pull cut to it answers.
    #[test]
    fn a_projection_beneath_the_pairs_pulls_the_path_of_each_pair() {
        let point = |k: u64| Predicate::point(Value::UInt(k));
        let pair = Predicate::record(HashMap::from([
            (tuple_field(0), point(2)),
            (tuple_field(1), point(1)),
        ]));
        let codomain = |g: TileGuard| TileGuard::Function(FunctionGuard::Codomain(Box::new(g)));
        let domain = |p: Predicate| TileGuard::Function(FunctionGuard::Domain(p));
        let guard = codomain(domain(Predicate::qualified(pair, point(5))));
        let (mut uncurry, pulled) = paired_groups_of_collections();
        uncurry.read_in_pipeline(guard.clone());
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [codomain(codomain(domain(Predicate::qualified(
                Predicate::qualified(point(2), point(1)),
                point(5),
            ))))]
        );
        assert_conforms(|| Box::new(paired_groups_of_collections().0), guard);
    }

    /// Two pairs under one standing row that differ in both components stay a union beneath
    /// the row, and each is the path of its own outer and inner key: the pairs `(0, 1)` and
    /// `(1, 0)` under row 1 pull the paths `(1, 0, 1)` and `(1, 1, 0)`.
    #[test]
    fn pairs_under_one_row_that_differ_in_both_components_pull_the_path_of_each() {
        let uint = || Extent::UInt;
        let in_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(uint()))),
        );
        let out = Tiling::data_function(
            uint(),
            Tiling::data_function(
                Extent::Record(
                    [(tuple_field(0), uint()), (tuple_field(1), uint())]
                        .into_iter()
                        .collect(),
                ),
                Tiling::cells(uint()),
            ),
        );
        // Rows 0 and 1, each holding outer keys 0 and 1, each holding inner keys 0 and 1.
        let rows = || {
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
                Box::new(Tile::grouped(
                    vec![0, 2],
                    Tile::Scalar(ColumnValue::UInts(vec![0, 1, 0, 1])),
                    Box::new(Tile::grouped(
                        vec![0, 2, 4, 6],
                        Tile::Scalar(ColumnValue::UInts(vec![0, 1, 0, 1, 0, 1, 0, 1])),
                        Box::new(Tile::Scalar(ColumnValue::UInts((10..18).collect()))),
                        Predicate::True,
                        BitSet::new(),
                    )),
                    Predicate::True,
                    BitSet::new(),
                )),
                Predicate::True,
                BitSet::new(),
            )
        };
        let make = || {
            let (input, pulled, _) = ProjectionSpy::new(rows(), in_tiling.clone());
            let uncurry = UncurryProducer {
                base: ProducerBase::unowned(UncurryProducer::alloc_id(), &out),
                input: Box::new(input),
                level: CurryLevel::new(1),
                empty_pair: out.empty_at_no_rows(),
            };
            (uncurry, pulled)
        };
        let point = |k: u64| Predicate::point(Value::UInt(k));
        let pair = |outer: u64, inner: u64| {
            Predicate::record(HashMap::from([
                (tuple_field(0), point(outer)),
                (tuple_field(1), point(inner)),
            ]))
        };
        let path = |outer: u64, inner: u64| {
            Predicate::qualified(Predicate::qualified(point(1), point(outer)), point(inner))
        };
        let guard = Projection::keys_at(
            CurryLevel::new(1),
            Predicate::qualified(point(1), pair(0, 1))
                .union(&Predicate::qualified(point(1), pair(1, 0))),
        )
        .guard(&out);
        let (uncurry, pulled) = make();
        let morsel = uncurry.get(guard.clone());
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [
                Projection::keys_at(CurryLevel::new(2), path(0, 1).union(&path(1, 0)))
                    .guard(&in_tiling)
            ]
        );
        assert_eq!(morsel.paths_at(CurryLevel::new(1)).len(), 2, "{morsel:?}");
        assert_conforms(|| Box::new(make().0), guard);
    }

    /// The grouping [`paired_groups`] pairs, with its tiling and the tiling of the pairs.
    fn groups() -> (Tile, Tiling, Tiling) {
        let groups = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2, 3])),
            Box::new(Tile::grouped(
                vec![0, 2, 3],
                Tile::from_indices(vec![0, 2, 1, 3]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 30, 20, 40]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let in_tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::data_function(
                Extent::uint_range(4),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        let out = Tiling::data_function(
            Extent::Record(
                [
                    (tuple_field(0), Extent::Base(BaseType::Int)),
                    (tuple_field(1), Extent::uint_range(4)),
                ]
                .into_iter()
                .collect(),
            ),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        (groups, in_tiling, out)
    }

    /// An `Uncurry` of [`groups`] over an [`OutermostSpy`], with the log of the guards the
    /// grouping is pulled at.
    fn paired_outermost_groups() -> (UncurryProducer, GuardLog) {
        let (groups, in_tiling, out) = groups();
        let pulled = GuardLog::default();
        let uncurry = UncurryProducer {
            base: ProducerBase::unowned(UncurryProducer::alloc_id(), &out),
            input: Box::new(OutermostSpy {
                base: ProducerBase::unowned(OutermostSpy::alloc_id(), &in_tiling),
                tile: groups,
                pulled: pulled.clone(),
            }),
            level: CurryLevel::OUTERMOST,
            empty_pair: out.empty_at_no_rows(),
        };
        (uncurry, pulled)
    }

    /// A producer over a fixed tile that restates its outermost keys only, the default
    /// ([`TileProducer::restates`]), answers without what it was released, and logs the guards
    /// it is pulled at.
    struct OutermostSpy {
        base: ProducerBase,
        tile: Tile,
        pulled: GuardLog,
    }

    impl TileProducer for OutermostSpy {
        impl_producer_base!();

        fn get_impl(&self, projection_guard: TileGuard) -> Tile {
            self.pulled
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .push(projection_guard.clone());
            self.tile.restricted_after_release(
                &projection_guard.projection(&self.name()),
                self.tiling(),
                self.obsolete_guard(),
            )
        }

        fn release_impl(&self, _obsolete_guard: TileGuard) {}
    }

    /// A pair named by both components is a path one level into the grouping. A grouping that
    /// restates its outermost keys only is pulled at the group the path runs through, and the
    /// pair is cut from it: `(1, 2)` of group 1's `(1, 0)` and `(1, 2)`.
    #[test]
    fn a_grouping_that_restates_outermost_keys_is_pulled_at_the_groups_of_the_pairs() {
        let (uncurry, pulled) = paired_outermost_groups();
        let group_one = Predicate::point(Value::int(1));
        let morsel = uncurry.get(pairs(group_one.clone(), Predicate::point(Value::index(2))));
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [TileGuard::Function(FunctionGuard::Domain(group_one))]
        );
        assert_eq!(pair_count(&morsel), 1, "only the pair (1, 2): {morsel:?}");
    }

    /// `input_level` declares a pull of pairs at the pair's path one level in, whatever the
    /// grouping restates. A grouping that restates every level is pulled there; one that restates
    /// its outermost keys only is pulled at its group, the nearest level it restates, by the `get`
    /// wrapper.
    #[test]
    fn the_declared_input_level_is_the_pairs_path_and_the_grouping_widens_its_own_pull() {
        let pair = pairs(
            Predicate::point(Value::int(1)),
            Predicate::point(Value::index(2)),
        );
        for ((uncurry, pulled), level) in [
            (paired_groups(), CurryLevel::new(1)),
            (paired_outermost_groups(), CurryLevel::OUTERMOST),
        ] {
            uncurry.get(pair.clone());
            let restates = uncurry.input.restates();
            assert_eq!(
                uncurry.input_level("input", CurryLevel::OUTERMOST),
                Some(CurryLevel::new(1)),
                "{restates}"
            );
            let [guard] = pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .clone()
                .try_into()
                .expect("one pull");
            assert_eq!(
                Projection::of(&guard).expect("a projection").level(),
                Some(level),
                "{restates}"
            );
        }
    }

    /// A pair released after such a pull is released to the grouping as its path, and the
    /// group's other pair is then cut from the group read again without it: `(1, 0)` once
    /// `(1, 2)` is released.
    #[test]
    fn a_pair_released_from_a_group_pulled_whole_is_gone_from_the_group_s_next_pull() {
        let (uncurry, pulled) = paired_outermost_groups();
        let group_one = Predicate::point(Value::int(1));
        let pair = |member: u64| pairs(group_one.clone(), Predicate::point(Value::index(member)));
        assert_eq!(pair_count(&uncurry.get(pair(2))), 1);
        uncurry.release(pair(2));
        let morsel = uncurry.get(pair(0));
        assert_eq!(pair_count(&morsel), 1, "only the pair (1, 0): {morsel:?}");
        // The released pair is answered marked deleted, which compacting drops.
        let mut whole = uncurry.get(pairs(group_one.clone(), Predicate::True));
        whole.compact();
        assert_eq!(pair_count(&whole), 1, "(1, 2) is released: {whole:?}");
        let group = TileGuard::Function(FunctionGuard::Domain(group_one));
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [group.clone(), group.clone(), group]
        );
    }

    #[test]
    fn uncurry_reports_a_partial_field_release_under_the_original_pair() {
        let uint = || Extent::UInt;
        let value = Tiling::Record(
            [
                ("qty".into(), Tiling::cells(uint())),
                ("price".into(), Tiling::cells(uint())),
            ]
            .into(),
        );
        let input = Tiling::data_function(uint(), Tiling::data_function(uint(), value));
        let op = Arc::new(Uncurry::new(Arc::new(Constant::collection(
            input.empty_tile(),
            input,
        ))));
        let whole = op.tiling().universal_guard();
        let reader = op.subscribe(whole, Box::new(|| {}), &mut SubscribeContext::new());
        let qty = Projection::of_field("qty", Projection::Everything);
        let pair = Predicate::record(
            [
                (tuple_field(0), Predicate::point(Value::UInt(42))),
                (tuple_field(1), Predicate::point(Value::UInt(7))),
            ]
            .into(),
        );
        let release = Projection::within(CurryLevel::OUTERMOST, pair, qty).guard(reader.tiling());
        reader.release(release.clone());
        let reported = reader.obsolete_guard();
        assert!(
            reported.subsumes(&release) && release.subsumes(&reported),
            "{reported:?} vs {release:?}"
        );
    }

    #[test]
    fn releasing_one_order_then_rereading_its_customer_delivers_each_pair_once() {
        use crate::interpreter::tile_operators::test_helpers::ConsumeInPipeline;
        use crate::interpreter::{DataSink, sinks::ProducerSlot};

        #[derive(Default)]
        struct Deliveries(Mutex<Vec<Vec<Value>>>);
        impl DataSink for Deliveries {
            fn process(&self, tile: &Tile) {
                let Tile::DataFunction { domain, .. } = tile else {
                    panic!("expected a collection of pairs")
                };
                self.0
                    .lock()
                    .unwrap()
                    .push((0..domain.len()).map(|i| domain.index_at(i)).collect());
            }
        }
        let uint = Extent::UInt;
        let tiling = Tiling::data_function(
            uint.clone(),
            Tiling::data_function(uint.clone(), Tiling::cells(uint)),
        );
        let customers = Tile::data_function(
            Tile::from_uints(vec![42, 43]),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::from_uints(vec![7, 8, 7]),
                Box::new(Tile::from_uints(vec![4207, 4208, 4307])),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let op = Arc::new(Uncurry::new(Arc::new(Constant::collection(
            customers, tiling,
        ))));
        let whole = op.tiling().universal_guard();
        let reader = op.subscribe(whole.clone(), Box::new(|| {}), &mut SubscribeContext::new());
        let slot: ProducerSlot = Arc::new(RwLock::new(Some(reader)));
        let deliveries = Arc::new(Deliveries::default());
        let sink = SinkConsumer::over(slot, deliveries.clone());
        let point = |n| Predicate::point(Value::UInt(n));
        let pair = |c, o| {
            Value::Record(
                [
                    (tuple_field(0), Value::UInt(c)),
                    (tuple_field(1), Value::UInt(o)),
                ]
                .into(),
            )
        };
        // Each consume releases its answer back through Uncurry to the nested collection.
        sink.consume_in_pipeline(InputId::ONLY, pairs(point(42), point(7)));
        let released = sink.input_released(InputId::ONLY);
        assert!(released.covers_path(&[pair(42, 7)]));
        assert!(!released.covers_path(&[pair(42, 8)]));
        assert!(!released.covers_path(&[pair(43, 7)]));
        sink.consume_in_pipeline(InputId::ONLY, pairs(point(42), Predicate::True));
        sink.consume_in_pipeline(InputId::ONLY, pairs(point(43), Predicate::True));
        sink.consume_in_pipeline(InputId::ONLY, whole);
        assert_eq!(
            *deliveries.0.lock().unwrap(),
            [
                vec![pair(42, 7)],
                vec![pair(42, 8)],
                vec![pair(43, 7)],
                vec![]
            ]
        );
    }

    /// Beneath a standing level, a region of the input's inner keys climbs as the pairs they
    /// make with their outer key, and one of the outer keys as every pair they head: inner key 0
    /// under row 1's outer key 2 is the pair `(2, 0)` under row 1.
    #[test]
    fn a_region_beneath_a_standing_level_climbs_as_the_pairs_it_names() {
        let point = |k: u64| Predicate::point(Value::UInt(k));
        let record = |outer: Predicate, inner: Predicate| {
            Predicate::record(HashMap::from([
                (tuple_field(0), outer),
                (tuple_field(1), inner),
            ]))
        };
        let standing = CurryLevel::new(1);
        let inner = Projection::keys_at(
            CurryLevel::new(2),
            Predicate::qualified(Predicate::qualified(point(1), point(2)), point(0)),
        );
        assert_eq!(
            paired(&inner, standing),
            Projection::keys_at(
                standing,
                Predicate::qualified(point(1), record(point(2), point(0)))
            )
        );
        let outer = Projection::keys_at(standing, Predicate::qualified(point(1), point(2)));
        assert_eq!(
            paired(&outer, standing),
            Projection::keys_at(
                standing,
                Predicate::qualified(point(1), record(point(2), Predicate::True))
            )
        );
        let rows = Projection::keys_at(CurryLevel::OUTERMOST, point(1));
        assert_eq!(paired(&rows, standing), rows);
    }

    /// A morsel of pairs headed by groups 1 and 3 reads those groups of the grouping alone, and
    /// holds the pairs they head: `(1, 0)`, `(1, 2)` and `(3, 3)`.
    #[test]
    fn a_morsel_of_pairs_reads_the_groups_that_head_them() {
        let (mut uncurry, pulled) = paired_groups();
        let guard = pairs(groups_one_and_three(), Predicate::True);
        let morsel = uncurry.read_in_pipeline(guard);
        assert_eq!(pair_count(&morsel), 3);
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [TileGuard::Function(FunctionGuard::Domain(
                groups_one_and_three()
            ))]
        );
    }

    /// A morsel that names the second component only names that member under every group, so
    /// the grouping is read at it: the pair `(2, 1)`.
    #[test]
    fn a_morsel_of_second_components_reads_that_member_under_every_group() {
        let (mut uncurry, pulled) = paired_groups();
        let guard = pairs(Predicate::True, Predicate::point(Value::index(1)));
        let morsel = uncurry.read_in_pipeline(guard);
        assert_eq!(pair_count(&morsel), 1, "only the pair (2, 1)");
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [TileGuard::Function(FunctionGuard::Codomain(Box::new(
                TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::index(1))))
            )))]
        );
    }

    /// A constant collection of collections answers the pairs whose second component is 1: the
    /// pull reaches it as that member under every group, a projection beneath its outermost keys.
    #[test]
    fn a_constant_answers_the_pairs_of_one_second_component() {
        use crate::interpreter::tile_operators::Constant;
        let (spied, _) = paired_groups();
        let groups = Tile::data_function(
            Tile::Scalar(ColumnValue::ints(vec![1, 2, 3])),
            Box::new(Tile::grouped(
                vec![0, 2, 3],
                Tile::from_indices(vec![0, 2, 1, 3]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 30, 20, 40]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let uncurry = Arc::new(Uncurry::new(Arc::new(Constant::collection(
            groups,
            spied.input.tiling().clone(),
        ))));
        let out = uncurry.tiling().clone();
        let mut producer = uncurry.clone().subscribe(
            out.universal_guard(),
            Box::new(|| {}),
            &mut Default::default(),
        );
        let guard = pairs(Predicate::True, Predicate::point(Value::index(1)));
        let morsel = producer.read_in_pipeline(guard.clone());
        let (whole, _) = paired_groups();
        let mut expected = whole.get(out.universal_guard());
        expected.restrict_to(&Projection::of(&guard).unwrap(), &out);
        assert_eq!(morsel, expected);
        assert_eq!(pair_count(&morsel), 1, "only the pair (2, 1)");
    }

    #[test]
    fn a_morsel_of_pairs_is_the_whole_pull_cut_to_it() {
        for guard in [
            pairs(groups_one_and_three(), Predicate::True),
            pairs(Predicate::True, Predicate::point(Value::index(1))),
            pairs(
                Predicate::point(Value::int(1)),
                Predicate::point(Value::index(2)),
            ),
        ] {
            assert_conforms(|| Box::new(paired_groups().0), guard);
        }
    }

    #[test]
    fn nothing_pairs_nothing() {
        let (uncurry, pulled) = paired_groups();
        let nothing = uncurry.tiling().empty_guard();
        assert_eq!(uncurry.get(nothing), uncurry.tiling().empty_tile());
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }
}

/// `Product` as a correlated inner comprehension uses it: `[(x, y) for x in xs for y in ys_of(x)]`
/// pairs each row of `xs` with the keys of the collection that row holds. A worker owns a range
/// of the rows.
#[cfg(test)]
mod product_projection_tests {
    use super::*;
    use crate::interpreter::BaseType;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, ProjectionSpy, assert_conforms, indices_between, ints_by_position,
    };
    use bit_set::BitSet;

    /// Four rows `100, 200, 300, 400`, row `i` holding a collection over the keys `0..=i`.
    fn rows_and_their_keys() -> (ProductProducer, GuardLog, GuardLog) {
        let outer = ints_by_position(&[100, 200, 300, 400], true);
        let outer_tiling = Tiling::data_function(
            Extent::uint_range(4),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let sizes = [1usize, 2, 3, 4];
        let starts: Vec<usize> = sizes
            .iter()
            .scan(0, |at, n| {
                let start = *at;
                *at += n;
                Some(start)
            })
            .collect();
        let keys: Vec<u64> = sizes.iter().flat_map(|n| 0..*n as u64).collect();
        let values: Vec<i64> = (0..keys.len() as i64).collect();
        let inner = Tile::data_function(
            Tile::from_indices(vec![0, 1, 2, 3]),
            Box::new(Tile::grouped(
                starts,
                Tile::from_indices(keys),
                Box::new(Tile::Scalar(ColumnValue::ints(values))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let inner_tiling = Tiling::data_function(
            Extent::uint_range(4),
            Tiling::data_function(
                Extent::uint_range(4),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        let out_tiling = outer_tiling.append_level(
            Extent::uint_range(4),
            Tiling::tuple(&[
                Tiling::cells(Extent::Base(BaseType::Int)),
                Tiling::cells(Extent::uint_range(4)),
            ]),
        );
        let (outer, outer_pulled, _) = ProjectionSpy::new(outer, outer_tiling);
        let (inner, inner_pulled, _) = ProjectionSpy::new(inner, inner_tiling);
        (
            ProductProducer {
                base: ProducerBase::unowned(ProductProducer::alloc_id(), &out_tiling),
                outer: Box::new(outer),
                inner: Box::new(inner),
                level: CurryLevel::OUTERMOST,
                empty_level: out_tiling.empty_at_no_rows(),
                side: InnerSide::RowAligned,
                second: Paired::Key,
            },
            outer_pulled,
            inner_pulled,
        )
    }

    /// The paired level states what the inner side states of each paired row's keys, and nothing
    /// of a row the inner side states but the outer side has not paired.
    #[test]
    fn a_pairing_states_the_inner_keys_complete_under_the_rows_it_pairs() {
        let point = |k: u64| Predicate::point(Value::UInt(k));
        let outer = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::Scalar(ColumnValue::ints(vec![100, 200]))),
            Predicate::False,
            BitSet::new(),
        );
        // Row 0 holds keys 0 and 1 and is whole; row 1 holds key 0, stated through 0; row 2
        // is stated whole and has nothing paired with it.
        let inner = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2])),
            Box::new(Tile::grouped(
                vec![0, 2, 3],
                Tile::Scalar(ColumnValue::UInts(vec![0, 1, 0])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![7, 8, 9]))),
                Predicate::qualified(point(0), Predicate::True)
                    .union(&Predicate::qualified(point(1), point(0)))
                    .union(&Predicate::qualified(point(2), Predicate::True)),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let paired = pair_one_level(&outer, &inner, Paired::Key);
        let Tile::DataFunction {
            domain_predicate, ..
        } = paired.values_at(CurryLevel::new(1))
        else {
            panic!("a level of pairs beneath the rows, got {paired:?}")
        };
        let path = |row: u64, key: u64| [Value::UInt(row), Value::UInt(key)];
        assert!(
            domain_predicate.contains_path(&path(0, 5)),
            "{domain_predicate:?}"
        );
        assert!(
            domain_predicate.contains_path(&path(1, 0)),
            "{domain_predicate:?}"
        );
        assert!(
            !domain_predicate.contains_path(&path(1, 1)),
            "{domain_predicate:?}"
        );
        assert!(
            !domain_predicate.contains_path(&path(2, 0)),
            "row 2 pairs nothing, so its pairs are not stated: {domain_predicate:?}"
        );
    }

    /// An outer row whose value holds a level leaves its pairs open until the outer side calls
    /// the row complete, whatever the inner side states of its keys.
    #[test]
    fn a_pairing_leaves_the_pairs_of_a_growing_outer_value_open() {
        let point = |k: u64| Predicate::point(Value::UInt(k));
        let inner = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(Tile::grouped(
                vec![0],
                Tile::Scalar(ColumnValue::UInts(vec![0])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![7]))),
                Predicate::qualified(point(0), Predicate::True),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        // Row 0's value is a collection of one element, stated open or whole by `row`.
        let outer = |row: Predicate| {
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(vec![0])),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::Scalar(ColumnValue::UInts(vec![0])),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![5]))),
                    Predicate::False,
                    BitSet::new(),
                )),
                row,
                BitSet::new(),
            )
        };
        let pairs_stated = |outer: Tile| {
            let paired = pair_one_level(&outer, &inner, Paired::Key);
            let Tile::DataFunction {
                domain_predicate, ..
            } = paired.values_at(CurryLevel::new(1))
            else {
                panic!("a level of pairs beneath the rows, got {paired:?}")
            };
            domain_predicate.contains_path(&[Value::UInt(0), Value::UInt(0)])
        };
        assert!(
            !pairs_stated(outer(Predicate::False)),
            "row 0's value may still grow"
        );
        assert!(
            pairs_stated(outer(Predicate::True)),
            "row 0's value is whole"
        );
    }

    #[test]
    fn a_range_of_rows_pulls_both_sides_at_it() {
        let (mut product, outer_pulled, inner_pulled) = rows_and_their_keys();
        let rows = product.read_in_pipeline(indices_between(1, 2));
        let Tile::DataFunction {
            domain, codomain, ..
        } = &rows
        else {
            panic!("a collection of rows")
        };
        assert_eq!(*domain, Box::new(Tile::from_indices(vec![1, 2])));
        let Tile::DataFunction { domain: keys, .. } = codomain.as_ref() else {
            panic!("a collection per row")
        };
        assert_eq!(keys.len(), 2 + 3, "rows 1 and 2 hold two and three keys");
        assert_eq!(
            *outer_pulled.read().unwrap_or_else(PoisonError::into_inner),
            [indices_between(1, 2)]
        );
        assert_eq!(
            *inner_pulled.read().unwrap_or_else(PoisonError::into_inner),
            [indices_between(1, 2)]
        );
    }

    #[test]
    fn a_range_of_rows_is_the_whole_pull_cut_to_it() {
        for guard in [indices_between(0, 1), indices_between(3, 9)] {
            assert_conforms(|| Box::new(rows_and_their_keys().0), guard);
        }
    }

    /// An outer row whose inner collection has not arrived has no pairs yet and is not in the
    /// output, and the output states complete only the rows both sides settle: the inner side
    /// may still deliver rows 1 and 2, and a statement covering them would have a consumer
    /// release them before they exist.
    #[test]
    fn a_row_with_no_inner_collection_yet_is_not_stated_complete() {
        let uint = || Extent::UInt;
        let int = || Extent::Base(BaseType::Int);
        let list = Extent::all_indices;
        let outer_tiling = Tiling::data_function(list(), Tiling::cells(int()));
        let outer = ints_by_position(&[100, 200, 300], true);
        let inner_tiling =
            Tiling::data_function(list(), Tiling::data_function(uint(), Tiling::cells(int())));
        let inner = Tile::data_function(
            Tile::from_indices(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![0]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![7]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::exactly(&[Value::index(0)]),
            BitSet::new(),
        );
        let out_tiling = outer_tiling.append_level(
            uint(),
            Tiling::tuple(&[Tiling::cells(int()), Tiling::cells(uint())]),
        );
        let mut producer = ProductProducer {
            base: ProducerBase::unowned(ProductProducer::alloc_id(), &out_tiling),
            outer: Box::new(ProjectionSpy::new(outer, outer_tiling).0),
            inner: Box::new(ProjectionSpy::new(inner, inner_tiling).0),
            level: CurryLevel::OUTERMOST,
            empty_level: out_tiling.empty_at_no_rows(),
            side: InnerSide::RowAligned,
            second: Paired::Key,
        };
        let out = producer.read_in_pipeline(out_tiling.universal_guard());
        let Tile::DataFunction {
            domain,
            domain_predicate,
            ..
        } = &out
        else {
            panic!("Product tiles as a collection, got {out:?}")
        };
        assert_eq!(
            *domain,
            Box::new(Tile::from_indices([0])),
            "rows 1 and 2 have no pairs yet"
        );
        for withheld in [1, 2] {
            assert!(
                !domain_predicate.contains(&Value::index(withheld)),
                "row {withheld} may still be paired, so it is not complete: {domain_predicate:?}"
            );
        }
    }

    #[test]
    fn nothing_pairs_nothing() {
        let (product, outer_pulled, inner_pulled) = rows_and_their_keys();
        let nothing = product.tiling().empty_guard();
        assert_eq!(product.get(nothing), product.tiling().empty_tile());
        assert!(
            outer_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
                && inner_pulled
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .is_empty()
        );
    }
}

/// `Converse` as the bucketize step of a group-by uses it: the key stream `sales ≫ key` is
/// inverted into the groups `key ⤇ (position ⤇ position)`, and a worker owns a range of groups.
#[cfg(test)]
mod converse_projection_tests {
    use super::*;
    use crate::interpreter::BaseType;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, ProjectionSpy, assert_conforms, indices_between, ints_by_position,
    };
    use bit_set::BitSet;

    const ROWS: u64 = 8;

    /// The group of each position: `1, 2, 1, 3, 2, 1, 3, 2`, so group 1 holds positions
    /// `{0, 2, 5}`, group 2 holds `{1, 4, 7}` and group 3 holds `{3, 6}`.
    const GROUPS: [i64; 8] = [1, 2, 1, 3, 2, 1, 3, 2];

    fn groups_tiling() -> Tiling {
        Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::data_function(
                Extent::uint_range(ROWS),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        )
    }

    fn bucketize() -> (ConverseProducer, GuardLog, GuardLog) {
        let in_tiling = Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (keys, pulled, released) =
            ProjectionSpy::new(ints_by_position(&GROUPS, true), in_tiling);
        (
            ConverseProducer::new(
                ProducerBase::unowned(ConverseProducer::alloc_id(), &groups_tiling()),
                Box::new(keys),
                CurryLevel::OUTERMOST,
                groups_tiling()
                    .values_at(CurryLevel::OUTERMOST)
                    .empty_at_no_rows(),
            ),
            pulled,
            released,
        )
    }

    fn groups(keys: &[i64]) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(
            keys.iter()
                .map(|k| Predicate::point(Value::int(*k)))
                .fold(Predicate::False, |all, one| all.union(&one)),
        ))
    }

    /// Each group of `tile` as `(key, members)`, members in position order.
    fn members_by_group(tile: &Tile) -> Vec<(i64, Vec<u64>)> {
        let Tile::DataFunction {
            domain, codomain, ..
        } = tile
        else {
            panic!("groups keyed by integers, got {tile:?}")
        };
        let Tile::Scalar(ColumnValue::Ints(keys)) = domain.as_ref() else {
            panic!("unexpected key type")
        };
        let Tile::DataFunction {
            row_starts, domain, ..
        } = codomain.as_ref()
        else {
            panic!("members per group, got {codomain:?}")
        };
        let members = test_helpers::key_positions(domain);
        let mut groups: Vec<(i64, Vec<u64>)> = keys
            .iter()
            .enumerate()
            .map(|(group, key)| {
                let end = row_starts.get(group + 1).copied().unwrap_or(members.len());
                let mut held = members[row_starts[group]..end].to_vec();
                held.sort_unstable();
                (key.to_i64().unwrap(), held)
            })
            .collect();
        groups.sort();
        groups
    }

    /// A worker's groups: the keys are read from the rows, so the whole key stream is read and
    /// the groups outside the range are cut.
    #[test]
    fn a_range_of_groups_reads_the_whole_key_stream_and_cuts_the_groups() {
        let (converse, pulled, _) = bucketize();
        let answer = converse.get(groups(&[1, 3]));
        assert_eq!(
            members_by_group(&answer),
            [(1, vec![0, 2, 5]), (3, vec![3, 6])]
        );
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [converse.input.tiling().universal_guard()]
        );
    }

    /// The consumer releases the groups it took. That frees the rows they hold at the input and
    /// no others, so the next range finds its own rows still there.
    #[test]
    fn releasing_a_range_of_groups_frees_its_rows_and_leaves_the_others() {
        let (converse, _, released) = bucketize();
        converse.get(groups(&[1]));
        converse.release(groups(&[1]));
        let freed = released
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .clone();
        assert_eq!(freed.len(), 1);
        let TileGuard::Function(FunctionGuard::Domain(rows)) = &freed[0] else {
            panic!("a domain release of the rows, got {freed:?}")
        };
        for row in [0u64, 2, 5] {
            assert!(rows.contains(&Value::index(row)), "row {row} is group 1's");
        }
        for row in [1u64, 3, 4, 6, 7] {
            assert!(!rows.contains(&Value::index(row)), "row {row} is not");
        }
        let rest = converse.get(groups(&[2, 3]));
        assert_eq!(
            members_by_group(&rest),
            [(2, vec![1, 4, 7]), (3, vec![3, 6])]
        );
    }

    #[test]
    fn a_range_of_groups_is_the_whole_pull_cut_to_it() {
        for guard in [groups(&[1]), groups(&[2, 3]), groups(&[9])] {
            assert_conforms(|| Box::new(bucketize().0), guard);
        }
    }

    /// A group-by whose source varies per enclosing row inverts each row's collection on its
    /// own: the outer keys stand, so the projection of rows reaches the rows.
    #[test]
    fn beneath_a_standing_level_the_projection_reaches_the_enclosing_rows() {
        let rows = Tile::data_function(
            Tile::from_indices(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 3],
                Tile::from_indices(vec![0, 1, 2, 0, 1]),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![5, 6, 5, 7, 7]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let in_tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::data_function(
                Extent::uint_range(3),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        let out = Tiling::data_function(Extent::uint_range(2), groups_tiling());
        let make = || {
            let (input, pulled, _) = ProjectionSpy::new(rows.clone(), in_tiling.clone());
            (
                ConverseProducer::new(
                    ProducerBase::unowned(ConverseProducer::alloc_id(), &out),
                    Box::new(input),
                    CurryLevel::new(1),
                    out.values_at(CurryLevel::new(1)).empty_at_no_rows(),
                ),
                pulled,
            )
        };
        let (mut converse, pulled) = make();
        converse.read_in_pipeline(indices_between(1, 1));
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [indices_between(1, 1)]
        );
        assert_conforms(|| Box::new(make().0), indices_between(1, 1));
    }

    #[test]
    fn nothing_inverts_nothing() {
        let (converse, pulled, _) = bucketize();
        let nothing = converse.tiling().empty_guard();
        assert_eq!(converse.get(nothing), converse.tiling().empty_tile());
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }
}

/// A `Converse` pulled at the input's keys one level in, as its readers pull it: what it holds
/// across pulls and what reaches the input when a group is released.
#[cfg(test)]
mod converse_pull_tests {
    use super::*;
    use std::collections::BTreeSet;

    use crate::interpreter::BaseType;
    use crate::interpreter::tile_operators::growing::{Input, KEYS, Shared, source_of};

    /// The group a key joins: three groups, so rows share a value.
    fn group_of(key: u64) -> i64 {
        (key % 3) as i64
    }

    fn out_tiling() -> Tiling {
        Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::data_function(
                Extent::uint_range(KEYS),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        )
    }

    fn converse_over(source: &Shared) -> ConverseProducer {
        ConverseProducer::new(
            ProducerBase::unowned(ConverseProducer::alloc_id(), &out_tiling()),
            Box::new(Input::over(source)),
            CurryLevel::OUTERMOST,
            out_tiling().empty_at_no_rows(),
        )
    }

    /// The input keys `first` to `last` under every group, as a reader pulls them.
    fn keys_one_level_in(first: u64, last: u64) -> TileGuard {
        let keys = Predicate::at_or_below(Value::index(last));
        let keys = match first {
            0 => keys,
            first => keys.minus(&Predicate::at_or_below(Value::index(first - 1))),
        };
        TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
            FunctionGuard::Domain(keys),
        ))))
    }

    fn group(value: i64) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::int(value))))
    }

    /// The keys of the universe the input has been released at.
    fn released_keys(source: &Shared) -> BTreeSet<u64> {
        source
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .released
            .iter()
            .flat_map(|guard| {
                let TileGuard::Function(FunctionGuard::Domain(keys)) = guard else {
                    panic!("a release of keys, got {guard:?}")
                };
                (0..KEYS).filter(|key| keys.contains(&Value::index(*key)))
            })
            .collect()
    }

    /// A group released after a later pull read other rows releases the rows an earlier pull
    /// read: the converse holds every row read and not released, not only the last pull's.
    #[test]
    fn a_released_group_releases_rows_an_earlier_pull_read() {
        let source = source_of(0..9, group_of);
        let converse = converse_over(&source);
        converse.get(keys_one_level_in(0, 0));
        converse.get(keys_one_level_in(1, 1));
        converse.release(group(0));
        assert_eq!(released_keys(&source), BTreeSet::from([0]));
    }

    #[test]
    fn two_slots_reclaim_a_late_member_without_growing_the_shared_release() {
        use crate::interpreter::tile_operators::test_helpers::ScriptedOp;
        let feed = |keys: Vec<u64>| {
            let values = keys.iter().map(|&key| group_of(key)).collect();
            Tile::data_function(
                Tile::from_indices(keys),
                Box::new(Tile::from_ints(values)),
                Predicate::False,
                BitSet::new(),
            )
        };
        let (source, cell) = ScriptedOp::new(
            feed(vec![0, 1]),
            Tiling::data_function(
                Extent::uint_range(KEYS),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        let fan = FanOut::new(Arc::new(Converse::new(Arc::new(source))));
        let mut cx = SubscribeContext::new();
        let mut slot = || {
            let op = fan.slot();
            op.clone()
                .subscribe(op.tiling().universal_guard(), Box::new(|| {}), &mut cx)
        };
        let (left, right) = (slot(), slot());
        left.get(group(1));
        left.release(group(1));
        right.release(group(1));
        *cell.write().unwrap() = feed(vec![0, 1, 4]);
        left.get(group(0));
        left.release(left.tiling().empty_guard());
        let mut checked = false;
        left.visit_input_producers(&mut |_, converse| {
            assert_eq!(converse.obsolete_guard(), group(1));
            converse.visit_input_producers(&mut |_, source| {
                let late =
                    TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::index(4))));
                assert!(source.obsolete_guard().subsumes(&late));
                checked = true;
            });
        });
        assert!(checked);
    }

    /// The groups' keys follow the input keys beneath them: answers of pulls one level in each
    /// state part of the level beneath, and once a reader holds them all, a value no row holds is
    /// complete with no group, and every group is complete.
    #[test]
    fn groups_follow_the_input_keys_beneath_them() {
        let source = source_of(0..KEYS, group_of);
        let mut converse = converse_over(&source);
        let mut answer = converse.read_in_pipeline(keys_one_level_in(0, 4));
        assert!(
            !answer.level_statement().contains(&Value::int(5)),
            "a part states no group set: {answer:?}"
        );
        let rest = TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
            FunctionGuard::Domain(Predicate::True.minus(&Predicate::at_or_below(Value::index(4)))),
        ))));
        answer.merge(converse.read_in_pipeline(rest));
        let stated = answer.level_statement();
        assert!(stated.contains(&Value::int(5)), "{answer:?}");
        assert!(stated.contains(&Value::int(0)), "{answer:?}");
    }

    /// Pulls of one converse from several threads keep each input row once: no pull adds a row
    /// while another replaces it.
    #[test]
    fn concurrent_pulls_hold_each_input_row_once() {
        let source = source_of(0..KEYS, group_of);
        let converse = converse_over(&source);
        std::thread::scope(|scope| {
            for _ in 0..8 {
                scope.spawn(|| {
                    for _ in 0..50 {
                        crate::interpreter::dispatcher::in_a_run(|| {
                            converse.get(out_tiling().universal_guard())
                        });
                    }
                });
            }
        });
        let held = converse.held.lock().unwrap_or_else(PoisonError::into_inner);
        assert_eq!(held.len() as u64, KEYS, "{held:?}");
    }

    /// A released group stays released across pulls: each row of it a later pull reads is
    /// omitted from the answer, then reclaimed by the next release.
    #[test]
    fn rows_of_a_released_group_in_later_pulls_are_reclaimed_on_release() {
        let source = source_of(0..9, group_of);
        let converse = converse_over(&source);
        converse.get(keys_one_level_in(0, 2));
        converse.release(group(1));
        assert_eq!(released_keys(&source), BTreeSet::from([1]));
        let answer = converse.get(keys_one_level_in(3, 5));
        assert_eq!(
            released_keys(&source),
            BTreeSet::from([1]),
            "read does not release"
        );
        converse.release(group(1));
        assert_eq!(released_keys(&source), BTreeSet::from([1, 4]));
        assert!(
            !answer.contains_guarded(&group(1)),
            "group 1 is released: {answer:?}"
        );
    }
}
