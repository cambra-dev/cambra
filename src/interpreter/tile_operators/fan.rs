#[cfg(test)]
use crate::interpreter::ColumnValue;
use crate::interpreter::Tile;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ReadInPipeline as _;
use smol_str::SmolStr;
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex, PoisonError};

use crate::interpreter::tiling::KeysFollow;

use bit_set::BitSet;

use super::*;
use crate::interpreter::operator_graph::{value, value_at};
use crate::interpreter::{
    Consumer, Projection, SubscribeContext, Value, shared_consumer, tuple_field,
};

/// Pairs its operands at `level`, producing a collection carrying the levels standing above it
/// whose values are a record of what each operand holds there.
///
/// The standing levels are the ones every operand was applied over. That is a property of what
/// they were applied to and not of their own shapes, so the caller states `level`
/// ([`zip_arms_at`]). Beneath the standing levels the operands may differ, which is what lets
/// one of them hold a collection while its sibling holds a column.
///
/// Output fields are named `_0`, `_1`, … matching the input order.
pub struct Zip {
    /// Output tiling: the standing levels, with a `Record` where the operands' values sat.
    base: OperatorBase,
    /// Field names in input order, used when producing the output Record tile.
    names: Vec<SmolStr>,
    /// The input collections to pair.
    inputs: Vec<Arc<dyn TileOperator>>,
    /// The level the record sits at — the values every standing level is over.
    level: CurryLevel,
}

/// `tiling`'s levels above `level`, with `inner` at it.
pub fn with_values_at(tiling: &Tiling, level: CurryLevel, inner: Tiling) -> Tiling {
    if level == CurryLevel::OUTERMOST {
        return inner;
    }
    let Tiling::DataFunction { domain, codomain } = tiling else {
        unreachable!("{level} was counted off this tiling")
    };
    Tiling::DataFunction {
        domain: domain.clone(),
        codomain: Box::new(with_values_at(codomain, level.in_codomain(), inner)),
    }
}

impl Zip {
    /// Create a `Zip` pairing its operands at `level`, beneath the levels standing above it.
    ///
    /// `level` is the caller's to state, not something the operands say: the standing levels
    /// are the ones the operands were applied over. Two arms that agree beneath them (two
    /// projections of one grouped row, say) look pairable all the way down, and two that
    /// differ there are the collection-valued component case.
    pub fn new_at(names: Vec<SmolStr>, ops: Vec<Arc<dyn TileOperator>>, level: CurryLevel) -> Self {
        assert!(!ops.is_empty(), "Zip requires at least one input");
        assert!(
            level != CurryLevel::OUTERMOST,
            "Zip pairs under at least one standing level"
        );
        // The operands agree on the standing levels — they were applied over them — and may
        // differ below, which is what lets one hold a collection while its sibling holds a
        // column. Their runtime *presence* may still differ (one branch has emitted 0..3
        // while another has 0..2), which `ZipProducer::get_impl` intersects.
        for op in ops.iter() {
            for d in (0..level.index()).map(CurryLevel::new) {
                let (
                    Tiling::DataFunction { domain, .. },
                    Tiling::DataFunction { domain: other, .. },
                ) = (ops[0].tiling().values_at(d), op.tiling().values_at(d))
                else {
                    panic!(
                        "Zip pairs collections over the {} levels above it, got {} and {}",
                        level.index(),
                        ops[0].tiling(),
                        op.tiling()
                    )
                };
                assert_eq!(
                    domain, other,
                    "Zip's operands were applied over the same standing levels, so they agree \
                     on their keys at every one"
                );
            }
        }
        let record = Tiling::Record(
            names
                .iter()
                .zip(ops.iter())
                .map(|(name, op)| (name.clone(), op.tiling().values_at(level).clone()))
                .collect(),
        );
        let tiling = with_values_at(ops[0].tiling(), level, record);
        Self {
            base: OperatorBase::new(tiling),
            names,
            inputs: ops,
            level,
        }
    }
}

/// Build the right product combinator for the compiled arms, pairing at `level`, over the
/// levels standing above it.
///
/// A scalar-only product is a record of values ([`MakeRecord`]); anything with a collection
/// among its arms is a pointwise pairing over the levels the arms were applied over
/// ([`Zip`]). `level` is where the record lands, which the caller knows because it applied
/// them. See the "CCL types vs. tilings" section of
/// [`design-operators.md`](./design-operators.md) for why the same CCL-level `zip` compiles
/// to two different tile operators.
pub fn zip_arms_at(inputs: Vec<Arc<dyn TileOperator>>, level: CurryLevel) -> Arc<dyn TileOperator> {
    if inputs.iter().all(|op| op.tiling().is_scalar()) {
        return Arc::new(MakeRecord::new(inputs));
    }
    let names = (0..inputs.len()).map(tuple_field).collect();
    Arc::new(Zip::new_at(names, inputs, level))
}

/// Named-field variant of [`zip_arms_at`], for record literals.
pub fn zip_arms_named_at(
    inputs: Vec<(SmolStr, Arc<dyn TileOperator>)>,
    level: CurryLevel,
) -> Arc<dyn TileOperator> {
    if inputs.iter().all(|(_, op)| op.tiling().is_scalar()) {
        return Arc::new(MakeRecord::new_named(inputs));
    }
    // A lone arm over a collection has nothing to pair with, so its values are wrapped in place.
    let inputs = match <[_; 1]>::try_from(inputs) {
        Ok([(name, input)]) => return Arc::new(RecordWrap::new_at(name, input, level)),
        Err(inputs) => inputs,
    };
    let (names, ops) = inputs.into_iter().unzip();
    Arc::new(Zip::new_at(names, ops, level))
}

/// The values at `level` of its input, wrapped in a one-field record, under the levels
/// standing above it: [`Zip`] with one arm.
///
/// A zip pairs its arms by key. One arm is paired with nothing, so the keys pass through and
/// only the values change. Rows the input marks deleted pass through as they are, as they do
/// through [`VariantWrap`].
///
/// An input that is a bare value, with no collection above `level`, is a [`MakeRecord`]'s to
/// wrap, which [`zip_arms_named_at`] checks first.
pub struct RecordWrap {
    /// Output tiling: the standing levels, with a one-field `Record` where the values sat.
    base: OperatorBase,
    name: SmolStr,
    input: Arc<dyn TileOperator>,
    /// The level the record sits at — the values every standing level is over.
    level: CurryLevel,
}

impl RecordWrap {
    /// Wrap the values `input` holds at `level` as the field `name`.
    pub fn new_at(name: SmolStr, input: Arc<dyn TileOperator>, level: CurryLevel) -> Self {
        assert!(
            level != CurryLevel::OUTERMOST,
            "RecordWrap wraps the values of a collection, beneath at least one standing level"
        );
        let record = Tiling::Record(
            [(name.clone(), input.tiling().values_at(level).clone())]
                .into_iter()
                .collect(),
        );
        let tiling = with_values_at(input.tiling(), level, record);
        Self {
            base: OperatorBase::new(tiling),
            name,
            input,
            level,
        }
    }
}

impl TileOperator for RecordWrap {
    impl_operator_base!();

    fn inspect_annotation(&self) -> Option<String> {
        Some(format!("field {}", self.name))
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
        let readiness = consumer.readiness().rows();
        let consumer = crate::interpreter::notifications::through_values(self.level, consumer);
        let input = self.input.clone().subscribe(
            self.input.tiling().universal_guard(),
            readiness.consumer(consumer),
            cx,
        );
        forwarding_subscription(RecordWrapProducer {
            base: ProducerBase::new(
                RecordWrapProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            name: self.name.clone(),
            level: self.level,
            input,
        })
    }
}

struct RecordWrapProducer {
    base: ProducerBase,
    name: SmolStr,
    level: CurryLevel,
    input: Box<dyn TileProducer>,
}

impl TileProducer for RecordWrapProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    /// It keeps its input's keys above its level and computes the values beneath it.
    fn restates(&self) -> Restates {
        Restates::Above(self.level)
    }

    /// Wrapping keeps the input's keys, so the input is pulled at the projection.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let mut tile = self.input.get(projection.guard(self.input.tiling()));
        assert!(
            tile.is_data_function(),
            "RecordWrap: the input must be a function tile, got {tile:?}"
        );
        // Lift the values out, as `Zip` does, and put them back as the one field.
        let slot = tile.values_at_mut(self.level);
        let values = std::mem::replace(slot, Tile::record(HashMap::new()));
        *slot = Tile::record(HashMap::from([(self.name.clone(), values)]));
        tile
    }

    fn obsolete_guard(&self) -> TileGuard {
        match self.input.obsolete_guard() {
            // The outer keys stand above the field and the input has already normalized them.
            keys @ TileGuard::Function(FunctionGuard::Domain(_)) => keys,
            released => crate::interpreter::tiling::through_standing_levels(
                released,
                self.level.index(),
                self.tiling(),
                &mut |field| TileGuard::Record(HashMap::from([(self.name.clone(), field)])),
            ),
        }
    }

    fn forward_release(&self, issued: &Issued, guard: TileGuard) {
        assert!(
            guard.check_from(self.tiling()),
            "{guard:?} vs {:?}",
            self.tiling()
        );
        self.release_impl(issued, guard);
    }

    fn release_impl(&self, issued: &Issued, guard: TileGuard) {
        self.input.release(
            issued,
            crate::interpreter::tiling::onto_record_field(
                guard,
                self.level.index(),
                &self.name,
                self.input.tiling(),
            ),
        );
    }
}

impl TileOperator for Zip {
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
        // Beneath rows each arm is one field of the pair, so a region of an arm names that field
        // of the rows it reaches and nothing of another arm's. At the
        // outermost level the pair is one record, whose regions widen.
        let beneath_rows = self.level != CurryLevel::OUTERMOST;
        let shared = shared_consumer(match beneath_rows {
            true => consumer,
            false => crate::interpreter::notifications::through_values(self.level, consumer),
        });
        // The arms share the rows' keys, beneath rows and at the outermost level alike, and a
        // row exists once every arm has delivered it (`AlignedInputs`).
        let rows = self
            .level
            .enclosing()
            .filter(|_| beneath_rows)
            .unwrap_or(CurryLevel::OUTERMOST);
        let aligned =
            crate::interpreter::notifications::AlignedInputs::new(rows, self.inputs.len());
        let keys = crate::interpreter::notifications::InputRows::Keys;
        let inputs = self
            .inputs
            .iter()
            .zip(&self.names)
            .enumerate()
            // Every arm is pulled at the projection: the arms share the pair's keys.
            .map(|(arm, (input, name))| {
                let forward = forwarding_consumer_keeping_keys(&shared);
                let notifications = if beneath_rows {
                    aligned.zip_field(arm, name.clone(), forward)
                } else {
                    aligned.consumer(arm, keys, forward)
                };
                input
                    .clone()
                    .subscribe(input.tiling().universal_guard(), notifications, cx)
            })
            .collect();
        Box::new(ZipProducer {
            base: ProducerBase::new(ZipProducer::alloc_id(), self.tiling(), self.clone(), cx),
            names: self.names.clone(),
            level: self.level,
            state: Mutex::new(ZipState::new(self.inputs.len())),
            inputs,
        })
    }
}

/// `tile`, which stands beneath the rows `rows` admits, with each collection level in it
/// complete only beneath those rows.
fn qualify_beneath(tile: &mut Tile, rows: &Predicate) {
    match tile {
        Tile::Record { fields, .. } => fields.values_mut().for_each(|f| qualify_beneath(f, rows)),
        Tile::DataFunction {
            domain_predicate,
            codomain,
            ..
        } => {
            let beneath = Predicate::qualified(rows.clone(), Predicate::True);
            *domain_predicate = domain_predicate.intersect(&beneath);
            qualify_beneath(codomain, &beneath);
        }
        _ => {}
    }
}

/// Producer for [`Zip`]: pulls each input and assembles a record-codomain tile.
struct ZipProducer {
    base: ProducerBase,
    /// Field names in input order, used when producing the output Record tile.
    names: Vec<SmolStr>,
    /// Live input producers, in field order.
    inputs: Vec<Box<dyn TileProducer>>,
    /// The level the record sits at ([`Zip`]).
    level: CurryLevel,
    /// What a pull and a release both change, under one lock.
    // shared-state-ok: this producer's own state, which `get` and `release` change through `&self`
    // while several workers pull its pipeline; no other operator holds it.
    state: Mutex<ZipState>,
}

struct ZipState {
    /// Beneath a standing level, the paths of the rows each arm has held at the pair's enclosing
    /// level, on any pull: an arm gives back only a row it held. `limit_keys_at` demotes a key
    /// released above the pair to the rows under it for an arm holding a level, so a keyless arm
    /// can lack a key that arm still holds ([`ZipProducer::release_impl`]). A flat zip has no
    /// level above the pair to demote, so it records none.
    held: Vec<HashSet<Vec<Value>>>,
    /// The keys of the pairs a flat zip has emitted, whose one-field reads answer from that
    /// field's arm alone ([`ZipProducer::matched_field`]). Recovery starts it empty, which sends
    /// every read to all the arms.
    emitted: Predicate,
}

impl ZipState {
    fn new(arms: usize) -> Self {
        Self {
            held: vec![HashSet::new(); arms],
            emitted: Predicate::False,
        }
    }

    fn remember_dropped(&mut self, arm: usize, dropped: TileGuard) {
        self.held[arm].retain(|path| !dropped.covers_path(path));
        // A pair an arm no longer holds is no matched pair: a one-field read of it consults every
        // arm again ([`ZipProducer::matched_field`]). Every key the drop touches leaves, which
        // can only send a read to every arm.
        self.emitted = self.emitted.minus(&dropped.touched_keys());
    }
}

/// The flat rows a read will emit.
struct FlatZipRows {
    paired: Predicate,
    /// Physical keys per arm. Aligned inputs already hold exactly the paired rows.
    arm_keys: Vec<Predicate>,
}

impl FlatZipRows {
    /// The keys every arm holds. No arm lacks a key because it gave back part of a pair that still
    /// stands ([`ZipProducer::release_impl`]), so a key one arm lacks is no pair yet: that arm has
    /// not reached it, has deleted it, or never holds it, as in an inner join.
    fn common(tiles: &[Tile]) -> Self {
        let arm_keys: Vec<_> = tiles
            .iter()
            .map(|tile| {
                let Tile::DataFunction { domain, .. } = tile else {
                    unreachable!("Zip inputs are keyed")
                };
                Predicate::from_column_value(domain)
            })
            .collect();
        let paired = arm_keys
            .iter()
            .cloned()
            .reduce(|a, b| a.intersect(&b))
            .expect("Zip has inputs");
        Self { paired, arm_keys }
    }
}

impl ZipProducer {
    /// Only a pair seen on a previous read can answer without consulting the other arms.
    fn matched_field(&self, projection: &Projection) -> Option<(usize, &SmolStr)> {
        let Projection::Within {
            level,
            keys,
            values,
        } = projection
        else {
            return None;
        };
        let Projection::Fields { fields, rest } = values.as_ref() else {
            return None;
        };
        if self.level.index() != 1
            || *level != CurryLevel::OUTERMOST
            || **rest != Projection::Nothing
            || fields.len() != 1
        {
            return None;
        }
        let matched = self
            .state
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .emitted
            .subsumes(keys);
        if !matched {
            return None;
        }
        self.names
            .iter()
            .enumerate()
            .find(|(_, name)| fields.contains_key(*name))
    }

    fn read_field(&self, guard: TileGuard, arm: usize, name: &SmolStr) -> Tile {
        let input = &self.inputs[arm];
        let part = crate::interpreter::tiling::onto_record_field(
            guard,
            self.level.index(),
            name,
            input.tiling(),
        );
        let mut answer = input.get(TileGuard::flatten_or(vec![part]));
        if let Some(dropped) = compact_answer(&mut answer, || input.withheld_guard()) {
            self.state
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .remember_dropped(arm, dropped);
        }
        answer.unfollow_values_at(self.level);
        let Tile::DataFunction { domain, .. } = &answer else {
            unreachable!("zip arm is keyed")
        };
        let record = self
            .tiling()
            .values_at(self.level)
            .empty_at_rows(domain.len());
        let slot = answer.values_at_mut(self.level);
        let field = std::mem::replace(slot, record);
        let Tile::Record { fields, .. } = slot else {
            unreachable!("zip values are records")
        };
        fields.insert(name.clone(), field);
        // A keyless arm keeps the cells a consumer released until the whole pair is released
        // ([`Self::release_impl`]), so the zip takes them out here.
        let released = self.reclaimed_guard();
        if !released.is_empty() {
            answer.remove_guarded(released);
        }
        answer
    }
    /// Assemble the owned inputs. Only a missing row can consult the arm's release history.
    ///
    /// `rejected` holds, per level above the pair, the rows an arm rejected
    /// ([`Tile::rejected_at`]). The pair states each of them complete: the meet of the arms'
    /// statements leaves out a row another arm does not state, and the pair holds none of them, so
    /// without this no consumer's release names the row.
    fn assemble(
        &self,
        mut tiles: Vec<Tile>,
        rejected: &[Predicate],
        released: &[Option<TileGuard>],
        flat_rows: Option<FlatZipRows>,
        gave_back: impl Fn(usize, &[Value]) -> bool,
    ) -> Tile {
        // Every level above the pair has to agree before anything pairs beneath it. The
        // arms are pulled from their own branches, so one may already hold a row under a
        // key the other has not reached, and beneath a standing level a key alone does not
        // name that row — it repeats across its siblings' groups. So the arms are aligned
        // over whole paths, level by level: each keeps the paths every arm holds or has given
        // back.
        //
        // Level by level rather than by extension, because a group may legitimately be
        // empty. A key holding nothing extends to no path of the level below, and reading
        // the levels above off the deepest one's paths would take that key away — where
        // what every arm agrees on is that the key is there and holds nothing.
        // Only where something stands above the pair's own enclosing level. One level up is
        // the flat case, which the presence intersection below already aligns over the
        // outermost keys.
        if let Some(above) = self.level.enclosing()
            && above.index() >= 1
            && tiles[0].is_data_function()
        {
            let present: Vec<HashSet<Vec<Value>>> = (0..=above.index())
                .map(|depth| {
                    let level = CurryLevel::new(depth);
                    let held: Vec<HashSet<Vec<Value>>> = tiles
                        .iter()
                        .map(|tile| tile.paths_at(level).into_iter().collect())
                        .collect();
                    held.iter()
                        .flatten()
                        .filter(|path| {
                            held.iter()
                                .enumerate()
                                .all(|(arm, paths)| paths.contains(*path) || gave_back(arm, path))
                        })
                        .cloned()
                        .collect()
                })
                .collect();
            let keep = |path: &[Value]| present[path.len() - 1].contains(path);
            for tile in tiles.iter_mut() {
                tile.retain_paths(above, &keep);
            }
        }

        match &tiles[0] {
            Tile::DataFunction { .. } => {
                // All inputs are DataFunction tiles, but they may differ in
                // which *actual rows* are present — one branch may have
                // emitted positions 0..3 while another has only 0..2 (or one
                // input's upstream release shrank its known region).  We
                // compute the intersection of every input's actually-present
                // positions (a `Predicate` built from each tile's `domain`
                // column), filter every tile down to it, and only then build
                // the combined codomain record.
                //
                // We separately intersect the inputs' `domain_predicate`s for
                // the *output* tile's predicate — that's purely forward-
                // looking finality, not what governs which rows to keep,
                // because a non-terminal input (e.g. an incremental data
                // source) carries `domain_predicate: False` alongside
                // fully-valid concrete rows.
                let flat = flat_rows.is_some();
                let (presence, arm_keys) = if let Some(rows) = flat_rows {
                    (rows.paired, rows.arm_keys)
                } else {
                    let domains: Vec<_> = tiles
                        .iter()
                        .map(|tile| {
                            let Tile::DataFunction { domain, .. } = tile else {
                                unreachable!("Zip inputs are keyed")
                            };
                            domain.as_ref()
                        })
                        .collect();
                    let arm_keys: Vec<_> = domains
                        .iter()
                        .map(|domain| Predicate::from_column_value(domain))
                        .collect();
                    // A field release below an outer row cannot stand in for that row.
                    // Consult physical keys from the other arms only for whole-row releases.
                    let outermost = std::cell::LazyCell::new(|| {
                        domains
                            .iter()
                            .flat_map(|domain| (0..domain.len()).map(|i| domain.index_at(i)))
                            .collect::<Vec<_>>()
                    });
                    let mut presence = Predicate::True;
                    for (arm, keys) in arm_keys.iter().enumerate() {
                        let extra = match &released[arm] {
                            Some(guard) if !guard.is_empty() && !guard.whole_keys().is_false() => {
                                Predicate::union_all(
                                    outermost
                                        .iter()
                                        .filter(|key| {
                                            !keys.contains(key)
                                                && gave_back(arm, std::slice::from_ref(*key))
                                        })
                                        .map(|key| Predicate::point(key.clone()))
                                        .collect(),
                                )
                            }
                            _ => Predicate::False,
                        };
                        presence = if extra.is_false() {
                            presence.intersect(keys)
                        } else {
                            presence.intersect(&keys.union(&extra))
                        };
                    }
                    (presence, arm_keys)
                };
                let intersect_pred = tiles
                    .iter()
                    .map(|tile| {
                        if tile.values_at(CurryLevel::new(1)).holds_a_level() {
                            tile.complete_keys()
                        } else {
                            tile.level_statement()
                        }
                    })
                    .reduce(|a, b| a.intersect(&b))
                    .expect("Zip has inputs");

                // Filter each tile to the intersection of present positions
                // (compute "to_remove" as that tile's domain minus the
                // intersection, then drop those rows).
                let rows_level = self.level.enclosing().expect("a pair stands beneath a row");
                let mut filtered_tiles: Vec<Tile> = Vec::with_capacity(tiles.len());
                // A pair is complete where every arm's key is: each level above the pair
                // states the meet of the arms' statements, not the skeleton arm's alone,
                // which calls a row complete that another arm is still filling.
                let mut standing: Vec<Predicate> = Vec::new();
                for (arm, mut filtered) in tiles.into_iter().enumerate() {
                    for depth in 1..self.level.index() {
                        let stated = filtered.values_at(CurryLevel::new(depth)).level_statement();
                        match standing.get_mut(depth - 1) {
                            Some(meet) => *meet = meet.intersect(&stated),
                            None => standing.push(stated),
                        }
                    }
                    if let Some(keys) = arm_keys.get(arm) {
                        let to_remove = keys.minus(&presence);
                        if to_remove.as_bool() != Some(false) {
                            filtered.remove_guarded(TileGuard::Function(FunctionGuard::Domain(
                                to_remove,
                            )));
                        }
                        filtered.compact();
                    }
                    filtered_tiles.push(filtered);
                }
                let arm_rows: Vec<_> = filtered_tiles
                    .iter()
                    .map(|t| t.paths_at(rows_level))
                    .collect();
                debug_assert!(
                    !flat
                        || arm_rows.iter().all(|paths| {
                            paths.iter().collect::<HashSet<_>>()
                                == arm_rows[0].iter().collect::<HashSet<_>>()
                        }),
                    "a flat zip's arms hold exactly the paired keys: {arm_rows:?}"
                );
                let (skeleton_at, skeleton_rows) = arm_rows
                    .iter()
                    .enumerate()
                    .max_by_key(|(_, paths)| paths.len())
                    .expect("Zip has at least one input");
                // The output keeps the skeleton's order. Every other arm holds a subset of the
                // skeleton's rows: at a flat zip each arm holds exactly the paired keys, and
                // beneath a standing level an arm lacks only rows it gave back.
                let mut seen = None;
                for (arm, paths) in arm_rows.iter().enumerate() {
                    if arm == skeleton_at || paths == skeleton_rows {
                        continue;
                    }
                    let seen =
                        seen.get_or_insert_with(|| skeleton_rows.iter().collect::<HashSet<_>>());
                    assert!(
                        paths.iter().all(|path| seen.contains(path)),
                        "Zip: arm {arm} holds a row the skeleton arm {skeleton_at} lacks"
                    );
                }
                let mut codomains: Vec<Tile> = Vec::with_capacity(filtered_tiles.len());
                let mut absent: HashMap<SmolStr, BitSet> = HashMap::new();
                // What a level inside a value states is the pair's to say only beneath the rows it
                // pairs: a row one arm states something about and the pair does not hold yet
                // arrives later.
                let paired = std::cell::LazyCell::new(|| {
                    if rows_level == CurryLevel::OUTERMOST {
                        presence
                    } else {
                        Predicate::union_all(
                            skeleton_rows
                                .iter()
                                .map(|p| Predicate::exactly(p))
                                .collect(),
                        )
                    }
                });
                for (arm, filtered) in filtered_tiles.iter_mut().enumerate() {
                    let held = &arm_rows[arm];
                    // Lift the values out, leaving the chain of keys behind: what stays is
                    // the output's own shape, and every input has to agree on it.
                    let mut values = std::mem::replace(
                        filtered.values_at_mut(self.level),
                        Tile::record(HashMap::new()),
                    );
                    // A statement naming rows is narrowed to the paired ones; one naming none
                    // is about every row and says nothing a withheld row could contradict.
                    if values.holds_a_level() {
                        values.map_level_predicates(
                            &mut |depth, stated| match stated.qualifies() {
                                true => {
                                    stated.intersect(&Predicate::True.qualified_by(&paired, depth))
                                }
                                false => stated.clone(),
                            },
                        );
                    }
                    if held == skeleton_rows {
                        // Equal item paths put the values in the same order. Empty groups
                        // can occupy different positions without contributing any values.
                        codomains.push(values);
                        continue;
                    }
                    let at: HashMap<&Vec<Value>, usize> =
                        held.iter().enumerate().map(|(i, p)| (p, i)).collect();
                    let cells: Vec<Option<usize>> = skeleton_rows
                        .iter()
                        .map(|path| {
                            let cell = at.get(path).copied();
                            assert!(
                                cell.is_some() || gave_back(arm, path),
                                "Zip: arm {arm} lacks row {path:?}, which it has not given back"
                            );
                            cell
                        })
                        .collect();
                    if let Some(order) = cells.iter().copied().collect::<Option<Vec<_>>>() {
                        codomains.push(values.select_rows(&order));
                        continue;
                    }
                    let (aligned, missing) = align_keyless(values, &cells);
                    if let Some(missing) = missing {
                        absent.insert(self.names[arm].clone(), missing);
                    }
                    codomains.push(aligned);
                }
                let skeleton = filtered_tiles.swap_remove(skeleton_at);

                let names = &self.names;
                let codomain_record = Tile::Record {
                    fields: codomains
                        .into_iter()
                        .enumerate()
                        .map(move |(i, cv)| (names[i].clone(), cv))
                        .collect(),
                    absent,
                };
                let mut out = skeleton;
                *out.values_at_mut(self.level) = codomain_record;
                // The pair's enclosing level holds a record of the arms' values beneath it, which
                // no key of that level follows; the levels above it stand over the skeleton
                // arm's keys, stated as the arms' meet, and keep its flag.
                let enclosing = self.level.enclosing().expect("a pair stands beneath a row");
                if let Tile::DataFunction {
                    keys_follow_beneath,
                    ..
                } = out.values_at_mut(enclosing)
                {
                    *keys_follow_beneath = KeysFollow::DoesNot;
                }
                for (at, meet) in standing.into_iter().enumerate() {
                    let Tile::DataFunction {
                        domain_predicate, ..
                    } = out.values_at_mut(CurryLevel::new(at + 1))
                    else {
                        unreachable!("the levels above the pair are collections")
                    };
                    *domain_predicate = meet;
                }
                let Tile::DataFunction {
                    domain_predicate, ..
                } = &mut out
                else {
                    unreachable!("the skeleton is one of the collection inputs")
                };
                *domain_predicate = intersect_pred;
                for (depth, keys) in rejected.iter().enumerate() {
                    if keys.is_false() {
                        continue;
                    }
                    let level = CurryLevel::new(depth);
                    debug_assert!(
                        out.paths_at(level)
                            .iter()
                            .all(|path| !keys.contains_path(path)),
                        "the pair holds no row an arm rejected: {keys:?} in {out:?}"
                    );
                    let Tile::DataFunction {
                        domain_predicate, ..
                    } = out.values_at_mut(level)
                    else {
                        unreachable!("the levels above the pair are collections")
                    };
                    *domain_predicate = domain_predicate.union(keys);
                }
                // An arm's statement about the levels beneath the pair holds beneath the rows
                // that arm holds, and the pair holds only the rows every arm does: beneath a
                // row one arm has reached and another has not, the pair has promised nothing
                // yet (`src/interpreter/design-operators.md`, "The completeness contract").
                // So each level beneath the pair is complete only beneath the rows the pair
                // holds or calls complete.
                if self
                    .inputs
                    .iter()
                    .any(|i| i.tiling().values_at(self.level).holds_a_level())
                {
                    let Tile::DataFunction {
                        domain_predicate, ..
                    } = out.values_at(rows_level)
                    else {
                        unreachable!("the pair stands beneath a collection")
                    };
                    let vouched = paired.union(domain_predicate);
                    qualify_beneath(out.values_at_mut(self.level), &vouched);
                }
                out
            }
            other => panic!("Zip: every input must be a function tile, got {other:?}"),
        }
    }
}

impl TileProducer for ZipProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        for (i, input) in self.inputs.iter().enumerate() {
            visit(&format!("_{i}"), &**input);
        }
    }

    /// It keeps its input's keys above its level and computes the values beneath it.
    fn restates(&self) -> Restates {
        Restates::Above(self.level)
    }

    fn input_level(&self, role: &str, level: CurryLevel) -> Option<CurryLevel> {
        // An exact field read can descend through the collection levels of its input.
        let arm: usize = role.strip_prefix('_')?.parse().ok()?;
        Some(if self.level.index() == 1 {
            level.max(CurryLevel::new(
                self.inputs[arm].tiling().levels().saturating_sub(1),
            ))
        } else {
            level
        })
    }

    fn get(&self, guard: TileGuard) -> Tile {
        self.checked_get(guard, &|guard| {
            let Some(rows) = guard.enclosing_rows() else {
                return self.get_impl(guard);
            };
            let projection = guard.projection_for(self);
            let mut answer = match self.matched_field(&projection) {
                Some((arm, name)) => self.read_field(guard, arm, name),
                None => self.get_impl(rows),
            };
            answer.restrict_to(&projection, self.tiling());
            answer
        })
    }

    /// The arms share the pair's keys, so each arm is pulled at the projection.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        // An arm's deleted rows are dropped here, and the pair holds no row an arm has dropped.
        // An arm that rejected a row states it complete, and so does the pair
        // ([`Self::assemble`]). A row an arm dropped because the zip released it to that arm is
        // already in the arm's withheld region, so the pair states nothing of it.
        let mut tiles = Vec::with_capacity(self.inputs.len());
        let mut dropped = Vec::with_capacity(self.inputs.len());
        let mut rejected = vec![Predicate::False; self.level.index()];
        for input in &self.inputs {
            let mut tile = input.get(projection.guard(input.tiling()));
            let withheld = std::cell::LazyCell::new(|| input.withheld_guard());
            if tile.holds_deleted_rows() {
                for (depth, keys) in rejected.iter_mut().enumerate() {
                    *keys = keys.union(&tile.rejected_at(CurryLevel::new(depth), &withheld));
                }
            }
            // Presence is read off the key columns, so a key an arm has dropped is gone
            // from them first.
            dropped.push(compact_answer(&mut tile, || (*withheld).clone()));
            tiles.push(tile);
        }
        // Beneath a standing level, `limit_keys_at` demotes a key released above the pair: a
        // keyless arm gives the key back, while a sibling holding a level keeps it
        // ([`ZipProducer::release_impl`]). Such a key stays; only a row an arm lacks without
        // having released it is one the arms disagree on. A flat zip demotes nothing, so it reads
        // neither this nor `held`.
        let flat = self.level.index() == 1;
        let released: Vec<Option<TileGuard>> = self
            .names
            .iter()
            .zip(self.inputs.iter())
            .map(|(name, input)| {
                // In canonical form, where a release of every cell under a key names the
                // key, which is what a path is read against.
                (!flat && !input.tiling().values_at(self.level).holds_a_level()).then(|| {
                    TileGuard::flatten_or(vec![crate::interpreter::tiling::onto_record_field(
                        self.reclaimed_guard().clone(),
                        self.level.index(),
                        name,
                        input.tiling(),
                    )])
                })
            })
            .collect();
        let rows_level = self.level.enclosing().expect("a pair stands beneath a row");
        let held: Vec<_> = match flat {
            true => Vec::new(),
            false => tiles.iter().map(|t| t.paths_at(rows_level)).collect(),
        };
        // Compare both keys and run boundaries at every standing level. The same leaves
        // alone would miss an empty group or an item under a different parent.
        let aligned = (0..self.level.index()).all(|depth| {
            let at = CurryLevel::new(depth);
            let Tile::DataFunction {
                row_starts, domain, ..
            } = tiles[0].values_at(at)
            else {
                return false;
            };
            tiles[1..].iter().all(|tile| {
                matches!(tile.values_at(at),
                Tile::DataFunction { row_starts: starts, domain: keys, .. }
                    if starts == row_starts && keys == domain)
            })
        });
        let flat_rows = flat.then(|| match aligned {
            true => {
                let Tile::DataFunction { domain, .. } = &tiles[0] else {
                    unreachable!()
                };
                FlatZipRows {
                    paired: Predicate::from_column_value(domain),
                    arm_keys: Vec::new(),
                }
            }
            false => FlatZipRows::common(&tiles),
        });
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        for (arm, paths) in state.held.iter_mut().zip(held) {
            arm.extend(paths);
        }
        debug_assert!(
            !flat || state.held.iter().all(HashSet::is_empty),
            "a flat zip records no rows an arm has held"
        );
        let finish = |mut state: std::sync::MutexGuard<'_, ZipState>,
                      emitted: Option<&Predicate>| {
            for (arm, guard) in dropped.into_iter().enumerate() {
                if let Some(guard) = guard {
                    state.remember_dropped(arm, guard);
                }
            }
            if let Some(keys) = emitted {
                state.emitted = state.emitted.union(keys);
            }
            self.reclaimed_guard()
        };
        let (mut out, obsolete) = if aligned || flat {
            // A release may now reclaim any emitted row. Assembly uses only owned tiles and the
            // rows decided above.
            let obsolete = finish(state, flat_rows.as_ref().map(|rows| &rows.paired));
            #[cfg(test)]
            if let Some(pause) = tests::AFTER_MATCH.take() {
                pause();
            }
            (
                self.assemble(tiles, &rejected, &released, flat_rows, |_, _| false),
                obsolete,
            )
        } else {
            let gave_back = |arm: usize, path: &[Value]| {
                released[arm]
                    .as_ref()
                    .is_some_and(|guard| guard.covers_path(path))
                    && state.held[arm].iter().any(|row| row.starts_with(path))
            };
            let out = self.assemble(tiles, &rejected, &released, None, gave_back);
            let obsolete = finish(state, None);
            (out, obsolete)
        };
        if !obsolete.is_empty() {
            out.remove_guarded(obsolete);
        }
        out.restrict_to(&projection, self.tiling());
        out
    }

    /// Each arm is released its part of the zip's accumulated release, less what would give back
    /// a row the pair still stands on.
    ///
    /// - A keyless arm (a scalar, an accumulator or a store) is released only the pairs released
    ///   whole and the keys released above the pair ([`whole_pair_rows`]). Releasing its cell at
    ///   a row gives the row back, so it keeps the cell until every field of the pair is
    ///   released, a sibling collection field that stays open at that key included.
    /// - An arm whose values hold a level is released its field's part of the release, with the
    ///   keys at the pair's enclosing level cut to those the whole-pair release names
    ///   ([`limit_keys_at`]). It gives up the inner rows a consumer took and keeps the key.
    ///
    /// What the arms are released follows from the accumulated release alone, which recovery
    /// replays onto a fresh zip. An arm that gave back the row of a pair still standing would
    /// leave the row present on one arm and absent on another, and only the pull-time record of
    /// which arm gave it back could pair it again.
    fn release_impl(&self, issued: &Issued, _obsolete_guard: TileGuard) {
        let level = self.level.index();

        let reclaimed = self.reclaimed_guard();
        let pair = self.base.tiling.values_at(self.level).empty_guard();
        let whole =
            TileGuard::flatten_or(vec![whole_pair_rows(reclaimed.clone(), 0, level, &pair)]);
        let enclosing = level - 1;
        let whole_keys = keys_at(&whole, enclosing);
        for (name, input) in self.names.iter().zip(self.inputs.iter()) {
            // A zip pairs its arms at the same positions, so the levels above the pair name the
            // same keys of every arm; at the pair each arm is one field of the record, and takes
            // that field's part.
            let field_of = |guard: &TileGuard| {
                TileGuard::flatten_or(vec![crate::interpreter::tiling::onto_record_field(
                    guard.clone(),
                    level,
                    name,
                    input.tiling(),
                )])
            };
            let guard = if whole.is_universal() {
                input.tiling().universal_guard()
            } else if input.tiling().values_at(self.level).holds_a_level() {
                limit_keys_at(field_of(&reclaimed), enclosing, &whole_keys)
            } else if whole.is_empty() {
                input.tiling().empty_guard()
            } else {
                field_of(&whole)
            };
            input.release(issued, guard);
        }
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        for paths in &mut state.held {
            paths.retain(|path| !whole.covers_path(path));
        }
        if whole.is_universal() {
            state.emitted = Predicate::False;
        } else if let TileGuard::Function(FunctionGuard::Domain(keys)) = &whole {
            state.emitted = state.emitted.minus(keys);
        }
    }
}

/// The part of `guard`, a release of a [`Zip`]'s output, that covers whole pairs: the keys it
/// releases above the pair, and the pairs it releases in full, without the fields it releases
/// of a pair it keeps. `depth` counts the levels `guard` stands beneath, the pair standing
/// beneath `level`, and `empty` is the release of no pair.
fn whole_pair_rows(guard: TileGuard, depth: usize, level: usize, empty: &TileGuard) -> TileGuard {
    match guard {
        TileGuard::Or(arms) => TileGuard::flatten_or(
            arms.into_iter()
                .map(|arm| whole_pair_rows(arm, depth, level, empty))
                .collect(),
        ),
        g if depth == level => match g.is_universal() {
            true => g,
            false => empty.clone(),
        },
        TileGuard::Function(FunctionGuard::Codomain(inner)) => TileGuard::Function(
            FunctionGuard::Codomain(Box::new(whole_pair_rows(*inner, depth + 1, level, empty))),
        ),
        g => g,
    }
}

/// The keys `guard`, in canonical form, names at `depth` codomain steps.
fn keys_at(guard: &TileGuard, depth: usize) -> Predicate {
    match guard {
        TileGuard::Or(arms) => arms.iter().map(|arm| keys_at(arm, depth)).collect(),
        TileGuard::Function(FunctionGuard::Codomain(inner)) if depth > 0 => {
            keys_at(inner, depth - 1)
        }
        TileGuard::Function(FunctionGuard::Domain(pred)) => pred.descend(depth),
        _ => Predicate::False,
    }
}

/// `guard`, in canonical form, naming at `depth` codomain steps only the keys `released`
/// names; what it names beneath the keys is left as it is.
fn limit_keys_at(guard: TileGuard, depth: usize, released: &Predicate) -> TileGuard {
    match guard {
        TileGuard::Or(arms) => TileGuard::flatten_or(
            arms.into_iter()
                .map(|arm| limit_keys_at(arm, depth, released))
                .collect(),
        ),
        TileGuard::Function(FunctionGuard::Codomain(inner)) if depth > 0 => TileGuard::Function(
            FunctionGuard::Codomain(Box::new(limit_keys_at(*inner, depth - 1, released))),
        ),
        TileGuard::Function(FunctionGuard::Domain(pred)) => {
            CurryLevel::new(depth).wrap_guard(TileGuard::Function(FunctionGuard::Domain(
                pred.descend(depth).intersect(released),
            )))
        }
        other => other,
    }
}

/// A value with no level of its own, rearranged onto the rows `cells` names: row `r` takes
/// the value's cell `cells[r]`, and holds none where that is `None`. A scalar answers the
/// rows it holds none at, for the record it is a field of to state; a record states its own
/// fields'.
fn align_keyless(values: Tile, cells: &[Option<usize>]) -> (Tile, Option<BitSet>) {
    match values {
        column @ Tile::Scalar(_) => {
            let picked: Vec<usize> = cells.iter().flatten().copied().collect();
            let missing: BitSet = (0..cells.len()).filter(|&r| cells[r].is_none()).collect();
            let n = picked.len();
            (
                column.select_indices(picked.into_iter(), n),
                (!missing.is_empty()).then_some(missing),
            )
        }
        Tile::Record { fields, absent } => {
            assert!(
                absent.is_empty(),
                "Zip: a record arm holding no cell of a field at a row is aligned field by \
                 field, which this one already is: {absent:?}"
            );
            let mut absent = HashMap::new();
            let fields = fields
                .into_iter()
                .map(|(name, field)| {
                    let (aligned, missing) = align_keyless(field, cells);
                    if let Some(missing) = missing {
                        absent.insert(name.clone(), missing);
                    }
                    (name, aligned)
                })
                .collect();
            (Tile::Record { fields, absent }, None)
        }
        other => panic!(
            "Zip: an arm short of rows the others hold gave them back, which only an arm \
             holding no level does: {other:?}"
        ),
    }
}

/// Build a product value from N components: a `Tile::Record` whose fields are `_0`, `_1`,
/// … for a tuple, or the source's own names for a record.
///
/// [`SelectField`] is the eliminator. See `src/interpreter/design-operators.md`, "A product
/// value is a record of tiles".
pub struct MakeRecord {
    base: OperatorBase,
    /// Field names in input order, used when producing `Tile::Record` tiles.
    names: Vec<SmolStr>,
    inputs: Vec<Arc<dyn TileOperator>>,
}

impl MakeRecord {
    /// Construct a `MakeRecord` whose fields are `inputs`, named `_0`, `_1`, … in order.
    ///
    /// Each field keeps its input's tiling, whatever that is.
    pub fn new(inputs: Vec<Arc<dyn TileOperator>>) -> Self {
        assert!(!inputs.is_empty(), "MakeRecord requires at least one input");
        let names = (0..inputs.len()).map(tuple_field).collect();
        Self::new_impl(names, inputs)
    }

    /// Construct a `MakeRecord` with explicit named fields for record literals.
    ///
    /// Like [`Self::new`] but uses the caller-supplied field names instead of
    /// the synthetic `_0`, `_1`, … names used for tuples.
    pub fn new_named(inputs: Vec<(SmolStr, Arc<dyn TileOperator>)>) -> Self {
        assert!(!inputs.is_empty(), "MakeRecord requires at least one input");
        let (names, ops) = inputs.into_iter().unzip();
        Self::new_impl(names, ops)
    }

    fn new_impl(names: Vec<SmolStr>, inputs: Vec<Arc<dyn TileOperator>>) -> Self {
        let tiling = Tiling::Record(
            names
                .iter()
                .zip(inputs.iter())
                .map(|(name, op)| (name.clone(), op.tiling().clone()))
                .collect(),
        );
        Self {
            base: OperatorBase::new(tiling),
            names,
            inputs,
        }
    }
}

impl TileOperator for MakeRecord {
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
        use crate::interpreter::notifications::{AlignedInputs, InputRows};
        let aligned = (consumer.readiness() == Readiness::Whole)
            .then(|| AlignedInputs::new(CurryLevel::OUTERMOST, self.inputs.len()));
        let shared = shared_consumer(consumer);
        forwarding_subscription(MakeRecordProducer {
            base: ProducerBase::new(
                MakeRecordProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            names: self.names.clone(),
            // A region of an operand names that field of the record.
            inputs: self
                .names
                .iter()
                .zip(&self.inputs)
                .enumerate()
                .map(|(arm, (name, input))| {
                    let downstream = forwarding_consumer_keeping_keys(&shared);
                    let reader = match &aligned {
                        Some(aligned) => aligned.consumer(arm, InputRows::Whole, downstream),
                        None => downstream,
                    };
                    input.clone().subscribe(
                        input.tiling().universal_guard(),
                        crate::interpreter::notifications::fielding(
                            name.clone(),
                            self.names.clone(),
                            reader,
                        ),
                        cx,
                    )
                })
                .collect(),
        })
    }
}

/// Producer for [`MakeRecord`]: pulls every operand and builds a `Tile::Record` of their
/// tiles.
struct MakeRecordProducer {
    base: ProducerBase,
    names: Vec<SmolStr>,
    inputs: Vec<Box<dyn TileProducer>>,
}

impl TileProducer for MakeRecordProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        for (i, input) in self.inputs.iter().enumerate() {
            visit(&format!("{i}"), &**input);
        }
    }

    /// A record of values has no keys to project: the projection names each field's part, and
    /// each operand is pulled at its field's part. A guard naming keys is a consumer's bug.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection(&self.name());
        if let Projection::Keys { .. } = projection {
            panic!(
                "{} is a record of values, which has no keys to project: {projection_guard:?}",
                self.name()
            );
        }
        // An operand withholds what [`Self::release_impl`] told it a consumer finished with, so a
        // field that settled early is not re-delivered.
        let fields: HashMap<SmolStr, Tile> = self
            .names
            .iter()
            .zip(self.inputs.iter())
            .map(|(name, input)| {
                let field = projection.field(name);
                let tile = match field {
                    Projection::Nothing => input.tiling().empty_tile(),
                    field => input.get(field.guard(input.tiling())),
                };
                (name.clone(), tile)
            })
            .collect();
        Tile::record(fields)
    }

    fn obsolete_guard(&self) -> TileGuard {
        TileGuard::Record(
            self.names
                .iter()
                .cloned()
                .zip(self.inputs.iter().map(|input| input.obsolete_guard()))
                .collect(),
        )
    }

    fn forward_release(&self, issued: &Issued, guard: TileGuard) {
        assert!(
            guard.check_from(self.tiling()),
            "{guard:?} vs {:?}",
            self.tiling()
        );
        self.release_impl(issued, TileGuard::flatten_or(vec![guard]));
    }

    fn release_impl(&self, issued: &Issued, guard: TileGuard) {
        // A release after retirement still reaches the operands so they can finish
        // reclamation on a repeated delivery, including an empty one.
        let guard = if guard.is_empty() {
            let released = self.obsolete_guard();
            if !released.is_universal() {
                return;
            }
            released
        } else {
            guard
        };
        let TileGuard::Record(fields) = guard else {
            unreachable!("a normalized release of a product value names its fields")
        };
        for (name, input) in self.names.iter().zip(&self.inputs) {
            input.release(issued, fields[name].clone());
        }
    }
}

/// Pick one field out of a **product value**, or one component out of a record codomain:
/// the eliminator for [`MakeRecord`], handing back that field's tile.
///
/// The `RecordField` application is the other projection, and it reads a record one row
/// at a time, so every field must fit in a column. See
/// `src/interpreter/design-operators.md`, "A product value is a record of tiles".
pub struct SelectField {
    base: OperatorBase,
    /// The product whose field this selects.
    input: Arc<dyn TileOperator>,
    /// The field's name — `_0`, `_1`, … for a tuple.
    name: SmolStr,
}

/// Restate a selector's release at field `name` in the product `tiling`.
/// Enclosing keys release those records whole. Unused collection fields remain available at
/// later rows: a zip needs their presence to retain each record. Unused keyless fields can be
/// released whole because a zip represents their missing cells. A bare product has no enclosing
/// rows, so its unused fields are released whole.
fn guard_at_field(tiling: &Tiling, name: &str, guard: TileGuard) -> TileGuard {
    fn at_field(tiling: &Tiling, name: &str, guard: TileGuard, under_keys: bool) -> TileGuard {
        match tiling {
            Tiling::DataFunction { codomain, .. } => match guard {
                g if g.is_universal() => tiling.universal_guard(),
                TileGuard::Function(FunctionGuard::Codomain(inner)) => TileGuard::Function(
                    FunctionGuard::Codomain(Box::new(at_field(codomain, name, *inner, true))),
                ),
                TileGuard::Or(arms) => TileGuard::flatten_or(
                    arms.into_iter()
                        .map(|arm| at_field(tiling, name, arm, under_keys))
                        .collect(),
                ),
                keys @ TileGuard::Function(FunctionGuard::Domain(_)) => keys,
                other => unreachable!("a collection's guard is a function guard, got {other:?}"),
            },
            Tiling::Record(fields) => {
                let release_unused = !under_keys || guard.is_universal();
                TileGuard::Record(
                    fields
                        .iter()
                        .map(|(field, tiling)| {
                            let released = if field == name {
                                guard.clone()
                            } else if release_unused || !tiling.holds_a_level() {
                                tiling.universal_guard()
                            } else {
                                tiling.empty_guard()
                            };
                            (field.clone(), released)
                        })
                        .collect(),
                )
            }
            other => unreachable!("SelectField's input holds a record, got {other}"),
        }
    }
    // A qualified field guard can also name a whole enclosing position.
    let guard = if tiling.is_data_function()
        && !matches!(guard, TileGuard::Function(FunctionGuard::Domain(_)))
    {
        if guard.is_empty() {
            return tiling.empty_guard();
        }
        TileGuard::flatten_or(vec![guard])
    } else {
        guard
    };
    at_field(tiling, name, guard, false)
}

/// Replace the record at a chain's deepest values with its `name` field, keeping the levels.
fn select_field_tiling(tiling: &Tiling, name: &str) -> Tiling {
    match tiling {
        Tiling::DataFunction { domain, codomain } => Tiling::DataFunction {
            domain: domain.clone(),
            codomain: Box::new(select_field_tiling(codomain, name)),
        },
        Tiling::Record(fields) => fields.get(name).cloned().unwrap_or_else(|| {
            panic!("SelectField({name}) over a product with no such field; got {tiling}")
        }),
        other => panic!(
            "SelectField reads a product value, so its input's values are a record; got {other}"
        ),
    }
}

impl SelectField {
    /// Construct a `SelectField` for `name` over a product value.
    ///
    /// The record may sit under any number of levels — a collection of products is one
    /// product per key — and the selection keeps them, because what it replaces is the
    /// record where it stands.
    ///
    /// # Panics
    ///
    /// Panics unless `input`'s deepest values are a `Tiling::Record` holding `name`.
    pub fn new(input: Arc<dyn TileOperator>, name: impl Into<SmolStr>) -> Self {
        let name = name.into();
        let tiling = select_field_tiling(input.tiling(), &name);
        Self {
            base: OperatorBase::new(tiling),
            input,
            name,
        }
    }
}

impl TileOperator for SelectField {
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
        // A stream of records is pulled at the projection, and a record of values at the part of
        // the selected field the projection names, whose regions are the selected field's part of
        // the record's.
        let consumer = match self.input.tiling().is_data_function() {
            true => crate::interpreter::notifications::selecting_field_beneath_keys(
                self.name.clone(),
                consumer,
            ),
            false => {
                crate::interpreter::notifications::selecting_field(self.name.clone(), consumer)
            }
        };
        // An intent may only widen on its way upstream, so the input is asked for all of
        // it. [`guard_at_field`] narrows, which is sound for a release and not here.
        let input_tiling = self.input.tiling();
        let input_producer =
            self.input
                .clone()
                .subscribe(input_tiling.universal_guard(), consumer, cx);
        forwarding_subscription(SelectFieldProducer {
            base: ProducerBase::new(
                SelectFieldProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            input: input_producer,
            name: self.name.clone(),
        })
    }

    /// The input's correlation, one step further into the record: what the `RecordField`
    /// application reports for the same projection.
    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        let mut correlation = self.input.result_correlation()?;
        correlation.push(TilePathStep::Record(self.name.clone()));
        Some(correlation)
    }
}

/// Producer for [`SelectField`].
///
/// **A pull of a record of values names the selected field.** A [`Memo`] over the record answers
/// a pull from what it has read, so a pull naming one field reads only what the memo was consumed
/// at. Every field reaches the memo: a field's change and completion arrive as that part of the
/// record (`notifications::fielding`), and a field nothing pushes is read at the start
/// (`src/interpreter/design-dispatcher.md`, "Running a compiled program"). A pull of a stream of
/// records may name keys of the stream the field sits under, since a key brings every field of
/// its record. A release names this field's part; enclosing keys release their whole records
/// ([`guard_at_field`]).
struct SelectFieldProducer {
    base: ProducerBase,
    input: Box<dyn TileProducer>,
    name: SmolStr,
}

impl TileProducer for SelectFieldProducer {
    impl_producer_base!();

    /// A stream of records keeps its keys at every level above the record, so its input is pulled
    /// at a projection there; the levels of a field that is itself a collection are inside the
    /// record's values. A product of collections is pulled at the selected field's part, at any
    /// level of the field.
    fn restates(&self) -> Restates {
        match self.input.tiling().is_data_function() {
            true => Restates::Above(CurryLevel::values_of(self.input.tiling())),
            false => Restates::Every,
        }
    }

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    /// A stream of records keeps its keys under the field, so the input is pulled at the
    /// projection. A product of collections has no keys of its own: it is pulled at the selected
    /// field's part of the projection ([`Projection::of_field`]), and the field cut after.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let input_guard = match self.input.tiling().is_data_function() {
            true => projection.guard(self.input.tiling()),
            false => {
                Projection::of_field(&self.name, projection.clone()).guard(self.input.tiling())
            }
        };
        let mut tile = self.input.get(input_guard);
        // A row holding no cell of this field gave that cell back to this reader's release
        // (`Tile::Record`'s `absent`), and the field is the whole value here, so the row
        // leaves with it. The record gathers its other fields' cells along.
        let missing = match tile.deepest_values() {
            Tile::Record { absent, .. } => absent.get(&self.name).cloned(),
            _ => None,
        };
        if let Some(missing) = missing {
            let rows = tile.deepest_values().rows();
            let level = CurryLevel::innermost_of(self.input.tiling())
                .expect("only a record beneath a level holds no cell at a row");
            tile.values_at_mut(level).retain_keys(
                &(0..rows)
                    .map(|row| !missing.contains(row))
                    .collect::<Vec<bool>>(),
            );
        }
        // The record stands at the chain's deepest values, so the field takes its place and
        // every level above it is left where it was.
        let slot = tile.deepest_values_mut();
        let Tile::Record { mut fields, .. } = std::mem::replace(slot, Tile::record(HashMap::new()))
        else {
            panic!("SelectField({}) expected a record tile", self.name);
        };
        *slot = fields.remove(&self.name).unwrap_or_else(|| {
            panic!(
                "SelectField({}) over a record tile with no such field",
                self.name
            )
        });
        // Rows already deleted by the input never reach this consumer ([`compact_answer`]).
        compact_answer(&mut tile, || {
            crate::interpreter::tiling::onto_record_field(
                self.input.withheld_guard(),
                self.input.tiling().levels(),
                &self.name,
                self.tiling(),
            )
        });
        // A row is complete for this field once the field's value is, where the input states a
        // row complete only once all its fields are. A plain field is complete once held, so each
        // held row is; a field of any other value states nothing here.
        tile.state_held_values_complete();
        tile.restrict_to(&projection, self.tiling());
        tile
    }

    fn obsolete_guard(&self) -> TileGuard {
        crate::interpreter::tiling::onto_record_field(
            self.input.obsolete_guard(),
            self.input.tiling().levels(),
            &self.name,
            self.tiling(),
        )
    }

    fn forward_release(&self, issued: &Issued, guard: TileGuard) {
        assert!(guard.check_from(self.tiling()));
        self.release_impl(issued, guard);
    }

    fn release_impl(&self, issued: &Issued, obsolete_guard: TileGuard) {
        let released = guard_at_field(self.input.tiling(), &self.name, obsolete_guard);
        self.input.release(issued, released);
    }
}

#[cfg(test)]
mod nested_projection_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{
        ProjectionSpyOp, assert_conforms_beneath, two_levels_of_ints,
    };

    fn spy() -> Arc<dyn TileOperator> {
        let (tile, tiling) = two_levels_of_ints();
        Arc::new(ProjectionSpyOp::new(tile, tiling).0)
    }

    #[test]
    fn a_wrap_beneath_two_levels_answers_a_projection_of_paths() {
        assert_conforms_beneath(|| {
            Arc::new(RecordWrap::new_at("a".into(), spy(), CurryLevel::new(2)))
        });
    }

    #[test]
    fn a_zip_beneath_two_levels_answers_a_projection_of_paths() {
        assert_conforms_beneath(|| {
            Arc::new(Zip::new_at(
                vec!["a".into(), "b".into()],
                vec![spy(), spy()],
                CurryLevel::new(2),
            ))
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, QuietSpy, ReleaseSpy, ScriptedProducer, TestTileProducer, assert_release_replays,
        keys_between,
    };
    use crate::interpreter::{BaseType, ColumnValue, Extent, Value, validate_tile};
    use bit_set::BitSet;

    /// A row an arm deletes leaves the matched pairs, so a later one-field read of it consults
    /// every arm rather than the one whose field it reads.
    #[test]
    fn a_row_an_arm_drops_is_no_matched_pair() {
        let row = |k| Predicate::point(Value::UInt(k));
        let mut state = ZipState::new(2);
        state.emitted = row(7).union(&row(8));
        state.remember_dropped(0, TileGuard::Function(FunctionGuard::Domain(row(7))));
        assert!(!state.emitted.contains_path(&[Value::UInt(7)]));
        assert!(state.emitted.contains_path(&[Value::UInt(8)]));
    }

    #[rstest::rstest]
    #[case::row_close(true)]
    #[case::remaining_history_keys(false)]
    fn zip_announces_the_first_match_then_reads_only_the_new_history_item(
        #[case] closes_row: bool,
        #[values(true, false)] orders_first: bool,
    ) {
        use crate::interpreter::tile_operators::test_helpers::{
            ConsumeInPipeline, NotifyingOp, RegionLog, notify_input,
        };
        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let keyed = |value| Tiling::data_function(Extent::uint_range(16), value);
        let by_customer = |values, closed| {
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(vec![7])),
                Box::new(values),
                if closed {
                    Predicate::point(Value::UInt(7))
                } else {
                    Predicate::False
                },
                BitSet::new(),
            )
        };
        let orders = |items: &[u64], closed| {
            by_customer(
                Tile::grouped(
                    vec![0],
                    Tile::Scalar(ColumnValue::UInts(items.to_vec())),
                    Box::new(Tile::Scalar(ColumnValue::Ints(
                        items.iter().map(|x| *x as i64 * 10).collect(),
                    ))),
                    Predicate::False,
                    BitSet::new(),
                ),
                closed,
            )
        };
        let name_ty = keyed(int.clone());
        let orders_ty = keyed(keyed(int));
        let (name, name_push, name_value, name_reads) =
            NotifyingOp::scripted(name_ty.empty_tile(), name_ty.clone());
        let (history, history_push, history_value, history_reads) =
            NotifyingOp::scripted(orders_ty.empty_tile(), orders_ty.clone());
        let zip = Arc::new(Zip::new_at(
            vec!["name".into(), "history".into()],
            vec![Arc::new(name), Arc::new(history)],
            CurryLevel::new(1),
        ));
        let ty = zip.tiling().clone();
        let (log, notifications) = RegionLog::new();
        let input = zip.subscribe(
            ty.universal_guard(),
            Box::new(log),
            &mut SubscribeContext::new(),
        );
        let mut memo = MemoProducer::over(input, &ty);
        let point = |k| Predicate::point(Value::UInt(k));
        let row = Projection::admitting(point(7));
        let order = |i| Projection::of_path(&[Value::UInt(7), Value::UInt(i)]);
        let pop = || std::mem::take(&mut *notifications.write().unwrap());
        let consume = |memo: &mut MemoProducer, p: &Projection| {
            memo.consume_in_pipeline(InputId::ONLY, p.guard(&ty))
        };
        let deliver_orders = || {
            *history_value.write().unwrap() = orders(&[1, 2], false);
            notify_input(&history_push, &order(1).union(&order(2)));
        };
        let deliver_name = || {
            *name_value.write().unwrap() =
                by_customer(Tile::Scalar(ColumnValue::Ints(vec![42])), true);
            notify_input(&name_push, &row);
        };
        if orders_first {
            deliver_orders();
            assert!(pop().is_empty());
            deliver_name();
        } else {
            deliver_name();
            assert!(pop().is_empty());
            deliver_orders();
        }
        assert_eq!(pop(), vec![row.clone()]);
        consume(&mut memo, &row);
        let first = memo.read_in_pipeline(row.guard(&ty));
        let Tile::Record { fields, .. } = first.deepest_values() else {
            unreachable!()
        };
        assert_eq!(fields["name"], Tile::Scalar(ColumnValue::Ints(vec![42])));
        assert_eq!(
            fields["history"].deepest_values(),
            &Tile::Scalar(ColumnValue::Ints(vec![10, 20]))
        );
        name_reads.write().unwrap().clear();
        history_reads.write().unwrap().clear();
        *history_value.write().unwrap() = orders(&[1, 2, 3], false);
        notify_input(&history_push, &order(3));
        let item = Projection::within(
            CurryLevel::OUTERMOST,
            point(7),
            Projection::of_field("history", Projection::admitting(point(3))),
        );
        assert_eq!(pop(), vec![item.clone()]);
        consume(&mut memo, &item);
        assert!(name_reads.read().unwrap().is_empty());
        assert_eq!(*history_reads.read().unwrap(), [order(3).guard(&orders_ty)]);
        let answer = memo.read_in_pipeline(item.guard(&ty));
        assert_eq!(answer.to_guard(), item.guard(&ty));
        let Tile::Record { fields, .. } = answer.deepest_values() else {
            unreachable!()
        };
        assert_eq!(
            fields["history"].deepest_values(),
            &Tile::Scalar(ColumnValue::Ints(vec![30]))
        );
        // Either form of closure arrives without an order. The memo still learns that
        // customer 7 is complete, including the orders that arrived before the name.
        *history_value.write().unwrap() = orders(&[1, 2, 3], true);
        let closing = if closes_row {
            row.clone()
        } else {
            row.minus(&order(1).union(&order(2)).union(&order(3)))
        };
        notify_input(&history_push, &closing);
        assert_eq!(pop(), vec![row.clone()]);
        consume(&mut memo, &row);
        let closed = memo.read_in_pipeline(row.guard(&ty));
        assert!(closed.to_guard().subsumes(&row.guard(&ty)));
        let Tile::Record { fields, .. } = closed.deepest_values() else {
            unreachable!()
        };
        assert_eq!(
            fields["history"].deepest_values(),
            &Tile::Scalar(ColumnValue::Ints(vec![10, 20, 30]))
        );
    }

    fn record_wrap_over(
        input_tile: Tile,
        input_tiling: Tiling,
        name: &str,
    ) -> (RecordWrapProducer, Arc<RwLock<Vec<TileGuard>>>) {
        let (spy, log) = ReleaseSpy::new(input_tile, input_tiling.clone());
        let level = CurryLevel::new(1);
        let record = Tiling::Record(
            [(SmolStr::new(name), input_tiling.values_at(level).clone())]
                .into_iter()
                .collect(),
        );
        let out_tiling = with_values_at(&input_tiling, level, record);
        let producer = RecordWrapProducer {
            base: ProducerBase::unowned(RecordWrapProducer::alloc_id(), &out_tiling),
            name: SmolStr::new(name),
            level,
            input: Box::new(spy),
        };
        (producer, log)
    }

    fn keyed_ints() -> (Tile, Tiling) {
        let int = Extent::Base(BaseType::Int);
        let tiling = Tiling::data_function(Extent::Base(BaseType::UInt), Tiling::cells(int));
        let tile = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::from_ints(vec![10, 20])),
            Predicate::True,
            BitSet::new(),
        );
        (tile, tiling)
    }

    /// The keys of the input pass through and its values become the one field of a record.
    #[test]
    fn record_wrap_keeps_the_keys_and_wraps_the_values() {
        let (tile, tiling) = keyed_ints();
        let (mut producer, _) = record_wrap_over(tile, tiling, "f");
        let wrapped = producer.read_in_pipeline(producer.tiling().universal_guard());
        let Tile::DataFunction {
            domain, codomain, ..
        } = &wrapped
        else {
            panic!("a wrapped function is a function, got {wrapped:?}");
        };
        assert_eq!(domain.len(), 2, "the keys pass through");
        let Tile::Record { fields, .. } = codomain.as_ref() else {
            panic!("the values are a record, got {codomain:?}");
        };
        assert_eq!(fields.len(), 1);
        let Some(values @ Tile::Scalar(_)) = fields.get(&SmolStr::new("f")) else {
            panic!("the one field holds the input's values, got {fields:?}");
        };
        assert_eq!(values.len(), 2);
    }

    /// Wrap the records that pass a collection-valued filter. Rows 42 and 43 pass and
    /// row 44 is rejected; each has two independently releasable scalar fields.
    fn wrapped_filtered_records() -> Box<dyn TileProducer> {
        let uint = Extent::Base(BaseType::UInt);
        let field = Tiling::cells(uint.clone());
        let data = Tile::record(
            [
                ("qty".into(), Tile::from_uints(vec![1, 2, 3])),
                ("price".into(), Tile::from_uints(vec![10, 20, 30])),
            ]
            .into(),
        );
        let keyed = |tile, values| {
            Arc::new(Constant::collection(
                Tile::data_function(
                    Tile::from_uints(vec![42, 43, 44]),
                    Box::new(tile),
                    Predicate::True,
                    BitSet::new(),
                ),
                Tiling::data_function(uint.clone(), values),
            ))
        };
        let filter = Filter::new_at(
            keyed(
                data,
                Tiling::Record([("qty".into(), field.clone()), ("price".into(), field)].into()),
            ),
            keyed(
                Tile::Scalar(ColumnValue::Bools(vec![true, true, false])),
                Tiling::cells(Extent::Base(BaseType::Bool)),
            ),
            CurryLevel::OUTERMOST,
        );
        let wrap = Arc::new(RecordWrap::new_at(
            "item".into(),
            Arc::new(filter),
            CurryLevel::new(1),
        ));
        let whole = wrap.tiling().universal_guard();
        wrap.subscribe(whole, Box::new(|| {}), &mut SubscribeContext::new())
    }

    fn at_row_42(part: Projection) -> Projection {
        Projection::within(
            CurryLevel::OUTERMOST,
            Predicate::point(Value::UInt(42)),
            part,
        )
    }

    #[test]
    fn filter_and_record_wrap_derive_an_existing_data_release() {
        let wrap = wrapped_filtered_records();
        let qty = Projection::of_field("qty", Projection::Everything);
        // Model a subscription which already carries a release. Neither wrapper has
        // received release(), so a separate local release record would still be empty.
        wrap.visit_input_producers(&mut |_, filter| {
            let released = at_row_42(qty.clone()).guard(filter.tiling());
            filter.visit_input_producers(&mut |role, input| {
                if role == "input" {
                    input.release(&Issued::test(), released.clone());
                }
            });
            assert_eq!(
                filter.obsolete_guard(),
                TileGuard::flatten_or(vec![released])
            );
        });
        let reported = at_row_42(Projection::of_field("item", qty)).guard(wrap.tiling());
        assert_eq!(wrap.obsolete_guard(), TileGuard::flatten_or(vec![reported]));
    }

    #[test]
    fn wrapped_filter_releases_rows_and_keeps_the_mask_for_a_partly_released_record() {
        let wrap = wrapped_filtered_records();
        let part = |name| {
            at_row_42(Projection::of_field(
                "item",
                Projection::of_field(name, Projection::Everything),
            ))
            .guard(wrap.tiling())
        };
        let row_43 = Projection::admitting(Predicate::point(Value::UInt(43))).guard(wrap.tiling());
        wrap.release(&Issued::test(), row_43);
        wrap.release(&Issued::test(), part("qty"));
        let mask_released = |row| {
            let mut answer = None;
            wrap.visit_input_producers(&mut |_, filter| {
                filter.visit_input_producers(&mut |role, input| {
                    if role == "predicate" {
                        answer = Some(input.obsolete_guard().covers_path(&[Value::UInt(row)]));
                    }
                });
            });
            answer.expect("a collection mask")
        };
        assert!(mask_released(43));
        assert!(!mask_released(42));
        let read = || {
            crate::interpreter::dispatcher::in_a_run(|| {
                let mut answer = wrap.get(wrap.tiling().universal_guard());
                answer.compact();
                answer
            })
        };
        let answer = read();
        let Tile::DataFunction {
            domain, codomain, ..
        } = answer
        else {
            panic!("wrapped collection")
        };
        assert_eq!(*domain, Tile::from_uints(vec![42]));
        let Tile::Record { fields, .. } = *codomain else {
            panic!("wrapper record")
        };
        let Tile::Record { fields, absent } = &fields["item"] else {
            panic!("item record")
        };
        assert!(absent["qty"].contains(0));
        assert!(fields["qty"].is_empty());
        assert_eq!(fields["price"], Tile::from_uints(vec![10]));
        wrap.release(&Issued::test(), part("price"));
        assert!(mask_released(42));
        assert!(wrap.obsolete_guard().covers_path(&[Value::UInt(42)]));
        assert!(read().is_empty());
    }

    /// The universal release of the record reaches the input whole.
    // Debug builds deliberately query release history before and after each read
    // to check the producer contract, independently of production field cleanup.
    #[cfg(not(debug_assertions))]
    #[test]
    fn a_forwarding_read_does_not_query_the_childs_release_history() {
        struct Input {
            reader: Box<dyn TileProducer>,
        }
        impl TileProducer for Input {
            fn base(&self) -> &ProducerBase {
                self.reader.base()
            }
            fn base_mut(&mut self) -> &mut ProducerBase {
                self.reader.base_mut()
            }
            fn get_impl(&self, guard: TileGuard) -> Tile {
                self.reader.get(guard)
            }
            fn release_impl(&self, issued: &Issued, guard: TileGuard) {
                self.reader.release(issued, guard);
            }
            fn obsolete_guard(&self) -> TileGuard {
                panic!("ordinary read queried the child's release history")
            }
        }
        let (tile, tiling) = keyed_ints();
        let (mut wrap, _) = record_wrap_over(tile, tiling, "f");
        wrap.input = Box::new(Input { reader: wrap.input });
        let whole = wrap.tiling().universal_guard();
        let answer = crate::interpreter::dispatcher::in_a_run(|| wrap.get(whole));
        assert!(!answer.is_empty());
        assert!(wrap.base().local_release.get().is_none());
    }

    #[test]
    fn record_wrap_forwards_a_release_to_its_input() {
        let (tile, tiling) = keyed_ints();
        let (producer, log) = record_wrap_over(tile, tiling, "f");
        producer.release(&Issued::test(), producer.tiling().universal_guard());
        assert!(
            log.read()
                .unwrap_or_else(PoisonError::into_inner)
                .iter()
                .any(|g| g.is_universal()),
            "the universal release reaches the input, saw {:?}",
            log.read().unwrap_or_else(PoisonError::into_inner)
        );
    }

    /// A release of the record's keys reaches the input as the same keys.
    #[test]
    fn record_wrap_forwards_a_release_of_its_keys() {
        let (tile, tiling) = keyed_ints();
        let (producer, log) = record_wrap_over(tile, tiling, "f");
        let key_zero = Predicate::at_or_below(Value::UInt(0));
        producer.release(
            &Issued::test(),
            TileGuard::Function(FunctionGuard::Domain(key_zero.clone())),
        );
        assert_eq!(
            *log.read().unwrap_or_else(PoisonError::into_inner),
            vec![TileGuard::Function(FunctionGuard::Domain(key_zero))],
            "key 0 of the record is key 0 of the input"
        );
    }

    /// A release of part of the field reaches the input as that part of its values. The field's
    /// values are a collection, so a part of them is a region and not the whole: the arm of
    /// `onto_record_field` that restates a record guard for the field's operand.
    #[test]
    fn record_wrap_forwards_the_part_of_the_field_a_release_names() {
        let int = Extent::Base(BaseType::Int);
        let uint = Extent::Base(BaseType::UInt);
        let tiling = Tiling::data_function(
            uint.clone(),
            Tiling::data_function(uint, Tiling::cells(int)),
        );
        let (producer, log) = record_wrap_over(tiling.empty_tile(), tiling.clone(), "f");
        let key_zero = TileGuard::Function(FunctionGuard::Domain(Predicate::at_or_below(
            Value::UInt(0),
        )));
        let field = TileGuard::Record(HashMap::from([(SmolStr::new("f"), key_zero.clone())]));
        producer.release(
            &Issued::test(),
            TileGuard::Function(FunctionGuard::Codomain(Box::new(field))),
        );
        assert_eq!(
            *log.read().unwrap_or_else(PoisonError::into_inner),
            vec![TileGuard::Function(FunctionGuard::Codomain(Box::new(
                key_zero.clone()
            )))],
            "key 0 of the field's values is key 0 of the input's values"
        );
    }

    /// A universal guard names every field, so every operand is released. Swallowing it
    /// strands every producer beneath a record field, and because [`FanOut`] forwards the
    /// intersection of its branches' guards, one branch that never releases blocks
    /// reclamation for all of them.
    #[test]
    fn make_record_forwards_a_universal_release_to_every_component() {
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let mut logs = Vec::new();
        let mut inputs: Vec<Box<dyn TileProducer>> = Vec::new();
        for _ in 0..2 {
            let (spy, log) =
                ReleaseSpy::new(Tile::Scalar(ColumnValue::Ints(vec![1])), tiling.clone());
            logs.push(log);
            inputs.push(Box::new(spy));
        }
        let out_tiling = Tiling::Record((0..2).map(|i| (tuple_field(i), tiling.clone())).collect());
        let producer = MakeRecordProducer {
            base: ProducerBase::unowned(MakeRecordProducer::alloc_id(), &out_tiling),
            names: (0..2).map(tuple_field).collect(),
            inputs,
        };

        producer.release(&Issued::test(), out_tiling.universal_guard());
        producer.release(&Issued::test(), out_tiling.empty_guard());
        for (i, log) in logs.iter().enumerate() {
            let seen = log.read().unwrap_or_else(PoisonError::into_inner);
            assert_eq!(seen.len(), 2, "operand {i} receives the repeat release");
            assert!(seen.iter().all(TileGuard::is_universal));
        }
    }

    /// An empty guard names no field, so it reaches no operand.
    #[test]
    fn make_record_does_not_forward_an_empty_release() {
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let (spy, log) = ReleaseSpy::new(Tile::Scalar(ColumnValue::Ints(vec![1])), tiling.clone());
        let out_tiling = Tiling::Record([(tuple_field(0), tiling.clone())].into_iter().collect());
        let producer = MakeRecordProducer {
            base: ProducerBase::unowned(MakeRecordProducer::alloc_id(), &out_tiling),
            names: vec![tuple_field(0)],
            inputs: vec![Box::new(spy)],
        };

        producer.release(&Issued::test(), out_tiling.empty_guard());
        assert!(
            log.read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty(),
            "an empty release names nothing to free, so nothing is forwarded"
        );
    }

    /// A guard between the two extremes names one field, and that field's operand is
    /// what it releases. A product whose components settle at different moments is
    /// released a field at a time as a matter of course, so this is the ordinary
    /// case rather than an edge: `to_guard` reports a settled component as covered
    /// and an unsettled one as not.
    ///
    /// The operand is what withholds the released region afterwards — a conforming
    /// producer answers a released region empty — so what is asserted here is that
    /// the guard reaches the right one and not its neighbour.
    #[test]
    fn make_record_releases_the_operand_a_guard_names() {
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let mut logs = Vec::new();
        let mut inputs: Vec<Box<dyn TileProducer>> = Vec::new();
        for _ in 0..2 {
            let (spy, log) =
                ReleaseSpy::new(Tile::Scalar(ColumnValue::Ints(vec![1])), tiling.clone());
            logs.push(log);
            inputs.push(Box::new(spy));
        }
        let names: Vec<SmolStr> = (0..2).map(tuple_field).collect();
        let out_tiling =
            Tiling::Record(names.iter().map(|n| (n.clone(), tiling.clone())).collect());
        let producer = MakeRecordProducer {
            base: ProducerBase::unowned(MakeRecordProducer::alloc_id(), &out_tiling),
            names: names.clone(),
            inputs,
        };

        // Field `_0` released, `_1` still live — neither empty nor universal.
        let partial = TileGuard::Record(
            [
                (names[0].clone(), TileGuard::Scalar(Predicate::True)),
                (names[1].clone(), TileGuard::Scalar(Predicate::False)),
            ]
            .into_iter()
            .collect(),
        );
        producer.release(&Issued::test(), partial);

        assert_eq!(
            *logs[0].read().unwrap_or_else(PoisonError::into_inner),
            vec![TileGuard::Scalar(Predicate::True)],
            "the named field's operand is released",
        );
        assert!(
            logs[1]
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .iter()
                .all(TileGuard::is_empty),
            "the other operand is not, got {:?}",
            logs[1].read().unwrap_or_else(PoisonError::into_inner),
        );
    }

    #[test]
    fn a_record_announces_one_field_while_its_sibling_is_pending() {
        use crate::interpreter::tile_operators::test_helpers::{
            NotifyingOp, RegionLog, notify_input,
        };
        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let (x, push) = NotifyingOp::new(Tile::from_ints(vec![1]), int.clone());
        let (y, _) = NotifyingOp::new(int.empty_tile(), int);
        let record = Arc::new(MakeRecord::new_named(vec![
            ("x".into(), Arc::new(x)),
            ("y".into(), Arc::new(y)),
        ]));
        let (log, seen) = RegionLog::new();
        let guard = record.tiling().universal_guard();
        let _reader = record.subscribe(guard, Box::new(log), &mut SubscribeContext::new());
        notify_input(&push, &Projection::Everything);
        assert_eq!(
            *seen.read().unwrap(),
            [Projection::of_field("x", Projection::Everything)]
        );
    }

    #[test]
    fn make_record_reads_a_sibling_after_field_release_and_reports_its_inputs() {
        let int = Extent::Base(BaseType::Int);
        let field = |value| {
            Arc::new(Constant::new(Value::Int(value), int.clone())) as Arc<dyn TileOperator>
        };
        let op = Arc::new(MakeRecord::new_named(vec![
            ("qty".into(), field(3)),
            ("price".into(), field(50)),
        ]));
        let whole = op.tiling().universal_guard();
        let reader = op.subscribe(whole.clone(), Box::new(|| {}), &mut SubscribeContext::new());
        let qty = Projection::of_field("qty", Projection::Everything).guard(reader.tiling());
        reader.release(&Issued::test(), qty.clone());
        assert!(reader.base().local_release.get().is_none());
        assert_eq!(reader.obsolete_guard(), qty);
        let read = || crate::interpreter::dispatcher::in_a_run(|| reader.get(whole.clone()));
        let Tile::Record { fields, .. } = read() else {
            panic!("expected a record")
        };
        assert!(fields["qty"].is_empty());
        assert_eq!(fields["price"], Tile::from_ints(vec![50]));

        // The second operand records its own release. A separate local record would
        // still describe price as live until MakeRecord itself received another release.
        reader.visit_input_producers(&mut |role, input| {
            if role == "1" {
                input.release(&Issued::test(), input.tiling().universal_guard());
            }
        });
        assert!(reader.obsolete_guard().is_universal());
        let Tile::Record { fields, .. } = read() else {
            panic!("expected a record")
        };
        assert!(fields.values().all(Tile::is_empty));
    }

    /// `UInt ⤇ {a: Int, xs: UInt ⤇ Int}`: a record holding a collection, under a level.
    fn record_under_a_level() -> Tiling {
        Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::Record(HashMap::from([
                ("a".into(), Tiling::cells(Extent::Base(BaseType::Int))),
                (
                    "xs".into(),
                    Tiling::data_function(
                        Extent::Base(BaseType::UInt),
                        Tiling::cells(Extent::Base(BaseType::Int)),
                    ),
                ),
            ])),
        )
    }

    /// An operator that states a correlation and is never subscribed.
    struct Correlated {
        tiling: Tiling,
        correlation: Vec<TilePathStep>,
    }

    impl TileOperator for Correlated {
        fn tiling(&self) -> &Tiling {
            &self.tiling
        }

        fn visit_inputs(&self, _visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {}

        fn subscribe(
            self: Arc<Self>,
            _intent_guard: TileGuard,
            _consumer: Box<dyn Consumer>,
            _cx: &mut SubscribeContext,
        ) -> Box<dyn TileProducer> {
            unreachable!("only the correlation is read")
        }

        fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
            Some(self.correlation.clone())
        }
    }

    /// A selection is one record step further in than its input, as the `RecordField`
    /// application it stands in for reports; `MapResultWithSource` needs the path.
    #[test]
    fn select_field_extends_its_input_correlation_by_the_field() {
        let select = SelectField::new(
            Arc::new(Correlated {
                tiling: record_under_a_level(),
                correlation: vec![TilePathStep::Codomain],
            }),
            "a",
        );
        assert_eq!(
            select.result_correlation(),
            Some(vec![
                TilePathStep::Codomain,
                TilePathStep::Record("a".into())
            ]),
        );
    }

    /// Releasing a whole row leaves all sibling fields at the remaining rows available.
    #[test]
    fn small_morsels_release_only_the_selected_records_rows() {
        let scalar = Tiling::cells(Extent::Base(BaseType::Int));
        let input_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::Record(HashMap::from([
                ("a".into(), scalar.clone()),
                ("b".into(), scalar),
            ])),
        );
        let (spy, log) = ReleaseSpy::new(
            Tile::Scalar(ColumnValue::Ints(vec![])),
            input_tiling.clone(),
        );
        let output_tiling = select_field_tiling(&input_tiling, "a");
        let producer = SelectFieldProducer {
            base: ProducerBase::unowned(SelectFieldProducer::alloc_id(), &output_tiling),
            input: Box::new(spy),
            name: "a".into(),
        };
        let rows = TileGuard::Function(FunctionGuard::Domain(Predicate::at_or_below(Value::UInt(
            0,
        ))));
        producer.release(&Issued::test(), rows.clone());
        let same_row_at_field =
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Scalar(
                Predicate::qualified(Predicate::at_or_below(Value::UInt(0)), Predicate::True),
            ))));
        producer.release(&Issued::test(), same_row_at_field);
        assert!(producer.base().local_release.get().is_none());
        assert_eq!(
            *log.read().unwrap_or_else(PoisonError::into_inner),
            vec![rows.clone(), rows]
        );
    }

    #[test]
    fn small_morsels_keep_unused_collections_while_record_cells_are_live() {
        let scalar = Tiling::cells(Extent::Base(BaseType::Int));
        let selected = Tiling::Record(HashMap::from([
            ("x".into(), scalar.clone()),
            ("y".into(), scalar.clone()),
        ]));
        let sibling = Tiling::data_function(Extent::uint_range(2), scalar.clone());
        let input = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::Record(HashMap::from([
                ("a".into(), selected),
                ("xs".into(), sibling.clone()),
                ("q".into(), scalar),
            ])),
        );
        let cells = TileGuard::Record(HashMap::from([
            ("x".into(), TileGuard::Scalar(Predicate::True)),
            ("y".into(), TileGuard::Scalar(Predicate::False)),
        ]));
        let released = guard_at_field(
            &input,
            "a",
            TileGuard::Function(FunctionGuard::Codomain(Box::new(cells.clone()))),
        );
        assert_eq!(
            released,
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
                HashMap::from([
                    ("a".into(), cells),
                    ("xs".into(), sibling.empty_guard()),
                    ("q".into(), TileGuard::Scalar(Predicate::True)),
                ])
            ))))
        );
    }

    /// Over a bare product the other fields are released whole and the selected one as its
    /// consumer released it.
    #[test]
    fn select_field_over_a_bare_product_releases_every_other_field() {
        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let product = Tiling::Record(HashMap::from([
            ("a".into(), int.clone()),
            ("b".into(), int.clone()),
        ]));
        assert_eq!(
            guard_at_field(&product, "a", TileGuard::Scalar(Predicate::False)),
            TileGuard::Record(HashMap::from([
                ("a".into(), TileGuard::Scalar(Predicate::False)),
                ("b".into(), TileGuard::Scalar(Predicate::True)),
            ])),
        );
    }

    /// A collection with keys `0, 1, 2` whose row 1 a filter rejected, which states the row
    /// complete ([`Tile::reject_keys`]).
    fn rejected_collection() -> Tile {
        let mut tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2])),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![10, 11, 12]))),
            Predicate::False,
            BitSet::new(),
        );
        tile.reject_keys(&[true, false, true]);
        tile
    }

    /// Whether a guard in `released` names row `key` of a one-level collection.
    fn releases_row(released: &[TileGuard], key: u64) -> bool {
        released.iter().any(|g| g.covers_path(&[Value::UInt(key)]))
    }

    /// The field's rejected row is dropped from what `SelectField` emits and stays stated
    /// complete, so a release of the answer names it, and a fresh producer releases it the same.
    #[test]
    fn select_field_releases_a_rejected_row_it_drops() {
        let field_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let input_tiling = Tiling::Record(HashMap::from([("xs".into(), field_tiling.clone())]));
        let released = assert_release_replays(|| {
            let (spy, log) = ReleaseSpy::new(
                Tile::record(HashMap::from([("xs".into(), rejected_collection())])),
                input_tiling.clone(),
            );
            let producer: Box<dyn TileProducer> = Box::new(SelectFieldProducer {
                base: ProducerBase::unowned(SelectFieldProducer::alloc_id(), &field_tiling),
                input: Box::new(spy),
                name: "xs".into(),
            });
            (producer, vec![log])
        });
        assert!(
            releases_row(&released[0], 1),
            "the field's row 1 is released: {released:?}"
        );
    }

    /// A row holding no cell of the selected field gave that cell back, so it leaves the
    /// output rather than standing under its key with no value: `a` holds `5` at key `1`
    /// only, beside `b`, a collection still growing under both keys.
    #[test]
    fn select_field_drops_a_row_whose_cell_was_given_back() {
        let uint = || Extent::Base(BaseType::UInt);
        let int = || Extent::Base(BaseType::Int);
        let row_tiling = Tiling::Record(HashMap::from([
            ("a".into(), Tiling::cells(int())),
            (
                "b".into(),
                Tiling::data_function(uint(), Tiling::cells(int())),
            ),
        ]));
        let input_tiling = Tiling::data_function(uint(), row_tiling);
        let field_tiling = Tiling::data_function(uint(), Tiling::cells(int()));
        let input = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::Record {
                fields: HashMap::from([
                    ("a".into(), Tile::Scalar(ColumnValue::Ints(vec![5]))),
                    (
                        "b".into(),
                        Tile::grouped(
                            vec![0, 1],
                            Tile::Scalar(ColumnValue::UInts(vec![0, 0])),
                            Box::new(Tile::Scalar(ColumnValue::Ints(vec![7, 8]))),
                            Predicate::False,
                            BitSet::new(),
                        ),
                    ),
                ]),
                absent: HashMap::from([("a".into(), BitSet::from_iter([0]))]),
            }),
            Predicate::False,
            BitSet::new(),
        );
        let mut producer = SelectFieldProducer {
            base: ProducerBase::unowned(SelectFieldProducer::alloc_id(), &field_tiling),
            input: Box::new(TestTileProducer::new(input, input_tiling.clone())),
            name: "a".into(),
        };
        let out = producer.read_in_pipeline(producer.tiling().universal_guard());
        let Tile::DataFunction {
            domain, codomain, ..
        } = &out
        else {
            panic!("the field is a collection: {out:?}")
        };
        assert_eq!(*domain, Box::new(Tile::Scalar(ColumnValue::UInts(vec![1]))));
        assert_eq!(**codomain, Tile::Scalar(ColumnValue::Ints(vec![5])));
    }

    /// What `SelectField(a)` states complete over key `0` of rows `{a, b}`, where `b` is a
    /// collection still growing: first with `a` holding `earlier`, then after the part of key
    /// `0` that holds `later` merges into its input.
    fn stated_as_a_arrives(earlier: Tile, later: Tile, a_tiling: Tiling) -> (Predicate, Predicate) {
        let uint = || Extent::Base(BaseType::UInt);
        let int = || Extent::Base(BaseType::Int);
        let row_tiling = Tiling::Record(HashMap::from([
            ("a".into(), a_tiling.clone()),
            (
                "b".into(),
                Tiling::data_function(uint(), Tiling::cells(int())),
            ),
        ]));
        let input_tiling = Tiling::data_function(uint(), row_tiling);
        let field_tiling = Tiling::data_function(uint(), a_tiling);
        // Key `0`'s part holding `a` and the `b` element at `b_key`.
        let part = |a: Tile, b_key: u64| {
            let b = Tile::grouped(
                vec![0],
                Tile::Scalar(ColumnValue::UInts(vec![b_key])),
                Box::new(Tile::Scalar(ColumnValue::Ints(vec![7]))),
                Predicate::False,
                BitSet::new(),
            );
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(vec![0])),
                Box::new(Tile::record(HashMap::from([
                    ("a".into(), a),
                    ("b".into(), b),
                ]))),
                Predicate::False,
                BitSet::new(),
            )
        };
        let (input, cell) = ScriptedProducer::new(part(earlier, 0), input_tiling.clone());
        let mut producer = SelectFieldProducer {
            base: ProducerBase::unowned(SelectFieldProducer::alloc_id(), &field_tiling),
            input: Box::new(input),
            name: "a".into(),
        };
        let mut stated = || {
            let out = producer.read_in_pipeline(producer.tiling().universal_guard());
            assert!(validate_tile(&out), "{out:?}");
            let Tile::DataFunction {
                domain_predicate, ..
            } = out
            else {
                panic!("the field is a collection: {out:?}")
            };
            domain_predicate
        };
        let before = stated();
        cell.write()
            .unwrap_or_else(PoisonError::into_inner)
            .merge(part(later, 1));
        (before, stated())
    }

    /// A selected scalar that has not arrived leaves its row open, and the row is complete once
    /// the scalar arrives.
    #[test]
    fn select_field_leaves_a_row_open_until_its_scalar_arrives() {
        let (before, after) = stated_as_a_arrives(
            Tile::Scalar(ColumnValue::Ints(vec![])),
            Tile::Scalar(ColumnValue::Ints(vec![5])),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        assert!(before.is_false(), "{before:?}");
        assert!(after.contains(&Value::UInt(0)), "{after:?}");
    }

    /// A selected record of scalars with one field arrived leaves its row open, and the row is
    /// complete once the other field arrives.
    #[test]
    fn select_field_leaves_a_row_open_until_every_field_of_its_record_arrives() {
        let int = || Tiling::cells(Extent::Base(BaseType::Int));
        let record_tiling =
            Tiling::Record(HashMap::from([("x".into(), int()), ("y".into(), int())]));
        let record = |x: Vec<i64>, y: Vec<i64>| {
            Tile::record(HashMap::from([
                ("x".into(), Tile::Scalar(ColumnValue::Ints(x))),
                ("y".into(), Tile::Scalar(ColumnValue::Ints(y))),
            ]))
        };
        let (before, after) = stated_as_a_arrives(
            record(vec![5], vec![]),
            record(vec![], vec![6]),
            record_tiling,
        );
        assert!(before.is_false(), "{before:?}");
        assert!(after.contains(&Value::UInt(0)), "{after:?}");
    }

    /// A zip over two arms of one-level collections of integers, named `a` and `b`, reading
    /// `arms` through spies that log what they are released.
    fn zip_over(arms: [Tile; 2]) -> (Box<dyn TileProducer>, Vec<GuardLog>) {
        let input_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let output_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::Record(HashMap::from([
                ("a".into(), Tiling::cells(Extent::Base(BaseType::Int))),
                ("b".into(), Tiling::cells(Extent::Base(BaseType::Int))),
            ])),
        );
        let [a, b] = arms;
        let (spy_a, log_a) = ReleaseSpy::new(a, input_tiling.clone());
        let (spy_b, log_b) = ReleaseSpy::new(b, input_tiling);
        let zip = ZipProducer {
            level: CurryLevel::new(1),
            state: Mutex::new(ZipState::new(2)),
            base: ProducerBase::unowned(ZipProducer::alloc_id(), &output_tiling),
            names: vec!["a".into(), "b".into()],
            inputs: vec![Box::new(spy_a), Box::new(spy_b)],
        };
        (Box::new(zip), vec![log_a, log_b])
    }

    /// The collection of [`rejected_collection`] with row 1 live and nothing stated.
    fn live_collection() -> Tile {
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2])),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![10, 11, 12]))),
            Predicate::False,
            BitSet::new(),
        )
    }

    /// A row both arms reject is dropped from what `Zip` emits and stays stated complete, so a
    /// release of the answer reaches each arm, and a fresh zip releases it the same.
    #[test]
    fn zip_releases_a_row_its_arms_reject() {
        let released =
            assert_release_replays(|| zip_over([rejected_collection(), rejected_collection()]));
        for arm in &released {
            assert!(
                releases_row(arm, 1),
                "each arm's row 1 is released: {released:?}"
            );
        }
    }

    /// A row one arm rejects is no pair, whatever the other arm holds there, so the zip states it
    /// complete although the other arm does not.
    #[test]
    fn zip_states_complete_a_row_one_arm_rejects() {
        let (mut zip, _) = zip_over([rejected_collection(), live_collection()]);
        let answer = zip.read_in_pipeline(zip.tiling().universal_guard());
        let Tile::DataFunction {
            domain,
            domain_predicate,
            ..
        } = &answer
        else {
            panic!("a zip of collections is a collection: {answer:?}")
        };
        assert_eq!(**domain, Tile::Scalar(ColumnValue::UInts(vec![0, 2])));
        assert!(
            domain_predicate.contains(&Value::UInt(1)),
            "row 1 is stated: {domain_predicate:?}"
        );
    }

    /// A row arm `a` rejects while arm `b` holds it live is released to both arms by the release
    /// of the answer, and a fresh zip releases it the same.
    #[test]
    fn zip_releases_a_row_one_arm_rejects_to_both_arms() {
        let released =
            assert_release_replays(|| zip_over([rejected_collection(), live_collection()]));
        for arm in &released {
            assert!(
                releases_row(arm, 1),
                "each arm's row 1 is released: {released:?}"
            );
        }
    }

    // ── ZipProducer: asymmetric per-branch presence ────────────────────────

    #[test]
    fn zip_pairs_items_when_its_arms_store_an_empty_group_in_different_positions() {
        let grouped = |parents, starts, values| {
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(parents)),
                Box::new(Tile::grouped(
                    starts,
                    Tile::Scalar(ColumnValue::UInts(vec![3, 4])),
                    Box::new(Tile::Scalar(ColumnValue::Ints(values))),
                    Predicate::True,
                    BitSet::new(),
                )),
                Predicate::True,
                BitSet::new(),
            )
        };
        let levels = |values| {
            Tiling::data_function(
                Extent::Base(BaseType::UInt),
                Tiling::data_function(Extent::Base(BaseType::UInt), values),
            )
        };
        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let inputs = [
            (vec![7, 8], vec![0, 2], vec![13, 14]),
            (vec![8, 7], vec![0, 0], vec![23, 24]),
        ]
        .into_iter()
        .map(|(parents, starts, values)| {
            Box::new(TestTileProducer::new(
                grouped(parents, starts, values),
                levels(int.clone()),
            )) as Box<dyn TileProducer>
        })
        .collect();
        let output = levels(Tiling::tuple(&[int.clone(), int]));
        let mut zip = ZipProducer {
            level: CurryLevel::new(2),
            state: Mutex::new(ZipState::new(2)),
            base: ProducerBase::unowned(ZipProducer::alloc_id(), &output),
            names: (0..2).map(tuple_field).collect(),
            inputs,
        };
        let result = zip.read_in_pipeline(output.universal_guard());
        assert!(
            result
                .paths_at(CurryLevel::OUTERMOST)
                .contains(&vec![Value::UInt(8)])
        );
        assert_eq!(
            result.paths_at(CurryLevel::new(1)),
            [
                vec![Value::UInt(7), Value::UInt(3)],
                vec![Value::UInt(7), Value::UInt(4)]
            ]
        );
        let Tile::Record { fields, .. } = result.values_at(CurryLevel::new(2)) else {
            panic!("zip pairs its inputs");
        };
        for (index, expected) in [(0, vec![13, 14]), (1, vec![23, 24])] {
            assert_eq!(
                scalar_tile_to_column_value(fields[&tuple_field(index)].clone()),
                Tile::Scalar(ColumnValue::Ints(expected))
            );
        }
    }

    /// Two `DataFunction` inputs with different sets of present positions.
    /// The output should restrict to the intersection of those positions.
    #[test]
    fn zip_producer_intersects_branch_presence() {
        let input_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::cells(Extent::Base(BaseType::UInt)),
        );
        let tile_a = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2])),
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![10, 11, 12]))),
            // Non-terminal: branch A has emitted [0, 1, 2] but its
            // upstream hasn't yet signaled "no more".
            Predicate::False,
            BitSet::new(),
        );
        let tile_b = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![20, 21]))),
            Predicate::False,
            BitSet::new(),
        );

        let output_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::Record(HashMap::from([
                ("a".into(), Tiling::cells(Extent::Base(BaseType::UInt))),
                ("b".into(), Tiling::cells(Extent::Base(BaseType::UInt))),
            ])),
        );
        let mut zip = ZipProducer {
            level: CurryLevel::new(1),
            state: Mutex::new(ZipState::new(2)),
            base: ProducerBase::unowned(ZipProducer::alloc_id(), &output_tiling),
            names: vec!["a".into(), "b".into()],
            inputs: vec![
                Box::new(TestTileProducer::new(tile_a, input_tiling.clone())),
                Box::new(TestTileProducer::new(tile_b, input_tiling)),
            ],
        };

        let result = zip.read_in_pipeline(zip.tiling().universal_guard());
        let Tile::DataFunction {
            domain, codomain, ..
        } = result
        else {
            panic!("expected Function output, got {result:?}");
        };
        // Intersection of [0, 1, 2] and [0, 1] is [0, 1].
        let Tile::Scalar(ColumnValue::UInts(domain_vals)) = *domain else {
            panic!("expected UInts keys, got {domain:?}");
        };
        assert_eq!(
            domain_vals,
            vec![0, 1],
            "output keys should be the intersection of input presences"
        );

        let Tile::Record {
            fields: field_tiles,
            ..
        } = *codomain
        else {
            panic!("expected Record values");
        };
        assert_eq!(
            scalar_tile_to_column_value(field_tiles.get("a").unwrap().clone()),
            Tile::Scalar(ColumnValue::UInts(vec![10, 11])),
            "branch a's values should be filtered to positions [0, 1]",
        );
        assert_eq!(
            scalar_tile_to_column_value(field_tiles.get("b").unwrap().clone()),
            Tile::Scalar(ColumnValue::UInts(vec![20, 21])),
            "branch b's values should remain [0, 1] (already its full presence)",
        );
    }

    /// A pair's keys are complete where every arm's are, each arm's read through
    /// `Tile::level_statement`: the collection arm's keys follow its complete level beneath, so the
    /// pair's keys are complete though no arm's `domain_predicate` says so alone. The pair's level
    /// follows no level of its own: its values are a record of the arms'.
    #[test]
    fn a_pair_states_the_meet_of_its_arms_level_statements() {
        let uint = || Extent::Base(BaseType::UInt);
        let int = || Extent::Base(BaseType::Int);
        let arm0_tiling = Tiling::data_function(uint(), Tiling::cells(int()));
        let arm1_tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int())));
        let arm0 = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![5]))),
            Predicate::True,
            BitSet::new(),
        );
        let mut arm1 = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![3]),
                Box::new(Tile::Scalar(ColumnValue::Ints(vec![30]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let Tile::DataFunction {
            keys_follow_beneath,
            ..
        } = &mut arm1
        else {
            unreachable!("a collection")
        };
        *keys_follow_beneath = KeysFollow::Follows;
        let out_tiling = Tiling::data_function(
            uint(),
            Tiling::Record(HashMap::from([
                (tuple_field(0), Tiling::cells(int())),
                (
                    tuple_field(1),
                    Tiling::data_function(uint(), Tiling::cells(int())),
                ),
            ])),
        );
        let (spy0, _) = QuietSpy::new(arm0, arm0_tiling);
        let (spy1, _) = QuietSpy::new(arm1, arm1_tiling);
        let mut zip = ZipProducer {
            base: ProducerBase::unowned(ZipProducer::alloc_id(), &out_tiling),
            names: vec![tuple_field(0), tuple_field(1)],
            inputs: vec![Box::new(spy0), Box::new(spy1)],
            level: CurryLevel::new(1),
            state: Mutex::new(ZipState::new(2)),
        };
        let out = zip.read_in_pipeline(out_tiling.universal_guard());
        let Tile::DataFunction {
            domain_predicate,
            keys_follow_beneath,
            ..
        } = &out
        else {
            panic!("the zip is a collection, got {out:?}")
        };
        assert!(domain_predicate.is_true(), "{out:?}");
        assert_ne!(*keys_follow_beneath, KeysFollow::Follows, "{out:?}");
    }

    #[rstest::rstest]
    #[case::aligned(&[(1, 10), (2, 20)], &[(1, 10), (2, 20)])]
    #[case::reordered(&[(1, 10), (2, 20)], &[(2, 20), (1, 10)])]
    #[case::partial(&[(1, 10), (3, 30), (2, 20)], &[(2, 20), (4, 40), (1, 10)])]
    fn record_keys_qualify_child_completion_only_under_the_paired_rows(
        #[case] left: &[(u64, u64)],
        #[case] right: &[(u64, u64)],
    ) {
        let uint = Extent::Base(BaseType::UInt);
        let key_extent = Extent::Record(
            [
                ("user".into(), uint.clone()),
                ("order".into(), uint.clone()),
            ]
            .into(),
        );
        let key = |user, order| {
            Value::Record(
                [
                    ("user".into(), Value::UInt(user)),
                    ("order".into(), Value::UInt(order)),
                ]
                .into(),
            )
        };
        let keys = vec![key(1, 10), key(2, 20)];
        let child_type = Tiling::data_function(uint.clone(), Tiling::Scalar(uint));
        let arm_type = Tiling::data_function(key_extent.clone(), child_type.clone());
        let arm = |rows: &[(u64, u64)], offset| -> Box<dyn TileProducer> {
            let child = Tile::grouped(
                (0..rows.len()).collect(),
                Tile::from_uints(vec![9; rows.len()]),
                Box::new(Tile::Scalar(ColumnValue::UInts(
                    rows.iter().map(|(_, order)| order + offset).collect(),
                ))),
                Predicate::point(Value::UInt(9)),
                BitSet::new(),
            );
            let tile = Tile::data_function(
                Tile::from_values(rows.iter().map(|&(u, o)| key(u, o)).collect(), &key_extent),
                Box::new(child),
                Predicate::False,
                BitSet::new(),
            );
            Box::new(QuietSpy::new(tile, arm_type.clone()).0)
        };
        let pair_type = Tiling::data_function(
            key_extent.clone(),
            Tiling::Record(
                [
                    (tuple_field(0), child_type.clone()),
                    (tuple_field(1), child_type),
                ]
                .into(),
            ),
        );
        let mut zip = ZipProducer {
            base: ProducerBase::unowned(ZipProducer::alloc_id(), &pair_type),
            names: vec![tuple_field(0), tuple_field(1)],
            inputs: vec![arm(left, 100u64), arm(right, 200u64)],
            level: CurryLevel::new(1),
            state: Mutex::new(ZipState::new(2)),
        };
        let out = zip.read_in_pipeline(pair_type.universal_guard());
        let Tile::DataFunction {
            domain,
            codomain,
            domain_predicate,
            ..
        } = out
        else {
            panic!("expected rows")
        };
        let emitted: Vec<_> = (0..domain.len()).map(|i| domain.index_at(i)).collect();
        assert_eq!(emitted.len(), 2);
        assert!(keys.iter().all(|key| emitted.contains(key)));
        assert!(domain_predicate.is_false());
        let Tile::Record { fields, .. } = *codomain else {
            panic!("expected pair")
        };
        for (index, offset) in [(0, 100), (1, 200)] {
            let field = &fields[&tuple_field(index)];
            let Tile::DataFunction { codomain, .. } = field else {
                panic!("expected history items")
            };
            let expected = emitted
                .iter()
                .map(|row| {
                    if *row == key(1, 10) {
                        10 + offset
                    } else {
                        20 + offset
                    }
                })
                .collect();
            assert_eq!(**codomain, Tile::Scalar(ColumnValue::UInts(expected)));
            let complete = field.level_statement();
            for row in &keys {
                assert!(complete.contains_path(&[row.clone(), Value::UInt(9)]));
                assert!(!complete.contains_path(&[row.clone(), Value::UInt(8)]));
            }
            for withheld in [key(1, 20), key(3, 30), key(4, 40)] {
                assert!(!complete.contains_path(&[withheld, Value::UInt(9)]));
            }
        }
    }

    #[test]
    fn qualified_statements_in_both_zip_arms_stay_under_the_matched_parent_paths() {
        let uint = Extent::Base(BaseType::UInt);
        let collection = |values| Tiling::data_function(uint.clone(), values);
        let children = collection(Tiling::Scalar(uint.clone()));
        let arm_type = collection(collection(children.clone()));
        let arm = |item: u64| -> Box<dyn TileProducer> {
            // Physical pairs are (0, 7) and (1, 8). The child statement names
            // both day keys without restricting which customer they belong to.
            let days = Predicate::from_column_value(&Tile::from_uints(vec![7, 8]));
            let nested = Tile::grouped(
                vec![0, 1],
                Tile::from_uints(vec![item; 2]),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![item; 2]))),
                Predicate::qualified(days, Predicate::point(Value::UInt(item))),
                BitSet::new(),
            );
            let tile = Tile::data_function(
                Tile::from_uints(vec![0, 1]),
                Box::new(Tile::grouped(
                    vec![0, 1],
                    Tile::from_uints(vec![7, 8]),
                    Box::new(nested),
                    Predicate::True,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            );
            Box::new(QuietSpy::new(tile, arm_type.clone()).0)
        };
        let pair_type = collection(collection(Tiling::Record(
            [
                (tuple_field(0), children.clone()),
                (tuple_field(1), children),
            ]
            .into(),
        )));
        let mut zip = ZipProducer {
            base: ProducerBase::unowned(ZipProducer::alloc_id(), &pair_type),
            names: vec![tuple_field(0), tuple_field(1)],
            inputs: vec![arm(3), arm(4)],
            level: CurryLevel::new(2),
            state: Mutex::new(ZipState::new(2)),
        };
        let out = zip.read_in_pipeline(pair_type.universal_guard());
        let Tile::Record { fields, .. } = out.values_at(zip.level) else {
            panic!("expected pair")
        };
        for (field, item) in [(0, 3), (1, 4)] {
            let complete = fields[&tuple_field(field)].level_statement();
            let admits = |customer, day, key| {
                complete.contains_path(&[Value::UInt(customer), Value::UInt(day), Value::UInt(key)])
            };
            assert!(admits(0, 7, item) && admits(1, 8, item));
            assert!(!admits(1, 7, item) && !admits(0, 8, item));
            assert!(!admits(0, 7, item + 1));
        }
    }

    /// A release reaches each arm as that arm's field, spelled against the arm's own tiling. The
    /// guard a consumer builds with `to_guard` while row 0 of the collection-valued arm is still
    /// open releases that arm's inner key and leaves both arms holding row 0; a release of key 0
    /// whole reaches both arms as key 0.
    #[test]
    fn a_zip_release_reaches_each_arm_as_its_own_field() {
        let uint = || Extent::Base(BaseType::UInt);
        let int = || Extent::Base(BaseType::Int);
        let arm0_tiling = Tiling::data_function(uint(), Tiling::cells(int()));
        let arm1_tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int())));
        let arm0 = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![5]))),
            Predicate::False,
            BitSet::new(),
        );
        let arm1 = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![3]),
                Box::new(Tile::Scalar(ColumnValue::Ints(vec![30]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let out_tiling = Tiling::data_function(
            uint(),
            Tiling::Record(HashMap::from([
                (tuple_field(0), Tiling::cells(int())),
                (
                    tuple_field(1),
                    Tiling::data_function(uint(), Tiling::cells(int())),
                ),
            ])),
        );
        let (spy0, released0) = QuietSpy::new(arm0, arm0_tiling.clone());
        let (spy1, released1) = QuietSpy::new(arm1, arm1_tiling.clone());
        let mut zip = ZipProducer {
            base: ProducerBase::unowned(ZipProducer::alloc_id(), &out_tiling),
            names: vec![tuple_field(0), tuple_field(1)],
            inputs: vec![Box::new(spy0), Box::new(spy1)],
            level: CurryLevel::new(1),
            state: Mutex::new(ZipState::new(2)),
        };
        let out = zip.read_in_pipeline(out_tiling.universal_guard());
        let guard = out.to_guard();
        zip.release(&Issued::test(), guard.clone());
        // Key 0 is open, since the collection arm can still grow under it, so the pair is not
        // released whole: the scalar arm keeps its cell, and the collection arm gives up the
        // inner key it delivered and keeps key 0.
        let covers = |log: &Arc<RwLock<Vec<TileGuard>>>, path: &[Value]| {
            log.read()
                .unwrap_or_else(PoisonError::into_inner)
                .iter()
                .any(|g| TileGuard::flatten_or(vec![g.clone()]).covers_path(path))
        };
        assert!(
            !covers(&released0, &[Value::UInt(0)]),
            "the scalar arm was released its cell at key 0: {:?}, from {guard:?}",
            released0.read().unwrap_or_else(PoisonError::into_inner)
        );
        assert!(
            covers(&released1, &[Value::UInt(0), Value::UInt(3)]),
            "the collection arm was not released its inner key: {:?}, from {guard:?}",
            released1.read().unwrap_or_else(PoisonError::into_inner)
        );
        assert!(!covers(&released1, &[Value::UInt(0)]));
        // The row stays while its collection is open, holding no cell of the scalar field.
        let Tile::DataFunction {
            domain, codomain, ..
        } = zip.read_in_pipeline(out_tiling.universal_guard())
        else {
            panic!("the zip is a collection")
        };
        assert_eq!(domain, Box::new(Tile::from_uints(vec![0])), "key 0 stays");
        let Tile::Record { absent, .. } = codomain.as_ref() else {
            panic!("the pair is a record: {codomain:?}")
        };
        assert_eq!(
            absent.get(&tuple_field(0)),
            Some(&BitSet::from_iter([0])),
            "the scalar field's cell at key 0 was released: {codomain:?}"
        );
        // Releasing key 0 whole reaches both arms as key 0.
        zip.release(
            &Issued::test(),
            TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(0)))),
        );
        for (log, tiling) in [(&released0, &arm0_tiling), (&released1, &arm1_tiling)] {
            for g in log.read().unwrap_or_else(PoisonError::into_inner).iter() {
                assert!(
                    g.check_from(tiling),
                    "{g:?} is not a guard over the arm's tiling {tiling}"
                );
            }
            assert!(
                covers(log, &[Value::UInt(0)]),
                "an arm was not released key 0: {:?}",
                log.read().unwrap_or_else(PoisonError::into_inner)
            );
        }
    }

    /// A release of one field reaches no arm, at an emitted pair or at a row the pair has not
    /// paired. A release of a whole row reaches every arm, and takes the row out of the emitted
    /// keys.
    #[test]
    fn a_field_release_reaches_no_arm_and_a_row_release_reaches_every_arm() {
        let uint = || Extent::Base(BaseType::UInt);
        let int = || Extent::Base(BaseType::Int);
        let arm_tiling = Tiling::data_function(uint(), Tiling::cells(int()));
        // Arm 0 holds rows 0, 1 and 2. Arm 1 holds only row 0, so that is the only emitted pair.
        let arm0 = Tile::data_function(
            Tile::from_uints(vec![0, 1, 2]),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![5, 6, 8]))),
            Predicate::False,
            BitSet::new(),
        );
        let arm1 = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![7]))),
            Predicate::False,
            BitSet::new(),
        );
        let out_tiling = Tiling::data_function(
            uint(),
            Tiling::Record(HashMap::from([
                (tuple_field(0), Tiling::cells(int())),
                (tuple_field(1), Tiling::cells(int())),
            ])),
        );
        let (spy0, released0) = QuietSpy::new(arm0, arm_tiling.clone());
        let (spy1, released1) = QuietSpy::new(arm1, arm_tiling);
        let mut zip = ZipProducer {
            base: ProducerBase::unowned(ZipProducer::alloc_id(), &out_tiling),
            names: vec![tuple_field(0), tuple_field(1)],
            inputs: vec![Box::new(spy0), Box::new(spy1)],
            level: CurryLevel::new(1),
            state: Mutex::new(ZipState::new(2)),
        };
        zip.read_in_pipeline(out_tiling.universal_guard());
        let covers = |log: &Arc<RwLock<Vec<TileGuard>>>, path: &[Value]| {
            log.read()
                .unwrap_or_else(PoisonError::into_inner)
                .iter()
                .any(|g| TileGuard::flatten_or(vec![g.clone()]).covers_path(path))
        };
        // A consumer done with field `_0` at every row.
        zip.release(
            &Issued::test(),
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
                HashMap::from([
                    (tuple_field(0), TileGuard::Scalar(Predicate::True)),
                    (tuple_field(1), TileGuard::Scalar(Predicate::False)),
                ]),
            )))),
        );
        for row in 0..3 {
            assert!(
                !covers(&released0, &[Value::UInt(row)]),
                "arm 0 was released row {row} of a field release: {:?}",
                released0.read().unwrap_or_else(PoisonError::into_inner)
            );
        }
        assert!(
            zip.state
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .emitted
                .contains(&Value::UInt(0)),
            "a pair released in part stays emitted"
        );
        // The same call may release the other field at row 0 and all of the unpaired row 2.
        // Row 0 is then released in every field, and both rows reach both arms.
        let other_field = TileGuard::Function(FunctionGuard::Codomain(Box::new(
            TileGuard::Record(HashMap::from([
                (tuple_field(0), TileGuard::Scalar(Predicate::False)),
                (tuple_field(1), TileGuard::Scalar(Predicate::True)),
            ])),
        )));
        let first_row =
            TileGuard::Function(FunctionGuard::Domain(Predicate::exactly(&[Value::UInt(0)])));
        zip.release(
            &Issued::test(),
            other_field.intersect(&first_row).union(&keys_between(2, 2)),
        );
        for log in [&released0, &released1] {
            for row in [0, 2] {
                assert!(
                    covers(log, &[Value::UInt(row)]),
                    "an arm was not released row {row}: {:?}",
                    log.read().unwrap_or_else(PoisonError::into_inner)
                );
            }
        }
        assert!(!covers(&released0, &[Value::UInt(1)]));
        assert!(
            !zip.state
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .emitted
                .contains(&Value::UInt(0)),
            "a released pair must leave the emitted-key predicate"
        );
        zip.release(&Issued::test(), out_tiling.universal_guard());
        assert_eq!(
            zip.state
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .emitted,
            Predicate::False
        );
    }

    /// An arm whose tile a test sets between pulls, returned as it stands, deleted rows
    /// included, and that withholds `withheld` beyond its own release, as a fan-out's current
    /// slot withholds history its publication released for it. The tile is its holder's state,
    /// which outlives the arm: a release is logged and removed from the tile, as a holder reclaims
    /// it, so a second arm over the same tile reads what the holder kept.
    struct Scripted {
        base: ProducerBase,
        tile: Arc<RwLock<Tile>>,
        withheld: Arc<RwLock<Option<TileGuard>>>,
        released: Arc<RwLock<Vec<TileGuard>>>,
    }

    impl Scripted {
        fn arm(tile: &Arc<RwLock<Tile>>, tiling: &Tiling) -> (Box<dyn TileProducer>, GuardLog) {
            Self::withholding(tile, tiling, &Default::default())
        }

        fn withholding(
            tile: &Arc<RwLock<Tile>>,
            tiling: &Tiling,
            withheld: &Arc<RwLock<Option<TileGuard>>>,
        ) -> (Box<dyn TileProducer>, GuardLog) {
            let released = Arc::new(RwLock::new(Vec::new()));
            let arm = Box::new(Scripted {
                base: ProducerBase::unowned(Scripted::alloc_id(), tiling),
                tile: Arc::clone(tile),
                withheld: Arc::clone(withheld),
                released: Arc::clone(&released),
            });
            (arm, released)
        }
    }

    impl TileProducer for Scripted {
        impl_producer_base!();

        fn add_inspect_children(
            &self,
            node: InspectNode,
            _walk: &mut Inspection<'_>,
        ) -> InspectNode {
            node
        }

        fn get_impl(&self, _projection_guard: TileGuard) -> Tile {
            self.tile
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .clone()
        }

        fn withheld_guard(&self) -> TileGuard {
            let released = self.obsolete_guard();
            match &*self.withheld.read().unwrap_or_else(PoisonError::into_inner) {
                Some(withheld) => released.union(withheld),
                None => released,
            }
        }

        fn release_impl(&self, _: &Issued, obsolete_guard: TileGuard) {
            if !obsolete_guard.is_empty() {
                let mut tile = self.tile.write().unwrap_or_else(PoisonError::into_inner);
                tile.remove_guarded(obsolete_guard.clone());
                tile.compact();
            }
            self.released
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .push(obsolete_guard);
        }
    }

    /// Whether a release in `log` covers `path`.
    fn released_at(log: &GuardLog, path: &[Value]) -> bool {
        log.read()
            .unwrap_or_else(PoisonError::into_inner)
            .iter()
            .any(|g| TileGuard::flatten_or(vec![g.clone()]).covers_path(path))
    }

    /// A row an arm withholds after the zip held it, as a fan-out's current slot withholds history
    /// its publication released, reaches no consumer, so the zip stops tracking it. A consumer's
    /// release of every pair it saw then leaves nothing held.
    #[test]
    fn a_row_an_arm_withholds_leaves_the_row_tracking_state() {
        let uint = || Extent::Base(BaseType::UInt);
        let int = || Extent::Base(BaseType::Int);
        let arm_tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int())));
        // Each outer key holds one row, at inner key 0.
        let rows = |keys: Vec<u64>, deleted: BitSet| {
            let values = keys.iter().map(|k| *k as i64).collect();
            Tile::data_function(
                Tile::from_uints(keys.clone()),
                Box::new(Tile::grouped(
                    (0..keys.len()).collect(),
                    Tile::from_uints(vec![0; keys.len()]),
                    Box::new(Tile::Scalar(ColumnValue::Ints(values))),
                    Predicate::False,
                    BitSet::new(),
                )),
                Predicate::False,
                deleted,
            )
        };
        let withheld = Arc::new(RwLock::new(None));
        // Arm 0 holds rows 0 and 1, arm 1 row 0.
        let arm0 = Arc::new(RwLock::new(rows(vec![0, 1], BitSet::new())));
        let arm1 = Arc::new(RwLock::new(rows(vec![0], BitSet::new())));
        let out_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(
                uint(),
                Tiling::Record(HashMap::from([
                    (tuple_field(0), Tiling::cells(int())),
                    (tuple_field(1), Tiling::cells(int())),
                ])),
            ),
        );
        let mut zip = ZipProducer {
            base: ProducerBase::unowned(ZipProducer::alloc_id(), &out_tiling),
            names: vec![tuple_field(0), tuple_field(1)],
            inputs: vec![
                Scripted::withholding(&arm0, &arm_tiling, &withheld).0,
                Scripted::withholding(&arm1, &arm_tiling, &withheld).0,
            ],
            level: CurryLevel::new(2),
            state: Mutex::new(ZipState::new(2)),
        };
        zip.read_in_pipeline(out_tiling.universal_guard());
        assert!(
            zip.state
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .held[0]
                .contains(&vec![Value::UInt(1), Value::UInt(0)])
        );
        // The arms withhold row 1, which arm 0 answers deleted, and the consumer releases row 0,
        // the pair it saw.
        *withheld.write().unwrap_or_else(PoisonError::into_inner) = Some(TileGuard::Function(
            FunctionGuard::Domain(Predicate::point(Value::UInt(1))),
        ));
        *arm0.write().unwrap_or_else(PoisonError::into_inner) =
            rows(vec![0, 1], BitSet::from_iter([1]));
        zip.read_in_pipeline(out_tiling.universal_guard());
        zip.release(
            &Issued::test(),
            TileGuard::Function(FunctionGuard::Domain(Predicate::exactly(&[Value::UInt(0)]))),
        );
        assert!(
            zip.state
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .held
                .iter()
                .all(HashSet::is_empty),
            "a deleted row stays tracked: {:?}",
            zip.state
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .held
        );
    }

    fn zip_rows(keys: &[u64], offset: i64) -> Tile {
        Tile::data_function(
            Tile::from_uints(keys.to_vec()),
            Box::new(Tile::Scalar(ColumnValue::Ints(
                keys.iter().map(|k| *k as i64 + offset).collect(),
            ))),
            Predicate::False,
            BitSet::new(),
        )
    }

    /// A flat zip of two scripted scalar arms, with each arm's release log.
    fn scripted_flat_zip(
        left: Arc<RwLock<Tile>>,
        right: Arc<RwLock<Tile>>,
    ) -> (ZipProducer, [GuardLog; 2]) {
        let uint = Extent::Base(BaseType::UInt);
        let int = Tiling::Scalar(Extent::Base(BaseType::Int));
        let arm_type = Tiling::data_function(uint.clone(), int.clone());
        let pair_type = Tiling::data_function(
            uint,
            Tiling::Record([(tuple_field(0), int.clone()), (tuple_field(1), int)].into()),
        );
        let (left, left_log) = Scripted::arm(&left, &arm_type);
        let (right, right_log) = Scripted::arm(&right, &arm_type);
        let zip = ZipProducer {
            base: ProducerBase::unowned(ZipProducer::alloc_id(), &pair_type),
            names: vec![tuple_field(0), tuple_field(1)],
            inputs: vec![left, right],
            level: CurryLevel::new(1),
            state: Mutex::new(ZipState::new(2)),
        };
        (zip, [left_log, right_log])
    }

    /// The release of field `_{arm}` of a two-field pair at key `key`.
    fn field_at(arm: usize, key: u64) -> TileGuard {
        let field = TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
            (0..2)
                .map(|i| (tuple_field(i), TileGuard::Scalar(TileGuard::leaf(i == arm))))
                .collect(),
        ))));
        field.intersect(&keys_between(key, key))
    }

    /// Releases of different fields at different keys reach no arm, so both arms keep every row
    /// and the zip pairs each, holding no cell of the released field. Once every field of a pair
    /// is released, the pair reaches both arms whole.
    #[test]
    fn flat_zip_keeps_both_arms_rows_after_complementary_field_releases() {
        let left = Arc::new(RwLock::new(zip_rows(&[7, 9], 100)));
        let right = Arc::new(RwLock::new(zip_rows(&[7, 9], 200)));
        let (mut zip, logs) = scripted_flat_zip(left.clone(), right.clone());
        let all = zip.tiling().universal_guard();
        zip.read_in_pipeline(all.clone());
        for (arm, key) in [(0, 7), (1, 9)] {
            zip.release(&Issued::test(), field_at(arm, key));
        }
        for (arm, log) in logs.iter().enumerate() {
            for key in [7, 9] {
                assert!(
                    !released_at(log, &[Value::UInt(key)]),
                    "arm {arm} was released key {key} of a pair released in part"
                );
            }
        }
        *left.write().unwrap() = zip_rows(&[7, 9, 11], 100);
        let Tile::DataFunction {
            domain, codomain, ..
        } = zip.read_in_pipeline(all)
        else {
            panic!("expected keyed pairs")
        };
        let Tile::Scalar(ColumnValue::UInts(keys)) = *domain else {
            panic!("expected UInt keys")
        };
        assert_eq!(keys.len(), 2);
        let Tile::Record { fields, absent } = *codomain else {
            panic!("expected a pair")
        };
        for (arm, missing, value) in [(0, 7, 109), (1, 9, 207)] {
            let at = keys.iter().position(|k| *k == missing).unwrap();
            assert_eq!(absent[&tuple_field(arm)], BitSet::from_iter([at]));
            assert_eq!(
                fields[&tuple_field(arm)],
                Tile::Scalar(ColumnValue::Ints(vec![value]))
            );
        }
        assert!(!zip.state.lock().unwrap().emitted.contains(&Value::UInt(11)));
        // The other field at key 7 completes that pair's release.
        zip.release(&Issued::test(), field_at(1, 7));
        for (arm, log) in logs.iter().enumerate() {
            assert!(
                released_at(log, &[Value::UInt(7)]),
                "arm {arm} was not released key 7, whose every field is released: {:?}",
                log.read().unwrap_or_else(PoisonError::into_inner)
            );
            assert!(!released_at(log, &[Value::UInt(9)]));
        }
    }

    /// `tile` as a holder that has reclaimed every release in `log` holds it: new rows arrive at
    /// the holder, and none of them is a row it gave back.
    fn held_after(mut tile: Tile, log: &GuardLog) -> Tile {
        for guard in log.read().unwrap_or_else(PoisonError::into_inner).iter() {
            if !guard.is_empty() {
                tile.remove_guarded(guard.clone());
            }
        }
        tile.compact();
        tile
    }

    /// The tilings of a scalar arm and a collection arm over `UInt` keys, and of the flat zip of
    /// the two, `_0` the scalar and `_1` the collection.
    fn scalar_and_collection_tilings() -> (Tiling, Tiling, Tiling) {
        let uint = || Extent::Base(BaseType::UInt);
        let int = || Extent::Base(BaseType::Int);
        let scalar = Tiling::data_function(uint(), Tiling::cells(int()));
        let collection =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int())));
        let out = Tiling::data_function(
            uint(),
            Tiling::Record(HashMap::from([
                (tuple_field(0), Tiling::cells(int())),
                (
                    tuple_field(1),
                    Tiling::data_function(uint(), Tiling::cells(int())),
                ),
            ])),
        );
        (scalar, collection, out)
    }

    /// A scalar arm's tile holding `value` at `key`.
    fn scalar_at(key: u64, value: i64) -> Tile {
        Tile::data_function(
            Tile::from_uints(vec![key]),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![value]))),
            Predicate::False,
            BitSet::new(),
        )
    }

    /// A collection arm's tile holding the inner keys `inner` under `key`, each with ten times
    /// its key. `complete` states the collection under `key` complete.
    fn collection_at(key: u64, inner: &[u64], complete: bool) -> Tile {
        let stated = match complete {
            true => Predicate::qualified(Predicate::point(Value::UInt(key)), Predicate::True),
            false => Predicate::False,
        };
        Tile::data_function(
            Tile::from_uints(vec![key]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(inner.to_vec()),
                Box::new(Tile::Scalar(ColumnValue::Ints(
                    inner.iter().map(|k| *k as i64 * 10).collect(),
                ))),
                stated,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        )
    }

    /// A flat zip of a scripted scalar arm over `a` and a scripted collection arm over `b`, with
    /// each arm's release log.
    fn scalar_and_collection_zip(
        a: &Arc<RwLock<Tile>>,
        b: &Arc<RwLock<Tile>>,
    ) -> (ZipProducer, [GuardLog; 2]) {
        let (scalar, collection, out) = scalar_and_collection_tilings();
        let (a, a_log) = Scripted::arm(a, &scalar);
        let (b, b_log) = Scripted::arm(b, &collection);
        let zip = ZipProducer {
            base: ProducerBase::unowned(ZipProducer::alloc_id(), &out),
            names: vec![tuple_field(0), tuple_field(1)],
            inputs: vec![a, b],
            level: CurryLevel::new(1),
            state: Mutex::new(ZipState::new(2)),
        };
        (zip, [a_log, b_log])
    }

    /// The inner keys of field `_1` that `tile`, a pull of [`scalar_and_collection_zip`],
    /// answers under `key`. A released row the zip still holds is answered deleted.
    fn answered_under(mut tile: Tile, key: u64) -> Vec<u64> {
        tile.compact();
        let Tile::DataFunction {
            domain, codomain, ..
        } = tile
        else {
            panic!("the zip is a collection")
        };
        let Tile::Scalar(ColumnValue::UInts(keys)) = *domain else {
            panic!("expected UInt keys: {domain:?}")
        };
        let Some(at) = keys.iter().position(|k| *k == key) else {
            return Vec::new();
        };
        let Tile::Record { fields, .. } = *codomain else {
            panic!("the pair is a record")
        };
        let Tile::DataFunction {
            row_starts, domain, ..
        } = &fields[&tuple_field(1)]
        else {
            panic!("field `_1` is a collection")
        };
        let Tile::Scalar(ColumnValue::UInts(inner)) = domain.as_ref() else {
            panic!("expected UInt inner keys")
        };
        let start = row_starts[at];
        let end = row_starts.get(at + 1).copied().unwrap_or(inner.len());
        inner[start..end].to_vec()
    }

    /// A collection arm whose pair stays open gives back the inner rows a consumer took, and
    /// keeps the key.
    #[test]
    fn a_collection_arm_gives_back_taken_inner_rows_while_its_pair_stays_open() {
        let (_, _, out_tiling) = scalar_and_collection_tilings();
        let a = Arc::new(RwLock::new(scalar_at(0, 5)));
        let b = Arc::new(RwLock::new(collection_at(0, &[3], false)));
        let (mut zip, [_, b_log]) = scalar_and_collection_zip(&a, &b);
        let out = zip.read_in_pipeline(out_tiling.universal_guard());
        zip.release(&Issued::test(), out.to_guard());
        assert!(
            released_at(&b_log, &[Value::UInt(0), Value::UInt(3)]),
            "the collection arm keeps inner key 3, which the consumer took: {:?}",
            b_log.read().unwrap_or_else(PoisonError::into_inner)
        );
        assert!(
            !released_at(&b_log, &[Value::UInt(0)]),
            "the collection arm gave up key 0, whose pair stays open"
        );
    }

    /// Field releases that together cover a pair of a scalar and a collection release it whole,
    /// once the collection under its key is complete: both arms give up the key.
    #[test]
    fn field_releases_covering_a_scalar_and_a_complete_collection_release_the_key() {
        let (_, _, out_tiling) = scalar_and_collection_tilings();
        let a = Arc::new(RwLock::new(scalar_at(0, 5)));
        let b = Arc::new(RwLock::new(collection_at(0, &[3, 4], true)));
        let (mut zip, logs) = scalar_and_collection_zip(&a, &b);
        let out = zip.read_in_pipeline(out_tiling.universal_guard());
        zip.release(&Issued::test(), out.to_guard());
        for (arm, log) in logs.iter().enumerate() {
            assert!(
                released_at(log, &[Value::UInt(0)]),
                "arm {arm} keeps key 0, whose every field the consumer released: {:?}, zip \
                 released {:?}",
                log.read().unwrap_or_else(PoisonError::into_inner),
                zip.reclaimed_guard()
            );
        }
    }

    /// A flat zip rebuilt after a crash pairs a row whose scalar field a consumer released
    /// before the crash, so collection rows that arrive under it after recovery are answered.
    ///
    /// The crash is modelled at the operator level: recovery rebuilds the zip with empty `held`
    /// and `emitted`, over arms whose holders are as they were at the crash, and replays the
    /// consumer's accumulated release onto it (`DurableRun::start`). Each holder reclaims what
    /// it was released ([`Scripted`]).
    #[test]
    fn a_recovered_flat_zip_pairs_a_row_whose_scalar_field_was_released_before_the_crash() {
        let (_, _, out_tiling) = scalar_and_collection_tilings();
        let a = Arc::new(RwLock::new(scalar_at(0, 5)));
        let b = Arc::new(RwLock::new(collection_at(0, &[3], false)));
        let (mut zip, [_, b_log]) = scalar_and_collection_zip(&a, &b);
        let out = zip.read_in_pipeline(out_tiling.universal_guard());
        assert_eq!(answered_under(out.clone(), 0), vec![3]);
        // The consumer releases what it took, leaving key 0 open for the collection field.
        let consumer_release = out.to_guard();
        zip.release(&Issued::test(), consumer_release.clone());
        // Inner key 4 arrives under key 0, at a holder that has reclaimed what it was released.
        *b.write().unwrap_or_else(PoisonError::into_inner) =
            held_after(collection_at(0, &[3, 4], false), &b_log);
        let uncrashed = answered_under(zip.read_in_pipeline(out_tiling.universal_guard()), 0);
        assert_eq!(
            uncrashed,
            vec![4],
            "the run without a crash answers inner key 4"
        );

        // Recovery: a fresh zip over the holders as they stand, with the consumer's recorded
        // release replayed onto it before any pull.
        let (mut recovered, _) = scalar_and_collection_zip(&a, &b);
        recovered.release(&Issued::test(), consumer_release);
        let after_recovery =
            answered_under(recovered.read_in_pipeline(out_tiling.universal_guard()), 0);
        assert_eq!(
            after_recovery, uncrashed,
            "the recovered zip answers under key 0 what the run without a crash does"
        );
    }

    /// The level-2 counterpart of
    /// [`a_recovered_flat_zip_pairs_a_row_whose_scalar_field_was_released_before_the_crash`]: a zip
    /// beneath a standing level, rebuilt after a crash with empty `held`, pairs the row `(0, 7)`
    /// whose scalar field a consumer released before the crash, and answers the collection rows
    /// that arrive under it after recovery.
    #[test]
    fn a_recovered_zip_beneath_a_standing_level_pairs_a_row_whose_scalar_field_was_released() {
        let uint = || Extent::Base(BaseType::UInt);
        let int = || Extent::Base(BaseType::Int);
        let under = |tiling| Tiling::data_function(uint(), Tiling::data_function(uint(), tiling));
        let scalar_tiling = under(Tiling::cells(int()));
        let collection_tiling = under(Tiling::data_function(uint(), Tiling::cells(int())));
        let out_tiling = under(Tiling::Record(HashMap::from([
            (tuple_field(0), Tiling::cells(int())),
            (
                tuple_field(1),
                Tiling::data_function(uint(), Tiling::cells(int())),
            ),
        ])));
        // A tile holding `values` under the row `(0, 7)`.
        let at_0_7 = |values: Tile| {
            Tile::data_function(
                Tile::from_uints(vec![0]),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::from_uints(vec![7]),
                    Box::new(values),
                    Predicate::False,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )
        };
        let collection = |inner: &[u64]| {
            at_0_7(Tile::grouped(
                vec![0],
                Tile::from_uints(inner.to_vec()),
                Box::new(Tile::Scalar(ColumnValue::Ints(
                    inner.iter().map(|k| *k as i64 * 10).collect(),
                ))),
                Predicate::False,
                BitSet::new(),
            ))
        };
        let build = |a: &Arc<RwLock<Tile>>, b: &Arc<RwLock<Tile>>| {
            let (a, _) = Scripted::arm(a, &scalar_tiling);
            let (b, b_log) = Scripted::arm(b, &collection_tiling);
            let zip = ZipProducer {
                base: ProducerBase::unowned(ZipProducer::alloc_id(), &out_tiling),
                names: vec![tuple_field(0), tuple_field(1)],
                inputs: vec![a, b],
                level: CurryLevel::new(2),
                state: Mutex::new(ZipState::new(2)),
            };
            (zip, b_log)
        };
        // The inner keys of field `_1` the zip answers under the row `(0, 7)`.
        let answered = |mut tile: Tile| -> Vec<u64> {
            tile.compact();
            let Tile::DataFunction {
                domain, codomain, ..
            } = tile
            else {
                panic!("the zip is a collection")
            };
            if *domain != Tile::from_uints(vec![0]) {
                return Vec::new();
            }
            let Tile::DataFunction {
                domain, codomain, ..
            } = *codomain
            else {
                panic!("the rows stand beneath key 0")
            };
            if *domain != Tile::from_uints(vec![7]) {
                return Vec::new();
            }
            let Tile::Record { fields, .. } = *codomain else {
                panic!("the pair is a record")
            };
            let Tile::DataFunction { domain, .. } = &fields[&tuple_field(1)] else {
                panic!("field `_1` is a collection")
            };
            let Tile::Scalar(ColumnValue::UInts(inner)) = domain.as_ref() else {
                panic!("expected UInt inner keys")
            };
            inner.clone()
        };

        let a = Arc::new(RwLock::new(at_0_7(Tile::Scalar(ColumnValue::Ints(vec![
            5,
        ])))));
        let b = Arc::new(RwLock::new(collection(&[3])));
        let (mut zip, b_log) = build(&a, &b);
        let out = zip.read_in_pipeline(out_tiling.universal_guard());
        assert_eq!(answered(out.clone()), vec![3]);
        let consumer_release = out.to_guard();
        zip.release(&Issued::test(), consumer_release.clone());
        *b.write().unwrap_or_else(PoisonError::into_inner) =
            held_after(collection(&[3, 4]), &b_log);
        let uncrashed = answered(zip.read_in_pipeline(out_tiling.universal_guard()));
        assert_eq!(
            uncrashed,
            vec![4],
            "the run without a crash answers inner key 4"
        );

        let (mut recovered, _) = build(&a, &b);
        recovered.release(&Issued::test(), consumer_release);
        let after_recovery = answered(recovered.read_in_pipeline(out_tiling.universal_guard()));
        assert_eq!(
            after_recovery, uncrashed,
            "the recovered zip answers under `(0, 7)` what the run without a crash does"
        );
    }

    #[rstest::rstest]
    fn flat_zip_pairs_reordered_rows_and_distinguishes_released_from_unseen_cells(
        #[values(true, false)] release_whole_field: bool,
    ) {
        let left = Arc::new(RwLock::new(zip_rows(&[7, 9], 100)));
        let right = Arc::new(RwLock::new(zip_rows(&[9, 7], 200)));
        let (mut zip, [left_log, _]) = scripted_flat_zip(left.clone(), right.clone());
        let pair_type = zip.tiling().clone();
        let pull = |zip: &mut ZipProducer| {
            let tile = zip.read_in_pipeline(pair_type.universal_guard());
            let Tile::DataFunction {
                domain, codomain, ..
            } = tile
            else {
                panic!("expected keyed rows")
            };
            let Tile::Scalar(ColumnValue::UInts(keys)) = *domain else {
                panic!("expected UInt keys")
            };
            let Tile::Record { fields, absent } = *codomain else {
                panic!("expected a pair")
            };
            (keys, fields, absent)
        };
        let (keys, fields, absent) = pull(&mut zip);
        assert!(absent.is_empty());
        assert_eq!(keys.len(), 2);
        for (arm, offset) in [(0, 100), (1, 200)] {
            let expected = keys.iter().map(|key| *key as i64 + offset).collect();
            assert_eq!(
                fields[&tuple_field(arm)],
                Tile::Scalar(ColumnValue::Ints(expected))
            );
        }

        // A release can cover an entire field or just its cell at key 7.
        let field = TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
            [
                (tuple_field(0), TileGuard::Scalar(Predicate::True)),
                (tuple_field(1), TileGuard::Scalar(Predicate::False)),
            ]
            .into(),
        ))));
        let release = if release_whole_field {
            field
        } else {
            field.intersect(&TileGuard::Function(FunctionGuard::Domain(
                Predicate::point(Value::UInt(7)),
            )))
        };
        zip.release(&Issued::test(), release);
        // The release names no whole pair, so the left arm keeps its rows.
        assert!(!released_at(&left_log, &[Value::UInt(7)]));
        *right.write().unwrap() = zip_rows(&[9, 11, 7], 200);
        let (keys, fields, absent) = pull(&mut zip);
        assert_eq!(keys, vec![9, 7]);
        assert_eq!(
            fields[&tuple_field(0)],
            Tile::Scalar(ColumnValue::Ints(if release_whole_field {
                vec![]
            } else {
                vec![109]
            }))
        );
        assert_eq!(
            fields[&tuple_field(1)],
            Tile::Scalar(ColumnValue::Ints(vec![209, 207]))
        );
        let missing: BitSet = if release_whole_field {
            [0, 1].as_slice()
        } else {
            &[1]
        }
        .iter()
        .copied()
        .collect();
        assert_eq!(absent[&tuple_field(0)], missing);
        assert!(!absent.contains_key(&tuple_field(1)));
        assert!(!zip.state.lock().unwrap().emitted.contains(&Value::UInt(11)));
    }

    /// An arm answering only the keys a pull asks for, out of `0..KEYS`. A nested arm holds one
    /// row under each key, at inner key 0.
    struct KeysAsked {
        base: ProducerBase,
        nested: bool,
    }

    impl TileProducer for KeysAsked {
        impl_producer_base!();

        fn get_impl(&self, projection_guard: TileGuard) -> Tile {
            let asked = projection_guard.whole_keys();
            let keys: Vec<u64> = (0..KEYS)
                .filter(|key| asked.contains_path(&[Value::UInt(*key)]))
                .collect();
            let values = Tile::Scalar(ColumnValue::Ints(keys.iter().map(|k| *k as i64).collect()));
            let values = match self.nested {
                false => values,
                true => Tile::grouped(
                    (0..keys.len()).collect(),
                    Tile::from_uints(vec![0; keys.len()]),
                    Box::new(values),
                    Predicate::False,
                    BitSet::new(),
                ),
            };
            Tile::data_function(
                Tile::from_uints(keys),
                Box::new(values),
                Predicate::False,
                BitSet::new(),
            )
        }

        fn release_impl(&self, _: &Issued, _obsolete_guard: TileGuard) {}
    }

    const KEYS: u64 = 64;

    thread_local! {
        pub(super) static AFTER_MATCH: std::cell::Cell<Option<Box<dyn FnOnce()>>> = const { std::cell::Cell::new(None) };
    }

    #[test]
    fn a_release_can_finish_while_a_matched_zip_read_assembles_its_record() {
        use std::{sync::mpsc, time::Duration};
        let uint = || Extent::Base(BaseType::UInt);
        let int = || Tiling::Scalar(Extent::Base(BaseType::Int));
        let arm_ty = Tiling::data_function(uint(), int());
        let pair_ty = Tiling::data_function(
            uint(),
            Tiling::Record([(tuple_field(0), int()), (tuple_field(1), int())].into()),
        );
        let arm = || -> Box<dyn TileProducer> {
            Box::new(KeysAsked {
                base: ProducerBase::unowned(KeysAsked::alloc_id(), &arm_ty),
                nested: false,
            })
        };
        let zip = ZipProducer {
            base: ProducerBase::unowned(ZipProducer::alloc_id(), &pair_ty),
            names: vec![tuple_field(0), tuple_field(1)],
            inputs: vec![arm(), arm()],
            level: CurryLevel::new(1),
            state: Mutex::new(ZipState::new(2)),
        };
        let (matched, matching) = mpsc::channel();
        let (resume, paused) = mpsc::channel();
        std::thread::scope(|scope| {
            let zip = &zip;
            let read = scope.spawn(move || {
                AFTER_MATCH.set(Some(Box::new(move || {
                    matched.send(()).unwrap();
                    paused
                        .recv_timeout(Duration::from_secs(5))
                        .expect("release must finish during assembly");
                })));
                crate::interpreter::dispatcher::in_a_run(|| zip.get(keys_between(7, 7)))
            });
            matching.recv_timeout(Duration::from_secs(5)).unwrap();
            assert!(zip.state.lock().unwrap().emitted.contains(&Value::UInt(7)));
            zip.release(&Issued::test(), keys_between(7, 7));
            assert!(
                zip.inputs
                    .iter()
                    .all(|arm| arm.obsolete_guard().subsumes(&keys_between(7, 7)))
            );
            resume.send(()).unwrap();
            let tile = read.join().unwrap();
            let Tile::Record { fields, .. } = tile.values_at(CurryLevel::new(1)) else {
                panic!("expected a pair");
            };
            for field in [tuple_field(0), tuple_field(1)] {
                assert_eq!(fields[&field], Tile::Scalar(ColumnValue::Ints(vec![7])));
            }
            assert!(!zip.state.lock().unwrap().emitted.contains(&Value::UInt(7)));
        });
    }

    /// Pulls of one zip beneath a standing level from several threads at once, each for its own
    /// keys, leave the zip recording, per arm, the rows of every pull: no pull's rows are lost to
    /// another's.
    #[test]
    fn concurrent_pulls_keep_the_rows_each_arm_holds() {
        const THREADS: u64 = 8;
        let uint = || Extent::Base(BaseType::UInt);
        let int = || Extent::Base(BaseType::Int);
        let arm_tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int())));
        let out_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(
                uint(),
                Tiling::Record(HashMap::from([
                    (tuple_field(0), Tiling::cells(int())),
                    (tuple_field(1), Tiling::cells(int())),
                ])),
            ),
        );
        let arm = || -> Box<dyn TileProducer> {
            Box::new(KeysAsked {
                base: ProducerBase::unowned(KeysAsked::alloc_id(), &arm_tiling),
                nested: true,
            })
        };
        let per_thread = KEYS / THREADS;
        // Each round starts its pulls together, on a zip with nothing recorded.
        for round in 0..100 {
            let zip = ZipProducer {
                base: ProducerBase::unowned(ZipProducer::alloc_id(), &out_tiling),
                names: vec![tuple_field(0), tuple_field(1)],
                inputs: vec![arm(), arm()],
                level: CurryLevel::new(2),
                state: Mutex::new(ZipState::new(2)),
            };
            let start = std::sync::Barrier::new(THREADS as usize);
            std::thread::scope(|scope| {
                for thread in 0..THREADS {
                    let (zip, start) = (&zip, &start);
                    scope.spawn(move || {
                        let first = thread * per_thread;
                        start.wait();
                        crate::interpreter::dispatcher::in_a_run(|| {
                            zip.get(keys_between(first, first + per_thread - 1))
                        });
                    });
                }
            });
            let state = zip.state.lock().unwrap_or_else(PoisonError::into_inner);
            assert_eq!(state.held.len(), 2, "the zip tracks each arm's rows");
            for (index, held) in state.held.iter().enumerate() {
                assert_eq!(
                    held.len(),
                    KEYS as usize,
                    "round {round}: arm {index} holds the rows of every pull"
                );
            }
        }
    }

    #[test]
    fn a_zip_keeps_an_unselected_collections_keys_under_standing_levels() {
        let uint = Extent::Base(BaseType::UInt);
        let scalar = Tiling::cells(Extent::Base(BaseType::Int));
        let under = |mut tiling: Tiling, levels| {
            for _ in 0..levels {
                tiling = Tiling::data_function(uint.clone(), tiling);
            }
            tiling
        };
        for levels in 1..=3 {
            let collection = under(Tiling::data_function(uint.clone(), scalar.clone()), levels);
            let value = under(scalar.clone(), levels);
            let out = under(
                Tiling::Record(HashMap::from([
                    (
                        tuple_field(0),
                        Tiling::data_function(uint.clone(), scalar.clone()),
                    ),
                    (tuple_field(1), scalar.clone()),
                ])),
                levels,
            );
            let (xs, released) = QuietSpy::new(collection.empty_tile(), collection.clone());
            let (n, _) = QuietSpy::new(value.empty_tile(), value.clone());
            let zip = ZipProducer {
                base: ProducerBase::unowned(ZipProducer::alloc_id(), &out),
                names: vec![tuple_field(0), tuple_field(1)],
                inputs: vec![Box::new(xs), Box::new(n)],
                level: CurryLevel::new(levels),
                state: Mutex::new(ZipState::new(2)),
            };
            let selected = tuple_field(1);
            zip.release(
                &Issued::test(),
                guard_at_field(&out, &selected, value.empty_guard()),
            );
            assert!(
                released
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .iter()
                    .all(TileGuard::is_empty)
            );

            let path = vec![Value::UInt(0); levels];
            let keys = CurryLevel::new(levels - 1).wrap_guard(TileGuard::Function(
                FunctionGuard::Domain(Predicate::exactly(&path)),
            ));
            zip.release(&Issued::test(), guard_at_field(&out, &selected, keys));
            let covers = |path: &[Value]| {
                released
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .iter()
                    .any(|g| g.covers_path(path))
            };
            assert!(covers(&path));
            for depth in 0..levels {
                let mut later = path.clone();
                later[depth] = Value::UInt(1);
                assert!(
                    !covers(&later),
                    "level {depth} of {levels} was released: {:?}",
                    released.read().unwrap_or_else(PoisonError::into_inner)
                );
            }

            zip.release(
                &Issued::test(),
                TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(0)))),
            );
            let below = vec![Value::UInt(0); levels + 1];
            assert!(covers(&below));
            let mut sibling = below;
            sibling[0] = Value::UInt(1);
            assert!(!covers(&sibling));
            assert!(
                released
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .iter()
                    .all(|g| g.check_from(&collection))
            );
        }
    }

    /// Beneath a standing level, an arm whose field the consumer released at every path holds no
    /// row of its own afterwards, and the rows the other arm holds stay: a released arm has given
    /// those rows back rather than lacking them, at the outermost keys as at the rows.
    #[test]
    fn rows_an_arm_gave_back_beneath_a_standing_level_stay() {
        let uint = || Extent::Base(BaseType::UInt);
        let int = || Extent::Base(BaseType::Int);
        let arm0_tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int())));
        let arm1_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int()))),
        );
        // Parent 2 carries the same inner key as the released parents, but arm 0
        // never held it. A release must not create that pair.
        let arm1 = Tile::data_function(
            Tile::from_uints(vec![0, 1, 2]),
            Box::new(Tile::grouped(
                vec![0, 1, 2],
                Tile::from_uints(vec![7, 7, 7]),
                Box::new(Tile::grouped(
                    vec![0, 1, 2],
                    Tile::from_uints(vec![3, 3, 3]),
                    Box::new(Tile::Scalar(ColumnValue::Ints(vec![30, 31, 32]))),
                    Predicate::False,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let out_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(
                uint(),
                Tiling::Record(HashMap::from([
                    (tuple_field(0), Tiling::cells(int())),
                    (
                        tuple_field(1),
                        Tiling::data_function(uint(), Tiling::cells(int())),
                    ),
                ])),
            ),
        );
        let (spy0, _) = QuietSpy::new(arm0_tiling.empty_tile(), arm0_tiling.clone());
        let (spy1, _) = QuietSpy::new(arm1, arm1_tiling);
        let mut zip = ZipProducer {
            base: ProducerBase::unowned(ZipProducer::alloc_id(), &out_tiling),
            names: vec![tuple_field(0), tuple_field(1)],
            inputs: vec![Box::new(spy0), Box::new(spy1)],
            level: CurryLevel::new(2),
            // Arm `_0` held both rows before the consumer released its field, so it gives them
            // back rather than lacking them.
            state: Mutex::new(ZipState {
                held: vec![
                    HashSet::from([
                        vec![Value::UInt(0), Value::UInt(7)],
                        vec![Value::UInt(1), Value::UInt(7)],
                    ]),
                    HashSet::new(),
                ],
                ..ZipState::new(2)
            }),
        };
        // The consumer reads field `_1` only, so it releases field `_0` at every path.
        let every_path = |field: TileGuard| {
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
                FunctionGuard::Codomain(Box::new(field)),
            ))))
        };
        zip.release(
            &Issued::test(),
            every_path(TileGuard::Record(HashMap::from([
                (tuple_field(0), TileGuard::Scalar(TileGuard::leaf(true))),
                (
                    tuple_field(1),
                    TileGuard::Function(FunctionGuard::Domain(Predicate::False)),
                ),
            ]))),
        );
        let out = zip.read_in_pipeline(out_tiling.universal_guard());
        let Tile::DataFunction { domain, .. } = &out else {
            panic!("the zip is a collection")
        };
        assert_eq!(
            *domain,
            Box::new(Tile::from_uints(vec![0, 1])),
            "both rows stay"
        );
        assert_eq!(
            out.paths_at(CurryLevel::new(1)),
            vec![
                vec![Value::UInt(0), Value::UInt(7)],
                vec![Value::UInt(1), Value::UInt(7)]
            ],
            "the rows beneath stay"
        );
        let Tile::Record { fields, absent } = out.values_at(CurryLevel::new(2)) else {
            panic!("the pair is a record: {out:?}")
        };
        assert_eq!(
            absent.get(&tuple_field(0)),
            Some(&BitSet::from_iter([0, 1])),
            "no row holds a cell of the field given back: {out:?}"
        );
        let Some(Tile::DataFunction { codomain, .. }) = fields.get(&tuple_field(1)) else {
            panic!("the other field is a collection: {out:?}")
        };
        assert_eq!(
            **codomain,
            Tile::Scalar(ColumnValue::Ints(vec![30, 31])),
            "the other arm's values are paired at their rows"
        );
    }

    /// Beneath a standing level, an arm that lacks a row it has not given back drops the row from
    /// every arm: only a release counts as giving a row back.
    #[test]
    fn a_row_an_arm_lacks_without_a_release_drops_beneath_a_standing_level() {
        let uint = || Extent::Base(BaseType::UInt);
        let int = || Extent::Base(BaseType::Int);
        let arm0_tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int())));
        let arm1_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int()))),
        );
        let arm0 = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::grouped(
                vec![0],
                Tile::from_uints(vec![7]),
                Box::new(Tile::Scalar(ColumnValue::Ints(vec![5]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let arm1 = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::from_uints(vec![7, 7]),
                Box::new(Tile::grouped(
                    vec![0, 1],
                    Tile::from_uints(vec![3, 3]),
                    Box::new(Tile::Scalar(ColumnValue::Ints(vec![30, 31]))),
                    Predicate::False,
                    BitSet::new(),
                )),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let out_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(
                uint(),
                Tiling::Record(HashMap::from([
                    (tuple_field(0), Tiling::cells(int())),
                    (
                        tuple_field(1),
                        Tiling::data_function(uint(), Tiling::cells(int())),
                    ),
                ])),
            ),
        );
        let (spy0, _) = QuietSpy::new(arm0, arm0_tiling);
        let (spy1, _) = QuietSpy::new(arm1, arm1_tiling);
        let mut zip = ZipProducer {
            base: ProducerBase::unowned(ZipProducer::alloc_id(), &out_tiling),
            names: vec![tuple_field(0), tuple_field(1)],
            inputs: vec![Box::new(spy0), Box::new(spy1)],
            level: CurryLevel::new(2),
            state: Mutex::new(ZipState::new(2)),
        };
        let Tile::DataFunction { domain, .. } = zip.read_in_pipeline(out_tiling.universal_guard())
        else {
            panic!("the zip is a collection")
        };
        assert_eq!(
            domain,
            Box::new(Tile::from_uints(vec![0])),
            "row 1 waits for arm 0"
        );
    }
}

/// How the operators of this module are pulled in the shapes they are built for: a record
/// literal over a stream (`(a: x for x in xs)`), a pair of streams zipped by key, and a field
/// read out of a record stream.
#[cfg(test)]
mod projection_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, ProjectionSpy, assert_conforms, int_entries, ints_by_position, keys_between,
    };
    use crate::interpreter::{BaseType, Extent};

    const ROWS: u64 = 8;

    fn ints() -> Tiling {
        Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::cells(Extent::Base(BaseType::Int)),
        )
    }

    fn stream(offset: i64) -> (ProjectionSpy, GuardLog) {
        let values: Vec<i64> = (0..ROWS as i64).map(|i| i + offset).collect();
        let (spy, pulled, _) = ProjectionSpy::new(ints_by_position(&values, true), ints());
        (spy, pulled)
    }

    /// `(a: x for x in xs)`: one field over a stream.
    fn wrapped() -> (RecordWrapProducer, GuardLog) {
        let (input, pulled) = stream(0);
        let out = Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::Record(
                [(
                    SmolStr::new("a"),
                    Tiling::cells(Extent::Base(BaseType::Int)),
                )]
                .into_iter()
                .collect(),
            ),
        );
        (
            RecordWrapProducer {
                base: ProducerBase::unowned(RecordWrapProducer::alloc_id(), &out),
                name: SmolStr::new("a"),
                level: CurryLevel::new(1),
                input: Box::new(input),
            },
            pulled,
        )
    }

    #[test]
    fn a_wrapped_stream_pulls_its_input_at_the_morsel() {
        let (mut wrap, pulled) = wrapped();
        let morsel = wrap.read_in_pipeline(keys_between(2, 4));
        let Tile::DataFunction { domain, .. } = &morsel else {
            panic!("a collection")
        };
        assert_eq!(domain.len(), 3);
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [keys_between(2, 4)]
        );
    }

    #[test]
    fn a_wrapped_morsel_is_the_whole_pull_cut_to_it() {
        for guard in [keys_between(0, 2), keys_between(6, 20)] {
            assert_conforms(|| Box::new(wrapped().0), guard);
        }
    }

    /// `[r.amount for r in rows]`: a field read out of a stream of records.
    fn amounts_of_records() -> (SelectFieldProducer, GuardLog) {
        let rows = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts((0..ROWS).collect())),
            Box::new(Tile::record(HashMap::from([
                (
                    SmolStr::new("amount"),
                    Tile::Scalar(ColumnValue::Ints(
                        (0..ROWS as i64).map(|i| 100 + i).collect(),
                    )),
                ),
                (
                    SmolStr::new("qty"),
                    Tile::Scalar(ColumnValue::Ints((0..ROWS as i64).collect())),
                ),
            ]))),
            Predicate::True,
            BitSet::new(),
        );
        let in_tiling = Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::Record(
                ["amount", "qty"]
                    .into_iter()
                    .map(|name| {
                        (
                            SmolStr::new(name),
                            Tiling::cells(Extent::Base(BaseType::Int)),
                        )
                    })
                    .collect(),
            ),
        );
        let (input, pulled, _) = ProjectionSpy::new(rows, in_tiling.clone());
        (
            SelectFieldProducer {
                base: ProducerBase::unowned(SelectFieldProducer::alloc_id(), &ints()),
                input: Box::new(input),
                name: SmolStr::new("amount"),
            },
            pulled,
        )
    }

    #[test]
    fn a_field_of_a_record_stream_is_read_at_the_morsel() {
        let (mut select, pulled) = amounts_of_records();
        let morsel = select.read_in_pipeline(keys_between(1, 3));
        assert_eq!(int_entries(&morsel), [(1, 101), (2, 102), (3, 103)]);
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [keys_between(1, 3)]
        );
    }

    #[test]
    fn a_field_morsel_is_the_whole_pull_cut_to_it() {
        for guard in [keys_between(0, 1), keys_between(6, 20)] {
            assert_conforms(|| Box::new(amounts_of_records().0), guard);
        }
    }

    /// A product of two collections, as a `Let` or a record of comprehensions makes it, is pulled
    /// at the selected field's part of the projection, and the field is cut after.
    #[test]
    fn a_field_of_a_product_is_pulled_at_its_part_of_the_product() {
        let product_tiling = Tiling::Record(
            ["a", "b"]
                .into_iter()
                .map(|name| (SmolStr::new(name), ints()))
                .collect(),
        );
        let make = || {
            let product = Tile::record(HashMap::from([
                (
                    SmolStr::new("a"),
                    ints_by_position(&(0..ROWS as i64).collect::<Vec<_>>(), true),
                ),
                (
                    SmolStr::new("b"),
                    ints_by_position(&(100..100 + ROWS as i64).collect::<Vec<_>>(), true),
                ),
            ]));
            let (input, pulled, _) = ProjectionSpy::new(product, product_tiling.clone());
            (
                SelectFieldProducer {
                    base: ProducerBase::unowned(SelectFieldProducer::alloc_id(), &ints()),
                    input: Box::new(input),
                    name: SmolStr::new("a"),
                },
                pulled,
            )
        };
        let (mut select, pulled) = make();
        let morsel = select.read_in_pipeline(keys_between(2, 3));
        assert_eq!(int_entries(&morsel), [(2, 2), (3, 3)]);
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [
                Projection::of_field("a", Projection::of(&keys_between(2, 3)).unwrap())
                    .guard(&product_tiling)
            ]
        );
        assert_conforms(|| Box::new(make().0), keys_between(2, 3));
    }

    /// `[(x, y) for ...]`: two arms over the same positions, the second holding only what has
    /// been delivered of `delivered` positions.
    fn pair(delivered: usize) -> (ZipProducer, GuardLog, GuardLog) {
        let (a, a_pulled) = stream(0);
        let values: Vec<i64> = (0..delivered as i64).map(|i| 100 + i).collect();
        let (b, b_pulled, _) =
            ProjectionSpy::new(ints_by_position(&values, delivered as u64 == ROWS), ints());
        let out = Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::Record(
                [0, 1]
                    .into_iter()
                    .map(|i| (tuple_field(i), Tiling::cells(Extent::Base(BaseType::Int))))
                    .collect(),
            ),
        );
        (
            ZipProducer {
                base: ProducerBase::unowned(ZipProducer::alloc_id(), &out),
                names: vec![tuple_field(0), tuple_field(1)],
                inputs: vec![Box::new(a), Box::new(b)],
                level: CurryLevel::new(1),
                state: Mutex::new(ZipState::new(2)),
            },
            a_pulled,
            b_pulled,
        )
    }

    /// Both arms are pulled at the morsel, so neither reads the other's rows.
    #[test]
    fn a_pair_of_streams_pulls_each_arm_at_the_morsel() {
        let (mut zip, a_pulled, b_pulled) = pair(ROWS as usize);
        let morsel = zip.read_in_pipeline(keys_between(2, 4));
        let Tile::DataFunction {
            domain,
            domain_predicate,
            ..
        } = &morsel
        else {
            panic!("a collection")
        };
        assert_eq!(domain.len(), 3);
        let TileGuard::Function(FunctionGuard::Domain(stated)) = keys_between(2, 4) else {
            unreachable!("a morsel is a domain guard")
        };
        assert_eq!(*domain_predicate, stated);
        assert_eq!(
            *a_pulled.read().unwrap_or_else(PoisonError::into_inner),
            [keys_between(2, 4)]
        );
        assert_eq!(
            *b_pulled.read().unwrap_or_else(PoisonError::into_inner),
            [keys_between(2, 4)]
        );
    }

    /// An arm that has delivered less pairs only the keys both hold, and the pair is complete
    /// only where both arms are: the morsel past the slower arm is not stated complete.
    #[test]
    fn a_morsel_past_a_lagging_arm_pairs_the_common_keys_and_states_them_complete() {
        let (mut zip, _, _) = pair(4);
        let morsel = zip.read_in_pipeline(keys_between(2, 6));
        let Tile::DataFunction {
            domain,
            domain_predicate,
            ..
        } = &morsel
        else {
            panic!("a collection")
        };
        assert_eq!(
            *domain,
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![2, 3])))
        );
        let TileGuard::Function(FunctionGuard::Domain(stated)) = keys_between(2, 3) else {
            unreachable!("a morsel is a domain guard")
        };
        assert_eq!(*domain_predicate, stated);
    }

    #[test]
    fn a_paired_morsel_is_the_whole_pull_cut_to_it() {
        for delivered in [ROWS as usize, 5] {
            for guard in [keys_between(0, 2), keys_between(3, 20)] {
                assert_conforms(|| Box::new(pair(delivered).0), guard);
            }
        }
    }

    #[test]
    fn nothing_pairs_nothing() {
        let (zip, a_pulled, b_pulled) = pair(ROWS as usize);
        let nothing = zip.tiling().empty_guard();
        assert_eq!(zip.get(nothing), zip.tiling().empty_tile());
        assert!(
            a_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
                && b_pulled
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .is_empty()
        );
    }

    /// `(a: 1, b: 2)`: a record of two values, each pulled whole.
    fn two_values() -> (MakeRecordProducer, GuardLog, GuardLog) {
        let scalar = Tiling::cells(Extent::Base(BaseType::Int));
        let spy = |value: i64| {
            ProjectionSpy::new(Tile::Scalar(ColumnValue::Ints(vec![value])), scalar.clone())
        };
        let ((a, a_pulled, _), (b, b_pulled, _)) = (spy(1), spy(2));
        let out = Tiling::Record(
            ["a", "b"]
                .into_iter()
                .map(|name| (SmolStr::new(name), scalar.clone()))
                .collect(),
        );
        (
            MakeRecordProducer {
                base: ProducerBase::unowned(MakeRecordProducer::alloc_id(), &out),
                names: vec![SmolStr::new("a"), SmolStr::new("b")],
                inputs: vec![Box::new(a), Box::new(b)],
            },
            a_pulled,
            b_pulled,
        )
    }

    #[test]
    fn a_record_of_values_pulls_each_value_whole() {
        let (record, a_pulled, b_pulled) = two_values();
        let whole = record.tiling().universal_guard();
        let tile = record.get(whole);
        let Tile::Record { fields, .. } = &tile else {
            panic!("a record")
        };
        assert_eq!(fields.len(), 2);
        let scalar = Tiling::cells(Extent::Base(BaseType::Int)).universal_guard();
        assert_eq!(
            *a_pulled.read().unwrap_or_else(PoisonError::into_inner),
            std::slice::from_ref(&scalar)
        );
        assert_eq!(
            *b_pulled.read().unwrap_or_else(PoisonError::into_inner),
            [scalar]
        );
    }

    #[test]
    fn nothing_makes_no_record_and_pulls_no_value() {
        let (record, a_pulled, b_pulled) = two_values();
        let nothing = record.tiling().empty_guard();
        assert_eq!(record.get(nothing), record.tiling().empty_tile());
        assert!(
            a_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
                && b_pulled
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .is_empty()
        );
    }

    #[test]
    #[should_panic(expected = "a record of values, which has no keys to project")]
    fn a_projection_of_keys_is_refused_by_a_record_of_values() {
        let (mut record, _, _) = two_values();
        record.read_in_pipeline(keys_between(0, 1));
    }

    #[test]
    fn nothing_wraps_nothing() {
        let (wrap, pulled) = wrapped();
        let nothing = wrap.tiling().empty_guard();
        assert_eq!(wrap.get(nothing), wrap.tiling().empty_tile());
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }
}
