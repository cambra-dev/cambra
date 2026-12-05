use crate::interpreter::Tile;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ReadInPipeline as _;
use crate::interpreter::tiling::CompleteKeys;
use bit_set::BitSet;
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, PoisonError, RwLock};

use super::*;
use crate::interpreter::operator_graph::value;
use crate::interpreter::{FieldPath, tuple_field};
use crate::{
    interpreter::{
        ColumnValue, Consumer, DataSourceDomainExtentImpl, Extent, Projection, SubscribeContext,
        Value, shared_consumer,
    },
    pretty_graph::VizOptions,
    pretty_tree::InspectNode,
};

/// Applies a function operator to the values of a collection at the level the program applies
/// it ([`MapResult::new_at`]).
///
/// The result takes the place of the value the function was applied to, so the function's
/// own levels come to sit under the input's.
pub struct MapResult {
    /// Output tiling matches `input` tiling, transforming the codomain according to `function`.
    base: OperatorBase,
    /// The function input to iterate over.
    input: Arc<dyn TileOperator>,
    /// The function to apply to each element.
    function: Arc<dyn TileOperator>,
    /// The level the arguments stand at ([`MapResult::new_at`]).
    level: CurryLevel,
}

impl MapResult {
    /// Apply `function` to each of `input`'s values at `level`: the iteration the
    /// application sits in, which the caller states from where it is in the program.
    ///
    /// Not read off `input`'s tiling: an argument may be a collection of its own, whose
    /// levels a descent to the input's values would take for more of the iteration. The
    /// codomain of `function` takes the argument's place, beneath the levels above it.
    pub fn new_at(
        input: Arc<dyn TileOperator>,
        function: Arc<dyn TileOperator>,
        level: CurryLevel,
    ) -> Self {
        let function_tiling = function.tiling();
        // Application consumes the function's outermost level and leaves whatever sits
        // under it, so a keyed collection `B ⤇ C ⤇ D` applied at a `B` yields the `C ⤇ D`
        // beneath, which goes where the argument was: that is how the function's levels come
        // to sit under the input's.
        let (fn_domain_extent, fn_result) = match function_tiling {
            Tiling::DataFunction { domain, codomain } => (domain.clone(), (**codomain).clone()),
            other => (
                other
                    .domain_extent()
                    .unwrap_or_else(|| panic!("Map function had non-function tiling {other}")),
                other
                    .codomain()
                    .unwrap_or_else(|| panic!("Map function had non-function tiling {other}")),
            ),
        };

        let input_tiling = input.tiling();
        let arguments = input_tiling.values_at(level);
        // A function applied to an argument holding a collection as a tile yields its
        // codomain's collections as tiles too ([`Tiling::from_extent`]): the argument could
        // not have been boxed into a column, and neither can the result. A function's type
        // says only its codomain extent, which cannot draw that distinction on its own.
        let fn_result = if arguments.holds_a_level() {
            Tiling::from_extent(&fn_result.extent())
        } else {
            fn_result
        };
        // Subtyping, not equality: an argument whose extent is a *width subtype* of the
        // function's domain applies soundly. A variant with fewer tags is the case that makes
        // this observable — the function handles tags this argument never carries, and
        // projecting one of those simply yields nothing — but the same holds for a record
        // with extra fields. [`Extent::includes`] is the runtime statement of that rule.
        //
        // An extent carries no refinement, so a `UInt` or range argument applied at a range it
        // does not fit in is the erasure of `{UInt | 𝑝} <: 0..𝑛` or `{0..𝑚 | 𝑝} <: 0..𝑛`, which
        // inference admits only where `𝑝` entails the bound. Such an argument is therefore one
        // the program proved inside the range.
        let erased_refined_index = matches!(
            (&fn_domain_extent, arguments.extent()),
            (
                Extent::UIntRange(_),
                Extent::Base(crate::ccl::BaseType::UInt) | Extent::UIntRange(_)
            )
        );
        assert!(
            erased_refined_index || fn_domain_extent.includes(&arguments.extent()),
            "Cannot apply {function_tiling} to the values of {input_tiling} at {level}"
        );
        // The result takes the place of the argument it was applied to, which is where the
        // program applies it: a collection-valued argument is itself one, so its own levels
        // are not the iteration.
        let tiling = with_values_at(input_tiling, level, fn_result);
        Self {
            base: OperatorBase::new(tiling),
            input,
            function,
            level,
        }
    }
}

/// The keys an application looks up that the function has not settled, each with the complete
/// input paths that look it up. `lookups` pairs each input path with the key it looks up;
/// `complete` is the input's statement over whole paths, and `answered` the function's settled
/// keys. `complete` is read before [`withhold_unanswered`] opens the paths that look up an
/// unsettled key: such a path stays open, and what the function states within the key still
/// holds beneath it.
///
/// Beneath every other complete input path the looked-up key is complete in the function, so
/// everything gathered beneath it is complete, and [`restate_gathered`] states that with one
/// arm however many paths share it.
fn incomplete_lookups(
    lookups: impl Iterator<Item = (Vec<Value>, Value)>,
    complete: &Predicate,
    answered: &CompleteKeys,
) -> Vec<(Value, Predicate)> {
    // Keys in the order they first appear, so the statement is spelled the same way each time.
    let mut by_key: Vec<(Value, Vec<Predicate>)> = Vec::new();
    let mut position: HashMap<Value, usize> = HashMap::new();
    for (path, key) in lookups {
        if !complete.contains_path(&path) || answered.contains(&key) {
            continue;
        }
        let path = Predicate::exactly(&path);
        match position.get(&key) {
            Some(&at) => by_key[at].1.push(path),
            None => {
                position.insert(key.clone(), by_key.len());
                by_key.push((key, vec![path]));
            }
        }
    }
    by_key
        .into_iter()
        .map(|(key, paths)| (key, Predicate::flatten_or(paths)))
        .collect()
}

/// A level of the function's values, gathered beneath the input's paths, restated over those
/// paths. `stated` is the level's statement over the function's paths, `depth` levels beneath
/// the function's key.
///
/// A gathered path is complete where the input path above it is complete and the function
/// calls complete what lies beneath the key that path looks up. Beneath a key the function
/// calls complete, that is everything; beneath one of `incomplete` (from
/// [`incomplete_lookups`]), it is the function's own statement within that key
/// ([`Predicate::within`]), qualified by the paths that look it up.
fn restate_gathered(
    stated: &Predicate,
    depth: usize,
    complete: &Predicate,
    incomplete: &[(Value, Predicate)],
) -> Predicate {
    let looking_up_incomplete =
        Predicate::union_all(incomplete.iter().map(|(_, paths)| paths.clone()).collect());
    let reads: Vec<_> = incomplete
        .iter()
        .map(|(key, rows)| ValueRead {
            from: vec![key.clone()],
            rows: rows.clone(),
            complete: false,
        })
        .collect();
    restate_value_reads(
        stated,
        depth,
        &reads,
        Predicate::True.qualified_by(&complete.minus(&looking_up_incomplete), depth),
    )
}

/// Keep the enclosing keys aligned with the readable arguments and preserve the input's
/// completion. A missing operand at an open key can still arrive. At a complete key, as
/// after a field release, there can be no result for that key.
fn retain_readable_arguments(input: &mut Tile, level: CurryLevel, keep: &[bool]) {
    if let Some(keys) = level.enclosing() {
        input.values_at_mut(keys).retain_keys(keep);
    } else {
        input.retain_rows(keep);
    }
}

/// Withholds each argument at `level` of `input` that the function has not answered, the
/// arguments outside `answered`, its settled keys: its key path is taken out of every level's
/// statement, since more of its value arrives later beneath each prefix of the path and no level
/// may call that prefix complete ([`Tile::withhold`]). An argument the function answers without
/// holding it in `defined`, its domain, is a key the function states absent: its row is dropped
/// and its path stays complete.
///
/// An unanswered argument the function does not hold has no value yet, and its row is dropped.
/// One it holds keeps its row where `stream_held`: the function's values hold a level there, so
/// the value held is the part that has arrived, and it goes out beneath the open path.
fn withhold_unanswered(
    input: &mut Tile,
    level: CurryLevel,
    answered: &CompleteKeys,
    defined: &Tile,
    stream_held: bool,
) {
    let arguments = input.values_at(level);
    // The arguments stand beneath the keys of the level above them, so their paths are the
    // rows at `level`.
    let innermost = CurryLevel::new(
        level
            .index()
            .checked_sub(1)
            .unwrap_or_else(|| unreachable!("the input was matched as a collection")),
    );
    let defined: HashSet<Value> = (0..defined.len()).map(|i| defined.index_at(i)).collect();
    let unanswered: Vec<bool> = (0..arguments.len())
        .map(|i| !answered.contains(&arguments.index_at(i)))
        .collect();
    let keep: Vec<bool> = (0..arguments.len())
        .map(|i| (stream_held || !unanswered[i]) && defined.contains(&arguments.index_at(i)))
        .collect();
    if !keep.contains(&false) && !unanswered.contains(&true) {
        return;
    }
    let paths = input.row_paths_at(level.index());
    let withheld: Vec<&[Value]> = paths
        .iter()
        .zip(&unanswered)
        .filter(|&(_, &u)| u)
        .map(|(path, _)| path.as_slice())
        .collect();
    input.withhold(innermost, &keep, &withheld);
}

/// The rows of a `MapResult` that a region of its collection operand names, where each row reads
/// the operand at its own key at `at` ([`MapResult::subscribe`]): the operand's keys, under every
/// path above `at`.
///
/// # Panics
///
/// Where `region` names keys beneath the operand's outermost, which a one-level operand has none
/// of.
fn keys_looked_up(region: &Projection, at: CurryLevel) -> Projection {
    match region {
        Projection::Keys { level, keys } if *level == CurryLevel::OUTERMOST => {
            Projection::keys_at(at, keys.clone())
        }
        Projection::Keys { .. } => {
            panic!("a one-level operand names its outermost keys: {region:?}")
        }
        whole_or_none => whole_or_none.clone(),
    }
}

impl TileOperator for MapResult {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("input", &*self.input));
        visit(value("fn", &*self.function));
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let shared = shared_consumer(consumer);
        let values_are_keys = self
            .input
            .result_correlation()
            .is_some_and(|path| path.is_empty())
            && matches!(
                self.input.tiling(),
                Tiling::DataFunction { codomain, .. } if !codomain.holds_a_level()
            );
        // A collection operand looked up at values that equal their own keys, at the level above
        // the one the function applies at, is read at each row's own key: a key of the operand
        // names, changed or decided, the rows whose last key it is, under every path above.
        let looked_up_at_keys = self.level.enclosing().filter(|&at| {
            self.input.result_correlation() == Some(vec![TilePathStep::Codomain; at.index()])
                && matches!(
                    self.input.tiling().values_at(at),
                    Tiling::DataFunction { codomain, .. } if !codomain.holds_a_level()
                )
                && matches!(
                    self.function.tiling(),
                    Tiling::DataFunction { codomain, .. } if !codomain.holds_a_level()
                )
        });
        if let Some(at) = looked_up_at_keys {
            // The values are keys the operand's domain admits: one extent, or positions within
            // `UInt`, as a literal's positions read a table keyed by `UInt`.
            let positions = |extent: &Extent| {
                matches!(
                    extent,
                    Extent::UIntRange(_) | Extent::Base(crate::interpreter::BaseType::UInt)
                )
            };
            debug_assert!(
                matches!(
                    (self.input.tiling().values_at(at), self.function.tiling()),
                    (
                        Tiling::DataFunction { codomain: values, .. },
                        Tiling::DataFunction { domain, .. },
                    ) if values.extent() == *domain || (positions(&values.extent()) && positions(domain))
                ),
                "a lookup at its rows' own keys reads its operand at the values at {at:?}: {:?} \
                 and {:?}",
                self.input.tiling(),
                self.function.tiling()
            );
        }
        // A row of the result exists once the input has delivered it and the function operand
        // has (`AlignedInputs`): the input is arm 0 and the function arm 1. In a lookup at its
        // rows' own keys the operand's region names the rows whose key it holds; outside one the
        // operand is read at every key, so a region of it names every row.
        use crate::interpreter::notifications::{AlignedInputs, InputRows};
        let aligned = AlignedInputs::new(
            looked_up_at_keys.unwrap_or(CurryLevel::OUTERMOST),
            [&self.input, &self.function],
        );
        let function_producer = self.function.clone().subscribe(
            self.function.tiling().universal_guard(),
            match looked_up_at_keys {
                Some(at) => crate::interpreter::notifications::restating(
                    Box::new(move |region| keys_looked_up(region, at)),
                    aligned.consumer(
                        1,
                        InputRows::Keys,
                        forwarding_consumer_keeping_keys(&shared),
                    ),
                ),
                None => aligned.consumer(
                    1,
                    InputRows::Whole,
                    forwarding_consumer_keeping_keys(&shared),
                ),
            },
            cx,
        );
        // The result's outermost keys are the input's where the function applies to the input's
        // values, one level in, so the input's region is the result's. Applied to the input
        // itself, or to a scalar, the result's keys are the keys of the function's value at the
        // input's value, so a region of the input names none of them without that value, and
        // names every row.
        let keeps_keys =
            self.level != CurryLevel::OUTERMOST && self.input.tiling().is_data_function();
        let input_consumer = match keeps_keys {
            // The function computes each value anew from the input's value there, so a part of
            // that value names the rows holding it (`whole_values_at`).
            true => crate::interpreter::notifications::whole_values_at(aligned.consumer(
                0,
                InputRows::Keys,
                forwarding_consumer_keeping_keys(&shared),
            )),
            false => {
                let whole = aligned.consumer(
                    0,
                    InputRows::Whole,
                    forwarding_consumer_keeping_keys(&shared),
                );
                // A record of values is read whole, and its fields arrive independently, so the
                // input has delivered once every field has (`whole_once_complete`).
                match self.input.fields_arrive_by_push() {
                    Some(fields) => {
                        crate::interpreter::notifications::whole_once_complete(fields, whole)
                    }
                    None => whole,
                }
            }
        };
        let input_producer =
            self.input
                .clone()
                .subscribe(self.input.tiling().universal_guard(), input_consumer, cx);
        Box::new(MapResultProducer {
            dropped_rows: Default::default(),
            base: ProducerBase::new(
                MapResultProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            input: input_producer,
            function: function_producer,
            values_are_keys,
            level: self.level,
        })
    }

    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        // A function selecting a field of record values answers what that field equals, as a
        // product pair's second field equals the key it pairs.
        if let Some([TilePathStep::Record(field)]) = self.function.result_correlation().as_deref()
            && let Some(correlation) = self.input.field_correlation(field)
        {
            return Some(correlation);
        }
        if let Some(mut input_corr) = self.input.result_correlation()
            && let Some(transform) = self.function.result_correlation()
        {
            input_corr.extend(transform);
            return Some(input_corr);
        }
        None
    }
}

struct MapResultProducer {
    dropped_rows: DroppedRows,
    base: ProducerBase,
    input: Box<dyn TileProducer>,
    function: Box<dyn TileProducer>,
    /// Whether each of the input's values is its own key: a one-level stream such as an
    /// iteration's positions, which the function is then looked up at.
    values_are_keys: bool,
    /// The level the arguments stand at.
    level: CurryLevel,
}

impl MapResultProducer {
    /// Whether a projection of the keys is also a projection of the function operand's keys: a
    /// one-level stream whose values are its keys, mapped one level in, over a collection
    /// operand. The keys a projection admits are then the keys the function is looked up at.
    /// Other collection lookups derive their keys from the input's values after reading it.
    fn projection_reaches_function(&self) -> bool {
        self.values_are_keys
            && self.level == CurryLevel::new(1)
            && self.function.tiling().is_data_function()
    }

    /// A function whose values are collections, applied at arguments standing at
    /// [`level`](Self::level) beneath the input's keys: each argument's group gathered in its
    /// place, beneath the input's levels.
    ///
    /// An argument the function has not answered is withheld ([`withhold_unanswered`]): its
    /// path is open, and the part of its group the function holds goes out beneath it. One the
    /// function has settled without holding is dropped. Each gathered group is complete wherever
    /// the input calls complete the path that looks it up, because every argument beneath a
    /// complete path is one the function calls complete, beneath it as well.
    fn apply_beneath(
        &self,
        mut input_tile: Tile,
        f_domain: &Tile,
        f_groups: &Tile,
        answered: &CompleteKeys,
    ) -> Tile {
        let innermost = CurryLevel::new(
            self.level
                .index()
                .checked_sub(1)
                .unwrap_or_else(|| unreachable!("the input was matched as a collection")),
        );
        let mut f_index: HashMap<Value, Vec<usize>> = HashMap::new();
        for i in 0..f_domain.len() {
            f_index.entry(f_domain.index_at(i)).or_default().push(i);
        }
        let stated_before_withholding = input_tile.completion_at(innermost);
        withhold_unanswered(&mut input_tile, self.level, answered, f_domain, true);
        // Every argument left is held. An argument the function settles without holding has had
        // its row dropped by `withhold_unanswered`, so it is absent from the result.
        // `Restrict`'s rejected keys are such arguments, because [`Self::apply`] reads the
        // function without its deleted keys.
        let held = input_tile.values_at(self.level);
        let groups: Vec<Vec<usize>> = (0..held.len())
            .map(|i| f_index[&held.index_at(i)].clone())
            .collect();
        let complete = input_tile.completion_at(innermost);
        let incomplete = incomplete_lookups(
            input_tile
                .row_paths_at(self.level.index())
                .into_iter()
                .enumerate()
                .map(|(i, path)| (path, held.index_at(i))),
            &stated_before_withholding,
            answered,
        );
        let mut applied = gather_applied(f_groups, &groups);
        applied.map_level_predicates(&mut |depth, stated| {
            restate_gathered(stated, depth, &complete, &incomplete)
        });
        *input_tile.values_at_mut(self.level) = applied;
        input_tile
    }

    /// The function applied at every argument the input holds, for the keys `projection` names.
    fn apply(&self, projection: &Projection) -> Tile {
        let f_tiling = self.function.tiling().clone();
        assert!(
            f_tiling.has_domain(),
            "MapResult expected function tiling, Got {f_tiling:?}"
        );
        let f_extent = f_tiling.extent();
        let (f_domain_extent, f_codomain_extent) = f_extent.split_function().unwrap();
        let i_tiling = self.input.tiling().clone();
        // A scalar input is a key looked up in the function, and the keys the projection names
        // are the function's own: the input has none, so it is read whole and the answer cut.
        let input_guard = match i_tiling.is_data_function() {
            true => projection.guard(&i_tiling),
            false => i_tiling.universal_guard(),
        };

        let mut input_tile = self.input.get(input_guard);
        // Drop logically-deleted rows before mapping. Release marks rows deleted
        // rather than removing them (`Tile::remove_guarded`), and the paths below
        // carry the input's `domain` through to the output while building the
        // codomain only from live rows — so a tile still carrying deleted rows
        // yields a domain and codomain of different lengths, which is not a valid
        // tile. `Restrict` upstream produces the same shape. Mapping a filtered row
        // could evaluate the partial expression the filter guards, so the rows are
        // dropped rather than carried; retain their guard for native release handling.
        let dropped = input_tile.deleted_keys_guard();
        input_tile.compact();
        if let Some(dropped) = dropped {
            self.dropped_rows.remember(dropped);
        }
        // The function's deleted keys are keys it does not hold: `Restrict` marks the keys its
        // predicate rejects deleted rather than dropping them, and an argument at one of them
        // finds nothing. Every path below indexes the function's domain whole, so they go
        // before it is read.
        let keys = input_tile.values_at(self.level);
        if f_tiling.is_data_function()
            && let Some(ready) =
                crate::interpreter::TileRows::new(keys).whole_value_selection(Tile::has_value_at)
        {
            retain_readable_arguments(&mut input_tile, self.level, &ready);
        }
        let function_guard = match projection {
            Projection::Keys { .. } if self.projection_reaches_function() => {
                projection.guard(self.function.tiling())
            }
            _ if f_tiling.is_data_function() => {
                let arguments = input_tile.values_at(self.level);
                Projection::keys_at(
                    CurryLevel::OUTERMOST,
                    Predicate::from_column_value(arguments),
                )
                .guard(&f_tiling)
            }
            _ => f_tiling.universal_guard(),
        };
        let mut function_tile = self.function.get(function_guard);
        function_tile.compact();
        // The keys the function has settled: the keys it states complete, absent ones included,
        // and the held keys whose values are complete (`Tile::complete_keys`). A held value can
        // be complete without its key being stated: a held scalar, or a value whose parts
        // arrived in separate deliveries, none of which states the key.
        let answered = match &function_tile {
            Tile::DataFunction { .. } => function_tile.complete_key_set(),
            _ => CompleteKeys::nothing(),
        };

        // A function whose values are themselves a collection needs special-case handling:
        // the application adds a level, so it rebuilds the tile around it rather than
        // replacing its values. The shape is read through a borrow so a one-level operand
        // does not move the tile out of the fall-through path below.
        let function_is_nested = matches!(&function_tile, Tile::DataFunction { codomain, .. } if codomain.is_data_function());
        if function_is_nested
            && let Tile::DataFunction {
                domain: f_domain,
                codomain: f_groups,
                ..
            } = function_tile
        {
            // The function's levels below the one this application consumes become further
            // levels of the output, so the operand may be a keyed collection of any depth.

            // A scalar argument has no enclosing level. Its result is the group itself.
            if self.level == CurryLevel::OUTERMOST {
                // A key absent from a **settled** grouping is a genuinely empty group; one
                // absent from an unsettled grouping is simply not answered yet. `answered`
                // separates those, which is the same thing the stream case's incomplete-domain
                // set records.
                let key = input_tile.as_single();
                let settled = key.as_ref().is_some_and(|k| answered.contains(k));
                let rows: Vec<usize> = match &key {
                    Some(k) => (0..f_domain.len())
                        .filter(|&i| f_domain.index_at(i) == *k)
                        .collect(),
                    None => Vec::new(),
                };
                // One group: with no level above, the matching keys' groups run together
                // into the collection this application yields.
                let mut out = gather_applied(&f_groups, &[rows]);
                // A settled key's group is final at every depth. An unsettled key's group goes
                // out as far as it has arrived, and each level states what the function states
                // within the key.
                out.map_level_predicates(&mut |depth, stated| match (&key, settled) {
                    (_, true) => Predicate::True,
                    (Some(k), false) => stated.within(std::slice::from_ref(k), depth),
                    (None, false) => Predicate::False,
                });
                return out;
            }

            // Arguments beneath more than one level of keys: one lookup per element, the input's
            // levels kept above the groups it gathers.
            if matches!(&input_tile, Tile::DataFunction { codomain, .. } if codomain.is_data_function())
            {
                return self.apply_beneath(input_tile, &f_domain, &f_groups, &answered);
            }

            let Tile::DataFunction {
                domain,
                codomain: input_codomain,
                domain_predicate,
                ..
            } = input_tile
            else {
                panic!("Expected a collection tile");
            };

            let codomain_values = input_codomain.as_ref();

            // Sort the domain so the output's outermost level is ordered.
            let mut sort_indices: Vec<usize> = (0..domain.len()).collect();
            sort_indices.sort_by(|&a, &b| {
                domain
                    .index_at(a)
                    .partial_cmp(&domain.index_at(b))
                    .expect("Cannot compare keys values")
            });
            let sorted_domain =
                domain.select_indices(sort_indices.iter().cloned(), sort_indices.len());
            let sorted_codomain_values =
                codomain_values.select_indices(sort_indices.iter().cloned(), sort_indices.len());

            // Index the function's outermost level so each row costs one lookup. A value may
            // repeat, and every one of its entries contributes its subtree.
            let mut f_index: HashMap<Value, Vec<usize>> = HashMap::new();
            for i in 0..f_domain.len() {
                f_index.entry(f_domain.index_at(i)).or_default().push(i);
            }

            let domain_extent = i_tiling.domain_extent().unwrap();
            let mut kept_rows: Vec<usize> = Vec::new();
            // One group per kept row: its value's entries in the function, whose groups run
            // together under it.
            let mut groups: Vec<Vec<usize>> = Vec::new();
            // Input domain values whose argument the function has not settled: `answered` does
            // not contain the corresponding input codomain value.
            let mut incomplete_domain = Tile::from_values(Vec::new(), &domain_extent);

            // An unanswered argument keeps the part of its group that has arrived, as beneath
            // more levels ([`Self::apply_beneath`]). Here the output has one level, so
            // subtracting the argument's key from that level's predicate states the group
            // incomplete in place; beneath more levels [`Tile::withhold`] takes the path out of
            // every level's statement.
            for i in 0..sorted_domain.len() {
                let codomain_value = sorted_codomain_values.index_at(i);
                if !answered.contains(&codomain_value) {
                    incomplete_domain.append_column(Tile::from_values(
                        vec![sorted_domain.index_at(i)],
                        &domain_extent,
                    ));
                }

                if let Some(entries) = f_index.get(&codomain_value) {
                    kept_rows.push(i);
                    groups.push(entries.clone());
                }
            }

            let new_domain =
                sorted_domain.select_indices(kept_rows.iter().copied(), kept_rows.len());

            // The output predicate is the input's minus the values the function has not
            // answered. The obsolete region is excluded: there is not enough here to reason
            // about a region the consumer has already taken.
            let domain_obsolete = match self.input.obsolete_guard() {
                g if g.is_universal() => Predicate::True,
                TileGuard::Function(FunctionGuard::Domain(p)) => p.clone(),
                _ => Predicate::False,
            };
            let incomplete_predicate =
                Predicate::from_column_value(&incomplete_domain).minus(&domain_obsolete);
            let output_domain_predicate = domain_predicate.minus(&incomplete_predicate);
            // Each group states its completeness over the function's paths, beneath the
            // function's key. Placed under output row `x`, it is restated over `x`'s paths
            // ([`restate_gathered`]): complete where `x` is complete in the input and the
            // function calls complete what lies beneath `x`'s value. Every input row counts,
            // kept or not: a complete row whose value's group has not arrived is still
            // looked up, and its group arrives beneath it later.
            let incomplete = incomplete_lookups(
                (0..sorted_domain.len()).map(|i| {
                    (
                        vec![sorted_domain.index_at(i)],
                        sorted_codomain_values.index_at(i),
                    )
                }),
                &domain_predicate,
                &answered,
            );
            let mut applied = gather_applied(&f_groups, &groups);
            applied.map_level_predicates(&mut |depth, stated| {
                restate_gathered(stated, depth, &domain_predicate, &incomplete)
            });
            return Tile::data_function(
                new_domain,
                Box::new(applied),
                output_domain_predicate,
                BitSet::new(),
            );
        }

        // A data function may be applied before it has answered every key: `answered`
        // separates a key the function has settled, held or stated absent, from one it has
        // not answered yet. A key whose argument the function has not answered is withheld —
        // subtracted from its predicate, so the consumer pulls again once the function has
        // it. Where the function's values hold a level, the part of a held value that has
        // arrived goes out beneath the open key, and the branch below states nothing of it
        // that the function does not. A value holding no level is whole once held, so an
        // unanswered one is not held and is withheld as no rows, a value not known yet. The
        // nested branch above draws the same distinction through `incomplete_domain`.
        let stream_held = matches!(&function_tile, Tile::DataFunction { codomain, .. } if codomain.holds_a_level());
        if let Tile::DataFunction { domain: f_keys, .. } = &function_tile
            && self.level == CurryLevel::OUTERMOST
            && !input_tile.as_single().is_some_and(|key| {
                answered.contains(&key)
                    || (stream_held && (0..f_keys.len()).any(|i| f_keys.index_at(i) == key))
            })
        {
            input_tile = input_tile.select_indices(std::iter::empty(), 0);
        }
        // The input's statement above the arguments before withholding, which a gathered row
        // beneath a withheld path is restated against ([`incomplete_lookups`]).
        let stated_before_withholding = self
            .level
            .index()
            .checked_sub(1)
            .filter(|_| input_tile.is_data_function())
            .map(|innermost| input_tile.completion_at(CurryLevel::new(innermost)));
        if let Tile::DataFunction { domain: f_keys, .. } = &function_tile
            && input_tile.is_data_function()
        {
            withhold_unanswered(&mut input_tile, self.level, &answered, f_keys, stream_held);
        }

        // A function whose values hold a level under a record cannot be applied through a
        // column, which has nowhere to put one. The arguments name rows of the function's
        // values, so the application gathers those rows and puts them where the argument
        // column was — at whatever depth the input carries it, unlike the level-valued case
        // above, which adds a level and so rebuilds the tile around it.
        if let Tile::DataFunction {
            domain: f_keys,
            codomain: f_values,
            ..
        } = &function_tile
            && f_values.holds_a_level()
        {
            let arguments = input_tile.values_at(self.level);
            let rows: HashMap<Value, usize> =
                (0..f_keys.len()).map(|i| (f_keys.index_at(i), i)).collect();
            let groups: Vec<Vec<usize>> = (0..arguments.len())
                .map(|i| {
                    rows.get(&arguments.index_at(i))
                        .copied()
                        .into_iter()
                        .collect()
                })
                .collect();
            let mut gathered = gather_applied(f_values, &groups);
            // Each gathered row states its levels' completeness over the function's paths,
            // beneath the function's key. Placed where its argument was, it is restated over
            // the argument's path ([`restate_gathered`]), as the level-valued case above does.
            match self.level.index().checked_sub(1) {
                Some(innermost) => {
                    let paths = input_tile.row_paths_at(innermost + 1);
                    let complete = input_tile.completion_at(CurryLevel::new(innermost));
                    let incomplete = incomplete_lookups(
                        paths
                            .into_iter()
                            .enumerate()
                            .map(|(i, path)| (path, arguments.index_at(i))),
                        stated_before_withholding
                            .as_ref()
                            .expect("an argument beneath a level has its input's statement"),
                        &answered,
                    );
                    gathered.map_level_predicates(&mut |depth, stated| {
                        restate_gathered(stated, depth, &complete, &incomplete)
                    });
                }
                // A scalar argument is a lookup with no path above it, so each level states
                // what the function states within the key looked up.
                None => {
                    let keys: Vec<Value> = (0..arguments.len())
                        .map(|i| arguments.index_at(i))
                        .collect();
                    gathered.map_level_predicates(&mut |depth, stated| {
                        keys.iter()
                            .fold(Predicate::True, |all, key| match answered.contains(key) {
                                true => all,
                                false => {
                                    all.intersect(&stated.within(std::slice::from_ref(key), depth))
                                }
                            })
                    });
                }
            }
            input_tile.unfollow_values_at(self.level);
            *input_tile.values_at_mut(self.level) = gathered;
            return input_tile;
        }

        // An argument carrying a level cannot be materialized into a column, so a computable
        // function that takes one is applied to the tile instead ([`FunctionDef::apply_tile`]
        // — `insert`, whose collection operand reaches it opened).
        let level = self.level;
        let kernel = match &function_tile {
            Tile::Scalar(ColumnValue::Variants(functions)) => match functions.as_slice() {
                [Value::ComputableFunction(f)] => Some(f),
                _ => None,
            },
            _ => None,
        };
        if let Some(keep) = kernel.and_then(|f| f.input_selection(input_tile.values_at(level))) {
            retain_readable_arguments(&mut input_tile, level, &keep);
        }
        // The rows above `level` the input calls complete, which bound what a computed value
        // beneath them states.
        let complete_rows = level
            .index()
            .checked_sub(1)
            .map(|innermost| input_tile.completion_at(CurryLevel::new(innermost)));
        input_tile.unfollow_values_at(level);
        let arguments = std::mem::replace(
            input_tile.values_at_mut(level),
            Tile::Scalar(ColumnValue::Units(0)),
        );
        let selected = arguments.rows();
        let computable = kernel.is_some();
        let result = if selected == 0 {
            // **No rows, no application.** The result has a row per argument, so it is the
            // empty one whatever the function is, built from the tiling. Applying instead
            // reads the arguments as a column, and an argument holding a level that no
            // computable function takes has none: a record with a collection field, which is
            // a transaction body's row once a universal release has emptied it.
            self.tiling().values_at(level).empty_at_no_rows()
        } else if arguments.holds_a_level()
            && let Some(f) = kernel
        {
            let mut applied = f.apply_tile(arguments, f_domain_extent);
            // Each row's value is computed whole, so its levels are complete beneath that row,
            // but the function states them over its own paths: unqualified, a statement claims
            // every row, held or not. Beneath rows the input calls complete they are restated
            // over those rows' paths, as a gathered value is ([`restate_gathered`]).
            if let Some(complete) = &complete_rows {
                applied.map_level_predicates(&mut |depth, stated| {
                    stated.intersect(&Predicate::True.qualified_by(complete, depth))
                });
            }
            applied
        } else {
            // Standard logic for non-Function outputs
            process_tile_result(self.tiling().values_at(level), arguments, move |values| {
                apply_selected_function_tile(
                    function_tile,
                    values,
                    f_domain_extent,
                    f_codomain_extent,
                )
            })
        };
        if computable {
            assert_eq!(
                result.rows(),
                selected,
                "one kernel result per selected row"
            );
        }
        *input_tile.values_at_mut(level) = result;
        input_tile
    }
}

impl TileProducer for MapResultProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("fn", &*self.function);
        visit("input", &*self.input);
    }

    /// It keeps its input's keys above its level and computes the values beneath it.
    fn restates(&self) -> Restates {
        Restates::Above(self.level)
    }

    /// The input keeps the requested level. A collection function is read at its outermost
    /// keys, derived from the arguments, unless the projection reaches it directly.
    fn input_level(&self, role: &str, level: CurryLevel) -> Option<CurryLevel> {
        if role == "input" || self.projection_reaches_function() {
            Some(level)
        } else {
            self.function
                .tiling()
                .is_data_function()
                .then_some(CurryLevel::OUTERMOST)
        }
    }

    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let mut out = self.apply(&projection);
        // Part of an output value released names no part of the input, so the input keeps
        // the row and the value is recomputed on the next pull (`release_impl`); what the
        // consumer let go is taken back out here.
        if !self.obsolete_guard().is_empty() {
            out.remove_guarded(self.obsolete_guard());
        }
        // Mapping keeps the input's keys, so the input already answered the projection; the
        // cut states it for an input that answered more.
        out.restrict_to(&projection, self.tiling());
        out
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        self.dropped_rows.release_to(&*self.input);
        // A guard is shaped by the tiling it is handed to, so the input's is built
        // from the input's tiling — never from the function's, whose tiling is
        // unrelated (a function tiling, against the input's stream).
        // Mapping is position-preserving, so a region of the output's keys names that same
        // region of the input's; beneath them the output holds the function's values, not the
        // input's arguments. The levels above the arguments are the ones the two sides share.
        let input = self.input.tiling();
        let upstream_guard = crate::interpreter::tiling::through_shared_levels(
            obsolete_guard,
            self.level.index(),
            input,
        );
        let done = upstream_guard.is_universal();
        // Where a projection reached the function, the keys a released data region named are
        // the keys it was looked up at, and are looked up no more.
        if !done
            && self.projection_reaches_function()
            && matches!(
                upstream_guard,
                TileGuard::Function(FunctionGuard::Domain(_))
            )
        {
            self.function.release(upstream_guard.clone());
        }
        self.input.release(upstream_guard);
        // The **function** is re-read on every pull, so it can only be released
        // once there will be no next pull — which is what a universal release from
        // the consumer says. Releasing it on a narrower guard would leave the next
        // pull mapping over an emptied function; never releasing it strands whatever
        // produces it, and a function operand is not always a small `Constant` (a
        // UDF's materialized table lives here too).
        if done {
            self.function
                .release(self.function.tiling().universal_guard());
        }
    }
}

/// Takes a function input and returns a function with the same structure
/// but with a constant swapped or zipped in for its values at one level, as determined by
/// the [`MapResultToConstMode`] param.
///
/// The level is the caller's to state ([`MapResultToConst::new_at`]), as
/// [`MapResult`]'s is: a value at it may be a collection of its own, whose levels are part
/// of the value rather than of the iteration.
///
/// A collection constant streams: each row holds what has arrived of it, and no row is
/// complete until it is. Every row reads all of it, so it is released once everything is.
pub struct MapResultToConst {
    /// Output tiling matches `input` tiling, with the values at `level` transformed.
    base: OperatorBase,
    /// The function input to iterate over.
    input: Arc<dyn TileOperator>,
    /// The constant to apply to each element.
    constant: Arc<dyn TileOperator>,
    /// Whether to zip with the constant instead of replacing with the constant.
    mode: MapResultToConstMode,
    /// The level whose values the constant replaces or pairs with.
    level: CurryLevel,
}

/// The type fof MapResultToConst operation to perform
#[derive(Debug, Clone, Copy)]
pub enum MapResultToConstMode {
    /// Replace the codomain with the constant
    Replace,
    /// Replace the codomain x with (constant, x)
    ZipLeft,
    /// Replace the codomain x with (x, constant)
    ZipRight,
}

impl MapResultToConst {
    /// Replace, or pair with the constant, each of `input`'s values at `level`: the
    /// iteration the node sits in, which the caller states from where it is in the program.
    pub fn new_at(
        input: Arc<dyn TileOperator>,
        constant: Arc<dyn TileOperator>,
        mode: MapResultToConstMode,
        level: CurryLevel,
    ) -> Self {
        let values = input.tiling().values_at(level).clone();
        let constant_tiling = constant.tiling().clone();
        let result = match mode {
            MapResultToConstMode::Replace => constant_tiling,
            MapResultToConstMode::ZipLeft => Tiling::tuple(&[constant_tiling, values]),
            MapResultToConstMode::ZipRight => Tiling::tuple(&[values, constant_tiling]),
        };
        let tiling = with_values_at(input.tiling(), level, result);
        Self {
            base: OperatorBase::new(tiling),
            input,
            constant,
            mode,
            level,
        }
    }
}

impl TileOperator for MapResultToConst {
    impl_operator_base!();

    /// The constant replaces the collection at `level`, so its own keys are that level's keys,
    /// and what its values equal is shifted down to that level.
    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        let MapResultToConstMode::Replace = self.mode else {
            return None;
        };
        let mut correlation = vec![TilePathStep::Codomain; self.level.index()];
        correlation.extend(self.constant.result_correlation()?);
        Some(correlation)
    }

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("input", &*self.input));
        visit(value("constant", &*self.constant));
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let shared = shared_consumer(consumer);
        // Beneath the outermost level a collection constant pairs every row with each of its
        // keys, so each input's delta is restated as the pairs it creates with what the other
        // input has delivered (`notifications::Delivered`). At the outermost level the constant
        // replaces the input, and a scalar constant has no keys: its notification widens.
        let (constant_producer, input_consumer) = match self.level != CurryLevel::OUTERMOST
            && self.constant.tiling().is_data_function()
        {
            true => {
                use crate::interpreter::notifications::{
                    PairingSide, Partners, nothing_delivered, pairing,
                };
                let delivered = nothing_delivered(
                    self.input.keys_arrive_by_push(),
                    self.constant.keys_arrive_by_push(),
                );
                let universal = self.constant.tiling().universal_guard();
                let constant = self.constant.clone().subscribe(
                    universal,
                    pairing(
                        PairingSide::ConstantKeys,
                        self.level,
                        delivered.clone(),
                        forwarding_consumer_keeping_keys(&shared),
                    ),
                    cx,
                );
                let input = pairing(
                    PairingSide::Rows(Partners::ConstantKeys),
                    self.level,
                    delivered,
                    forwarding_consumer_keeping_keys(&shared),
                );
                (constant, input)
            }
            // Both sides' regions name the result's rows, the constant's widened to every row, and
            // a row exists once both have delivered, so each side's delivery is passed on under
            // the rows the other delivered ([`AlignedInputs`](crate::interpreter::notifications::AlignedInputs)).
            false => {
                use crate::interpreter::notifications::{AlignedInputs, InputRows};
                let aligned =
                    AlignedInputs::new(CurryLevel::OUTERMOST, [&self.input, &self.constant]);
                let constant = self.constant.clone().subscribe(
                    self.constant.tiling().universal_guard(),
                    aligned.consumer(
                        1,
                        InputRows::Whole,
                        forwarding_consumer_keeping_keys(&shared),
                    ),
                    cx,
                );
                let input = crate::interpreter::notifications::through_values(
                    self.level,
                    aligned.consumer(
                        0,
                        InputRows::Keys,
                        forwarding_consumer_keeping_keys(&shared),
                    ),
                );
                (constant, input)
            }
        };
        let input_producer =
            self.input
                .clone()
                .subscribe(self.input.tiling().universal_guard(), input_consumer, cx);
        Box::new(MapResultToConstProducer {
            dropped_rows: Default::default(),
            base: ProducerBase::new(
                MapResultToConstProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            input: input_producer,
            constant: constant_producer,
            mode: self.mode,
            level: self.level,
        })
    }
}

struct MapResultToConstProducer {
    dropped_rows: DroppedRows,
    base: ProducerBase,
    input: Box<dyn TileProducer>,
    constant: Box<dyn TileProducer>,
    mode: MapResultToConstMode,
    level: CurryLevel,
}

impl MapResultToConstProducer {
    /// No rows, stating what `input` states except beneath the paths holding a live row.
    ///
    /// Each output value is the input's value at its path paired with the constant, so a
    /// path the input calls complete is complete here once the constant is terminal. A path
    /// holding no live row depends on nothing else: a filtered row never reaches the output
    /// and a missing one never arrives. A path holding a live row gains that row once the
    /// constant is terminal, so until then no level calls it complete
    /// (`src/interpreter/design-operators.md`, "The completeness contract").
    fn empty_beneath_live_rows(&self, input: &Tile) -> Tile {
        let mut out = self.tiling().empty_tile();
        for level in (0..self.level.index()).map(CurryLevel::new) {
            let (
                Tile::DataFunction {
                    domain_predicate: stated,
                    ..
                },
                Tile::DataFunction {
                    domain_predicate: out_stated,
                    ..
                },
            ) = (input.values_at(level), out.values_at_mut(level))
            else {
                unreachable!("MapResultToConst keeps its input's collection levels")
            };
            *out_stated = stated.clone();
        }
        self.open_live_rows(&Self::live_paths(input, self.level), &mut out);
        out
    }

    /// The path of every live row of `input` at each level above `level`, as one predicate
    /// per level.
    fn live_paths(input: &Tile, level: CurryLevel) -> Vec<Predicate> {
        let mut live = input.clone();
        live.compact();
        (0..level.index())
            .map(|depth| live.paths_predicate(CurryLevel::new(depth)))
            .collect()
    }

    /// Leave every path in `live` (one predicate per level above `self.level`) out of what
    /// `out`'s levels call complete. The levels the output shares with the input are the ones
    /// above `self.level`, since the constant replaces or pairs with what sits there; a
    /// collection constant adds levels of its own beneath those, and nothing in the input
    /// names them.
    fn open_live_rows(&self, live: &[Predicate], out: &mut Tile) {
        for (depth, held) in live.iter().enumerate() {
            if *held != Predicate::False {
                out.unstate_at(CurryLevel::new(depth), held);
            }
        }
    }
}

impl TileProducer for MapResultToConstProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
        visit("constant", &*self.constant);
    }

    /// It keeps its input's keys above its level and computes the values beneath it. Beneath
    /// the outermost level a collection constant's keys stand at its level under every row, so
    /// it restates those too: the input is pulled at the rows and the answer cut.
    fn restates(&self) -> Restates {
        match self.level != CurryLevel::OUTERMOST && self.constant.tiling().is_data_function() {
            true => Restates::Above(CurryLevel::new(self.level.index() + 1)),
            false => Restates::Above(self.level),
        }
    }

    /// The constant is read whole, since every row reads all of it.
    fn input_level(&self, role: &str, level: CurryLevel) -> Option<CurryLevel> {
        (role == "input").then_some(level)
    }

    /// The input is pulled at the projection, since each output row is the input's row paired
    /// with the constant. A scalar input has no keys to project, so it is read whole and the
    /// answer is cut afterwards: in `Replace` mode at the outermost level a collection constant
    /// takes the input's place, and the projection names that collection's keys
    /// (`an_outermost_constant_answers_only_the_requested_keys`). The constant is read whole:
    /// every row reads all of it.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }

        let mut output = self.apply(&projection);
        output.restrict_to(&projection, self.tiling());
        output
    }

    /// The input shares the output's levels down to `level`, and beneath them the output
    /// holds the constant too, so only a release naming a whole value there reaches the
    /// input ([`through_shared_levels`]): the output is rebuilt from the input's rows on
    /// every pull, and a row the input gave back could not be rebuilt for what of it is still
    /// held here.
    fn release_impl(&self, obsolete_guard: TileGuard) {
        self.dropped_rows.release_to(&*self.input);
        let upstream = crate::interpreter::tiling::through_shared_levels(
            obsolete_guard,
            self.level.index(),
            self.input.tiling(),
        );
        let done = upstream.is_universal();
        self.input.release(upstream);
        // The constant is re-read on every pull, and every row reads all of it, so it is
        // released once there will be no next pull, which is what a universal release says.
        if done {
            self.constant
                .release(self.constant.tiling().universal_guard());
        }
    }
}

impl MapResultToConstProducer {
    /// The output for the keys `projection` names.
    fn apply(&self, projection: &Projection) -> Tile {
        let c_tiling = self.constant.tiling();
        assert!(
            !matches!(c_tiling, Tiling::Aggregation { .. } | Tiling::Store { .. }),
            "MapResultToConst broadcasts a value, got {c_tiling:?}"
        );
        let i_tiling = self.input.tiling().clone();
        // A scalar input has no keys to project, so it is read whole and the answer cut. Applied
        // at the outermost level the constant replaces the whole input, so the output's keys are
        // the constant's and the projection names none of the input's.
        let input_guard = match i_tiling.is_data_function() && self.level != CurryLevel::OUTERMOST {
            true => projection.above(self.level).guard(&i_tiling),
            false => i_tiling.universal_guard(),
        };
        let input_tile = self.input.get(input_guard);
        // **Laziness — do not evaluate an off-path arm.** In the scalar value-`Case`
        // C-form a false first-match gate empties this arm's `Units(1)` driver — the
        // `Restrict` marks the driver row *deleted* rather than dropping it. When
        // every driver row is deleted, the arm contributes no live rows, so the
        // constant's value is never observed. Crucially we must not *pull* it: the
        // arm's value may be a partial expression (`//`, `%`, an index) the gate
        // exists to guard, and pulling it would evaluate e.g. `x // 0` and panic.
        // The data-collection fan-out is lazy the same way (an emptied restrict is never
        // iterated); this brings the scalar form in line.
        if input_tile.is_data_function() && input_tile.is_empty() {
            // The empty tile below drops the input's deleted rows, which no consumer then
            // sees, so retain their guard for native release handling.
            if let Some(dropped) = input_tile.deleted_keys_guard() {
                self.dropped_rows.remember(dropped);
            }

            return self.empty_beneath_live_rows(&input_tile);
        }

        let streams = c_tiling.is_data_function();
        let constant_guard = c_tiling.universal_guard();
        let constant_tile = self.constant.get(constant_guard);
        // A **scalar** constant must be fully known before it is replicated across the
        // input's domain: `repeat` fabricates nothing, it copies a single present value. A
        // constant that is still absent (e.g. a scalar read from a sibling induction loop
        // that has not yet converged) yields an empty output — the consumer re-pulls once it
        // lands, rather than us inventing a value for the unknown positions.
        //
        // This is one half of a single invariant — "never fabricate a position from a
        // not-yet-converged sibling read." The other half is the co-presence truncate in
        // `binop::zip_arithmetic`/`zip_concat`: a binop over a lagging operand combines only
        // the common prefix instead of returning the longer side's tail. Keep the two in step.
        //
        // A **collection** constant fabricates nothing by streaming: it states which of its
        // keys are complete, so each row is handed what it holds so far, and a row is complete
        // only once the constant is ([`Self::open_live_rows`]).
        if !constant_tile.is_terminal() && !streams {
            return match input_tile.is_data_function() {
                true => self.empty_beneath_live_rows(&input_tile),
                false => self.tiling().empty_tile(),
            };
        }
        let growing =
            (!constant_tile.is_terminal()).then(|| Self::live_paths(&input_tile, self.level));

        let mode = self.mode;
        // A collection constant repeated down a column states each copy's completeness without
        // knowing which row holds it, so it is qualified by the rows that do
        // (`src/interpreter/design-operators.md`, "The completeness contract").
        let held = self
            .level
            .enclosing()
            .map(|rows| input_tile.paths_predicate(rows));
        // Stated over tiles rather than columns: `Replace` never reads the values, and the
        // two `Zip` modes pair with them whatever they carry — a level included, which a
        // column has nowhere to put.
        let mut output = input_tile;
        output.unfollow_values_at(self.level);
        let slot = output.values_at_mut(self.level);
        let values = std::mem::replace(slot, Tile::Scalar(ColumnValue::Units(0)));
        let mut const_tile = repeat_tile(constant_tile, values.rows());
        if let Some(held) = &held {
            const_tile.map_level_predicates(&mut |depth, pred| pred.qualified_by(held, depth));
        }
        *slot = match mode {
            MapResultToConstMode::Replace => const_tile,
            MapResultToConstMode::ZipLeft => Tile::tuple(vec![const_tile, values]),
            MapResultToConstMode::ZipRight => Tile::tuple(vec![values, const_tile]),
        };
        if let Some(live) = &growing {
            self.open_live_rows(live, &mut output);
        }
        // Each row is rebuilt from the input and the constant on every pull, so what a
        // consumer has released beneath a row still open comes back unless it is left out.
        output.remove_guarded(self.obsolete_guard().clone());
        output
    }
}
/// The extent of the leaves at `paths` of a source's values, given the extent of the values: the
/// values' own for no paths, one leaf's extent for one, and for several the record of their
/// extents under the component names of a tuple.
fn projected_extent(paths: &[FieldPath], values: Extent) -> Extent {
    if paths.is_empty() {
        return values;
    }
    let leaf = |path: &FieldPath| values.at_path(path).clone();
    match paths {
        [path] => leaf(path),
        paths => Extent::Record(
            paths
                .iter()
                .enumerate()
                .map(|(n, path)| (tuple_field(n), leaf(path)))
                .collect(),
        ),
    }
}

/// Produces a `DataFunction` tile that maps each domain element of a data
/// source to its corresponding output value.
///
/// Unlike [`IterateExtent`], which produces an identity function (domain→domain),
/// `MapResultWithSource` calls [`DataSourceDomainExtentImpl::get`] for each domain key to
/// look up the actual output value.  The result is
/// `DataFunction { domain: keys, codomain: Scalar(output_values) }`.
///
/// Notification at subscription time: if the source already has data when
/// `subscribe` is called, the consumer is notified immediately.
pub struct MapResultWithSource {
    input: Arc<dyn TileOperator>,
    /// The data source providing both domain keys and value lookup.
    source: Arc<RwLock<dyn DataSourceDomainExtentImpl>>,
    /// The paths to the leaves of the source's values this reads, none for the whole value
    /// ([`DataSourceDomainExtentImpl::get_fields`]).
    fields: Vec<FieldPath>,
    /// Output tiling:
    /// `DataFunction { domain: DataSourceDomain, codomain: Scalar(output_value_extent) }`,
    /// where the extent is that of the leaves at `fields` of the value ([`projected_extent`]).
    base: OperatorBase,
}

impl MapResultWithSource {
    /// Create a new `MapResultWithSource` wrapping `source`.
    ///
    /// The output tiling is derived from the source's
    /// [`output_value_extent`](DataSourceDomainExtentImpl::output_value_extent).
    pub fn new(
        source: Arc<RwLock<dyn DataSourceDomainExtentImpl>>,
        input: Arc<dyn TileOperator>,
    ) -> Self {
        Self::projecting(source, input, Vec::new())
    }

    /// [`new`](Self::new) reading only the leaves at `fields` of the source's values: the whole
    /// value for none, that leaf alone for one, and the tuple of them for several.
    pub fn projecting(
        source: Arc<RwLock<dyn DataSourceDomainExtentImpl>>,
        input: Arc<dyn TileOperator>,
        fields: Vec<FieldPath>,
    ) -> Self {
        let source_domain_extent = Extent::DataSourceDomain(source.clone());
        let output_extent = projected_extent(
            &fields,
            source
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .output_value_extent(),
        );
        let tiling = change_tiling_result(input.tiling(), move |codomain_extent| {
            assert_eq!(source_domain_extent, *codomain_extent);
            Tiling::from_extent(&output_extent)
        });
        Self {
            base: OperatorBase::new(tiling),
            input,
            source: source.clone(),
            fields,
        }
    }
}

impl TileOperator for MapResultWithSource {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        // The source is read here and states no edge: it is not a node of the
        // graph, and `input` descends from the `IterateExtent` over its domain.
        visit(value("input", &*self.input));
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        // The input is pulled at the projection, so its output keys are the input's.
        let input =
            self.input
                .clone()
                .subscribe(self.input.tiling().universal_guard(), consumer, cx);
        Box::new(MapResultWithSourceProducer::new(
            ProducerBase::new(
                MapResultWithSourceProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            input,
            self.source.clone(),
            self.fields.clone(),
            self.input.result_correlation(),
        ))
    }
}

/// Producer for [`MapResultWithSource`]: maps each domain key to its output value on `get`.
struct MapResultWithSourceProducer {
    base: ProducerBase,
    input: Box<dyn TileProducer>,
    /// The data source used for both domain enumeration and value lookup.
    source: Arc<RwLock<dyn DataSourceDomainExtentImpl>>,
    /// The paths to the leaves of the source's values this reads
    /// ([`MapResultWithSource::projecting`]).
    fields: Vec<FieldPath>,
    /// A correlation between the result values and some piece of the domain of the input tile.
    /// We need this in order to translate domain obsolete guards into releases of the underlying
    /// source.
    ///
    /// `None` where the input states none, as a pairing does: each of its rows reads every
    /// key the inner side holds, so no release short of the whole one frees a source row,
    /// and the source is held until then.
    result_correlation: Option<Vec<TilePathStep>>,
    /// What the input last read holds, where it holds a level beneath its keys: a release
    /// naming paths beneath particular keys is read against it
    /// ([`Self::released_beneath_every_key`]).
    // shared-state-ok: this producer's own state, which `get` and `release` change through `&self`
    // while several workers pull its pipeline; no other operator holds it.
    nested_input: RwLock<Option<HeldBeneathKeys>>,
}

/// The parts of an input a release beneath particular keys is read against, where the source's
/// key stands `depth` levels beneath the outermost: the rows above the key, at `depth - 1`, and the
/// paths through the key, at `depth`. Kept in place of the input itself so a pull does not copy its
/// values.
struct HeldBeneathKeys {
    /// The level of the source's key.
    depth: usize,
    /// Which rows above the key are complete, from any level on the path
    /// ([`Tile::completion_at`]): every one, once no row above can still arrive.
    rows_stated: Predicate,
    /// The key level's own completeness.
    keys_stated: Predicate,
    /// Which paths through a key are complete, from any level on the path.
    complete: Predicate,
    /// Rows above the key still requiring occurrence-completeness checks.
    rows: HashSet<Vec<Value>>,
    /// Unreleased paths through source keys, retained across overlapping or disjoint reads.
    key_paths: HashSet<Vec<Value>>,
    /// Keys remain candidates after their current paths are released, until completeness proves
    /// that no future occurrence can need their source values.
    keys: HashSet<Value>,
}

impl HeldBeneathKeys {
    /// What `input` holds beneath its keys, with the source's key `depth` levels beneath the
    /// outermost, or `None` for an input that holds no collection at that level.
    fn of(input: &Tile, depth: usize) -> Option<Self> {
        debug_assert!(
            depth >= 1,
            "a key beneath the outermost keys stands at level 1 or deeper"
        );
        // A collection at each level down to the key's.
        let mut level = input;
        for _ in 0..=depth {
            let Tile::DataFunction { codomain, .. } = level else {
                return None;
            };
            level = codomain;
        }
        let Tile::DataFunction {
            domain_predicate: keys_stated,
            ..
        } = input.values_at(CurryLevel::new(depth))
        else {
            return None;
        };
        let key_paths: HashSet<Vec<Value>> =
            input.paths_at(CurryLevel::new(depth)).into_iter().collect();
        let keys = key_paths
            .iter()
            .map(|path| path.last().unwrap().clone())
            .collect();
        Some(HeldBeneathKeys {
            depth,
            rows_stated: input.completion_at(CurryLevel::new(depth - 1)),
            keys_stated: keys_stated.clone(),
            complete: input.completion_at(CurryLevel::new(depth)),
            rows: input
                .paths_at(CurryLevel::new(depth - 1))
                .into_iter()
                .collect(),
            key_paths,
            keys,
        })
    }

    fn merge(&mut self, other: Self) {
        debug_assert_eq!(
            self.depth, other.depth,
            "one producer reads its source at one level"
        );
        self.rows_stated = self.rows_stated.union(&other.rows_stated);
        self.keys_stated = self.keys_stated.union(&other.keys_stated);
        self.complete = self.complete.union(&other.complete);
        self.rows.extend(other.rows);
        self.key_paths.extend(other.key_paths);
        self.keys.extend(other.keys);
    }

    /// The keys `released`, the accumulated release, frees for good: every path held through the
    /// key is released, and no path through it can still arrive, since the key is complete
    /// beneath every row above it, or beneath each row that is not itself released.
    fn releasable(&self, released: &TileGuard) -> Predicate {
        let everywhere_complete = self.keys_stated.unqualified_arms();
        self.keys
            .iter()
            .filter(|key| {
                let all_released = self
                    .key_paths
                    .iter()
                    .filter(|path| path.last() == Some(*key))
                    .all(|path| released.covers_path(path));
                all_released
                    && (everywhere_complete.contains(key)
                        || (self.rows_stated.is_true()
                            && self.rows.iter().all(|row| {
                                released.covers_path(row) || {
                                    let mut path = row.clone();
                                    path.push((*key).clone());
                                    self.complete.contains_path(&path)
                                }
                            })))
            })
            .fold(Predicate::False, |all, key| {
                all.union(&Predicate::point(key.clone()))
            })
    }

    fn reclaim(&mut self, released: &TileGuard, freed: &Predicate) {
        self.key_paths
            .retain(|path| !released.covers_path(path) && !freed.contains(path.last().unwrap()));
        let complete = &self.rows_stated;
        let pending = &self.key_paths;
        self.rows.retain(|row| {
            !released.covers_path(row)
                && (!complete.contains_path(row)
                    || pending.iter().any(|path| path.starts_with(row)))
        });
        self.keys.retain(|key| !freed.contains(key));
    }
}

impl MapResultWithSourceProducer {
    fn new(
        base: ProducerBase,
        input: Box<dyn TileProducer>,
        source: Arc<RwLock<dyn DataSourceDomainExtentImpl>>,
        fields: Vec<FieldPath>,
        result_correlation: Option<Vec<TilePathStep>>,
    ) -> Self {
        let result = Self {
            base,
            input,
            source,
            fields,
            result_correlation,
            nested_input: RwLock::new(None),
        };
        // Register this producer with the source by calling release with a false predicate.
        // This way the source knows about all producers that read it before execution starts.
        // This prevents sources from deleting data that a producer it doesn't know about yet might
        // need.
        result
            .source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .release(&result.name(), Predicate::False);
        result
    }
}

impl MapResultWithSourceProducer {
    /// The source keys a release of paths through them, `pred` at the key's level, frees for
    /// good: those released beneath every row above, since the source row a value reads is read
    /// wherever that key stands.
    ///
    /// An unqualified release already says the same beneath every row. Otherwise a key is free
    /// once every path this producer holds through it is released — by this release or an
    /// earlier one, so the accumulated `obsolete_guard` is what is read — and no path through it
    /// can still arrive ([`HeldBeneathKeys::releasable`]).
    fn released_beneath_every_key(&self, pred: &Predicate) -> Predicate {
        let everywhere = pred.unqualified_arms();
        let mut held = self
            .nested_input
            .write()
            .unwrap_or_else(PoisonError::into_inner);
        let Some(held) = &mut *held else {
            return everywhere;
        };
        let released = &self.obsolete_guard();
        let freed = everywhere.union(&held.releasable(released));
        held.reclaim(released, &freed);
        freed
    }
}

impl MapResultWithSourceProducer {
    /// The source rows freed by `released`, a release of this producer's output, read through
    /// `correlation`. Where the source's key stands at the outermost level, an `Or` frees what its
    /// arms free. Where it stands `depth` levels beneath, the release frees the keys it names
    /// beneath every row above and the keys the accumulated release frees for good
    /// ([`released_beneath_every_key`](Self::released_beneath_every_key)).
    ///
    /// # Panics
    ///
    /// Where an arm is no region of keys.
    fn freed(&self, released: &TileGuard, correlation: &[TilePathStep]) -> Predicate {
        let depth = correlation
            .iter()
            .take_while(|step| **step == TilePathStep::Codomain)
            .count();
        if released.is_universal() {
            return Predicate::True;
        }
        if depth > 0 {
            let at_keys = keys_released_at(released, depth);
            let keys = self.released_beneath_every_key(&at_keys);
            return extract_predicate(&keys, &correlation[depth..]);
        }
        match released {
            TileGuard::Or(arms) => arms
                .iter()
                .map(|arm| self.freed(arm, correlation))
                .fold(Predicate::False, |all, one| all.union(&one)),
            g if g.is_empty() => Predicate::False,
            TileGuard::Function(FunctionGuard::Domain(pred)) => {
                extract_predicate(pred, correlation)
            }
            _ => panic!("{} releases a guard of keys, got {released:?}", self.name()),
        }
    }
}

impl TileProducer for MapResultWithSourceProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    fn inspect(&self, opts: &VizOptions) -> InspectNode {
        InspectNode::new(self.name())
            .annotate(
                self.source
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .get_id()
                    .to_string(),
            )
            .with_tiling(self.tiling().to_string())
            .child("input", self.input.inspect(opts))
    }

    /// The input and output share keys through the input's value level. Fields opened from
    /// the source's returned value have no corresponding input level.
    fn restates(&self) -> Restates {
        Restates::Above(CurryLevel::values_of(self.input.tiling()))
    }

    /// The source is read at the keys the input answers, and the input is pulled at the
    /// projection, so a morsel reads only its own rows from the source.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let mut input_tile = self.input.get(projection.guard(self.input.tiling()));
        // Another claim can release a source row while the input is being pulled. Read the
        // accumulated release with the source pinned, then look up only the surviving rows.
        let source = self.source.read().unwrap_or_else(PoisonError::into_inner);
        let obsolete = self.obsolete_guard();
        if !obsolete.is_empty() {
            let input = self.input.tiling();
            input_tile.remove_guarded(crate::interpreter::tiling::through_shared_levels(
                obsolete,
                input.levels(),
                input,
            ));
        }
        input_tile.compact();
        let depth = self.result_correlation.as_deref().map_or(0, |correlation| {
            correlation
                .iter()
                .take_while(|step| **step == TilePathStep::Codomain)
                .count()
        });
        if depth > 0
            && let Some(next) = HeldBeneathKeys::of(&input_tile, depth)
        {
            let mut held = self
                .nested_input
                .write()
                .unwrap_or_else(PoisonError::into_inner);
            match &mut *held {
                Some(held) => held.merge(next),
                None => *held = Some(next),
            }
            held.as_mut()
                .unwrap()
                .reclaim(&self.obsolete_guard(), &Predicate::False);
        }
        let fields = &self.fields;
        let values_at = CurryLevel::values_of(self.input.tiling());
        let rows = values_at.enclosing().map(|level| {
            input_tile
                .paths_at(level)
                .iter()
                .fold(Predicate::False, |rows, path| {
                    rows.union(&Predicate::exactly(path))
                })
        });
        let mut tile = process_tile_result(self.tiling(), input_tile, move |codomain| {
            source.get_fields(codomain, fields)
        });
        if let Some(rows) = rows {
            tile.values_at_mut(values_at)
                .map_level_predicates(&mut |depth, pred| pred.qualified_by(&rows, depth));
        }
        tile
    }

    fn release_impl(&self, _obsolete_guard: TileGuard) {
        let obsolete_guard = crate::interpreter::tiling::through_shared_levels(
            self.obsolete_guard().clone(),
            self.input.tiling().levels(),
            self.input.tiling(),
        );
        let Some(correlation) = self.result_correlation.clone() else {
            if obsolete_guard.is_universal() {
                self.source
                    .write()
                    .unwrap_or_else(PoisonError::into_inner)
                    .release(&self.name(), Predicate::True);
            }
            self.input.release(obsolete_guard);
            return;
        };
        let freed = self.freed(&obsolete_guard, &correlation);
        if !freed.is_false() {
            self.source
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .release(&self.name(), freed);
        }
        self.input.release(obsolete_guard);
    }
}

#[cfg(test)]
mod nested_projection_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{
        ProjectionSpyOp, assert_conforms_beneath, two_levels_of_ints,
    };
    use crate::interpreter::{BaseType, Extent, FunctionDef, Predicate, UnaryOpKind, Value};

    fn int() -> Extent {
        Extent::Base(BaseType::Int)
    }

    fn spy() -> Arc<dyn TileOperator> {
        let (tile, tiling) = two_levels_of_ints();
        Arc::new(ProjectionSpyOp::new(tile, tiling).0)
    }

    /// A map beneath two levels of keys pulls its input at a projection of paths, and its answer
    /// is the whole answer cut to it.
    #[test]
    fn a_map_beneath_two_levels_answers_a_projection_of_paths() {
        assert_conforms_beneath(|| {
            let negate = Constant::new(
                Value::ComputableFunction(FunctionDef::UnaryOp(UnaryOpKind::Neg)),
                Extent::Function {
                    domain: Box::new(int()),
                    codomain: Box::new(int()),
                },
            );
            Arc::new(MapResult::new_at(
                spy(),
                Arc::new(negate),
                CurryLevel::new(2),
            ))
        });
    }

    #[test]
    fn a_constant_beneath_two_levels_answers_a_projection_of_paths() {
        assert_conforms_beneath(|| {
            Arc::new(MapResultToConst::new_at(
                spy(),
                Arc::new(Constant::new(Value::Int(7), int())),
                MapResultToConstMode::Replace,
                CurryLevel::new(2),
            ))
        });
    }

    #[test]
    fn an_outermost_constant_answers_only_the_requested_keys() {
        use crate::interpreter::tile_operators::test_helpers::ints_by_position;
        let tiling = Tiling::data_function(Extent::uint_range(2), Tiling::cells(int()));
        let map = Arc::new(MapResultToConst::new_at(
            Arc::new(Constant::new(Value::Int(1), int())),
            Arc::new(Constant::collection(
                ints_by_position(&[7, 8], true),
                tiling.clone(),
            )),
            MapResultToConstMode::Replace,
            CurryLevel::OUTERMOST,
        ));
        let mut producer = map.clone().subscribe(
            tiling.universal_guard(),
            Box::new(|| {}),
            &mut Default::default(),
        );
        let projection = Projection::admitting(Predicate::point(Value::UInt(1)));
        let actual = producer.read_in_pipeline(projection.guard(&tiling));
        let mut expected = ints_by_position(&[7, 8], true);
        expected.restrict_to(&projection, &tiling);
        assert_eq!(actual, expected);
    }

    /// A collection constant that replaces each row's collection holds the keys beneath the row,
    /// so a pull of some of them pulls the rows holding them and answers the cut of those rows.
    #[test]
    fn a_constant_answers_a_projection_of_the_keys_it_replaces_from_their_rows() {
        use crate::interpreter::tile_operators::test_helpers::ints_by_position;
        let constant_tiling = Tiling::data_function(Extent::uint_range(2), Tiling::cells(int()));
        let map = Arc::new(MapResultToConst::new_at(
            spy(),
            Arc::new(Constant::collection(
                ints_by_position(&[7, 8], true),
                constant_tiling,
            )),
            MapResultToConstMode::Replace,
            CurryLevel::new(1),
        ));
        let tiling = map.tiling();
        let mut producer = map.clone().subscribe(
            tiling.universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        let projection = Projection::of_path(&[Value::UInt(0), Value::UInt(1)]);
        let actual = producer.read_in_pipeline(projection.guard(tiling));
        let mut expected = producer.read_in_pipeline(tiling.universal_guard());
        expected.restrict_to(&projection, tiling);
        assert_eq!(actual, expected);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::interpreter::tile_operators::test_helpers::{
        ProjectionSpy, ReleaseSpy, TestTileProducer,
    };
    use bit_set::BitSet;

    use crate::interpreter::{BaseType, ColumnValue, Extent, Value};

    fn read_test_map(
        input: Tile,
        input_tiling: Tiling,
        function: Tile,
        fn_tiling: Tiling,
        output: &Tiling,
        level: usize,
    ) -> Tile {
        let mut map = MapResultProducer {
            dropped_rows: Default::default(),
            base: ProducerBase::unowned(MapResultProducer::alloc_id(), output),
            input: Box::new(TestTileProducer::new(input, input_tiling)),
            function: Box::new(ProjectionSpy::new(function, fn_tiling).0),
            values_are_keys: false,
            level: CurryLevel::new(level),
        };
        map.read_in_pipeline(output.universal_guard())
    }

    #[test]
    fn insert_uses_operands_from_one_logical_row_and_keeps_its_key() {
        use crate::interpreter::{FuncBinding, FunctionDef, tuple_field};
        let int = Extent::Base(BaseType::Int);
        let uint = Extent::Base(BaseType::UInt);
        let map = Extent::Function {
            domain: Box::new(int.clone()),
            codomain: Box::new(int.clone()),
        };
        let operands = Extent::Record(
            [
                (tuple_field(0), map.clone()),
                (tuple_field(1), int.clone()),
                (tuple_field(2), int),
            ]
            .into(),
        );
        for middle in [false, true] {
            let record = Tile::record(
                [
                    (
                        tuple_field(0),
                        Tile::Scalar(ColumnValue::Variants(vec![Value::Function(vec![]); 3])),
                    ),
                    (tuple_field(1), Tile::from_ints(vec![7, 17, 27])),
                    (tuple_field(2), Tile::from_ints(vec![44, 55, 66])),
                ]
                .into(),
            );
            let mut rows = Tile::data_function(
                Tile::from_uints(vec![8, 9, 10]),
                Box::new(record),
                Predicate::True,
                BitSet::new(),
            );
            // Key 8 keeps only its insert key. Key 10 keeps its map and value.
            let mut release = |key, operand| {
                let named =
                    Predicate::qualified(Predicate::point(Value::UInt(key)), Predicate::True);
                rows.remove_guarded(TileGuard::Function(FunctionGuard::Codomain(Box::new(
                    TileGuard::Record([(tuple_field(operand), TileGuard::Scalar(named))].into()),
                ))));
            };
            release(8, 0);
            release(8, 2);
            release(10, 1);
            if !middle {
                release(9, 1);
            }
            let output = read_test_map(
                rows,
                Tiling::data_function(uint.clone(), Tiling::cells(operands.clone())),
                Tile::single(Value::ComputableFunction(FunctionDef::Insert)),
                Tiling::cells(Extent::Function {
                    domain: Box::new(operands.clone()),
                    codomain: Box::new(map.clone()),
                }),
                &Tiling::data_function(uint.clone(), Tiling::cells(map.clone())),
                1,
            );
            let Tile::DataFunction {
                domain,
                codomain,
                domain_predicate,
                ..
            } = output
            else {
                panic!("expected keyed insert results")
            };
            let pairs: Vec<_> = (0..domain.rows())
                .map(|i| (domain.index_at(i), codomain.index_at(i)))
                .collect();
            let expected = middle.then(|| {
                (
                    Value::UInt(9),
                    Value::Function(vec![FuncBinding {
                        input: Value::Int(17),
                        output: Value::Int(55),
                    }]),
                )
            });
            assert_eq!(pairs, expected.into_iter().collect::<Vec<_>>());
            assert_eq!(domain_predicate, Predicate::True);
        }
    }

    #[test]
    fn addition_pairs_only_common_logical_rows_and_keeps_their_keys() {
        use crate::interpreter::{ArithmeticKind, BinOpKind, FunctionDef, tuple_field};
        let int = Extent::Base(BaseType::Int);
        let uint = Extent::Base(BaseType::UInt);
        let operands =
            Extent::Record([(tuple_field(0), int.clone()), (tuple_field(1), int.clone())].into());
        let f = FunctionDef::BinOp(BinOpKind::Arithmetic(ArithmeticKind::Add));
        let ft = Tiling::cells(Extent::Function {
            domain: Box::new(operands.clone()),
            codomain: Box::new(int.clone()),
        });
        for common in [false, true] {
            let input = Tile::Record {
                fields: [
                    (
                        tuple_field(0),
                        Tile::from_ints(if common { vec![20, 30] } else { vec![20] }),
                    ),
                    (
                        tuple_field(1),
                        Tile::from_ints(if common { vec![3, 4] } else { vec![3] }),
                    ),
                ]
                .into(),
                absent: [
                    (tuple_field(0), [0].into_iter().collect()),
                    (tuple_field(1), [1].into_iter().collect()),
                ]
                .into(),
            };
            let wanted = Tile::from_ints(if common { vec![34] } else { vec![] });
            assert_eq!(f.apply(input.clone()), wanted);
            let keys = if common { vec![8, 9, 10] } else { vec![8, 9] };
            let rows = Tile::data_function(
                Tile::from_uints(keys),
                Box::new(input),
                Predicate::point(Value::UInt(8)),
                BitSet::new(),
            );
            let out = read_test_map(
                rows,
                Tiling::data_function(uint.clone(), Tiling::cells(operands.clone())),
                Tile::single(Value::ComputableFunction(f.clone())),
                ft.clone(),
                &Tiling::data_function(uint.clone(), Tiling::cells(int.clone())),
                1,
            );
            let Tile::DataFunction {
                domain,
                codomain,
                domain_predicate,
                ..
            } = out
            else {
                panic!("expected keyed sums")
            };
            assert_eq!(
                *domain,
                Tile::from_uints(if common { vec![10] } else { vec![] })
            );
            assert_eq!(*codomain, wanted);
            // Both rows lack an operand. Only key 8 has been decided.
            assert!(domain_predicate.contains(&Value::UInt(8)));
            assert!(!domain_predicate.contains(&Value::UInt(9)));
        }
    }

    #[test]
    fn lookup_of_a_tagged_record_keeps_the_complete_keys_outer_position() {
        use crate::ccl::{FieldKey, TagMap};
        use crate::interpreter::UnionArm;
        let int = Extent::Base(BaseType::Int);
        let uint = Extent::Base(BaseType::UInt);
        let tag = FieldKey::Name("Sale".into());
        let record =
            Extent::Record([("sku".into(), int.clone()), ("qty".into(), int.clone())].into());
        let key_extent = Extent::Union(TagMap::from_arms(vec![(tag.clone(), record)]));
        let tagged = |rows, tile| {
            Tile::Union(TagMap::from_arms(vec![(
                tag.clone(),
                UnionArm::new(rows, tile),
            )]))
        };
        let keys = tagged(
            vec![0, 1],
            Tile::Record {
                fields: [
                    ("sku".into(), Tile::from_ints(vec![15, 16])),
                    ("qty".into(), Tile::from_ints(vec![3])),
                ]
                .into(),
                absent: [("qty".into(), [0].into_iter().collect())].into(),
            },
        );
        let held = tagged(
            vec![0],
            Tile::record(
                [
                    ("sku".into(), Tile::from_ints(vec![16])),
                    ("qty".into(), Tile::from_ints(vec![3])),
                ]
                .into(),
            ),
        );
        let answer = read_test_map(
            Tile::data_function(
                Tile::from_uints(vec![8, 9]),
                Box::new(keys),
                Predicate::True,
                BitSet::new(),
            ),
            Tiling::data_function(uint.clone(), Tiling::cells(key_extent.clone())),
            Tile::data_function(
                held,
                Box::new(Tile::from_ints(vec![42])),
                Predicate::True,
                BitSet::new(),
            ),
            Tiling::data_function(key_extent, Tiling::cells(int.clone())),
            &Tiling::data_function(uint, Tiling::cells(int)),
            1,
        );
        let Tile::DataFunction {
            domain,
            codomain,
            domain_predicate,
            ..
        } = answer
        else {
            panic!("expected a keyed lookup")
        };
        assert_eq!(
            (*domain, *codomain),
            (Tile::from_uints(vec![9]), Tile::from_ints(vec![42]))
        );
        assert!(domain_predicate.contains(&Value::UInt(8)));
    }

    #[test]
    fn a_record_key_lookup_distinguishes_one_key_from_a_one_row_collection() {
        let int = Extent::Base(BaseType::Int);
        let uint = Extent::Base(BaseType::UInt);
        let key_extent = Extent::Record([("k".into(), int.clone())].into());
        let key = || Tile::record([("k".into(), Tile::from_ints(vec![7]))].into());
        let group = Tiling::data_function(uint.clone(), Tiling::cells(int));
        let fn_tiling = Tiling::data_function(key_extent.clone(), group.clone());
        // An unsettled key's group is open: a group stated complete makes its held key whole,
        // which settles it (`Tile::complete_keys`).
        let make_fn = |settled: bool| {
            Tile::data_function(
                key(),
                Box::new(Tile::data_function(
                    Tile::from_uints(vec![0]),
                    Box::new(Tile::from_ints(vec![42])),
                    match settled {
                        true => Predicate::True,
                        false => Predicate::False,
                    },
                    BitSet::new(),
                )),
                if settled {
                    Predicate::True
                } else {
                    Predicate::False
                },
                BitSet::new(),
            )
        };
        for settled in [false, true] {
            let out = read_test_map(
                key(),
                Tiling::cells(key_extent.clone()),
                make_fn(settled),
                fn_tiling.clone(),
                &group,
                0,
            );
            let Tile::DataFunction {
                domain,
                codomain,
                domain_predicate,
                ..
            } = out
            else {
                panic!("expected a group")
            };
            // An unsettled key's group goes out as far as it has arrived, stated open.
            assert_eq!(*domain, Tile::from_uints(vec![0]));
            assert_eq!(*codomain, Tile::from_ints(vec![42]));
            assert_eq!(
                domain_predicate,
                if settled {
                    Predicate::True
                } else {
                    Predicate::False
                }
            );
        }
        // A flat lookup takes a different application path. A held scalar is final, so the
        // held key answers the scalar lookup whether or not the function states it.
        let integer = Tiling::cells(Extent::Base(BaseType::Int));
        for settled in [false, true] {
            let function = Tile::data_function(
                key(),
                Box::new(Tile::from_ints(vec![42])),
                if settled {
                    Predicate::True
                } else {
                    Predicate::False
                },
                BitSet::new(),
            );
            let answer = read_test_map(
                key(),
                Tiling::cells(key_extent.clone()),
                function,
                Tiling::data_function(key_extent.clone(), integer.clone()),
                &integer,
                0,
            );
            assert_eq!(answer, Tile::from_ints(vec![42]));
        }
        let input = Tile::data_function(
            Tile::from_uints(vec![99]),
            Box::new(key()),
            Predicate::True,
            BitSet::new(),
        );
        let out = read_test_map(
            input,
            Tiling::data_function(uint.clone(), Tiling::cells(key_extent)),
            make_fn(true),
            fn_tiling,
            &Tiling::data_function(uint, group),
            1,
        );
        let Tile::DataFunction {
            domain, codomain, ..
        } = out
        else {
            panic!("expected keyed groups")
        };
        assert_eq!(*domain, Tile::from_uints(vec![99]));
        let Tile::DataFunction {
            domain, codomain, ..
        } = *codomain
        else {
            panic!("expected inner group")
        };
        assert_eq!(*domain, Tile::from_uints(vec![0]));
        assert_eq!(*codomain, Tile::from_ints(vec![42]));
    }

    /// A lookup that reads its operand at each row's own key at level 1, as a group-by reads its
    /// input's values at the positions its groups hold: operand keys 2 and 3 name those positions
    /// under every group, and a whole or empty region stays what it is.
    #[test]
    fn a_lookup_at_its_rows_own_keys_names_those_keys_under_every_path() {
        let keys = Predicate::point(Value::UInt(2)).union(&Predicate::point(Value::UInt(3)));
        let region = Projection::Keys {
            level: CurryLevel::OUTERMOST,
            keys: keys.clone(),
        };
        assert_eq!(
            keys_looked_up(&region, CurryLevel::new(1)),
            Projection::keys_at(CurryLevel::new(1), keys)
        );
        assert_eq!(
            keys_looked_up(&Projection::Everything, CurryLevel::new(1)),
            Projection::Everything
        );
        assert_eq!(
            keys_looked_up(&Projection::Nothing, CurryLevel::new(1)),
            Projection::Nothing
        );
    }

    /// Build a `MapResultProducer` whose `function` operand records its releases.
    fn map_result_with_function_spy() -> (MapResultProducer, Arc<RwLock<Vec<TileGuard>>>, Tiling) {
        let in_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let fn_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::data_function(
                Extent::Base(BaseType::UInt),
                Tiling::cells(Extent::Base(BaseType::UInt)),
            ),
        );
        let (fn_spy, released) = ReleaseSpy::new(
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(vec![0])),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::Scalar(ColumnValue::UInts(vec![1])),
                    Box::new(Tile::Scalar(ColumnValue::UInts(vec![1]))),
                    Predicate::False,
                    BitSet::new(),
                )),
                Predicate::True,
                BitSet::new(),
            ),
            fn_tiling,
        );
        let input = TestTileProducer::new(
            Tile::data_function(
                Tile::from_uints(vec![0]),
                Box::new(Tile::Scalar(ColumnValue::Ints(vec![1]))),
                Predicate::True,
                BitSet::new(),
            ),
            in_tiling.clone(),
        );
        let producer = MapResultProducer {
            dropped_rows: Default::default(),
            base: ProducerBase::unowned(MapResultProducer::alloc_id(), &in_tiling),
            input: Box::new(input),
            function: Box::new(fn_spy),
            values_are_keys: false,
            level: CurryLevel::new(1),
        };
        (producer, released, in_tiling)
    }

    /// The function operand is re-read on **every** pull, so it can only be
    /// released once there will be no next pull — which is what a universal release
    /// from the consumer says. Never releasing it strands whatever produces it, and
    /// a function operand is not always a small `Constant`.
    #[test]
    fn map_result_releases_its_function_when_the_consumer_is_done() {
        let (producer, released, tiling) = map_result_with_function_spy();
        producer.release(tiling.universal_guard());
        assert!(
            released
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .iter()
                .any(|g| g.is_universal()),
            "a universal release means no further pull, so the function is free: {:?}",
            released.read().unwrap_or_else(PoisonError::into_inner)
        );
    }

    /// A narrower release must *not* reach the function: the next pull still needs
    /// it, and an emptied function would leave that pull mapping over nothing.
    #[test]
    fn map_result_keeps_its_function_for_a_narrower_release() {
        let (producer, released, _) = map_result_with_function_spy();
        producer.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::at_or_below(Value::UInt(0)),
        )));
        assert!(
            released
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty(),
            "the function is still being read: {:?}",
            released.read().unwrap_or_else(PoisonError::into_inner)
        );
    }

    #[test]
    fn map_result_producer_two_levels() {
        // Test MapResultProducer directly with unsorted domain input
        // This tests the actual MapResultProducer.get_impl implementation

        // Create a DataFunction tile
        let two_level_fn_tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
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

        let function_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::data_function(
                Extent::Base(BaseType::UInt),
                Tiling::cells(Extent::Base(BaseType::UInt)),
            ),
        );

        // Create a DataFunction tile with unsorted domain
        let one_level_fn_tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![2, 0, 1])),
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![1, 0, 1]))),
            Predicate::True,
            BitSet::new(),
        );

        let input_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::cells(Extent::Base(BaseType::UInt)),
        );

        // Create test producers
        let function_producer = ProjectionSpy::new(two_level_fn_tile, function_tiling).0;
        let input_producer = TestTileProducer::new(one_level_fn_tile, input_tiling);

        // Create MapResultProducer and test it
        let output_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::data_function(
                Extent::Base(BaseType::UInt),
                Tiling::cells(Extent::Base(BaseType::UInt)),
            ),
        );

        let mut map_result = MapResultProducer {
            dropped_rows: Default::default(),
            base: ProducerBase::unowned(MapResultProducer::alloc_id(), &output_tiling),
            input: Box::new(input_producer),
            function: Box::new(function_producer),
            values_are_keys: false,
            level: CurryLevel::new(1),
        };

        // Get the result from MapResultProducer
        let result = map_result.read_in_pipeline(map_result.tiling().universal_guard());

        // Verify the result
        match result {
            Tile::DataFunction {
                domain: ref domain1,
                codomain: ref groups,
                ..
            } => {
                let Tile::DataFunction {
                    row_starts: offsets,
                    domain: domain2,
                    codomain,
                    ..
                } = groups.as_ref()
                else {
                    panic!("expected two levels")
                };
                let codomain = scalar_tile_to_column_value((**codomain).clone());
                // After sorting unsorted input {2, 0, 1} with codomain {1, 0, 1},
                // we get sorted {0, 1, 2} with codomain {0, 1, 1}
                assert_eq!(domain1.len(), 3, "domain1 should have 3 elements");
                assert_eq!(offsets.len(), 3, "offsets should have 3 elements");
                assert_eq!(domain2.len(), 4, "domain2 should have 4 elements");
                assert_eq!(codomain.len(), 4, "codomain should have 4 elements");

                // Verify domain1 is sorted: [0, 1, 2]
                if let Tile::Scalar(ColumnValue::UInts(d1)) = &**domain1 {
                    assert_eq!(*d1, vec![0, 1, 2], "domain1 should be sorted");
                } else {
                    panic!("domain1 should be UInts");
                }

                // Verify offsets: [0, 2, 3]
                assert_eq!(*offsets, vec![0, 2, 3], "offsets should be [0, 2, 3]");

                // Verify domain2: [10, 20, 30, 30]
                if let Tile::Scalar(ColumnValue::UInts(d2)) = &**domain2 {
                    assert_eq!(
                        *d2,
                        vec![10, 20, 30, 30],
                        "domain2 should be [10, 20, 30, 30]"
                    );
                } else {
                    panic!("domain2 should be UInts");
                }

                // Verify codomain: [100, 200, 300, 300]
                if let Tile::Scalar(ColumnValue::UInts(cod)) = codomain {
                    assert_eq!(
                        cod,
                        vec![100, 200, 300, 300],
                        "codomain should be [100, 200, 300, 300]"
                    );
                } else {
                    panic!("codomain should be UInts");
                }
            }
            _ => panic!("Expected a collection result"),
        }
    }

    /// Verifies that the output `domain_predicate` of `MapResultProducer` (Function
    /// branch) is derived correctly from the input predicate.
    ///
    /// Setup:
    ///   `input`: Function: domain=[0,1,2,3], codomain=[0,1,2,3], domain_predicate=True
    ///   `function`: Function:
    ///     domain1=[0, 1]       –- no info for 2 and 3
    ///     domain_predicate = Intervals covering only 0
    ///
    /// Expected output domain_predicate:
    ///   Only 0 is true for `function`'s domain_predicate, so only the preimage of 0 in
    ///   `input` (i.e. {0}), should be true in the output domain_predicate.
    #[test]
    fn map_result_producer_two_levels_domain_predicate() {
        let f_pred = Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![0])));
        let two_level_fn_tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::Scalar(ColumnValue::UInts(vec![10, 20])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![100, 200]))),
                Predicate::False,
                BitSet::new(),
            )),
            f_pred,
            BitSet::new(),
        );
        let function_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::data_function(
                Extent::Base(BaseType::UInt),
                Tiling::cells(Extent::Base(BaseType::UInt)),
            ),
        );

        let one_level_fn_tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2, 3])),
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2, 3]))),
            Predicate::True,
            BitSet::new(),
        );
        let input_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::cells(Extent::Base(BaseType::UInt)),
        );

        let output_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::data_function(
                Extent::Base(BaseType::UInt),
                Tiling::cells(Extent::Base(BaseType::UInt)),
            ),
        );
        let mut map_result = MapResultProducer {
            dropped_rows: Default::default(),
            base: ProducerBase::unowned(MapResultProducer::alloc_id(), &output_tiling),
            input: Box::new(TestTileProducer::new(one_level_fn_tile, input_tiling)),
            function: Box::new(TestTileProducer::new(two_level_fn_tile, function_tiling)),
            values_are_keys: false,
            level: CurryLevel::new(1),
        };

        let result = map_result.read_in_pipeline(map_result.tiling().universal_guard());

        let Tile::DataFunction {
            domain,
            domain_predicate: out_pred,
            ..
        } = result
        else {
            panic!("Expected a collection");
        };

        // Only x=0 and x=1 have entries in the output (y=2,3 absent from the function).
        let Tile::Scalar(ColumnValue::UInts(d1_vals)) = &*domain else {
            panic!("domain1 should be UInts");
        };
        assert_eq!(*d1_vals, vec![0, 1], "only x=0,1 should appear in domain1");

        assert!(
            out_pred.contains(&Value::UInt(0))
                && !out_pred.contains(&Value::UInt(1))
                && !out_pred.contains(&Value::UInt(2))
                && !out_pred.contains(&Value::UInt(3)),
            "Incorrect pred {out_pred:?}"
        );
    }

    /// When the function states every key complete, the output states what the input states.
    #[test]
    fn map_result_producer_two_levels_domain_predicate_both_true() {
        let two_level_fn_tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::Scalar(ColumnValue::UInts(vec![10, 20])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![100, 200]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let function_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::data_function(
                Extent::Base(BaseType::UInt),
                Tiling::cells(Extent::Base(BaseType::UInt)),
            ),
        );
        let one_level_fn_tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![0, 1]))),
            Predicate::True,
            BitSet::new(),
        );
        let input_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::cells(Extent::Base(BaseType::UInt)),
        );
        let output_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::data_function(
                Extent::Base(BaseType::UInt),
                Tiling::cells(Extent::Base(BaseType::UInt)),
            ),
        );
        let mut map_result = MapResultProducer {
            dropped_rows: Default::default(),
            base: ProducerBase::unowned(MapResultProducer::alloc_id(), &output_tiling),
            input: Box::new(TestTileProducer::new(one_level_fn_tile, input_tiling)),
            function: Box::new(ProjectionSpy::new(two_level_fn_tile, function_tiling).0),
            values_are_keys: false,
            level: CurryLevel::new(1),
        };
        let result = map_result.read_in_pipeline(map_result.tiling().universal_guard());
        let Tile::DataFunction {
            domain_predicate: out_pred,
            ..
        } = result
        else {
            panic!("Expected a collection");
        };
        assert_eq!(
            out_pred,
            Predicate::True,
            "both predicates True → output should be True (terminal)"
        );
    }

    /// A function whose values are a record holding a collection, applied over a streaming
    /// input: the gathered collection is restated beneath each input row it lands under,
    /// so it states nothing beneath a row the input has not called complete, and the pull that
    /// brings that row keeps the completeness contract.
    #[test]
    fn a_record_valued_function_states_nothing_beneath_an_incomplete_row() {
        use crate::interpreter::tile_operators::test_helpers::ScriptedProducer;
        let uint = || Extent::Base(BaseType::UInt);
        let value_tiling = Tiling::Record(HashMap::from([
            ("n".into(), Tiling::cells(Extent::Base(BaseType::Int))),
            (
                "xs".into(),
                Tiling::data_function(uint(), Tiling::cells(uint())),
            ),
        ]));
        let fn_tiling = Tiling::data_function(uint(), value_tiling.clone());
        let in_tiling = Tiling::data_function(uint(), Tiling::cells(uint()));
        let out_tiling = Tiling::data_function(uint(), value_tiling);
        // f = {5 ↦ (n: 1, xs: [7 ↦ 70])}, complete at every level.
        let f = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![5])),
            Box::new(Tile::record(HashMap::from([
                ("n".into(), Tile::Scalar(ColumnValue::Ints(vec![1]))),
                (
                    "xs".into(),
                    Tile::grouped(
                        vec![0],
                        Tile::Scalar(ColumnValue::UInts(vec![7])),
                        Box::new(Tile::Scalar(ColumnValue::UInts(vec![70]))),
                        Predicate::True,
                        BitSet::new(),
                    ),
                ),
            ]))),
            Predicate::True,
            BitSet::new(),
        );
        // Every input row holds argument 5, and the rows through `upto` are complete.
        let input_at = |keys: Vec<u64>, upto: u64| {
            let n = keys.len();
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(keys)),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![5; n]))),
                Predicate::at_or_below(Value::UInt(upto)),
                BitSet::new(),
            )
        };
        let (input, next) = ScriptedProducer::new(input_at(vec![0], 0), in_tiling);
        let mut producer = MapResultProducer {
            dropped_rows: Default::default(),
            base: ProducerBase::unowned(MapResultProducer::alloc_id(), &out_tiling),
            input: Box::new(input),
            function: Box::new(ProjectionSpy::new(f, fn_tiling).0),
            values_are_keys: false,
            level: CurryLevel::new(1),
        };
        let out = producer.read_in_pipeline(producer.tiling().universal_guard());
        let Tile::DataFunction { codomain, .. } = &out else {
            panic!("expected a collection, got {out:?}")
        };
        let Tile::Record { fields, .. } = &**codomain else {
            panic!("expected a record codomain, got {codomain:?}")
        };
        let Tile::DataFunction {
            domain_predicate: xs_stated,
            ..
        } = &fields["xs"]
        else {
            panic!("xs is a collection")
        };
        assert!(
            xs_stated.contains_path(&[Value::UInt(0), Value::UInt(7)]),
            "row 0 is complete and f calls 5 complete, so [0, 7] is complete: {xs_stated:?}"
        );
        assert!(
            !xs_stated.contains_path(&[Value::UInt(1), Value::UInt(7)]),
            "row 1 has not arrived, so nothing beneath it is complete: {xs_stated:?}"
        );
        // The debug completeness check in `get` compares this pull with the last.
        *next.write().unwrap_or_else(PoisonError::into_inner) = input_at(vec![0, 1], 1);
        let _ = producer.read_in_pipeline(producer.tiling().universal_guard());
    }

    /// `input ▷ f` read once, for an input of one complete row 0 holding the argument 5.
    fn applied_at_five(f: Tile, value_tiling: Tiling) -> Tile {
        let mut producer = producer_at_five(f, value_tiling);
        producer.read_in_pipeline(producer.tiling().universal_guard())
    }

    /// `input ▷ f` for an input of one complete row 0 holding the argument 5.
    fn producer_at_five(f: Tile, value_tiling: Tiling) -> MapResultProducer {
        let uint = || Extent::Base(BaseType::UInt);
        let fn_tiling = Tiling::data_function(uint(), value_tiling.clone());
        let in_tiling = Tiling::data_function(uint(), Tiling::cells(uint()));
        let out_tiling = Tiling::data_function(uint(), value_tiling);
        let input = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![5]))),
            Predicate::point(Value::UInt(0)),
            BitSet::new(),
        );
        MapResultProducer {
            dropped_rows: Default::default(),
            base: ProducerBase::unowned(MapResultProducer::alloc_id(), &out_tiling),
            input: Box::new(TestTileProducer::new(input, in_tiling)),
            function: Box::new(TestTileProducer::new(f, fn_tiling)),
            values_are_keys: false,
            level: CurryLevel::new(1),
        }
    }

    /// f = {5 ↦ (n: 1, xs: [7 ↦ 70])}, with `xs` stating `xs_stated` beneath 5 and nothing stated
    /// at f's own level, and its value tiling.
    fn record_at_five(xs_stated: Predicate) -> (Tile, Tiling) {
        let uint = || Extent::Base(BaseType::UInt);
        let value_tiling = Tiling::Record(HashMap::from([
            ("n".into(), Tiling::cells(Extent::Base(BaseType::Int))),
            (
                "xs".into(),
                Tiling::data_function(uint(), Tiling::cells(uint())),
            ),
        ]));
        let f = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![5])),
            Box::new(Tile::record(HashMap::from([
                ("n".into(), Tile::Scalar(ColumnValue::Ints(vec![1]))),
                (
                    "xs".into(),
                    Tile::grouped(
                        vec![0],
                        Tile::Scalar(ColumnValue::UInts(vec![7])),
                        Box::new(Tile::Scalar(ColumnValue::UInts(vec![70]))),
                        Predicate::qualified(Predicate::point(Value::UInt(5)), xs_stated),
                        BitSet::new(),
                    ),
                ),
            ]))),
            Predicate::False,
            BitSet::new(),
        );
        (f, value_tiling)
    }

    /// The number of live `xs` items in an output of [`record_at_five`]'s values: a release
    /// marks an item deleted.
    fn xs_items(out: &Tile) -> usize {
        let Tile::DataFunction { codomain, .. } = out else {
            panic!("expected a collection, got {out:?}")
        };
        match &**codomain {
            Tile::Record { fields, .. } => match fields.get("xs") {
                Some(Tile::DataFunction {
                    domain, deleted, ..
                }) => domain.len() - deleted.len(),
                other => panic!("`xs` is a collection: {other:?}"),
            },
            other => panic!("the values are records: {other:?}"),
        }
    }

    /// A held row whose collection is still open goes out as far as it has arrived, beneath an
    /// open key.
    #[test]
    fn a_held_record_row_streams_beneath_an_open_key() {
        let (f, value_tiling) = record_at_five(Predicate::False);
        let out = applied_at_five(f, value_tiling);
        let Tile::DataFunction { domain, .. } = &out else {
            panic!("expected a collection, got {out:?}")
        };
        assert_eq!(domain.len(), 1, "row 0 goes out: {out:?}");
        assert!(
            !out.level_statement().contains(&Value::UInt(0)),
            "row 0's items are open: {out:?}"
        );
        assert_eq!(xs_items(&out), 1, "the item held goes out: {out:?}");
    }

    /// What the consumer releases of a streamed row does not go out again, though the function
    /// still holds it and the row stays open.
    #[test]
    fn a_released_part_of_a_streamed_row_does_not_go_out_again() {
        let (f, value_tiling) = record_at_five(Predicate::False);
        let mut producer = producer_at_five(f, value_tiling);
        let all = producer.tiling().universal_guard();
        let first = producer.read_in_pipeline(all.clone());
        assert_eq!(xs_items(&first), 1, "{first:?}");
        producer.release(first.to_guard());
        let second = producer.read_in_pipeline(all);
        assert_eq!(
            xs_items(&second),
            0,
            "the released item stays released: {second:?}"
        );
        let Tile::DataFunction {
            domain, codomain, ..
        } = &second
        else {
            panic!("expected a collection, got {second:?}")
        };
        assert_eq!(domain.len(), 1, "row 0 stays: {second:?}");
        assert!(
            !second.level_statement().contains(&Value::UInt(0)),
            "row 0 stays open: {second:?}"
        );
        let Tile::Record { absent, .. } = &**codomain else {
            panic!("the values are records: {second:?}")
        };
        assert!(
            absent.get("n").is_some_and(|rows| rows.contains(0)),
            "the released field cell is absent: {second:?}"
        );
    }

    /// A streamed row that settles later goes out with what arrived since the consumer's
    /// release, and is then stated complete.
    #[test]
    fn a_streamed_row_settles_with_only_the_items_not_yet_released() {
        use crate::interpreter::tile_operators::test_helpers::ScriptedProducer;
        let (open, value_tiling) = record_at_five(Predicate::False);
        let mut producer =
            producer_at_five(Tile::Scalar(ColumnValue::Units(0)), value_tiling.clone());
        let fn_tiling = Tiling::data_function(Extent::Base(BaseType::UInt), value_tiling);
        let (function, next) = ScriptedProducer::new(open, fn_tiling);
        producer.function = Box::new(function);
        let all = producer.tiling().universal_guard();
        let first = producer.read_in_pipeline(all.clone());
        producer.release(first.to_guard());
        // f = {5 ↦ (n: 1, xs: [7 ↦ 70, 8 ↦ 80])}, its items complete beneath 5.
        let settled = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![5])),
            Box::new(Tile::record(HashMap::from([
                ("n".into(), Tile::Scalar(ColumnValue::Ints(vec![1]))),
                (
                    "xs".into(),
                    Tile::grouped(
                        vec![0],
                        Tile::Scalar(ColumnValue::UInts(vec![7, 8])),
                        Box::new(Tile::Scalar(ColumnValue::UInts(vec![70, 80]))),
                        Predicate::qualified(Predicate::point(Value::UInt(5)), Predicate::True),
                        BitSet::new(),
                    ),
                ),
            ]))),
            Predicate::False,
            BitSet::new(),
        );
        *next.write().unwrap_or_else(PoisonError::into_inner) = settled;
        let second = producer.read_in_pipeline(all);
        assert_eq!(xs_items(&second), 1, "only item 8 is new: {second:?}");
        assert!(
            second.level_statement().contains(&Value::UInt(0)),
            "row 0 has settled: {second:?}"
        );
    }

    /// At one scalar key, a held row whose collection is open goes out with what the function
    /// states within the key and nothing more.
    #[test]
    fn a_held_record_row_streams_at_one_scalar_key() {
        let uint = || Extent::Base(BaseType::UInt);
        let (f, value_tiling) = record_at_five(Predicate::False);
        let out = read_test_map(
            Tile::Scalar(ColumnValue::UInts(vec![5])),
            Tiling::cells(uint()),
            f,
            Tiling::data_function(uint(), value_tiling.clone()),
            &value_tiling,
            0,
        );
        let Tile::Record { fields, .. } = &out else {
            panic!("expected the record, got {out:?}")
        };
        let Some(Tile::DataFunction {
            domain,
            domain_predicate,
            ..
        }) = fields.get("xs")
        else {
            panic!("`xs` is a collection: {out:?}")
        };
        assert_eq!(domain.len(), 1, "the item held goes out: {out:?}");
        assert!(!domain_predicate.is_true(), "the items are open: {out:?}");
    }

    #[test]
    fn a_lookup_waits_for_the_last_scalar_record_field() {
        use crate::interpreter::tile_operators::test_helpers::ScriptedProducer;

        let cell = Tiling::cells(Extent::Base(BaseType::Int));
        let record = Tiling::Record([("a".into(), cell.clone()), ("b".into(), cell)].into());
        let keys = Extent::Base(BaseType::UInt);
        let mapping = Tiling::data_function(keys.clone(), record);
        let function_at = |b: Vec<i64>| {
            Tile::data_function(
                Tile::from_uints(vec![5]),
                Box::new(Tile::record(
                    [
                        ("a".into(), Tile::Scalar(ColumnValue::Ints(vec![10]))),
                        ("b".into(), Tile::Scalar(ColumnValue::Ints(b))),
                    ]
                    .into(),
                )),
                Predicate::False,
                BitSet::new(),
            )
        };
        let partial = function_at(vec![]);
        let whole = function_at(vec![20]);
        let (function, next) = ScriptedProducer::new(partial.clone(), mapping.clone());
        let input = Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::from_uints(vec![5])),
            Predicate::point(Value::UInt(0)),
            BitSet::new(),
        );
        let mut map = MapResultProducer {
            dropped_rows: Default::default(),
            base: ProducerBase::unowned(MapResultProducer::alloc_id(), &mapping),
            input: Box::new(TestTileProducer::new(
                input,
                Tiling::data_function(keys.clone(), Tiling::cells(keys)),
            )),
            function: Box::new(function),
            values_are_keys: false,
            level: CurryLevel::new(1),
        };
        for (f, ready) in [(partial, false), (whole, true)] {
            let key = Value::UInt(5);
            assert_eq!(f.to_guard().whole_keys().contains(&key), ready);
            assert_eq!(f.complete_keys().contains(&key), ready);
            assert_eq!(f.complete_key_set().contains(&key), ready);
            *next.write().unwrap_or_else(PoisonError::into_inner) = f;
            let out = map.read_in_pipeline(mapping.universal_guard());
            assert_eq!(out.complete_keys().contains(&Value::UInt(0)), ready);
            let Tile::DataFunction {
                domain, codomain, ..
            } = out
            else {
                panic!("expected lookup rows")
            };
            if ready {
                assert_eq!(*domain, Tile::from_uints(vec![0]));
                assert_eq!(
                    *codomain,
                    Tile::record(
                        [
                            ("a".into(), Tile::Scalar(ColumnValue::Ints(vec![10]))),
                            ("b".into(), Tile::Scalar(ColumnValue::Ints(vec![20]))),
                        ]
                        .into()
                    )
                );
            } else {
                assert!(domain.is_empty());
            }
        }
    }

    /// A function's held row is answered once it is whole, whether or not the function's level
    /// states its key: here `xs` is complete beneath 5 and nothing is stated at 5, as when the
    /// row arrived in two deliveries. The argument's row is gathered and stated complete.
    #[test]
    fn a_record_row_whole_in_parts_is_answered() {
        let uint = || Extent::Base(BaseType::UInt);
        let value_tiling = Tiling::Record(HashMap::from([
            ("n".into(), Tiling::cells(Extent::Base(BaseType::Int))),
            (
                "xs".into(),
                Tiling::data_function(uint(), Tiling::cells(uint())),
            ),
        ]));
        // f = {5 ↦ (n: 1, xs: [7 ↦ 70])}
        let f = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![5])),
            Box::new(Tile::record(HashMap::from([
                ("n".into(), Tile::Scalar(ColumnValue::Ints(vec![1]))),
                (
                    "xs".into(),
                    Tile::grouped(
                        vec![0],
                        Tile::Scalar(ColumnValue::UInts(vec![7])),
                        Box::new(Tile::Scalar(ColumnValue::UInts(vec![70]))),
                        Predicate::qualified(Predicate::point(Value::UInt(5)), Predicate::True),
                        BitSet::new(),
                    ),
                ),
            ]))),
            Predicate::False,
            BitSet::new(),
        );
        let out = applied_at_five(f, value_tiling);
        let Tile::DataFunction { domain, .. } = &out else {
            panic!("expected a collection, got {out:?}")
        };
        assert_eq!(domain.len(), 1, "row 0 is gathered, not withheld: {out:?}");
        assert!(
            out.complete_keys().contains(&Value::UInt(0)),
            "row 0 and its value are complete: {out:?}"
        );
    }

    /// f = {5 ↦ [0 ↦ 42]}: the group under 5 is stated complete beneath 5, and nothing is stated
    /// at f's own level.
    fn group_complete_beneath_five() -> (Tile, Tiling) {
        let uint = || Extent::Base(BaseType::UInt);
        let f = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![5])),
            Box::new(Tile::grouped(
                vec![0],
                Tile::Scalar(ColumnValue::UInts(vec![0])),
                Box::new(Tile::Scalar(ColumnValue::Ints(vec![42]))),
                Predicate::qualified(Predicate::point(Value::UInt(5)), Predicate::True),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let group = Tiling::data_function(uint(), Tiling::cells(Extent::Base(BaseType::Int)));
        (f, Tiling::data_function(uint(), group))
    }

    /// A function whose values are collections answers a key whose group is complete beneath it,
    /// though its level states nothing: the output row is complete, and so is its group.
    #[test]
    fn a_complete_group_answers_its_key_in_a_one_level_input() {
        let uint = || Extent::Base(BaseType::UInt);
        let (f, fn_tiling) = group_complete_beneath_five();
        let group = Tiling::data_function(uint(), Tiling::cells(Extent::Base(BaseType::Int)));
        let input = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![5]))),
            Predicate::point(Value::UInt(0)),
            BitSet::new(),
        );
        let out = read_test_map(
            input,
            Tiling::data_function(uint(), Tiling::cells(uint())),
            f,
            fn_tiling,
            &Tiling::data_function(uint(), group),
            1,
        );
        assert!(
            out.level_statement().contains(&Value::UInt(0)),
            "row 0 is complete: {out:?}"
        );
        assert!(
            out.completion_at(CurryLevel::new(1))
                .contains_path(&[Value::UInt(0), Value::UInt(0)]),
            "row 0's group is complete: {out:?}"
        );
    }

    /// Beneath two levels of arguments, an argument whose group is complete is gathered, not
    /// withheld, and its group is complete beneath its complete path.
    #[test]
    fn a_complete_group_answers_its_key_beneath_two_levels() {
        let uint = || Extent::Base(BaseType::UInt);
        let (f, fn_tiling) = group_complete_beneath_five();
        let group = Tiling::data_function(uint(), Tiling::cells(Extent::Base(BaseType::Int)));
        let input = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(Tile::grouped(
                vec![0],
                Tile::Scalar(ColumnValue::UInts(vec![0])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![5]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let out = read_test_map(
            input,
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(uint()))),
            f,
            fn_tiling,
            &Tiling::data_function(uint(), Tiling::data_function(uint(), group)),
            2,
        );
        let path = [Value::UInt(0), Value::UInt(0), Value::UInt(0)];
        assert!(
            out.completion_at(CurryLevel::new(2)).contains_path(&path),
            "the gathered group is complete: {out:?}"
        );
        assert_eq!(
            *out.values_at(CurryLevel::new(3)),
            Tile::Scalar(ColumnValue::Ints(vec![42])),
            "the argument is gathered: {out:?}"
        );
    }

    /// f = {5 ↦ [7 ↦ 70]}: the group beneath 5 states 7 and 8 complete, and f states nothing at
    /// its own level, so 5 is open and absent 8 is final.
    fn open_group_at_five() -> (Tile, Tiling) {
        let uint = || Extent::Base(BaseType::UInt);
        let f = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![5])),
            Box::new(Tile::grouped(
                vec![0],
                Tile::Scalar(ColumnValue::UInts(vec![7])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![70]))),
                Predicate::qualified(
                    Predicate::point(Value::UInt(5)),
                    Predicate::point(Value::UInt(7)).union(&Predicate::point(Value::UInt(8))),
                ),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let group = Tiling::data_function(uint(), Tiling::cells(uint()));
        (f, Tiling::data_function(uint(), group))
    }

    /// Asserts that `stated` names `prefix.7` and `prefix.8` and not `prefix.9`: the function's
    /// statement within key 5, restated beneath the argument's path.
    fn states_seven_and_eight_beneath(stated: &Predicate, prefix: &[Value], out: &Tile) {
        let at = |key: u64| [prefix, &[Value::UInt(key)]].concat();
        assert!(stated.contains_path(&at(7)), "7 is complete: {out:?}");
        assert!(
            stated.contains_path(&at(8)),
            "absent 8 is complete: {out:?}"
        );
        assert!(!stated.contains_path(&at(9)), "9 can still arrive: {out:?}");
    }

    /// An open group goes out with what the function states within its key: beneath the open
    /// argument path, child 7 is complete and absent child 8 is final, at every input depth.
    #[test]
    fn an_open_group_keeps_its_child_statement_beneath_an_open_argument() {
        let uint = || Extent::Base(BaseType::UInt);
        let group = || Tiling::data_function(uint(), Tiling::cells(uint()));

        // One level of arguments: {0 ↦ 5}, row 0 complete.
        let (f, fn_tiling) = open_group_at_five();
        let input = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![5]))),
            Predicate::point(Value::UInt(0)),
            BitSet::new(),
        );
        let out = read_test_map(
            input,
            Tiling::data_function(uint(), Tiling::cells(uint())),
            f,
            fn_tiling,
            &Tiling::data_function(uint(), group()),
            1,
        );
        assert!(
            !out.level_statement().contains(&Value::UInt(0)),
            "row 0 is open: {out:?}"
        );
        states_seven_and_eight_beneath(
            &out.completion_at(CurryLevel::new(1)),
            &[Value::UInt(0)],
            &out,
        );

        // Two levels of arguments: {0 ↦ {0 ↦ 5}}, with every path complete where `stated`.
        let beneath_two_levels = |stated: bool| {
            let stated = match stated {
                true => Predicate::True,
                false => Predicate::False,
            };
            let (f, fn_tiling) = open_group_at_five();
            let input = Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(vec![0])),
                Box::new(Tile::grouped(
                    vec![0],
                    Tile::Scalar(ColumnValue::UInts(vec![0])),
                    Box::new(Tile::Scalar(ColumnValue::UInts(vec![5]))),
                    stated.clone(),
                    BitSet::new(),
                )),
                stated,
                BitSet::new(),
            );
            read_test_map(
                input,
                Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(uint()))),
                f,
                fn_tiling,
                &Tiling::data_function(uint(), Tiling::data_function(uint(), group())),
                2,
            )
        };
        // An argument path the input leaves open can still gain an argument, so nothing is
        // stated beneath it.
        let open = beneath_two_levels(false);
        assert!(
            !open.completion_at(CurryLevel::new(2)).contains_path(&[
                Value::UInt(0),
                Value::UInt(0),
                Value::UInt(7)
            ]),
            "the argument path is open in the input: {open:?}"
        );
        let out = beneath_two_levels(true);
        assert!(
            !out.completion_at(CurryLevel::new(1))
                .contains_path(&[Value::UInt(0), Value::UInt(0)]),
            "the argument path is open: {out:?}"
        );
        states_seven_and_eight_beneath(
            &out.completion_at(CurryLevel::new(2)),
            &[Value::UInt(0), Value::UInt(0)],
            &out,
        );

        // A scalar argument: the group itself.
        let (f, fn_tiling) = open_group_at_five();
        let out = read_test_map(
            Tile::Scalar(ColumnValue::UInts(vec![5])),
            Tiling::cells(uint()),
            f,
            fn_tiling,
            &group(),
            0,
        );
        states_seven_and_eight_beneath(&out.level_statement(), &[], &out);
    }

    /// A record row whose collection field is open goes out with what the function states
    /// within its key: beneath open row 0, `xs` item 7 is complete and absent item 8 is final.
    #[test]
    fn an_open_record_row_keeps_its_field_s_child_statement() {
        let (f, value_tiling) = record_at_five(
            Predicate::point(Value::UInt(7)).union(&Predicate::point(Value::UInt(8))),
        );
        let out = applied_at_five(f, value_tiling);
        assert!(
            !out.level_statement().contains(&Value::UInt(0)),
            "row 0 is open: {out:?}"
        );
        let Tile::DataFunction { codomain, .. } = &out else {
            panic!("expected a collection, got {out:?}")
        };
        let Tile::Record { fields, .. } = &**codomain else {
            panic!("the values are records: {out:?}")
        };
        let Some(Tile::DataFunction {
            domain_predicate, ..
        }) = fields.get("xs")
        else {
            panic!("`xs` is a collection: {out:?}")
        };
        states_seven_and_eight_beneath(domain_predicate, &[Value::UInt(0)], &out);
    }

    /// A held scalar is final, so the function answers its key without stating it.
    #[test]
    fn a_held_scalar_value_is_answered() {
        // f = {5 ↦ 50}
        let f = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![5])),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![50]))),
            Predicate::False,
            BitSet::new(),
        );
        let out = applied_at_five(f, Tiling::cells(Extent::Base(BaseType::Int)));
        let Tile::DataFunction {
            domain,
            codomain,
            domain_predicate,
            ..
        } = &out
        else {
            panic!("expected a collection, got {out:?}")
        };
        assert_eq!(
            **domain,
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            "{out:?}"
        );
        assert_eq!(
            **codomain,
            Tile::Scalar(ColumnValue::Ints(vec![50])),
            "{out:?}"
        );
        assert!(domain_predicate.contains(&Value::UInt(0)), "{out:?}");
    }

    /// An argument the function has not answered is withheld, and its row arrives later
    /// beneath each prefix of its path, so no level of the output calls that prefix complete.
    #[test]
    fn a_withheld_argument_is_taken_out_of_every_levels_statement() {
        use crate::interpreter::tile_operators::test_helpers::ScriptedProducer;
        let in_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::data_function(
                Extent::Base(BaseType::UInt),
                Tiling::cells(Extent::Base(BaseType::UInt)),
            ),
        );
        let fn_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let out_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::data_function(
                Extent::Base(BaseType::UInt),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        // Outer row 0 is open; its inner rows 0 and 1 (arguments 5 and 6) are complete.
        let input = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(Tile::grouped(
                vec![0],
                Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![5, 6]))),
                Predicate::qualified(
                    Predicate::point(Value::UInt(0)),
                    Predicate::at_or_below(Value::UInt(1)),
                ),
                BitSet::new(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let f_at = |keys: Vec<u64>| {
            let vals: Vec<i64> = keys.iter().map(|k| *k as i64 * 10).collect();
            let pred =
                Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(keys.clone())));
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(keys)),
                Box::new(Tile::Scalar(ColumnValue::Ints(vals))),
                pred,
                BitSet::new(),
            )
        };
        let (function, next) = ScriptedProducer::new(f_at(vec![5]), fn_tiling);
        let mut producer = MapResultProducer {
            dropped_rows: Default::default(),
            base: ProducerBase::unowned(MapResultProducer::alloc_id(), &out_tiling),
            input: Box::new(TestTileProducer::new(input, in_tiling)),
            function: Box::new(function),
            values_are_keys: false,
            level: CurryLevel::new(2),
        };
        let out = producer.read_in_pipeline(producer.tiling().universal_guard());
        let Tile::DataFunction { codomain, .. } = &out else {
            panic!("expected a collection, got {out:?}")
        };
        let Tile::DataFunction {
            domain_predicate: inner_stated,
            ..
        } = &**codomain
        else {
            panic!("expected a nested collection")
        };
        assert!(
            !inner_stated.contains_path(&[Value::UInt(0), Value::UInt(1)]),
            "[0, 1] was withheld, yet the inner level calls it complete: {out:?}"
        );
        *next.write().unwrap_or_else(PoisonError::into_inner) = f_at(vec![5, 6]);
        let _ = producer.read_in_pipeline(producer.tiling().universal_guard());
    }

    /// A function whose values are collections, applied at arguments two levels beneath the
    /// input's keys: an answered argument's group stands in its place, complete beneath a
    /// complete path; an argument the function holds but has not answered goes out as far as it
    /// has arrived, and no level calls its prefixes complete.
    #[test]
    fn a_grouping_applied_beneath_two_levels_gathers_each_argument_s_group() {
        let uint = || Extent::Base(BaseType::UInt);
        let in_tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(uint())));
        let fn_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(uint(), Tiling::cells(Extent::Base(BaseType::Int))),
        );
        let out_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(
                uint(),
                Tiling::data_function(uint(), Tiling::cells(Extent::Base(BaseType::Int))),
            ),
        );
        // Paths [0, 10] ↦ 0, [0, 11] ↦ 1, [1, 10] ↦ 0, every one complete.
        let input = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::Scalar(ColumnValue::UInts(vec![10, 11, 10])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![0, 1, 0]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        // Group 0 is answered, and group 1 is held but not answered.
        let function = two_groups(&[0]);
        let producer = MapResultProducer {
            base: ProducerBase::unowned(MapResultProducer::alloc_id(), &out_tiling),
            input: Box::new(TestTileProducer::new(input, in_tiling)),
            function: Box::new(TestTileProducer::new(function, fn_tiling)),
            values_are_keys: false,
            level: CurryLevel::new(2),
            dropped_rows: Default::default(),
        };
        let out = producer.get(producer.tiling().universal_guard());
        let paths = out.row_paths_at(3);
        let u = Value::UInt;
        assert_eq!(
            paths,
            vec![
                vec![u(0), u(10), u(100)],
                vec![u(0), u(11), u(100)],
                vec![u(1), u(10), u(100)]
            ],
            "each argument's group the function holds, beneath its path: {out:?}"
        );
        assert_eq!(
            scalar_tile_to_column_value(out.deepest_values().clone()),
            Tile::Scalar(ColumnValue::Ints(vec![7, 8, 7]))
        );
        let outer = out.completion_at(CurryLevel::new(0));
        assert!(
            outer.contains(&u(1)) && !outer.contains(&u(0)),
            "row 0 holds an unanswered argument and row 1 does not: {outer:?}"
        );
        let inner = out.completion_at(CurryLevel::new(1));
        assert!(
            inner.contains_path(&[u(0), u(10)]) && !inner.contains_path(&[u(0), u(11)]),
            "[0, 11] is unanswered: {inner:?}"
        );
        assert!(
            !out.completion_at(CurryLevel::new(2))
                .contains_path(&[u(0), u(11), u(100)]),
            "nothing beneath the open path is stated: {out:?}"
        );
        assert!(
            out.completion_at(CurryLevel::new(2))
                .contains_path(&[u(1), u(10), u(100)]),
            "a group the function calls complete is complete beneath a complete path: {out:?}"
        );
    }

    /// A grouping holding groups 0 and 1, with group 0 at `[100 ↦ 7]` and group 1 at
    /// `[100 ↦ 8]`, whose `domain_predicate` settles the keys `settled`.
    fn two_groups(settled: &[u64]) -> Tile {
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::Scalar(ColumnValue::UInts(vec![100, 100])),
                Box::new(Tile::Scalar(ColumnValue::Ints(vec![7, 8]))),
                Predicate::False,
                BitSet::new(),
            )),
            Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(settled.to_vec()))),
            BitSet::new(),
        )
    }

    /// An argument beneath two levels that the function has settled without holding is a key it
    /// states absent, for example a key a gated leg's `Restrict` rejected: its row is absent from
    /// the result.
    #[test]
    fn a_grouping_applied_beneath_two_levels_drops_a_row_at_a_settled_absent_key() {
        let uint = || Extent::Base(BaseType::UInt);
        let in_tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(uint())));
        let fn_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(uint(), Tiling::cells(Extent::Base(BaseType::Int))),
        );
        let out_tiling = Tiling::data_function(
            uint(),
            Tiling::data_function(
                uint(),
                Tiling::data_function(uint(), Tiling::cells(Extent::Base(BaseType::Int))),
            ),
        );
        // The path [0, 10] ↦ 2, a key the function settles and does not hold.
        let input = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0])),
            Box::new(Tile::grouped(
                vec![0],
                Tile::Scalar(ColumnValue::UInts(vec![10])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![2]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let producer = MapResultProducer {
            base: ProducerBase::unowned(MapResultProducer::alloc_id(), &out_tiling),
            input: Box::new(TestTileProducer::new(input, in_tiling)),
            function: Box::new(
                test_helpers::ScriptedProducer::new(two_groups(&[0, 2]), fn_tiling).0,
            ),
            values_are_keys: false,
            level: CurryLevel::new(2),
            dropped_rows: Default::default(),
        };
        let out = producer.get(producer.tiling().universal_guard());
        assert!(
            out.row_paths_at(3).is_empty(),
            "the row at [0, 10] is dropped: {out:?}"
        );
    }

    /// At a level above the innermost, `MapResultToConst` replaces each value there whole:
    /// over groups `0 ↦ [1]` and `1 ↦ [2, 3]` at level 1, each group becomes one constant,
    /// rather than each element.
    #[test]
    fn map_result_to_const_replaces_each_value_at_its_level() {
        let uint = || Extent::Base(BaseType::UInt);
        let int = || Extent::Base(BaseType::Int);
        let in_tiling =
            Tiling::data_function(uint(), Tiling::data_function(uint(), Tiling::cells(int())));
        let groups = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2])),
                Box::new(Tile::Scalar(ColumnValue::Ints(vec![1, 2, 3]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let operator = Arc::new(MapResultToConst::new_at(
            Arc::new(Constant::collection(groups.clone(), in_tiling.clone())),
            Arc::new(Constant::new(Value::Int(7), int())),
            MapResultToConstMode::Replace,
            CurryLevel::new(1),
        ));
        assert_eq!(
            operator.tiling(),
            &Tiling::data_function(uint(), Tiling::Scalar(int()))
        );
        let mut producer = MapResultToConstProducer {
            dropped_rows: Default::default(),
            base: ProducerBase::unowned(MapResultToConstProducer::alloc_id(), operator.tiling()),
            input: Box::new(TestTileProducer::new(groups, in_tiling)),
            constant: Box::new(TestTileProducer::new(
                Tile::Scalar(ColumnValue::Ints(vec![7])),
                Tiling::cells(int()),
            )),
            mode: MapResultToConstMode::Replace,
            level: CurryLevel::new(1),
        };
        let out = producer.read_in_pipeline(producer.tiling().universal_guard());
        assert_eq!(
            out,
            // Replacing the groups leaves the outer keys following nothing they hold.
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
                Box::new(Tile::Scalar(ColumnValue::Ints(vec![7, 7]))),
                Predicate::True,
                BitSet::new(),
            )
            .with_keys_follow(
                CurryLevel::new(0),
                crate::interpreter::tiling::KeysFollow::DoesNot
            )
        );
    }

    /// An argument with no rows yields no rows, even where it holds a level the function
    /// could not take as a column: a record whose field is a collection, applied a lookup
    /// table.
    #[test]
    fn map_result_over_no_arguments_is_empty_whatever_they_hold() {
        let uint = || Extent::Base(BaseType::UInt);
        let int = || Extent::Base(BaseType::Int);
        let row = Tiling::Record(HashMap::from([
            ("a".into(), Tiling::cells(int())),
            (
                "b".into(),
                Tiling::data_function(uint(), Tiling::cells(int())),
            ),
        ]));
        let in_tiling = Tiling::data_function(uint(), row.clone());
        let function = Constant::new(
            Value::Function(Vec::new()),
            Extent::Function {
                domain: Box::new(row.extent()),
                codomain: Box::new(int()),
            },
        );
        let operator = Arc::new(MapResult::new_at(
            Arc::new(Constant::collection(
                in_tiling.empty_at_no_rows(),
                in_tiling.clone(),
            )),
            Arc::new(function),
            CurryLevel::new(1),
        ));
        let fn_tiling = operator.function.tiling().clone();
        let fn_tile = Tile::single(Value::Function(Vec::new()));
        let mut producer = MapResultProducer {
            dropped_rows: Default::default(),
            base: ProducerBase::unowned(MapResultProducer::alloc_id(), operator.tiling()),
            input: Box::new(TestTileProducer::new(
                in_tiling.empty_at_no_rows(),
                in_tiling,
            )),
            function: Box::new(TestTileProducer::new(fn_tile, fn_tiling)),
            values_are_keys: false,
            level: CurryLevel::new(1),
        };
        let out = producer.read_in_pipeline(producer.tiling().universal_guard());
        assert!(out.is_empty(), "no argument, no result: {out:?}");
    }

    /// While its constant is not terminal, `MapResultToConst` emits no rows and states what
    /// its input states except beneath the rows it holds live: it neither takes back a
    /// filtered key it called complete nor claims the live key it has not emitted.
    #[test]
    fn map_result_to_const_states_its_input_while_the_constant_is_incomplete() {
        use crate::interpreter::tile_operators::test_helpers::ScriptedProducer;
        let in_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let c_tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let out_tiling = in_tiling.clone();
        // Key 0 is filtered out (deleted); every other key is live.
        let input_at = |keys: Vec<u64>, vals: Vec<i64>, upto: u64| {
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts(keys)),
                Box::new(Tile::Scalar(ColumnValue::Ints(vals))),
                Predicate::at_or_below(Value::UInt(upto)),
                BitSet::from_iter([0usize]),
            )
        };
        let stated = |tile: &Tile| match tile {
            Tile::DataFunction {
                domain_predicate, ..
            } => domain_predicate.clone(),
            other => panic!("expected a collection, got {other:?}"),
        };
        // Pull 1: only the filtered key, so the constant is not pulled.
        let (input, next) = ScriptedProducer::new(input_at(vec![0], vec![1], 0), in_tiling);
        let mut producer = MapResultToConstProducer {
            dropped_rows: Default::default(),
            base: ProducerBase::unowned(MapResultToConstProducer::alloc_id(), &out_tiling),
            input: Box::new(input),
            constant: Box::new(TestTileProducer::new(
                Tile::Scalar(ColumnValue::Ints(vec![])),
                c_tiling,
            )),
            mode: MapResultToConstMode::Replace,
            level: CurryLevel::new(1),
        };
        let first = producer.read_in_pipeline(producer.tiling().universal_guard());
        assert_eq!(stated(&first), Predicate::at_or_below(Value::UInt(0)));
        // Pull 2: key 1 arrives live, and the constant is still not terminal.
        *next.write().unwrap_or_else(PoisonError::into_inner) =
            input_at(vec![0, 1], vec![1, 10], 1);
        let second = producer.read_in_pipeline(producer.tiling().universal_guard());
        assert!(second.is_empty(), "no row before the constant: {second:?}");
        assert_eq!(
            stated(&second),
            Predicate::at_or_below(Value::UInt(0)),
            "key 0 stays complete; key 1 waits for the constant"
        );
    }

    /// Source key 10, held beneath complete outer rows 0 and 1, released beneath them either
    /// one row at a time or by one guard naming both. Answers what the source has agreed to
    /// release after each step.
    fn release_a_source_key_beneath_two_rows(
        inner_stated: Predicate,
        one_guard: bool,
    ) -> Vec<Predicate> {
        use crate::interpreter::{DataSourceDomainExtentImpl, test_source::TestDataSource};
        let src = TestDataSource::new(
            "source_key",
            crate::ccl::Type::Base(BaseType::String),
            Extent::Base(BaseType::String),
        )
        .runtime();
        src.write()
            .unwrap_or_else(PoisonError::into_inner)
            .add_data(&[(Value::UInt(10), Value::String("x".into()))]);
        let as_domain: Arc<RwLock<dyn DataSourceDomainExtentImpl>> = src.clone();
        let key_extent = Extent::DataSourceDomain(as_domain.clone());
        let in_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::data_function(key_extent.clone(), Tiling::cells(key_extent.clone())),
        );
        let out_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::data_function(key_extent, Tiling::cells(Extent::Base(BaseType::String))),
        );
        // Both rows hold source key 10. Row 0 also carries a tombstone for key 11, whose
        // source value has already been reclaimed. Only live keys may reach the source.
        let input = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::Scalar(ColumnValue::UInts(vec![10, 11, 10])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![10, 11, 10]))),
                inner_stated,
                [1].into_iter().collect(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let mut producer = MapResultWithSourceProducer::new(
            ProducerBase::unowned(MapResultWithSourceProducer::alloc_id(), &out_tiling),
            Box::new(TestTileProducer::new(input, in_tiling)),
            as_domain,
            Vec::new(),
            Some(vec![TilePathStep::Codomain]),
        );
        let _ = producer.read_in_pipeline(producer.tiling().universal_guard());
        let beneath = |outer: u64| {
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
                FunctionGuard::Domain(Predicate::qualified(
                    Predicate::point(Value::UInt(outer)),
                    Predicate::point(Value::UInt(10)),
                )),
            ))))
        };
        let mut agreed = Vec::new();
        if one_guard {
            producer.release(TileGuard::Function(FunctionGuard::Codomain(Box::new(
                TileGuard::Function(FunctionGuard::Domain(Predicate::qualified(
                    Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![0, 1]))),
                    Predicate::point(Value::UInt(10)),
                ))),
            ))));
            agreed.push(Predicate::False);
            agreed.push(
                src.read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .get_released_predicate(),
            );
            return agreed;
        }
        producer.release(beneath(0));
        agreed.push(
            src.read()
                .unwrap_or_else(PoisonError::into_inner)
                .get_released_predicate(),
        );
        producer.release(beneath(1));
        agreed.push(
            src.read()
                .unwrap_or_else(PoisonError::into_inner)
                .get_released_predicate(),
        );
        agreed
    }

    /// What the source agreed to release after each of `releases`, of the output of a map over
    /// source key 10 held beneath complete outer rows 0 and 1.
    fn release_whole_rows_over_one_source_key(releases: Vec<TileGuard>) -> Vec<Predicate> {
        use crate::interpreter::{DataSourceDomainExtentImpl, test_source::TestDataSource};
        let src = TestDataSource::new(
            "source_key",
            crate::ccl::Type::Base(BaseType::String),
            Extent::Base(BaseType::String),
        )
        .runtime();
        src.write()
            .unwrap_or_else(PoisonError::into_inner)
            .add_data(&[(Value::UInt(10), Value::String("x".into()))]);
        let as_domain: Arc<RwLock<dyn DataSourceDomainExtentImpl>> = src.clone();
        let key_extent = Extent::DataSourceDomain(as_domain.clone());
        let in_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::data_function(key_extent.clone(), Tiling::cells(key_extent.clone())),
        );
        let out_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::data_function(key_extent, Tiling::cells(Extent::Base(BaseType::String))),
        );
        let input = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 1],
                Tile::Scalar(ColumnValue::UInts(vec![10, 10])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![10, 10]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let mut producer = MapResultWithSourceProducer::new(
            ProducerBase::unowned(MapResultWithSourceProducer::alloc_id(), &out_tiling),
            Box::new(TestTileProducer::new(input, in_tiling)),
            as_domain,
            Vec::new(),
            Some(vec![TilePathStep::Codomain]),
        );
        let _ = producer.read_in_pipeline(producer.tiling().universal_guard());
        releases
            .into_iter()
            .map(|release| {
                producer.release(release);
                src.read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .get_released_predicate()
            })
            .collect()
    }

    /// Outer row `outer` whole.
    fn whole_row(outer: u64) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(outer))))
    }

    /// Released as whole outer rows one at a time, the source key is released once both rows
    /// are.
    #[test]
    fn a_source_key_is_released_once_every_outer_row_is_released_whole() {
        let agreed = release_whole_rows_over_one_source_key(vec![whole_row(0), whole_row(1)]);
        assert!(!agreed[0].contains(&Value::UInt(10)), "{agreed:?}");
        assert!(agreed[1].contains(&Value::UInt(10)), "{agreed:?}");
    }

    /// A release of one row whole and the key beneath the other in one guard releases the
    /// source key: an `Or` frees what its arms free together.
    #[test]
    fn a_release_of_a_row_and_a_path_together_releases_the_source_key() {
        let beneath_one = TileGuard::Function(FunctionGuard::Codomain(Box::new(
            TileGuard::Function(FunctionGuard::Domain(Predicate::qualified(
                Predicate::point(Value::UInt(1)),
                Predicate::point(Value::UInt(10)),
            ))),
        )));
        let agreed = release_whole_rows_over_one_source_key(vec![TileGuard::Or(vec![
            whole_row(0),
            beneath_one,
        ])]);
        assert!(agreed[0].contains(&Value::UInt(10)), "{agreed:?}");
    }

    /// Released one row at a time, the source key is released only once the second row
    /// releases it.
    #[test]
    fn a_source_key_is_released_once_released_beneath_every_outer_row() {
        let agreed = release_a_source_key_beneath_two_rows(Predicate::True, false);
        assert!(!agreed[0].contains(&Value::UInt(10)), "{agreed:?}");
        assert!(agreed[1].contains(&Value::UInt(10)), "{agreed:?}");
    }

    /// One guard naming both rows releases the source key.
    #[test]
    fn a_source_key_is_released_by_one_release_naming_every_outer_row() {
        let agreed = release_a_source_key_beneath_two_rows(Predicate::True, true);
        assert!(agreed[1].contains(&Value::UInt(10)), "{agreed:?}");
    }

    /// The inner level states nothing itself, and the outer level calls both rows complete,
    /// which is complete at every depth, so no later path reaches key 10.
    #[test]
    fn a_source_key_is_released_when_completeness_is_stated_above_it() {
        let agreed = release_a_source_key_beneath_two_rows(Predicate::False, true);
        assert!(!agreed[0].contains(&Value::UInt(10)), "{agreed:?}");
        assert!(agreed[1].contains(&Value::UInt(10)), "{agreed:?}");
    }
}

/// How `MapResult` is pulled in the patterns it is used in: a stream of positions looked up in a
/// table (`xs ▷ map(c)`, read a morsel at a time), a stream whose values are not its keys, a
/// scalar function applied to a stream, and the groups a `Converse` produces, whose members are
/// looked up in the table the groups were built from.
#[cfg(test)]
mod projection_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, ProjectionSpy, assert_conforms, int_entries, ints_by_position, keys_between,
    };
    use crate::interpreter::{BaseType, FunctionDef, UnaryOpKind};
    use bit_set::BitSet;

    const ROWS: u64 = 10;

    /// The table `c` with `c[i] = 100 + 10 i`, the function operand of `map(c)`.
    fn table() -> (Tile, Tiling) {
        let values: Vec<i64> = (0..ROWS as i64).map(|i| 100 + 10 * i).collect();
        (
            ints_by_position(&values, true),
            Tiling::data_function(
                Extent::uint_range(ROWS),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        )
    }

    /// A stream whose value at each position is `values[position]`.
    fn stream(values: Vec<u64>) -> (Tile, Tiling) {
        (
            Tile::data_function(
                Tile::Scalar(ColumnValue::UInts((0..values.len() as u64).collect())),
                Box::new(Tile::Scalar(ColumnValue::UInts(values))),
                Predicate::True,
                BitSet::new(),
            ),
            Tiling::data_function(
                Extent::uint_range(ROWS),
                Tiling::cells(Extent::Base(BaseType::UInt)),
            ),
        )
    }

    fn output_tiling() -> Tiling {
        Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::cells(Extent::Base(BaseType::Int)),
        )
    }

    /// The region a notification from the input reaches the consumer with is the input's, since
    /// the result's keys are the input's. A notification from the function operand is a change
    /// to the lookup at every key, which reaches the consumer as everything.
    #[test]
    fn a_map_result_forwards_its_inputs_region_and_everything_for_its_function() {
        use crate::interpreter::tile_operators::test_helpers::{
            NotifyingOp, RegionLog, notify_input,
        };
        let morsel = Projection::of(&keys_between(2, 4)).expect("keys");
        // One consumer notifies once between pulls, so each operand gets a subscription.
        let notified = |through_input: bool| {
            let (table_tile, table_tiling) = table();
            let positions = Tiling::data_function(
                Extent::uint_range(ROWS),
                Tiling::cells(Extent::uint_range(ROWS)),
            );
            let (input, input_consumer) =
                NotifyingOp::new(stream((0..ROWS).collect()).0, positions);
            let (function, function_consumer) = NotifyingOp::new(table_tile, table_tiling);
            let map = Arc::new(MapResult::new_at(
                Arc::new(input),
                Arc::new(function),
                CurryLevel::new(1),
            ));
            let (log, regions) = RegionLog::new();
            let _producer = map.clone().subscribe(
                map.tiling().universal_guard(),
                Box::new(log),
                &mut SubscribeContext::new(),
            );
            let operand = if through_input {
                &input_consumer
            } else {
                &function_consumer
            };
            notify_input(operand, &morsel);
            let seen = regions.write().unwrap_or_else(PoisonError::into_inner);
            seen.clone()
        };
        assert_eq!(notified(true), std::slice::from_ref(&morsel));
        assert_eq!(notified(false), [Projection::Everything]);
    }

    /// Applied to a whole collection at the outermost level, the function's keys are the
    /// result's, so a region of the collection's keys names none of them, though the input is a
    /// data function.
    #[test]
    fn a_map_result_at_the_outermost_level_sends_everything_for_a_region_of_its_input() {
        use crate::interpreter::tile_operators::test_helpers::{
            NotifyingOp, RegionLog, notify_input,
        };
        let positions = Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::cells(Extent::uint_range(ROWS)),
        );
        let (input, input_consumer) =
            NotifyingOp::new(stream((0..ROWS).collect()).0, positions.clone());
        let function = Constant::new(
            Value::Function(Vec::new()),
            Extent::Function {
                domain: Box::new(positions.extent()),
                codomain: Box::new(Extent::Base(BaseType::Int)),
            },
        );
        // A constant notifies its consumer when it is subscribed, which closes the gate, so a
        // stand-in of its tiling that does not notify takes its place.
        let function_tiling = function.tiling().clone();
        let (function, _) = NotifyingOp::new(function_tiling.empty_tile(), function_tiling);
        let map = Arc::new(MapResult::new_at(
            Arc::new(input),
            Arc::new(function),
            CurryLevel::OUTERMOST,
        ));
        let (log, regions) = RegionLog::new();
        let _producer = map.clone().subscribe(
            map.tiling().universal_guard(),
            Box::new(log),
            &mut SubscribeContext::new(),
        );
        notify_input(
            &input_consumer,
            &Projection::of(&keys_between(2, 4)).expect("keys"),
        );
        assert_eq!(
            *regions.write().unwrap_or_else(PoisonError::into_inner),
            [Projection::Everything]
        );
    }

    /// Applied to a scalar at the outermost level, the function's keys are the result's, so a
    /// region of the input names none of them.
    #[test]
    fn a_map_result_over_a_scalar_sends_everything_for_a_region_of_its_input() {
        use crate::interpreter::tile_operators::test_helpers::{
            NotifyingOp, RegionLog, notify_input,
        };
        let (table_tile, table_tiling) = table();
        let scalar = Tiling::cells(Extent::uint_range(ROWS));
        let (input, input_consumer) = NotifyingOp::new(Tile::single(Value::UInt(3)), scalar);
        let (function, _) = NotifyingOp::new(table_tile, table_tiling);
        let map = Arc::new(MapResult::new_at(
            Arc::new(input),
            Arc::new(function),
            CurryLevel::OUTERMOST,
        ));
        let (log, regions) = RegionLog::new();
        let _producer = map.clone().subscribe(
            map.tiling().universal_guard(),
            Box::new(log),
            &mut SubscribeContext::new(),
        );
        notify_input(
            &input_consumer,
            &Projection::of(&keys_between(2, 4)).expect("keys"),
        );
        assert_eq!(
            *regions.write().unwrap_or_else(PoisonError::into_inner),
            [Projection::Everything]
        );
    }

    /// The logs of a `MapResult` over two spies: the guards its input and its function operand
    /// were pulled with, and the guards released to each.
    struct Logs {
        input_pulled: GuardLog,
        function_pulled: GuardLog,
        input_released: GuardLog,
        function_released: GuardLog,
    }

    fn map_result(
        input: (Tile, Tiling),
        function: (Tile, Tiling),
        out: Tiling,
        values_are_keys: bool,
        level: CurryLevel,
    ) -> (MapResultProducer, Logs) {
        let (input, input_pulled, input_released) = ProjectionSpy::new(input.0, input.1);
        let (function, function_pulled, function_released) =
            ProjectionSpy::new(function.0, function.1);
        (
            MapResultProducer {
                dropped_rows: Default::default(),
                base: ProducerBase::unowned(MapResultProducer::alloc_id(), &out),
                input: Box::new(input),
                function: Box::new(function),
                values_are_keys,
                level,
            },
            Logs {
                input_pulled,
                function_pulled,
                input_released,
                function_released,
            },
        )
    }

    /// `xs ▷ map(c)` over a stream of positions, whose values are its keys.
    fn lookup_over_positions() -> (MapResultProducer, Logs) {
        map_result(
            stream((0..ROWS).collect()),
            table(),
            output_tiling(),
            true,
            CurryLevel::new(1),
        )
    }

    /// A worker pulls its chain one morsel at a time. The morsel reaches the stream and the
    /// table alike, so no pull reads the table whole.
    #[test]
    fn a_stream_of_positions_looks_up_only_its_morsel() {
        let (mut map, logs) = lookup_over_positions();
        let morsel = map.read_in_pipeline(keys_between(2, 4));
        assert_eq!(int_entries(&morsel), [(2, 120), (3, 130), (4, 140)]);
        assert_eq!(
            *logs
                .input_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner),
            [keys_between(2, 4)]
        );
        assert_eq!(
            *logs
                .function_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner),
            [keys_between(2, 4)]
        );
        let Tile::DataFunction {
            domain_predicate, ..
        } = &morsel
        else {
            panic!("a collection")
        };
        let TileGuard::Function(FunctionGuard::Domain(stated)) = keys_between(2, 4) else {
            unreachable!("a morsel is a domain guard")
        };
        assert_eq!(*domain_predicate, stated, "complete over the morsel alone");
    }

    /// The consumer releases the morsel it took, which retires the keys looked up and lets the
    /// next morsel be pulled: the table's completeness is stated per morsel.
    #[test]
    fn releasing_a_morsel_retires_the_table_keys_it_looked_up() {
        let (mut map, logs) = lookup_over_positions();
        map.read_in_pipeline(keys_between(0, 3));
        map.release(keys_between(0, 3));
        assert_eq!(
            *logs
                .input_released
                .read()
                .unwrap_or_else(PoisonError::into_inner),
            [keys_between(0, 3)]
        );
        assert_eq!(
            *logs
                .function_released
                .read()
                .unwrap_or_else(PoisonError::into_inner),
            [keys_between(0, 3)]
        );
        let next = map.read_in_pipeline(keys_between(4, 9));
        assert_eq!(
            int_entries(&next),
            (4..10)
                .map(|i| (i, 100 + 10 * i as i64))
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn the_morsels_together_are_the_whole_pull() {
        for guard in [keys_between(0, 3), keys_between(8, 20), keys_between(5, 5)] {
            assert_conforms(|| Box::new(lookup_over_positions().0), guard);
        }
    }

    /// A stream whose values are indexes into the table, not its own keys: the lookups are
    /// read from the requested rows. Releasing those rows does not release table keys that
    /// other rows may still reference.
    #[test]
    fn a_stream_of_indexes_reads_only_the_referenced_table_keys() {
        let (mut map, logs) = map_result(
            stream(vec![9, 8, 7, 6, 5, 4, 3, 2, 1, 0]),
            table(),
            output_tiling(),
            false,
            CurryLevel::new(1),
        );
        let morsel = map.read_in_pipeline(keys_between(0, 1));
        assert_eq!(int_entries(&morsel), [(0, 190), (1, 180)]);
        assert_eq!(
            *logs
                .input_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner),
            [keys_between(0, 1)]
        );
        assert_eq!(
            *logs
                .function_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner),
            [keys_between(8, 9)],
            "the table is pulled at the arguments, not the input positions"
        );
        map.release(keys_between(0, 1));
        assert!(
            logs.function_released
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }

    #[test]
    fn repeated_arguments_remain_readable_after_releasing_an_earlier_row() {
        let (mut map, logs) = map_result(
            stream(vec![8, 8, 2, 8, 4, 5, 6, 7, 8, 9]),
            table(),
            output_tiling(),
            false,
            CurryLevel::new(1),
        );
        assert_eq!(
            int_entries(&map.read_in_pipeline(keys_between(0, 0))),
            [(0, 180)]
        );
        map.release(keys_between(0, 0));
        assert_eq!(
            int_entries(&map.read_in_pipeline(keys_between(1, 1))),
            [(1, 180)]
        );
        assert!(
            logs.function_released
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
        assert_eq!(
            *logs
                .function_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner),
            [keys_between(8, 8), keys_between(8, 8)]
        );
    }

    /// `map(-)` applies a scalar function value: the projection is the stream's, and the
    /// function is one value read whole.
    #[test]
    fn a_scalar_function_is_applied_to_the_projected_stream() {
        let negate = Tile::single(Value::ComputableFunction(FunctionDef::UnaryOp(
            UnaryOpKind::Neg,
        )));
        let negate_tiling = Tiling::cells(Extent::Function {
            domain: Box::new(Extent::Base(BaseType::Int)),
            codomain: Box::new(Extent::Base(BaseType::Int)),
        });
        let (mut map, logs) = map_result(
            (
                ints_by_position(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10], true),
                output_tiling(),
            ),
            (negate, negate_tiling.clone()),
            output_tiling(),
            false,
            CurryLevel::new(1),
        );
        let morsel = map.read_in_pipeline(keys_between(3, 5));
        assert_eq!(int_entries(&morsel), [(3, -4), (4, -5), (5, -6)]);
        assert_eq!(
            *logs
                .input_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner),
            [keys_between(3, 5)]
        );
        assert_eq!(
            *logs
                .function_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner),
            [negate_tiling.universal_guard()]
        );
    }

    #[test]
    fn nothing_pulls_nothing() {
        let (map, logs) = lookup_over_positions();
        let nothing = map.tiling().empty_guard();
        assert_eq!(map.get(nothing), map.tiling().empty_tile());
        assert!(
            logs.input_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
        assert!(
            logs.function_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }

    /// The groups `Converse` makes: group `k` holds the positions that map to `k`, and
    /// `map(c)` looks each member up in the table the groups came from. The projection names
    /// groups, which are the outer keys the map leaves standing, so it reaches the groups and
    /// not the table: a member's position says nothing of which groups hold it.
    fn lookup_over_groups() -> (MapResultProducer, Logs) {
        // Group 1 holds positions 0 and 2, group 2 holds 1, group 3 holds 3.
        let groups = Tile::data_function(
            Tile::Scalar(ColumnValue::Ints(vec![1, 2, 3])),
            Box::new(Tile::grouped(
                vec![0, 2, 3],
                Tile::Scalar(ColumnValue::UInts(vec![0, 2, 1, 3])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![0, 2, 1, 3]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let groups_tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::data_function(
                Extent::uint_range(ROWS),
                Tiling::cells(Extent::Base(BaseType::UInt)),
            ),
        );
        let out = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::data_function(
                Extent::uint_range(ROWS),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        map_result(
            (groups, groups_tiling),
            table(),
            out,
            false,
            CurryLevel::new(2),
        )
    }

    /// `groupby(c)(1)`: a scalar key looked up in the groups. The keys the projection names are
    /// the group's own, which the scalar input does not have, so it is read whole.
    #[test]
    fn a_projection_of_a_looked_up_group_reads_the_scalar_key_whole() {
        let groups = Tile::data_function(
            Tile::Scalar(ColumnValue::Ints(vec![1, 2])),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::Scalar(ColumnValue::UInts(vec![0, 2, 1])),
                Box::new(Tile::Scalar(ColumnValue::UInts(vec![0, 2, 1]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let groups_tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::data_function(
                Extent::uint_range(ROWS),
                Tiling::cells(Extent::Base(BaseType::UInt)),
            ),
        );
        let key = Tiling::cells(Extent::Base(BaseType::Int));
        let out = Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::cells(Extent::Base(BaseType::UInt)),
        );
        let (mut map, logs) = map_result(
            (Tile::Scalar(ColumnValue::Ints(vec![1])), key.clone()),
            (groups, groups_tiling),
            out,
            false,
            CurryLevel::OUTERMOST,
        );
        let answer = map.read_in_pipeline(keys_between(0, 1));
        let Tile::DataFunction { domain, .. } = &answer else {
            panic!("a collection, got {answer:?}")
        };
        assert_eq!(
            *domain,
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![0]))),
            "group 1's key 0 only"
        );
        assert_eq!(
            *logs
                .input_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner),
            [key.universal_guard()]
        );
    }

    fn groups_one_and_three() -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(
            Predicate::point(Value::Int(1)).union(&Predicate::point(Value::Int(3))),
        ))
    }

    #[test]
    fn a_projection_of_groups_reads_only_their_members_from_the_table() {
        let (map, logs) = lookup_over_groups();
        let answer = map.get(groups_one_and_three());
        let Tile::DataFunction { domain, .. } = &answer else {
            panic!("a collection")
        };
        assert_eq!(
            *domain,
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![1, 3]))),
            "groups 1 and 3 only"
        );
        assert_eq!(
            *logs
                .input_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner),
            [groups_one_and_three()]
        );
        assert_eq!(
            *logs
                .function_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner),
            [Projection::keys_at(
                CurryLevel::OUTERMOST,
                Predicate::from_column_value(&Tile::Scalar(ColumnValue::UInts(vec![0, 2, 3]))),
            )
            .guard(&table().1)]
        );
    }

    #[test]
    fn the_groups_projected_are_the_whole_pull_cut_to_them() {
        assert_conforms(|| Box::new(lookup_over_groups().0), groups_one_and_three());
    }
}

/// `MapResultToConst` as a comprehension over a stream uses it: `[7 for x in xs]` replaces each
/// value with a constant, and `[(x, 2) for x in xs]` pairs each value with one. The stream is
/// cut into morsels and the constant is the same for every row.
#[cfg(test)]
mod const_projection_tests {
    use super::*;
    use crate::interpreter::BaseType;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, ProjectionSpy, assert_conforms, int_entries, ints_by_position, keys_between,
    };

    const ROWS: u64 = 10;

    fn int_stream_tiling() -> Tiling {
        Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::cells(Extent::Base(BaseType::Int)),
        )
    }

    fn seven(complete: bool) -> (Tile, Tiling) {
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        match complete {
            true => (Tile::Scalar(ColumnValue::Ints(vec![7])), tiling),
            false => (tiling.empty_tile(), tiling),
        }
    }

    fn broadcast(
        mode: MapResultToConstMode,
        constant: (Tile, Tiling),
    ) -> (MapResultToConstProducer, GuardLog, GuardLog) {
        let values: Vec<i64> = (0..ROWS as i64).map(|i| i * 3).collect();
        let (input, input_pulled, _) =
            ProjectionSpy::new(ints_by_position(&values, true), int_stream_tiling());
        let (constant, constant_pulled, _) = ProjectionSpy::new(constant.0, constant.1);
        let out = match mode {
            MapResultToConstMode::Replace => int_stream_tiling(),
            _ => Tiling::data_function(
                Extent::uint_range(ROWS),
                Tiling::Record(
                    [
                        (tuple_field(0), Tiling::cells(Extent::Base(BaseType::Int))),
                        (tuple_field(1), Tiling::cells(Extent::Base(BaseType::Int))),
                    ]
                    .into_iter()
                    .collect(),
                ),
            ),
        };
        (
            MapResultToConstProducer {
                dropped_rows: Default::default(),
                base: ProducerBase::unowned(MapResultToConstProducer::alloc_id(), &out),
                input: Box::new(input),
                constant: Box::new(constant),
                mode,
                level: CurryLevel::new(1),
            },
            input_pulled,
            constant_pulled,
        )
    }

    /// Each worker's morsel of `[7 for x in xs]`: the stream is read at the morsel and the
    /// constant whole.
    #[test]
    fn a_replaced_stream_reads_the_morsel_and_the_constant_whole() {
        let (mut map, input_pulled, constant_pulled) =
            broadcast(MapResultToConstMode::Replace, seven(true));
        let morsel = map.read_in_pipeline(keys_between(2, 4));
        assert_eq!(int_entries(&morsel), [(2, 7), (3, 7), (4, 7)]);
        assert_eq!(
            *input_pulled.read().unwrap_or_else(PoisonError::into_inner),
            [keys_between(2, 4)]
        );
        assert_eq!(
            *constant_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner),
            [Tiling::Scalar(Extent::Base(BaseType::Int)).universal_guard()]
        );
    }

    #[test]
    fn a_paired_stream_is_the_whole_pull_cut_to_the_morsel() {
        for mode in [
            MapResultToConstMode::ZipLeft,
            MapResultToConstMode::ZipRight,
        ] {
            for guard in [keys_between(0, 2), keys_between(8, 30)] {
                assert_conforms(|| Box::new(broadcast(mode, seven(true)).0), guard);
            }
        }
    }

    /// A constant that has not landed yet, such as a scalar read from a loop that has not
    /// converged, fabricates no rows: the projection answers nothing until it does.
    #[test]
    fn a_constant_that_has_not_landed_answers_nothing_for_any_morsel() {
        let (mut map, _, _) = broadcast(MapResultToConstMode::Replace, seven(false));
        let morsel = map.read_in_pipeline(keys_between(0, 3));
        assert!(int_entries(&morsel).is_empty());
    }

    #[test]
    fn nothing_pulls_nothing() {
        let (map, input_pulled, constant_pulled) =
            broadcast(MapResultToConstMode::Replace, seven(true));
        let nothing = map.tiling().empty_guard();
        assert_eq!(map.get(nothing), map.tiling().empty_tile());
        assert!(
            input_pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
                && constant_pulled
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .is_empty()
        );
    }
}

/// A program over a live source reads it as `iterate ▷ map_with_source`: the source's domain
/// supplies the keys, which this operator looks up, and a worker's morsel is a range of them.
#[cfg(test)]
mod source_projection_tests {
    use super::*;
    use crate::interpreter::BaseType;
    use crate::interpreter::test_source::TestDataSource;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, ProjectionSpy, assert_conforms, int_entries, keys_between,
    };
    use bit_set::BitSet;

    const ROWS: u64 = 5;

    /// A source holding `10, 20, 30, 40, 50` at positions `0..5`, and the producer reading it
    /// over a stream of its positions, which `spy` stands in for the domain iteration of.
    fn read_source() -> (MapResultWithSourceProducer, GuardLog) {
        let source = TestDataSource::new(
            "s",
            crate::ccl::Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        )
        .runtime();
        source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .add_data(
                &(0..ROWS)
                    .map(|i| (Value::UInt(i), Value::Int(10 * (i as i64 + 1))))
                    .collect::<Vec<_>>(),
            );
        let positions = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts((0..ROWS).collect())),
            Box::new(Tile::Scalar(ColumnValue::UInts((0..ROWS).collect()))),
            Predicate::True,
            BitSet::new(),
        );
        let in_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::cells(Extent::Base(BaseType::UInt)),
        );
        let out = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (input, pulled, _) = ProjectionSpy::new(positions, in_tiling);
        (
            MapResultWithSourceProducer {
                base: ProducerBase::unowned(MapResultWithSourceProducer::alloc_id(), &out),
                input: Box::new(input),
                source,
                fields: Vec::new(),
                result_correlation: None,
                nested_input: RwLock::new(None),
            },
            pulled,
        )
    }

    #[test]
    fn a_morsel_reads_only_its_rows_of_the_source() {
        let (mut read, pulled) = read_source();
        let morsel = read.read_in_pipeline(keys_between(1, 3));
        assert_eq!(int_entries(&morsel), [(1, 20), (2, 30), (3, 40)]);
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [keys_between(1, 3)]
        );
    }

    #[test]
    fn the_morsels_are_the_whole_pull_cut_to_them() {
        for guard in [keys_between(0, 1), keys_between(3, 9)] {
            assert_conforms(|| Box::new(read_source().0), guard);
        }
    }

    #[test]
    fn nothing_reads_nothing() {
        let (read, pulled) = read_source();
        let nothing = read.tiling().empty_guard();
        assert_eq!(read.get(nothing), read.tiling().empty_tile());
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }
}

/// The keys `released` names at level `depth`, beneath the paths above them: the domain guards of
/// each arm that steps `depth` codomains in. An arm releasing whole rows above names no key there
/// on its own; the accumulated release reads it ([`HeldBeneathKeys::releasable`]).
fn keys_released_at(released: &TileGuard, depth: usize) -> Predicate {
    match released {
        TileGuard::Or(arms) => arms
            .iter()
            .map(|arm| keys_released_at(arm, depth))
            .fold(Predicate::False, |all, one| all.union(&one)),
        TileGuard::Function(FunctionGuard::Codomain(inner)) if depth > 0 => {
            keys_released_at(inner, depth - 1)
        }
        TileGuard::Function(FunctionGuard::Domain(pred)) if depth == 0 => pred.clone(),
        _ => Predicate::False,
    }
}
