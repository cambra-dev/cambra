use crate::interpreter::Tile;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ReadInPipeline as _;
use bit_set::BitSet;
#[cfg(test)]
use std::sync::PoisonError;

use super::*;
use crate::ccl::{FieldKey, TagMap};
use crate::interpreter::UnionArm;
use crate::interpreter::operator_graph::value;
use crate::{
    interpreter::{
        BaseType, ColumnValue, Consumer, Extent, FunctionDef, Predicate, Projection,
        SubscribeContext, Value,
    },
    pretty_graph::VizOptions,
    pretty_tree::InspectNode,
};

/// A tile operator that always produces the same tile.
///
/// A constant is a tile at whatever shape its tiling names: a scalar for a literal value,
/// and levels for a collection a literal writes out in full ([`Constant::collection`]).
pub struct Constant {
    /// The fixed tile emitted on every `get`.
    tile: Tile,
    base: OperatorBase,
}

impl Constant {
    /// A constant scalar.
    ///
    /// The extent is a *parameter* rather than derived from `value`, because a value
    /// does not determine one: a `Value::Union` knows the arm it occupies but not the
    /// arm set it belongs to, and a `Value::Function` binding table knows its own
    /// keys but not the domain they are drawn from. Every caller has the node's type,
    /// which does.
    pub fn new(value: Value, extent: Extent) -> Self {
        Self::of(
            Tile::from_values(vec![value], &extent),
            Tiling::cells(extent),
        )
    }

    /// A constant collection: the table a list literal denotes, emitted as the tile it is
    /// rather than as a column of materialized values something downstream has to open.
    pub fn collection(tile: Tile, tiling: Tiling) -> Self {
        Self::of(tile, tiling)
    }

    /// A constant **collection** over a bindings table: one level keyed by the table's own
    /// domain.
    ///
    /// Every operator downstream derives its tiling from its input's, so this is what
    /// decides whether the table or its outputs are what a consumer iterates. A
    /// comprehension over a loaded `Map` is the case that separates the two: at the scalar
    /// tiling of [`Constant::new`] it transforms the table as one value and the arithmetic
    /// under it meets a `Value::Function`, while here it transforms each output and keeps
    /// the domain.
    ///
    /// Which of the two a constant is cannot be read off the value, so the call site states
    /// it.
    pub fn from_bindings(bindings: Value, extent: Extent) -> Self {
        let (Value::Function(table), Extent::Function { domain, codomain }) = (&bindings, &extent)
        else {
            panic!(
                "a collection constant is a bindings table at a function extent, got {bindings:?} \
                 at {extent}"
            );
        };
        let (keys, values): (Vec<Value>, Vec<Value>) = table
            .iter()
            .map(|b| (b.input.clone(), b.output.clone()))
            .unzip();
        // `Predicate::True` because a constant is decided in full on the pull that yields it:
        // the bindings are the whole collection, so there is no key it has yet to answer.
        let tile = Tile::data_function(
            Tile::from_values(keys, domain),
            Box::new(Tile::from_values(values, codomain)),
            Predicate::True,
            BitSet::new(),
        );
        let tiling = Tiling::DataFunction {
            domain: (**domain).clone(),
            codomain: Box::new(Tiling::cells((**codomain).clone())),
        };
        Self::of(tile, tiling)
    }

    fn of(tile: Tile, tiling: Tiling) -> Self {
        debug_assert!(
            tile.check_from(&tiling),
            "a constant's tile is its tiling's: {tile:?} vs {tiling}"
        );
        Self {
            tile,
            base: OperatorBase::new(tiling),
        }
    }

    /// The single value, where this constant is a scalar holding one.
    fn as_value(&self) -> Option<Value> {
        self.tile.as_single()
    }
}

impl TileOperator for Constant {
    impl_operator_base!();

    fn inspect_annotation(&self) -> Option<String> {
        Some(match self.as_value() {
            Some(v) => v.to_string(),
            None => format!("{}", self.tiling()),
        })
    }

    fn visit_inputs(&self, _visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {}

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        _consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        Box::new(ConstantProducer {
            base: ProducerBase::new(
                ConstantProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            operator: self.clone(),
        })
    }

    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        match self.as_value() {
            Some(Value::ComputableFunction(FunctionDef::RecordField(f))) => {
                Some(vec![TilePathStep::Record(f)])
            }
            _ => None,
        }
    }
}

struct ConstantProducer {
    base: ProducerBase,
    operator: Arc<Constant>,
}

impl TileProducer for ConstantProducer {
    fn state_info(&self) -> ProducerStateInfo {
        ProducerStateInfo::holding(self.operator.tile.cell_count())
    }

    impl_producer_base!();

    fn add_inspect_children(&self, node: InspectNode, _opts: &VizOptions) -> InspectNode {
        node.annotate(format!("{}", self.tiling()))
    }

    /// It holds its whole tile, so it cuts a projection at any level: an outermost `Uncurry`
    /// over a collection of collections pulls it at keys beneath the outermost ones.
    fn restates(&self) -> Restates {
        Restates::Every
    }

    /// A collection constant answers the keys the projection admits, which is how a worker reads
    /// the table a list literal denotes one morsel at a time. A scalar constant has one position,
    /// so its projection is the whole value or nothing.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        // A collection's consumers release the keys they are done with, so the whole
        // table is not what a later pull may return. `release` has already accumulated
        // every guard into `obsolete_guard`, and returning released rows is what `get`'s
        // post-condition forbids.
        let obsolete = self.obsolete_guard();
        if self.tiling().is_data_function() {
            self.operator
                .tile
                .restricted_after_release(&projection, self.tiling(), obsolete)
        } else if obsolete.is_universal() {
            self.tiling().empty_tile()
        } else {
            projection.apply(&self.operator.tile, self.tiling())
        }
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        // A collection is released a key at a time, and `get_impl` filters against the
        // guard `release` accumulates, so there is nothing to record here. A scalar has one
        // position and no way to name part of it, which is what makes its only release the
        // whole of it.
        if self.tiling().is_data_function() {
            return;
        }
        obsolete_guard.expect_universal_or_empty(&self.name());
    }
}

/// Wrap a payload at a fixed tag in a union, preserving the levels above it.
/// This is sum introduction, the dual of [`VariantProject`] and the runtime realization of
/// [`crate::ccl::TypedExprNode::VariantCtor`].
///
/// `variant_extents` states every arm of the result. The selected arm holds the input and the
/// other arms are empty. Scalar payloads form a union column. If an arm holds a collection,
/// the union retains arm tiles and the collection can grow before it is complete.
pub struct VariantWrap {
    /// The payload operator feeding `variants[tag]`.
    input: Arc<dyn TileOperator>,
    /// The tag being constructed.
    tag: FieldKey,
    /// Per-variant extents of the full union; `input` feeds the `tag` arm.
    /// The levels the payload stream sits under, which the wrap leaves standing. `0` for
    /// a bare payload value, `1` for an ordinary collection of them, and one more for each
    /// enclosing level a nested recurrence's body runs under.
    level: CurryLevel,
    /// The input's levels above `level`, over the union tiling.
    base: OperatorBase,
}

impl VariantWrap {
    /// Place `input` at `tag` in the union `variant_extents` states, under `level` enclosing
    /// levels. The enclosing levels keep their keys. Scalar payloads form a union column;
    /// a collection payload remains a tile inside its arm.
    pub fn new_at(
        input: Arc<dyn TileOperator>,
        tag: FieldKey,
        variant_extents: TagMap<Extent>,
        level: CurryLevel,
    ) -> Self {
        assert!(
            variant_extents.get(&tag).is_some(),
            "VariantWrap: tag `{tag}` is not an arm of the union being constructed"
        );
        let union_tiling = Tiling::Union(variant_extents.map(|arm_tag, extent| {
            if arm_tag == &tag && extent.holds_a_collection() {
                input.tiling().values_at(level).clone()
            } else {
                Tiling::from_extent(extent)
            }
        }));
        let tiling = with_values_at(input.tiling(), level, union_tiling);
        Self {
            base: OperatorBase::new(tiling),
            input,
            tag,
            level,
        }
    }
}

/// How many collection levels a guard reaches through before it names a value.
///
/// A guard shallower than an operator's level names only the levels that operator
/// leaves standing, so it crosses unchanged.
fn guard_depth(g: &TileGuard) -> usize {
    match g {
        TileGuard::Function(FunctionGuard::Codomain(inner)) => 1 + guard_depth(inner),
        TileGuard::Or(arms) => arms.iter().map(guard_depth).max().unwrap_or(0),
        _ => 0,
    }
}

/// Whether every field of `tile` has arrived. A field that has not carries no rows, counting its
/// absent cells, while a sibling carries some (`tiling::tile::valid_over`): its operand has no
/// answer yet. A collection field with no keys has arrived, since it carries a row start per row.
/// A value that is no record has arrived.
fn fields_arrived(tile: &Tile) -> bool {
    match tile {
        Tile::Record { fields, absent } => {
            // A cell released from a field is absent there, not missing (`Tile::Record`).
            let rows = |name: &SmolStr, field: &Tile| {
                field.rows() + absent.get(name).map_or(0, BitSet::len)
            };
            let missing = fields.iter().any(|(name, field)| rows(name, field) == 0);
            let present = fields.iter().any(|(name, field)| rows(name, field) > 0);
            !(missing && present) && fields.values().all(fields_arrived)
        }
        _ => true,
    }
}

impl TileOperator for VariantWrap {
    impl_operator_base!();

    fn inspect_annotation(&self) -> Option<String> {
        Some(format!("tag {}", self.tag))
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
        // A payload stream is pulled at the projection; a collection payload is one union column.
        let keeps_keys = self.tiling().is_data_function();
        let input = self.input.clone().subscribe(
            self.input.tiling().universal_guard(),
            consumer_keeping_keys_if(keeps_keys, consumer),
            cx,
        );
        forwarding_subscription(VariantWrapProducer {
            base: ProducerBase::new(
                VariantWrapProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            level: self.level,
            input,
            tag: self.tag.clone(),
        })
    }
}

struct VariantWrapProducer {
    /// See [`VariantWrap::level`].
    level: CurryLevel,
    base: ProducerBase,
    /// The subscribed payload producer.
    input: Box<dyn TileProducer>,
    tag: FieldKey,
}

impl TileProducer for VariantWrapProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("payload", &*self.input);
    }

    /// It keeps its input's keys above its level and computes the values beneath it.
    fn restates(&self) -> Restates {
        Restates::Above(self.level)
    }

    /// A projection above the wrap reaches the input unchanged. A projection at or below
    /// the wrap reads the input whole.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let input_guard = match self.tiling().is_data_function() {
            true => projection.guard(self.input.tiling()),
            false => self.input.tiling().universal_guard(),
        };
        let mut tile = self.input.get(input_guard);
        // A scalar union materializes its payload as one cell, so its aggregates and
        // record fields must be complete. A union tile keeps growing collection payloads.
        let Tiling::Union(arms) = self.tiling().values_at(self.level) else {
            unreachable!("VariantWrap produces a union")
        };
        if arms
            .get(&self.tag)
            .expect("the wrapped arm exists")
            .is_cell_layout()
        {
            let payload = tile.values_at(self.level);
            let payload_rows = payload.rows();
            let held = crate::interpreter::TileRows::new(payload)
                .whole_value_selection(Tile::has_materializable_row);
            match self.level.enclosing() {
                None if !tile.is_terminal() || self.input.obsolete_guard().is_universal() => {
                    return self.tiling().empty_tile();
                }
                None => {
                    if let Some(held) = held {
                        tile.retain_rows(&held);
                    }
                }
                Some(rows) => {
                    // A held payload whose parts are all complete is whole although the input
                    // states no path for it: the operator keeps no state, so a row it waited on
                    // a statement for would be lost where no statement ever comes.
                    // Each held row is read on its own: `Tile::complete_paths_at` would build one
                    // arm per enclosing row.
                    let stated = tile.completion_at(rows);
                    let held_whole = tile.held_values_complete_at(rows);
                    let paths = tile.paths_at(rows);
                    let whole = paths
                        .iter()
                        .enumerate()
                        .map(|(row, path)| {
                            row < payload_rows
                                && held.as_ref().is_none_or(|mask| mask[row])
                                && (held_whole[row] || stated.contains_path(path))
                        })
                        .collect::<Vec<_>>();
                    tile.values_at_mut(rows).retain_keys(&whole);
                }
            }
        }
        // Which of the two cases this is was decided at construction, from the input's
        // tiling, and is read back from the output's: a payload **stream** keeps its domain
        // and wraps element-wise (so the constructor composes as `payload ≫ variant_wrap`),
        // while a payload **value** becomes one union. The tile cannot say — a collection of
        // payloads and a payload that is itself a collection are both `Tile::DataFunction`,
        // and only the tiling separates them.
        // At the outermost level the payload is one row, the whole value, and once it is
        // released there is nothing left to wrap: a released collection reads as an empty one,
        // and wrapping that would deliver the row's tag again. What it stated complete stays
        // so, as a released collection's statement does.
        if self.level == CurryLevel::OUTERMOST
            && matches!(self.tiling(), Tiling::Union(_))
            && self.input.obsolete_guard().is_universal()
        {
            let mut released = self.tiling().empty_tile();
            released.map_level_predicates(&mut |_, _| Predicate::True);
            return released;
        }
        // The wrap makes the payload its arm's value at each row, so the keys above it follow no
        // level beneath.
        tile.unfollow_values_at(self.level);
        let slot = tile.values_at_mut(self.level);
        // A record payload is a value only once every field has arrived: an operand with no
        // answer yet, as a breaker before its first consume, leaves its field empty.
        if !fields_arrived(slot) {
            return self.tiling().empty_tile();
        }
        let payload = slot.take();
        *slot = wrap_variant_tile(payload, &self.tag, arms);
        if matches!(projection, Projection::Arms(_)) {
            tile.restrict_to(&projection, self.tiling());
        }
        tile
    }

    fn accepts_arm_release(&self, tag: &FieldKey, payload: &TileGuard) -> bool {
        tag == &self.tag
            && (payload.is_universal()
                || payload.is_empty()
                || matches!(payload, TileGuard::Function(FunctionGuard::Domain(_)))
                    && self.input.tiling().is_data_function())
    }

    fn obsolete_guard(&self) -> TileGuard {
        including_local_release(
            self,
            in_union_arm(
                self.input.obsolete_guard(),
                self.level.index(),
                &self.tag,
                self.tiling(),
            ),
        )
    }

    fn forward_release(&self, guard: TileGuard) {
        assert!(guard.check_from(self.tiling()));
        let guard = TileGuard::flatten_or(vec![guard]);
        let payload = onto_wrapped_arm(
            guard.clone(),
            0,
            self.level.index(),
            &self.tag,
            self.input.tiling(),
        );
        if in_union_arm(
            payload.clone(),
            self.level.index(),
            &self.tag,
            self.tiling(),
        ) == guard
        {
            self.input.release(payload);
        } else {
            // A release naming other arms cannot be recovered from this one payload.
            accumulate_release(self, guard);
        }
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        // Wrapping is element-wise and **domain-preserving**: output position `d`
        // is payload position `d`. So a domain release translates verbatim — and
        // it has to, since this producer re-emits whatever the payload answers
        // with. Swallowing it (as a whole-input reader may) would leave the
        // payload producing released positions and this operator handing them
        // back, which is the one thing a release forbids.
        let upstream_guard = match obsolete_guard {
            g if g.is_empty() => self.input.tiling().empty_guard(),
            g if g.is_universal() => self.input.tiling().universal_guard(),
            // Any guard that stays inside the **standing** levels names structure the
            // wrap left untouched, so it forwards verbatim. Only one that reaches the
            // wrapped level is shaped against the union extent rather than the payload's,
            // and nothing builds one of those.
            g if guard_depth(&g) < self.level.index() => g,
            // At the wrapped level a union guard names one region per tag, and the payload's
            // is the wrapped tag's: the other arms hold nothing this operator built.
            g if matches!(self.tiling().values_at(self.level), Tiling::Union(_)) => {
                onto_wrapped_arm(g, 0, self.level.index(), &self.tag, self.input.tiling())
            }
            g => todo!("Unimplemented guard in VariantWrapProducer: {g:?}"),
        };
        self.input.release(upstream_guard);
    }
}

/// `payload`, one tile over every row, as the arm `tag` of a union of `arm_tilings`: that arm
/// carries every row and every other arm none, so the union stays total over its tags.
fn wrap_variant_tile(payload: Tile, tag: &FieldKey, arm_tilings: &TagMap<Tiling>) -> Tile {
    let rows = payload.rows();
    let mut payload = Some(payload);
    Tile::Union(arm_tilings.map(|arm_tag, arm_tiling| match arm_tag == tag {
        true => {
            let payload = payload.take().expect("one arm is the wrapped tag");
            // A payload delivered as a materialized map opens into the level its arm holds.
            let tile = match &payload {
                cells @ Tile::Scalar(_) if arm_tiling.holds_a_level() => {
                    open_collections(cells, &arm_tiling.extent())
                }
                _ if arm_tiling.is_cell_layout() => {
                    let mut value = materialize_collections(payload);
                    value.retain_declared_fields(&arm_tiling.extent());
                    value
                }
                _ => payload,
            };
            UnionArm {
                rows: (0..rows).collect(),
                tile,
            }
        }
        false => UnionArm {
            rows: Vec::new(),
            tile: arm_tiling.empty_at_no_rows(),
        },
    }))
}

/// `guard`, standing `depth` levels down a wrap's output, restated over its payload: the
/// standing levels pass through, and at the wrapped level, `level`, the payload's region is the
/// union guard's arm for `tag`. `payload` is the input's tiling.
fn onto_wrapped_arm(
    guard: TileGuard,
    depth: usize,
    level: usize,
    tag: &FieldKey,
    payload: &Tiling,
) -> TileGuard {
    let at = || payload.values_at(CurryLevel::new(depth));
    match guard {
        g if g.is_empty() => at().empty_guard(),
        g if g.is_universal() => at().universal_guard(),
        TileGuard::Or(arms) => TileGuard::flatten_or(
            arms.into_iter()
                .map(|arm| onto_wrapped_arm(arm, depth, level, tag, payload))
                .collect(),
        ),
        TileGuard::Union(arms) if depth == level => {
            arms.get(tag).cloned().unwrap_or_else(|| at().empty_guard())
        }
        TileGuard::Function(FunctionGuard::Codomain(inner)) if depth < level => {
            TileGuard::Function(FunctionGuard::Codomain(Box::new(onto_wrapped_arm(
                *inner,
                depth + 1,
                level,
                tag,
                payload,
            ))))
        }
        g @ TileGuard::Function(FunctionGuard::Domain(_)) if depth < level => g,
        g => unreachable!(
            "a guard over a wrapped union is a chain down to it ending in a union guard, got \
             {g:?} at depth {depth} of {level}"
        ),
    }
}

/// Embed an arm's release beneath the standing keys of a union subscription.
fn in_union_arm(guard: TileGuard, level: usize, tag: &FieldKey, union: &Tiling) -> TileGuard {
    let Tiling::Union(arms) = union.values_at(CurryLevel::new(level)) else {
        unreachable!()
    };
    let mut embed = |payload: TileGuard| {
        TileGuard::Union(arms.map(|name, layout| {
            if name == tag {
                payload.clone()
            } else {
                layout.empty_guard()
            }
        }))
    };
    if level == 0 {
        return embed(guard);
    }
    crate::interpreter::tiling::through_standing_levels(guard, level, union, &mut embed)
}

/// The read-dual of [`VariantWrap`]: projects one arm out of a tagged-union
/// value stream, restricting to the sub-domain of positions that carry that tag.
///
/// This is the elimination primitive for a scrutinee-`Case` over a
/// [`crate::ccl::Type::Variant`] — the `variant_project(𝑐ᵢ)` step of
/// `match 𝑑 { 𝑐ᵢ(𝑤ᵢ) → 𝑒ᵢ }  ⤳  ⧺ᵢ ( 𝑑 ≫ variant_project(𝑐ᵢ) ≫ (λ 𝑤ᵢ → 𝑒ᵢ) )`
/// (a `≫`-chain: `𝑑` is the eliminated scrutinee morphism, and the two elements
/// after it are functions of its output).
/// It is a *single* step, not a restrict followed by a projection — see below.
/// Over a union stream the output is a `DataFunction { 𝑑 ⇒ P_𝑐ᵢ }`: arm `𝑐ᵢ`'s inner payload
/// column, keyed by the scrutinee positions that carried tag `𝑐ᵢ`. Over one variant value it is
/// the payload itself.
///
/// **Two input shapes:**
/// - `Scalar(Union)` or `Union` — one variant value (the `VariantCtor`/`VariantWrap`
///   shape). Projecting it is applying the projection: the output is the payload,
///   with no key of its own, and holds nothing while the value carries another tag.
/// - `DataFunction { D ⇒ Scalar(Union) }` — a union *stream* whose element
///   domain `D` is explicit (a variant field of a record stream, `x.f`). The
///   projected keys are the **actual `D` keys** at the tagged positions,
///   *not* synthetic positions — so the projected payload co-iterates by key
///   with the outer element `x` under a `zip`/`Zip` (the outer-binder arm
///   `λ (x, wᵢ) → eᵢ`), which inner-joins on shared keys.
///
/// **Restrict and project are one operation here.** A [`Tile::Union`] arm
/// stores its payloads densely *against the rows that carry them*
/// ([`UnionArm`]), so reading the arm **is** the tag restriction: the rows come
/// out as the projected keys and the payloads as the projected values, in one
/// step. There is no separate boolean `Restrict` and no tag-discriminating
/// `Predicate`.
///
/// A domain-level `Restrict` could not express this anyway: the tag lives in the
/// scrutinee's *codomain* (the union value), not its domain, and `Restrict`
/// consumes a boolean-producing operator over the domain.
///
/// **An absent arm projects empty, and is not an error.** The scrutinee may be a
/// width-subtype of what this projection was built for, in which case it simply
/// never carries this tag (see [`TagMap`], "Why keyed rather than positional").
/// The empty result is shaped by the arm's *declared* payload extent, which the
/// projection carries for exactly that reason: an absent arm offers no column to
/// take a shape from.
///
/// A downstream `map(λ wᵢ → eᵢ)` post-composes the arm body over the codomain,
/// and a **flat** [`UnionOperator`] re-totals the disjoint per-tag sub-domains
/// back to the full domain (the tags partition it exhaustively, so the union is
/// total by construction).
pub struct VariantProject {
    /// The scrutinee operator, producing a `Scalar(Union)` tile or a
    /// `DataFunction { D ⇒ Scalar(Union) }` tile.
    input: Arc<dyn TileOperator>,
    /// The tag to project.
    tag: FieldKey,
    /// The `tag` arm's declared payload extent — the output codomain, kept
    /// alongside the tiling so an empty result can be built at the right column
    /// shape without destructuring it back out.
    payload_extent: Extent,
    /// The level the union sits at, and `None` for a bare `Scalar(Union)` scrutinee. The
    /// levels above it stand: a projection rebuilds its keys from the rows it keeps, which
    /// has no meaning across a grouping, so each enclosing row is projected on its own.
    level: Option<CurryLevel>,
    /// The projected level, empty — what an enclosing row the scrutinee has not reached
    /// contributes to the regrouped result. For a bare union, the payload while the union
    /// holds none: nothing delivered yet.
    empty_level: Option<Tile>,
    /// Output tiling — `DataFunction { <scrutinee domain> ⇒ the `tag` arm }`, or the arm
    /// itself for a bare union.
    base: OperatorBase,
}

impl VariantProject {
    /// Construct a `VariantProject` reading arm `tag` out of the scrutinee's
    /// union. The projected sub-domain is keyed by the scrutinee's own domain: a
    /// `DataFunction { D ⇒ Scalar(Union) }` scrutinee keeps `D`, and a bare union,
    /// one value, projects to its payload alone. All
    /// arms of one `match` share the scrutinee's domain extent, so they
    /// flat-merge back to the full domain.
    /// `payload_extent` is the projected arm's extent, taken from the node's own
    /// type rather than looked up in the scrutinee's extent — because the
    /// scrutinee legitimately **may not carry this tag**. A scrutinee that is a
    /// width-subtype of what the `match` was written for simply never produces the
    /// tag, and the projection is empty; the operator still needs a codomain
    /// extent to describe that empty result, and only the type knows it.
    pub fn new(input: Arc<dyn TileOperator>, tag: FieldKey, payload_extent: Extent) -> Self {
        // The scrutinee is a union, either bare or as the values of a function of any
        // arity. The output keeps that arity and narrows only the codomain, so a union
        // per innermost element projects per innermost element.
        // The payload carries its own levels where it is a collection: an arm holding one is
        // handed to its consumer as a level rather than as a map in a cell
        // ([`Tiling::from_extent`]).
        //
        // An arm held as a tile keeps the tiling its union states for it, which is the shape its
        // payload's producer gave it.
        let arm_tiling = |arms: &TagMap<Tiling>| match arms.get(&tag) {
            Some(layout) if !layout.is_cell_layout() => layout.clone(),
            _ => Tiling::from_extent(&payload_extent),
        };
        let tiling = match input.tiling() {
            // A bare union is one value, and projecting it is applying the projection to it:
            // the output is the payload, with no position of its own.
            Tiling::Union(arms) => arm_tiling(arms),
            t @ Tiling::DataFunction { .. } => {
                let Tiling::Union(arms) = t.deepest_values() else {
                    panic!("VariantProject requires a union, got {t}");
                };
                let arm = arm_tiling(arms);
                with_values_at(t, CurryLevel::values_of(t), arm)
            }
            other => panic!("VariantProject: a scrutinee must be a union, got {other:?}"),
        };
        // The level the union sits at — the **scrutinee's** innermost, not the output's,
        // which a collection payload opens one deeper. The levels above it stand: a
        // projection rebuilds its own keys from the rows it keeps, which has no meaning
        // across a grouping, so a scrutinee under standing levels is projected one
        // enclosing row at a time ([`Tile::regroup_beneath`]).
        let level = CurryLevel::innermost_of(input.tiling());
        let empty_level = Some(match level {
            Some(l) => tiling.values_at(l).empty_at_no_rows(),
            None => tiling.empty_tile(),
        });
        Self {
            base: OperatorBase::new(tiling),
            input,
            tag,
            payload_extent,
            level,
            empty_level,
        }
    }
}

impl TileOperator for VariantProject {
    impl_operator_base!();

    fn inspect_annotation(&self) -> Option<String> {
        Some(format!("arm {}", self.tag))
    }

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("scrutinee", &*self.input));
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        // A union stream is pulled at the projection; a bare union has no keys of its own.
        let keeps_keys = self.input.tiling().is_data_function();
        let input = self.input.clone().subscribe(
            self.input.tiling().universal_guard(),
            consumer_keeping_keys_if(keeps_keys, consumer),
            cx,
        );
        forwarding_subscription(VariantProjectProducer {
            base: ProducerBase::new(
                VariantProjectProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            input,
            tag: self.tag.clone(),
            payload_extent: self.payload_extent.clone(),
            level: self.level,
            empty_level: self.empty_level.clone(),
        })
    }

    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        // Not identity: the output codomain is arm `tag`'s *payload*, unrelated to
        // the domain key (`d ⇒ variants[tag]`, not `d ⇒ d`). `Some([])` would
        // assert codomain == key and let a downstream predicate-pushdown consumer
        // push a codomain predicate onto the domain (the wrong axis). Like
        // `VariantWrap` (which also rewrites the codomain), it has no
        // domain↔codomain correlation to advertise.
        None
    }
}

struct VariantProjectProducer {
    base: ProducerBase,
    /// The subscribed scrutinee producer.
    input: Box<dyn TileProducer>,
    tag: FieldKey,
    /// The `tag` arm's declared payload extent, for shaping an empty result when
    /// the scrutinee carries no arm for `tag`. It has to be the *declared* one:
    /// an absent arm offers no column to take a shape from, and an empty column
    /// of the wrong kind (the untyped `Variants` catch-all rather than, say,
    /// `Ints`) fails the like-for-like concatenation a downstream merge does.
    payload_extent: Extent,
    level: Option<CurryLevel>,
    empty_level: Option<Tile>,
}

/// The guard a pull at `projection` reads a `match`'s scrutinee at: the projection for a union
/// stream, whose keys are the answer's, and the whole of a bare `Scalar(Union)`, which has no keys
/// of its own and whose positions the reader cuts after.
fn scrutinee_guard(scrutinee: &dyn TileProducer, projection: &Projection) -> TileGuard {
    match scrutinee.tiling().is_data_function() {
        true => projection.guard(scrutinee.tiling()),
        false => scrutinee.tiling().universal_guard(),
    }
}

/// Release a bare `Scalar(Union)` scrutinee, which an operator reads whole and supplies the
/// positions of. It has no keys to take a partial release, and the operator's own obsolete guard,
/// `released`, cuts the released positions from its answer. The scrutinee is released whole on the
/// release that makes `released` universal, whose argument is partial where earlier releases
/// named the rest.
fn release_bare_scrutinee(scrutinee: &dyn TileProducer, released: &TileGuard) {
    if released.is_universal() {
        scrutinee.release(scrutinee.tiling().universal_guard());
    }
}

impl VariantProjectProducer {
    fn has_matching_arm_layout(&self) -> bool {
        let input = self.input.tiling();
        let Tiling::Union(arms) = input.deepest_values() else {
            unreachable!()
        };
        arms.get(&self.tag) == Some(self.tiling().values_at(CurryLevel::new(input.levels())))
    }

    /// The payloads of the scrutinee's rows carrying the tag.
    fn project(&self, projection: &Projection) -> Tile {
        let tile = self.input.get(scrutinee_guard(&*self.input, projection));
        // Under standing levels the projection runs one enclosing row at a time: its keys
        // are the rows it keeps, and which rows those are is a fact about one group.
        if let (Some(level), Some(empty)) = (self.level, self.empty_level.as_ref())
            && level != CurryLevel::OUTERMOST
        {
            return tile.map_groups(level, empty.clone(), &mut |_, group| {
                self.project_level(group.into_owned())
            });
        }
        self.project_level(tile)
    }
}

impl TileProducer for VariantProjectProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("scrutinee", &*self.input);
    }

    /// A union stream keeps its keys at the rows carrying the tag, so the scrutinee is pulled at
    /// the projection. A bare union is one value with no keys of its own, so it is read whole,
    /// and the projection and the parts already released are cut from its payload after.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection(&self.name());
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let mut out = self.project(&projection);
        // A materialized arm or a region the input cannot release is cut locally.
        self.base.remove_locally_released(&mut out);
        out.restrict_to(&projection, self.tiling());
        out
    }

    fn obsolete_guard(&self) -> TileGuard {
        let input = self.input.tiling();
        let inherited = if self.has_matching_arm_layout() {
            onto_wrapped_arm(
                self.input.obsolete_guard(),
                0,
                input.levels(),
                &self.tag,
                self.tiling(),
            )
        } else {
            crate::interpreter::tiling::through_shared_levels(
                self.input.obsolete_guard(),
                input.levels(),
                self.tiling(),
            )
        };
        including_local_release(self, inherited)
    }

    fn forward_release(&self, guard: TileGuard) {
        let input = self.input.tiling();
        if self.has_matching_arm_layout() {
            assert!(guard.check_from(self.tiling()));
            let upstream = in_union_arm(guard.clone(), input.levels(), &self.tag, input);
            // A breaker's retained keys minus a field inside one tagged payload can
            // leave part of a keyed row, which its dispatcher projection cannot name.
            if (input.is_data_function() && Projection::of(&upstream).is_ok())
                || self.input.accepts_arm_release(&self.tag, &guard)
            {
                self.input.release(upstream);
                return;
            }
        }
        if input.is_data_function() {
            release_over_keys(self, guard, input.levels());
        } else {
            accumulate_release(self, guard);
        }
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        if !self.input.tiling().is_data_function() {
            release_bare_scrutinee(&*self.input, &self.obsolete_guard());
            return;
        }
        // A **domain** release passes straight through. This producer's output domain is the
        // scrutinee's own keys at the rows carrying `tag` (`get_impl` gathers them from the
        // scrutinee's domain column), so a released output key names a scrutinee key
        // directly. The sibling projections of one `match` share that scrutinee through a
        // `FanOut`, whose `release_impl` intersects the branches' guards, so a key reaches
        // the scrutinee only once *every* arm is done with it — this arm releasing a key it
        // did not carry does not take it from the arm that did.
        if let TileGuard::Function(FunctionGuard::Domain(_)) = &obsolete_guard {
            self.input.release(obsolete_guard);
            return;
        }
        // Beneath standing levels the keys are the scrutinee's too, down to its values; the
        // payload beneath them is not the scrutinee's variant, so only a release of all of it
        // reaches the scrutinee's values.
        if !obsolete_guard.is_universal() && !obsolete_guard.is_empty() {
            let input = self.input.tiling();
            let guard = crate::interpreter::tiling::through_shared_levels(
                obsolete_guard,
                input.levels(),
                input,
            );
            self.input.release(guard);
            return;
        }
        // Anything else is all-or-nothing: there is no other sub-region of the scrutinee
        // this producer could stop requesting.
        if obsolete_guard.expect_universal_or_empty(&self.name()) {
            self.input.release(self.input.tiling().universal_guard());
        }
    }
}

impl VariantProjectProducer {
    /// One level of the scrutinee projected: the keys carrying `tag`, against their
    /// payloads.
    fn project_level(&self, tile: Tile) -> Tile {
        // The scrutinee's own domain keys (explicit for a union *stream*, so the
        // projected payload co-iterates by key with the outer element) and its
        // union codomain. A bare union is one value, at position 0.
        let (domain_col, domain_predicate, deleted, scrutinee) = match tile {
            // A bare union's positions are known once its row is.
            arms @ Tile::Union(_) => {
                let known = match arms.is_empty() {
                    true => Predicate::False,
                    false => Predicate::True,
                };
                (None, known, BitSet::new(), arms)
            }
            Tile::DataFunction {
                row_starts,
                domain,
                codomain,
                domain_predicate,
                deleted,
                ..
            } => {
                assert_eq!(
                    row_starts.len(),
                    1,
                    "VariantProject rebuilds its keys from the positions it keeps, which has \
                     no meaning inside a grouping"
                );
                (Some(domain), domain_predicate, deleted, *codomain)
            }
            other => panic!("VariantProject expects a union input, got {other:?}"),
        };
        // The arm records exactly which rows carry this tag and, by position
        // within it, where each one's payload sits — so the projection is a
        // filter over the arm rather than a walk that reconstructs the
        // correspondence.
        //
        // **An absent arm is not an error**: the scrutinee is a width-subtype of
        // what this projection was built for, so it simply never carries this tag
        // and the restriction is empty. That is what makes variant width
        // subtyping free at runtime.
        let arm = crate::interpreter::TileRows::new(&scrutinee)
            .arm(&self.tag, self.input.tiling().deepest_values());
        let (key_positions, slots): (Vec<_>, Vec<_>) = arm
            .as_ref()
            .into_iter()
            .flat_map(|arm| arm.payload.entries())
            .filter(|(row, _)| !deleted.contains(*row))
            .unzip();
        let open_payload = self.payload_extent.holds_a_collection()
            && arm.as_ref().is_some_and(|arm| arm.layout.is_cell_layout());
        let stated_over_own_rows = domain_col.is_none() || open_payload;
        let out_domain = match domain_col {
            // Explicit stream domain: gather the actual keys at the kept positions.
            Some(d) => d.select_indices(key_positions.iter().copied(), key_positions.len()),
            // Implicit `Scalar(Union)` domain: the kept positions *are* the keys.
            None => Tile::uints_from_rows(key_positions),
        };
        // A payload held as a tile is handed out as the level it is. One held as a column is
        // opened the way every other materialized value is ([`Tiling::from_extent`]). An
        // absent arm's empty result is shaped by the arm's own declared payload extent.
        let out_codomain = match arm {
            Some(arm) if open_payload => open_collections(
                &arm.payload.column.select_rows(&slots),
                &self.payload_extent,
            ),
            Some(arm) => arm.payload.column.select_rows(&slots),
            None => Tiling::from_extent(&self.payload_extent).empty_at_no_rows(),
        };
        // A bare union's payload is the value: its one row, or none while the scrutinee is
        // unknown. A scrutinee known to carry another tag holds no rows of a collection
        // payload, as a keyed scrutinee's projection holds none at a row of another tag, and
        // that result is complete. The union needs each unselected branch's empty result.
        if self.level.is_none() {
            let known = !scrutinee.is_empty();
            return match (slots.is_empty(), known, self.tiling()) {
                (false, _, _) => out_codomain,
                (true, true, Tiling::DataFunction { domain, codomain }) => Tile::data_function(
                    Tile::from_values(Vec::new(), domain),
                    Box::new(codomain.empty_at_no_rows()),
                    Predicate::True,
                    BitSet::new(),
                ),
                (true, _, _) => self.empty_level.clone().expect("set for every scrutinee"),
            };
        }
        let mut out = Tile::data_function(
            out_domain,
            Box::new(out_codomain),
            domain_predicate,
            BitSet::new(),
        );
        if stated_over_own_rows {
            out.qualify_codomain_by_keys();
        }
        out
    }
}

/// ``variant_is(c) : Union({cᵢ: Pᵢ}) ⇒ Bool`` — whether each position of a union
/// stream carries the arm named `c`.
///
/// The **total** counterpart of [`VariantProject`]: same scrutinee, same domain
/// out as in, `true` on the rows the arm holds and `false` on the rest. Why a
/// total test rather than a projection is on
/// [`Builtin::VariantIs`](crate::ccl::Builtin::VariantIs).
///
/// **An absent arm is not an error** — it answers `false` everywhere, matching
/// [`VariantProject`]'s empty projection on a width-subtype scrutinee.
pub struct VariantIs {
    /// The scrutinee operator, producing a union (a column or arm tiles), bare or under
    /// any number of collection levels.
    input: Arc<dyn TileOperator>,
    /// The tag to test for.
    tag: FieldKey,
    /// Identity and the output tiling — the scrutinee's, with `Bool` in place of the union:
    /// `Scalar(Bool)` or `DataFunction { <scrutinee domain> ⇒ … ⇒ Bool }`.
    base: OperatorBase,
}

impl VariantIs {
    /// Construct a `VariantIs` testing arm `tag` of the scrutinee's union. The output has the
    /// scrutinee's shape with `Bool` in place of the union: a test answers every position, so
    /// it keeps every key, and a scalar scrutinee gets a scalar answer. [`VariantProject`]
    /// differs on a collection payload, which it hands out with the payload's own keys.
    pub fn new(input: Arc<dyn TileOperator>, tag: FieldKey) -> Self {
        let tiling = input.tiling();
        assert!(
            matches!(tiling.deepest_values(), Tiling::Union(_)),
            "VariantIs: a scrutinee's values must be a union, got {tiling:?}"
        );
        // The union sits under the levels the scrutinee stands at, however many: a match
        // inside a nested loop tests one value per innermost position.
        let tiling = change_tiling_result(tiling, |_| Tiling::cells(Extent::Base(BaseType::Bool)));
        Self {
            base: OperatorBase::new(tiling),
            input,
            tag,
        }
    }
}

impl TileOperator for VariantIs {
    impl_operator_base!();

    fn inspect_annotation(&self) -> Option<String> {
        Some(format!("is arm {}", self.tag))
    }

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("scrutinee", &*self.input));
    }

    fn subscribe(
        self: Arc<Self>,
        intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        // The scrutinee is pulled at the projection, so a region of its keys is a region of the
        // result's.
        let keeps_keys = self.input.tiling().is_data_function();
        let input = self.input.clone().subscribe(
            intent_guard,
            consumer_keeping_keys_if(keeps_keys, consumer),
            cx,
        );
        forwarding_subscription(VariantIsProducer {
            base: ProducerBase::new(
                VariantIsProducer::alloc_id(),
                &self.base.tiling,
                self.clone(),
                cx,
            ),
            input,
            tag: self.tag.clone(),
        })
    }

    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        // The codomain is a tag test, unrelated to the domain key, so there is no
        // domain↔codomain correlation to advertise — as for `VariantProject`.
        None
    }
}

struct VariantIsProducer {
    base: ProducerBase,
    /// The subscribed scrutinee producer.
    input: Box<dyn TileProducer>,
    tag: FieldKey,
}

impl TileProducer for VariantIsProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("scrutinee", &*self.input);
    }

    /// A test keeps every level of its scrutinee and changes only the values beneath them, so it
    /// cuts its answer at any level ([`get_impl`](Self::get_impl)).
    fn restates(&self) -> Restates {
        Restates::Every
    }

    /// Every key in is a key out, so the scrutinee is pulled at the projection, or whole where
    /// the scrutinee does not restate the projection's level, and the answer is cut to the
    /// projection after.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        // A test answers every position, so the scrutinee's levels, keys, groupings and
        // deletions stand as they are, and only its values change: each union value becomes
        // whether it carries the tag. A union of arm tiles holds levels inside its arms, but
        // its tags are one per row like a column's, which is all this reads.
        let projection = projection_guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let pulled = match projection.level() {
            Some(level) if self.input.restates().refuses(level) => Projection::Everything,
            _ => projection.clone(),
        };
        let mut tile = self.input.get(scrutinee_guard(&*self.input, &pulled));
        let values = tile.deepest_values_mut();
        // The arm records which rows carry the tag, so the test is a membership
        // check per position rather than a walk over the payloads.
        let (carried, rows): (BitSet, usize) = match &*values {
            Tile::Union(arms) => (
                arms.get(&self.tag)
                    .map(|arm| arm.rows.iter().copied().collect())
                    .unwrap_or_default(),
                arms.values()
                    .flat_map(|a| a.rows.iter().copied())
                    .max()
                    .map_or(0, |m| m + 1),
            ),
            other => panic!("VariantIs expects union values, got {other:?}"),
        };
        *values = Tile::Scalar(ColumnValue::Bools(
            (0..rows).map(|p| carried.contains(p)).collect(),
        ));
        tile.restrict_to(&projection, self.tiling());
        tile
    }

    fn forward_release(&self, guard: TileGuard) {
        assert!(
            guard.check_from(self.tiling()),
            "{guard:?} vs {:?}",
            self.tiling()
        );
        self.release_impl(TileGuard::flatten_or(vec![guard]));
    }

    fn release_impl(&self, released: TileGuard) {
        // A whole Boolean releases the whole union. Beneath collection levels a
        // Boolean cell normalizes to its enclosing key, shared with the input.
        let input = self.input.tiling();
        let upstream = match released {
            g if g.is_empty() => input.empty_guard(),
            g if g.is_universal() => input.universal_guard(),
            keys => keys,
        };
        self.input.release(upstream);
    }

    fn obsolete_guard(&self) -> TileGuard {
        let released = self.input.obsolete_guard();
        match released {
            TileGuard::Function(FunctionGuard::Domain(_)) => released,
            // A release inherited by the input can name part of a union payload. The
            // Boolean reports its tag and is relinquished only for whole shared rows.
            other => crate::interpreter::tiling::through_shared_levels(
                other,
                self.tiling().levels(),
                self.tiling(),
            ),
        }
    }
}

#[cfg(test)]
mod nested_projection_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{
        ProjectionSpyOp, assert_conforms, assert_conforms_beneath, two_levels_of_ints,
    };

    #[test]
    fn a_variant_wrap_beneath_two_levels_answers_a_projection_of_paths() {
        assert_conforms_beneath(|| {
            let (tile, tiling) = two_levels_of_ints();
            Arc::new(VariantWrap::new_at(
                Arc::new(ProjectionSpyOp::new(tile, tiling).0),
                FieldKey::Index(0),
                TagMap::from_arms(vec![(FieldKey::Index(0), Extent::Base(BaseType::Int))]),
                CurryLevel::new(2),
            ))
        });
    }

    #[test]
    fn a_wrapped_collection_payload_preserves_an_outer_projection() {
        let make = || {
            let (tile, tiling) = two_levels_of_ints();
            let level = CurryLevel::new(1);
            let payload_extent = tiling.values_at(level).extent();
            let op = Arc::new(VariantWrap::new_at(
                Arc::new(ProjectionSpyOp::new(tile, tiling).0),
                FieldKey::Index(0),
                TagMap::from_arms(vec![(FieldKey::Index(0), payload_extent)]),
                level,
            ));
            let intent = op.tiling().universal_guard();
            op.subscribe(intent, Box::new(|| {}), &mut SubscribeContext::new())
        };
        let tiling = make().tiling().clone();
        let projection = Projection::Keys {
            level: CurryLevel::OUTERMOST,
            keys: Predicate::point(Value::UInt(0)),
        };
        assert_conforms(make, projection.guard(&tiling));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{ReleaseSpy, TestTileProducer};

    /// A test operator that yields one fixed tile, so a `VariantProject`/union
    /// chain can be `subscribe`d and driven end-to-end.
    struct FixedOp {
        tile: Tile,
        tiling: Tiling,
    }

    impl TileOperator for FixedOp {
        // A test double holds no operator, and no session walks one.
        fn visit_inputs(&self, _visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {}
        fn tiling(&self) -> &Tiling {
            &self.tiling
        }
        fn subscribe(
            self: Arc<Self>,
            _intent_guard: TileGuard,
            _consumer: Box<dyn Consumer>,
            _cx: &mut SubscribeContext,
        ) -> Box<dyn TileProducer> {
            Box::new(TestTileProducer::new(
                self.tile.clone(),
                self.tiling.clone(),
            ))
        }
    }

    /// A collection of variants over `0..N`. A bare union holds one variant.
    fn union_stream(column: Tile, extent: Extent) -> FixedOp {
        let keys = Tile::from_uints((0..column.len() as u64).collect());
        FixedOp {
            tile: Tile::data_function(keys, Box::new(column), Predicate::True, BitSet::new()),
            tiling: Tiling::data_function(Extent::Base(BaseType::UInt), Tiling::cells(extent)),
        }
    }

    /// A mixed `[commit(Int) | abort(Unit)]` stream: positions 0,2 carry
    /// `commit`, position 1 carries `abort`.
    fn commit_abort_scrutinee() -> FixedOp {
        union_stream(
            Tile::positional_union(
                &[0, 1, 0],
                vec![
                    Tile::Scalar(ColumnValue::Ints(vec![10, 30])),
                    Tile::Scalar(ColumnValue::Units(1)),
                ],
            ),
            Extent::Union(TagMap::from_positional(vec![
                Extent::Base(BaseType::Int),
                Extent::Base(BaseType::Unit),
            ])),
        )
    }

    /// ``VariantProject(`commit)`` narrows to the tag-0 sub-domain (positions 0, 2)
    /// and reads back the arm-0 inner column `[10, 30]`.
    #[test]
    fn variant_project_commit_arm() {
        let scrut = Box::new(commit_abort_scrutinee());
        let op = Arc::new(VariantProject::new(
            Arc::new(*scrut),
            FieldKey::Index(0),
            Extent::Base(BaseType::Int),
        ));
        let mut cx = SubscribeContext::new();
        let mut producer =
            op.clone()
                .subscribe(op.tiling().universal_guard(), Box::new(|| {}), &mut cx);
        let tile = producer.read_in_pipeline(producer.tiling().universal_guard());

        let Tile::DataFunction {
            domain, codomain, ..
        } = tile
        else {
            panic!("expected Function, got {tile:?}");
        };
        assert_eq!(domain, Box::new(Tile::from_uints(vec![0, 2])));
        assert_eq!(*codomain, Tile::Scalar(ColumnValue::Ints(vec![10, 30])));
    }

    /// ``VariantProject(`abort)`` narrows to the tag-1 sub-domain (position 1) and
    /// reads back the (unit) arm-1 column.
    #[test]
    fn variant_project_abort_arm() {
        let scrut = Box::new(commit_abort_scrutinee());
        let op = Arc::new(VariantProject::new(
            Arc::new(*scrut),
            FieldKey::Index(1),
            Extent::Base(BaseType::Unit),
        ));
        let mut cx = SubscribeContext::new();
        let mut producer =
            op.clone()
                .subscribe(op.tiling().universal_guard(), Box::new(|| {}), &mut cx);
        let tile = producer.read_in_pipeline(producer.tiling().universal_guard());

        let Tile::DataFunction {
            domain, codomain, ..
        } = tile
        else {
            panic!("expected Function, got {tile:?}");
        };
        assert_eq!(domain, Box::new(Tile::from_uints(vec![1])));
        assert_eq!(*codomain, Tile::Scalar(ColumnValue::Units(1)));
    }

    /// **A tag the scrutinee's value does not carry projects empty**, and is not
    /// an error — the runtime half of variant width subtyping, and the reason
    /// `VariantProject` can be built against a wider declared arm set than any
    /// particular column happens to inhabit.
    ///
    /// The tile here is a ``{`abort}``-only column under a
    /// ``{`abort | `commit{Int}}`` tiling: the exact shape a width-subtype value
    /// has. Projecting `` `commit `` must yield an empty sub-domain, shaped by
    /// the projection's *declared*
    /// codomain (`Int`) so a downstream flat merge still has a like-for-like
    /// column to concatenate — an arm that cannot occur contributes nothing
    /// rather than breaking the fan-out.
    #[test]
    fn variant_project_of_an_absent_arm_is_empty_not_an_error() {
        let commit = FieldKey::Name("commit".into());
        let abort = FieldKey::Name("abort".into());
        // The column carries *only* `abort` — `commit` is absent, not empty.
        let scrutinee = union_stream(
            Tile::Union(TagMap::from_arms(vec![(
                abort.clone(),
                UnionArm::new(vec![0], Tile::Scalar(ColumnValue::Units(1))),
            )])),
            Extent::Union(TagMap::from_arms(vec![
                (commit.clone(), Extent::Base(BaseType::Int)),
                (abort, Extent::Base(BaseType::Unit)),
            ])),
        );

        let op = Arc::new(VariantProject::new(
            Arc::new(scrutinee),
            commit,
            Extent::Base(BaseType::Int),
        ));
        let mut cx = SubscribeContext::new();
        let mut producer =
            op.clone()
                .subscribe(op.tiling().universal_guard(), Box::new(|| {}), &mut cx);
        let out = producer.read_in_pipeline(producer.tiling().universal_guard());

        let Tile::DataFunction {
            domain, codomain, ..
        } = out
        else {
            panic!("expected Function, got {out:?}");
        };
        assert_eq!(domain, Box::new(Tile::from_uints(vec![])));
        assert_eq!(
            *codomain,
            Tile::Scalar(ColumnValue::Ints(vec![])),
            "the empty values are shaped by the declared arm extent (Int), not \
             by the tag that happened to be present"
        );
    }

    /// The full fan-out: two `VariantProject` arms over the same scrutinee,
    /// flat-unioned, re-total the disjoint tag partitions back to the full
    /// `0..N` position range in order. Uses same-extent arms (both `Int`) so no
    /// per-arm `map` is needed to reconcile codomains — this isolates the
    /// restrict+project+union re-totaling mechanism.
    #[test]
    fn variant_elim_fanout_re_totals() {
        // tags [0,1,0,1] → commit(10), abort'(20), commit(30), abort'(40),
        // with both arms carrying Int so the union codomain is uniform.
        let scrutinee = || {
            union_stream(
                Tile::positional_union(
                    &[0, 1, 0, 1],
                    vec![
                        Tile::Scalar(ColumnValue::Ints(vec![10, 30])),
                        Tile::Scalar(ColumnValue::Ints(vec![20, 40])),
                    ],
                ),
                Extent::Union(TagMap::from_positional(vec![
                    Extent::Base(BaseType::Int),
                    Extent::Base(BaseType::Int),
                ])),
            )
        };

        let arm0: Arc<dyn TileOperator> = Arc::new(VariantProject::new(
            Arc::new(scrutinee()),
            FieldKey::Index(0),
            Extent::Base(BaseType::Int),
        ));
        let arm1: Arc<dyn TileOperator> = Arc::new(VariantProject::new(
            Arc::new(scrutinee()),
            FieldKey::Index(1),
            Extent::Base(BaseType::Int),
        ));

        let union = Arc::new(UnionOperator::new_flat(
            vec![arm0, arm1],
            Extent::Base(BaseType::Int),
        ));
        let mut cx = SubscribeContext::new();
        let mut producer =
            union
                .clone()
                .subscribe(union.tiling().universal_guard(), Box::new(|| {}), &mut cx);
        let out = producer.read_in_pipeline(producer.tiling().universal_guard());

        let Tile::DataFunction {
            domain, codomain, ..
        } = out
        else {
            panic!("expected Function, got {out:?}");
        };
        // Disjoint tag partitions {0,2} and {1,3} re-total to the full 0..4 range,
        // sorted by position, with each position's arm value.
        assert_eq!(domain, Box::new(Tile::from_uints(vec![0, 1, 2, 3])));
        assert_eq!(
            *codomain,
            Tile::Scalar(ColumnValue::Ints(vec![10, 20, 30, 40]))
        );
    }

    /// **Outer-binder alignment.** Over a variant *stream* keyed by an explicit
    /// (non-`0..N`) domain, `VariantProject` keeps the real domain keys, so the
    /// projected payload co-iterates by key with the outer element under a
    /// `Zip` (the `⟨id, x.f ≫ variant_project(cᵢ)⟩` shape). This is the
    /// mechanism the outer-binder arm `λ (x, wᵢ) → eᵢ` relies on; the `Zip`
    /// inner-joins on the shared keys, so the outer arm need not be pre-restricted.
    #[test]
    fn variant_project_stream_preserves_keys_and_zips() {
        // A union stream over arbitrary UInt keys [10, 11, 12]: commit(100),
        // abort, commit(120). The explicit keys (not 0..N) prove real-key
        // preservation.
        let union_stream_tile = Tile::data_function(
            Tile::from_uints(vec![10, 11, 12]),
            Box::new(Tile::positional_union(
                &[0, 1, 0],
                vec![
                    Tile::Scalar(ColumnValue::Ints(vec![100, 120])),
                    Tile::Scalar(ColumnValue::Units(1)),
                ],
            )),
            Predicate::True,
            BitSet::new(),
        );
        let union_stream_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::cells(Extent::Union(TagMap::from_positional(vec![
                Extent::Base(BaseType::Int),
                Extent::Base(BaseType::Unit),
            ]))),
        );

        // ``VariantProject(`commit)`` keeps the *actual* keys 10 and 12.
        let vp = VariantProject::new(
            Arc::new(FixedOp {
                tile: union_stream_tile.clone(),
                tiling: union_stream_tiling.clone(),
            }),
            FieldKey::Index(0),
            Extent::Base(BaseType::Int),
        );
        assert_eq!(
            vp.tiling(),
            &Tiling::data_function(
                Extent::Base(BaseType::UInt),
                Tiling::Scalar(Extent::Base(BaseType::Int))
            )
        );

        // The outer element stream (e.g. `x.time`) over the *same* keys.
        let outer_tile = Tile::data_function(
            Tile::from_uints(vec![10, 11, 12]),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![1, 2, 3]))),
            Predicate::True,
            BitSet::new(),
        );
        let outer_tiling = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );

        // ⟨outer, x.decision ≫ variant_project(`commit)⟩ — the Zip joins
        // the full outer collection with the tag-restricted payload on shared keys.
        let ops: Vec<Arc<dyn TileOperator>> = vec![
            Arc::new(FixedOp {
                tile: outer_tile,
                tiling: outer_tiling,
            }),
            Arc::new(vp),
        ];
        let fan = Arc::new(Zip::new_at(
            (0..2).map(crate::interpreter::tuple_field).collect(),
            ops,
            CurryLevel::new(1),
        ));
        let mut cx = SubscribeContext::new();
        let mut producer =
            fan.clone()
                .subscribe(fan.tiling().universal_guard(), Box::new(|| {}), &mut cx);
        let out = producer.read_in_pipeline(producer.tiling().universal_guard());

        let Tile::DataFunction {
            domain, codomain, ..
        } = out
        else {
            panic!("expected Function, got {out:?}");
        };
        // Only the commit keys survive the join, aligned by key: (time, payload)
        // = (1, 100) at key 10 and (3, 120) at key 12.
        assert_eq!(domain, Box::new(Tile::from_uints(vec![10, 12])));
        let Tile::Record { fields, .. } = *codomain else {
            panic!("expected Record values, got {codomain:?}");
        };
        assert_eq!(fields["_0"], Tile::Scalar(ColumnValue::Ints(vec![1, 3])));
        assert_eq!(
            fields["_1"],
            Tile::Scalar(ColumnValue::Ints(vec![100, 120]))
        );
    }

    /// A partial domain release forwards to the scrutinee. The projection is
    /// **key-preserving** — output key `d` is scrutinee key `d`, and no output
    /// key past `d` reads a scrutinee key at or below it — so "never asked for
    /// keys ≤ w again" says the same thing on both sides. It narrows the domain
    /// rather than preserving it, unlike
    /// [`variant_wrap_forwards_a_partial_domain_release_to_its_payload`], and
    /// that is what a *count*-based guard would turn on; a domain guard is over
    /// keys, so it forwards verbatim.
    ///
    /// This is what lets a projection sit inside an induction writer body, whose
    /// driver reclaims the prefix it has consumed.
    #[test]
    fn variant_project_forwards_a_partial_domain_release_to_its_scrutinee() {
        let scrut_tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::cells(Extent::Union(TagMap::from_arms(vec![(
                FieldKey::Index(0),
                Extent::Base(BaseType::Int),
            )]))),
        );
        let (spy, released) = ReleaseSpy::new(
            Tile::data_function(
                Tile::from_uints(vec![0, 1]),
                Box::new(Tile::Union(TagMap::from_arms(vec![(
                    FieldKey::Index(0),
                    UnionArm::new(vec![0, 1], Tile::Scalar(ColumnValue::Ints(vec![10, 20]))),
                )]))),
                Predicate::False,
                BitSet::new(),
            ),
            scrut_tiling.clone(),
        );
        let out_tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let producer = VariantProjectProducer {
            base: ProducerBase::unowned(VariantProjectProducer::alloc_id(), &out_tiling),
            input: Box::new(spy),
            tag: FieldKey::Index(0),
            payload_extent: Extent::Base(BaseType::Int),
            level: CurryLevel::innermost_of(&out_tiling),
            empty_level: None,
        };

        let prefix = TileGuard::Function(FunctionGuard::Domain(Predicate::at_or_below(
            Value::UInt(0),
        )));
        producer.release(prefix.clone());

        assert_eq!(
            released
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .as_slice(),
            &[prefix],
            "a domain release must reach the scrutinee unchanged"
        );
    }

    /// The variant `{`none | `some{0..2 ⤇ Int}}` over a collection payload.
    fn some_of_a_collection() -> TagMap<Extent> {
        TagMap::from_arms(vec![
            (FieldKey::Name("none".into()), Extent::Base(BaseType::Unit)),
            (
                FieldKey::Name("some".into()),
                Extent::Function {
                    domain: Box::new(Extent::uint_range(2)),
                    codomain: Box::new(Extent::Base(BaseType::Int)),
                },
            ),
        ])
    }

    /// The collection `{0 ↦ 10}`, its key `1` still to come.
    fn growing_collection() -> Tile {
        Tile::data_function(
            Tile::from_uints(vec![0]),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![10]))),
            Predicate::False,
            BitSet::new(),
        )
    }

    #[test]
    fn materialized_wrap_keeps_only_readable_payloads_and_preserves_settlement() {
        let tag = FieldKey::Name("Sale".into());
        let int = Extent::Base(BaseType::Int);
        let record = Extent::Record([("sku".into(), int.clone()), ("qty".into(), int)].into());
        let input_tiling =
            Tiling::data_function(Extent::Base(BaseType::UInt), Tiling::cells(record.clone()));
        let tile = Tile::data_function(
            Tile::from_uints(vec![8, 9]),
            Box::new(Tile::Record {
                fields: [
                    ("sku".into(), Tile::from_ints(vec![15, 16])),
                    ("qty".into(), Tile::from_ints(vec![3])),
                ]
                .into(),
                absent: [("qty".into(), [0].into_iter().collect())].into(),
            }),
            Predicate::True,
            BitSet::new(),
        );
        let op = Arc::new(VariantWrap::new_at(
            Arc::new(FixedOp {
                tile,
                tiling: input_tiling,
            }),
            tag.clone(),
            TagMap::from_arms(vec![(tag.clone(), record)]),
            CurryLevel::new(1),
        ));
        let reader = op.clone().subscribe(
            op.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        let Tile::DataFunction {
            domain,
            codomain,
            domain_predicate,
            ..
        } = reader.get(op.tiling().universal_guard())
        else {
            panic!("expected keyed variant rows")
        };
        assert_eq!(*domain, Tile::from_uints(vec![9]));
        assert_eq!(
            codomain.value_at(0),
            Some(Value::Union {
                tag,
                inner: Box::new(Value::Record(
                    [
                        ("sku".into(), Value::Int(16)),
                        ("qty".into(), Value::Int(3))
                    ]
                    .into()
                ))
            })
        );
        assert!(domain_predicate.contains(&Value::UInt(8)));
    }

    #[test]
    fn a_bare_tag_for_an_empty_collection_disappears_only_on_whole_release() {
        let some = FieldKey::Name("some".into());
        let arms = some_of_a_collection();
        let empty =
            Constant::from_bindings(Value::Function(vec![]), arms.get(&some).unwrap().clone());
        let wrapped =
            VariantWrap::new_at(Arc::new(empty), some.clone(), arms, CurryLevel::OUTERMOST);
        let tag = Arc::new(VariantIs::new(Arc::new(wrapped), some));
        let whole = tag.tiling().universal_guard();
        let reader = tag.subscribe(whole.clone(), Box::new(|| {}), &mut SubscribeContext::new());
        reader.release(reader.tiling().empty_guard());
        assert_eq!(
            reader.get(whole.clone()).as_single(),
            Some(Value::Bool(true))
        );
        reader.release(whole.clone());
        assert_eq!(reader.get(whole), reader.tiling().empty_tile());
    }

    /// A payload row whose fields have all arrived is whole once held, so the wrap delivers it
    /// although the input's statement does not name its key yet. The operator keeps no state, so a
    /// row it holds back until a statement names it is lost where no statement ever does, as for a
    /// memo row whose parts arrived in separate deliveries.
    #[test]
    fn materialized_wrap_delivers_a_held_whole_payload_the_input_has_not_stated() {
        let tag = FieldKey::Name("Sale".into());
        let int = Extent::Base(BaseType::Int);
        let record = Extent::Record([("sku".into(), int.clone()), ("qty".into(), int)].into());
        let input_tiling =
            Tiling::data_function(Extent::Base(BaseType::UInt), Tiling::cells(record.clone()));
        let tile = Tile::data_function(
            Tile::from_uints(vec![8, 9]),
            Box::new(Tile::Record {
                fields: [
                    ("sku".into(), Tile::from_ints(vec![15, 16])),
                    ("qty".into(), Tile::from_ints(vec![3, 4])),
                ]
                .into(),
                absent: Default::default(),
            }),
            Predicate::False,
            BitSet::new(),
        );
        let op = Arc::new(VariantWrap::new_at(
            Arc::new(FixedOp {
                tile,
                tiling: input_tiling,
            }),
            tag,
            TagMap::from_arms(vec![(FieldKey::Name("Sale".into()), record)]),
            CurryLevel::new(1),
        ));
        let reader = op.clone().subscribe(
            op.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        let Tile::DataFunction { domain, .. } = reader.get(op.tiling().universal_guard()) else {
            panic!("expected keyed variant rows")
        };
        assert_eq!(
            *domain,
            Tile::from_uints(vec![8, 9]),
            "both rows hold every field, so both are whole"
        );
    }

    /// A payload row missing a field is not whole, so the wrap holds it back while it delivers a
    /// row whose fields have all arrived, neither stated by the input.
    #[test]
    fn materialized_wrap_holds_back_a_payload_missing_a_field() {
        let tag = FieldKey::Name("Sale".into());
        let int = Extent::Base(BaseType::Int);
        let record = Extent::Record([("sku".into(), int.clone()), ("qty".into(), int)].into());
        let input_tiling =
            Tiling::data_function(Extent::Base(BaseType::UInt), Tiling::cells(record.clone()));
        let tile = Tile::data_function(
            Tile::from_uints(vec![8, 9]),
            Box::new(Tile::Record {
                fields: [
                    ("sku".into(), Tile::from_ints(vec![15, 16])),
                    ("qty".into(), Tile::from_ints(vec![4])),
                ]
                .into(),
                absent: [("qty".into(), BitSet::from_iter([0]))].into(),
            }),
            Predicate::False,
            BitSet::new(),
        );
        let op = Arc::new(VariantWrap::new_at(
            Arc::new(FixedOp {
                tile,
                tiling: input_tiling,
            }),
            tag,
            TagMap::from_arms(vec![(FieldKey::Name("Sale".into()), record)]),
            CurryLevel::new(1),
        ));
        let reader = op.clone().subscribe(
            op.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        let Tile::DataFunction { domain, .. } = reader.get(op.tiling().universal_guard()) else {
            panic!("expected keyed variant rows")
        };
        assert_eq!(*domain, Tile::from_uints(vec![9]), "row 8 lacks `qty`");
    }

    /// **A collection payload is wrapped as it arrives.** The arm holds it as a level, so the
    /// wrap delivers the keys it has with the tag, rather than holding the value back until the
    /// collection is complete as a materialized cell would have to.
    #[test]
    fn a_collection_payload_is_wrapped_while_it_grows() {
        let some = FieldKey::Name("some".into());
        let extents = some_of_a_collection();
        let payload_tiling = Tiling::from_extent(extents.get(&some).unwrap());
        let op = Arc::new(VariantWrap::new_at(
            Arc::new(FixedOp {
                tile: growing_collection(),
                tiling: payload_tiling,
            }),
            some.clone(),
            extents,
            CurryLevel::OUTERMOST,
        ));
        assert!(matches!(op.tiling(), Tiling::Union(_)), "{}", op.tiling());
        let mut cx = SubscribeContext::new();
        let producer =
            op.clone()
                .subscribe(op.tiling().universal_guard(), Box::new(|| {}), &mut cx);
        let tile = producer.get(producer.tiling().universal_guard());
        let Some((tag, arm, slot)) = tile.union_arm_at(0) else {
            panic!("the wrapped value's one row carries a tag: {tile:?}");
        };
        assert_eq!((tag, slot), (&some, 0));
        assert_eq!(
            arm.tile,
            growing_collection(),
            "the payload is its own level, unopened"
        );
        assert!(!tile.is_terminal(), "the collection is still growing");
    }

    /// **A projection hands out an arm's level as it is.** Projecting one variant value is
    /// applying the projection to it, so the payload is the output, with nothing opened or
    /// copied.
    #[test]
    fn projecting_a_collection_arm_hands_out_its_level() {
        let some = FieldKey::Name("some".into());
        let extents = some_of_a_collection();
        let tiling = Tiling::from_extent(&Extent::Union(extents.clone()));
        let tile = Tile::Union(TagMap::from_arms(vec![
            (
                FieldKey::Name("none".into()),
                UnionArm {
                    rows: Vec::new(),
                    tile: Tile::Scalar(ColumnValue::Units(0)),
                },
            ),
            (
                some.clone(),
                UnionArm {
                    rows: vec![0],
                    tile: growing_collection(),
                },
            ),
        ]));
        let op = Arc::new(VariantProject::new(
            Arc::new(FixedOp { tile, tiling }),
            some.clone(),
            extents.get(&some).unwrap().clone(),
        ));
        let mut cx = SubscribeContext::new();
        let producer =
            op.clone()
                .subscribe(op.tiling().universal_guard(), Box::new(|| {}), &mut cx);
        assert_eq!(
            producer.get(producer.tiling().universal_guard()),
            growing_collection()
        );
    }

    #[test]
    fn releasing_one_item_in_a_collection_arm_leaves_its_sibling_readable() {
        let some = FieldKey::Name("some".into());
        let arms = some_of_a_collection();
        let extent = arms.get(&some).unwrap().clone();
        let collection = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::from_ints(vec![10, 11])),
            Predicate::True,
            BitSet::new(),
        );
        let payload = Arc::new(Constant::collection(
            collection,
            Tiling::from_extent(&extent),
        ));
        let wrap = Arc::new(VariantWrap::new_at(
            payload,
            some.clone(),
            arms,
            CurryLevel::OUTERMOST,
        ));
        let project = Arc::new(VariantProject::new(wrap, some, extent));
        let whole = project.tiling().universal_guard();
        let mut reader =
            project.subscribe(whole.clone(), Box::new(|| {}), &mut SubscribeContext::new());
        let first = TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(0))));
        reader.release(first.clone());
        assert_eq!(reader.obsolete_guard(), first);
        assert!(reader.base().local_release.get().is_none());
        reader.visit_input_producers(&mut |_, wrap| {
            assert!(wrap.base().local_release.get().is_none());
            wrap.visit_input_producers(&mut |_, payload| {
                assert_eq!(payload.obsolete_guard(), first)
            });
        });
        let mut remaining = reader.read_in_pipeline(whole);
        remaining.compact();
        assert_eq!(
            remaining.paths_at(CurryLevel::OUTERMOST),
            [vec![Value::UInt(1)]]
        );
        assert_eq!(remaining.deepest_values(), &Tile::from_ints(vec![11]));
    }

    #[test]
    fn a_partial_release_of_a_bare_constant_arm_leaves_the_other_item() {
        let some = FieldKey::Name("some".into());
        let arms = some_of_a_collection();
        let extent = arms.get(&some).unwrap().clone();
        let collection = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::from_ints(vec![10, 11])),
            Predicate::True,
            BitSet::new(),
        );
        let layout = arms.map(|_, extent| Tiling::from_extent(extent));
        let constant = Constant::collection(
            wrap_variant_tile(collection, &some, &layout),
            Tiling::Union(layout),
        );
        let project = Arc::new(VariantProject::new(Arc::new(constant), some, extent));
        let all = project.tiling().universal_guard();
        let reader = project.subscribe(all.clone(), Box::new(|| {}), &mut SubscribeContext::new());
        reader.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::point(Value::UInt(0)),
        )));
        let mut rest = reader.get(all);
        rest.compact();
        assert_eq!(rest.paths_at(CurryLevel::OUTERMOST), [vec![Value::UInt(1)]]);
        assert_eq!(rest.deepest_values(), &Tile::from_ints(vec![11]));
    }

    #[test]
    fn retiring_a_bare_wrapped_payload_retires_only_its_active_tag() {
        let some = FieldKey::Name("some".into());
        let arms = some_of_a_collection();
        let payload =
            Constant::from_bindings(Value::Function(vec![]), arms.get(&some).unwrap().clone());
        let wrap = Arc::new(VariantWrap::new_at(
            Arc::new(payload),
            some.clone(),
            arms,
            CurryLevel::OUTERMOST,
        ));
        let all = wrap.tiling().universal_guard();
        let Tiling::Union(arms) = wrap.tiling() else {
            unreachable!()
        };
        let active = TileGuard::Union(arms.map(|tag, layout| {
            if tag == &some {
                layout.universal_guard()
            } else {
                layout.empty_guard()
            }
        }));
        let reader = wrap.subscribe(all.clone(), Box::new(|| {}), &mut SubscribeContext::new());
        assert!(reader.get(all.clone()).union_arm_at(0).is_some());
        reader.release(active.clone());
        assert_eq!(reader.obsolete_guard(), active);
        assert!(reader.get(all).union_arm_at(0).is_none());
    }

    /// `VariantWrap` is domain-preserving, so output position `d` is payload
    /// position `d` and a **partial** domain release forwards verbatim. This is
    /// the shape a writer's decision stream has: the commit operator releases
    /// one committed position at a time, and if the wrap swallows that, the
    /// payload keeps producing the released position and the wrap hands it back
    /// — the one thing a release forbids.
    #[test]
    fn variant_wrap_forwards_a_partial_domain_release_to_its_payload() {
        let commit = FieldKey::Name("commit".into());
        let payload_tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (spy, released) = ReleaseSpy::new(
            Tile::data_function(
                Tile::from_uints(vec![0, 1]),
                Box::new(Tile::Scalar(ColumnValue::Ints(vec![10, 20]))),
                Predicate::False,
                BitSet::new(),
            ),
            payload_tiling.clone(),
        );
        let out_tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::cells(Extent::Union(TagMap::from_arms(vec![(
                commit.clone(),
                Extent::Base(BaseType::Int),
            )]))),
        );
        let producer = VariantWrapProducer {
            level: CurryLevel::new(1),
            base: ProducerBase::unowned(VariantWrapProducer::alloc_id(), &out_tiling),
            input: Box::new(spy),
            tag: commit.clone(),
        };

        let prefix = TileGuard::Function(FunctionGuard::Domain(Predicate::at_or_below(
            Value::UInt(0),
        )));
        producer.release(prefix.clone());

        assert_eq!(
            released
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .as_slice(),
            &[prefix],
            "a domain release must reach the payload unchanged, not be swallowed \
             as a whole-input read would"
        );
    }
}

/// How a constant is pulled in a morsel pipeline: a list literal is the function operand of a
/// `map`, looked up at the keys of the morsel, and a function value is a scalar read whole.
#[cfg(test)]
mod projection_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{
        int_entries, ints_by_position, keys_between,
    };
    use crate::interpreter::{BaseType, FunctionGuard};

    /// The constant the literal `[10, 20, 30, 40, 50]` denotes.
    fn list_literal() -> ConstantProducer {
        let tile = ints_by_position(&[10, 20, 30, 40, 50], true);
        let tiling = Tiling::data_function(
            Extent::uint_range(5),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        ConstantProducer {
            base: ProducerBase::unowned(ConstantProducer::alloc_id(), &tiling),
            operator: Arc::new(Constant::collection(tile, tiling)),
        }
    }

    fn completeness(tile: &Tile) -> Predicate {
        let Tile::DataFunction {
            domain_predicate, ..
        } = tile
        else {
            panic!("a collection, got {tile:?}")
        };
        domain_predicate.clone()
    }

    /// Each worker's `map` looks the literal up at its own morsel, and the morsels together read
    /// the whole table.
    #[test]
    fn a_list_literal_answers_the_morsel_it_is_looked_up_at() {
        let mut literal = list_literal();
        let first = literal.read_in_pipeline(keys_between(0, 2));
        assert_eq!(int_entries(&first), [(0, 10), (1, 20), (2, 30)]);
        let TileGuard::Function(FunctionGuard::Domain(morsel)) = keys_between(0, 2) else {
            unreachable!("a morsel is a domain guard")
        };
        assert_eq!(
            completeness(&first),
            morsel,
            "the literal is decided in full, so the morsel is complete"
        );
        literal.release(keys_between(0, 2));
        let rest = literal.read_in_pipeline(keys_between(3, 9));
        assert_eq!(int_entries(&rest), [(3, 40), (4, 50)]);
    }

    /// A lookup of scattered keys, as a `map` over a stream whose positions are not contiguous
    /// makes it, answers those keys and no others.
    #[test]
    fn scattered_keys_are_answered_alone() {
        let mut literal = list_literal();
        let scattered = Predicate::point(Value::UInt(1)).union(&Predicate::point(Value::UInt(4)));
        let tile = literal.read_in_pipeline(TileGuard::Function(FunctionGuard::Domain(scattered)));
        assert_eq!(int_entries(&tile), [(1, 20), (4, 50)]);
    }

    #[test]
    fn a_released_key_is_not_answered_inside_a_projection() {
        let mut literal = list_literal();
        literal.release(keys_between(1, 1));
        let tile = literal.read_in_pipeline(keys_between(0, 2));
        assert_eq!(int_entries(&tile), [(0, 10), (2, 30)]);
    }

    /// A function value, such as the `x ↦ x + 1` a `map` applies, is one position: the whole value
    /// or nothing, and a release retires it.
    #[test]
    fn a_scalar_constant_is_read_whole_or_not_at_all() {
        let tiling = Tiling::cells(Extent::Base(BaseType::Int));
        let mut seven = ConstantProducer {
            base: ProducerBase::unowned(ConstantProducer::alloc_id(), &tiling),
            operator: Arc::new(Constant::new(Value::Int(7), Extent::Base(BaseType::Int))),
        };
        assert_eq!(
            seven.read_in_pipeline(tiling.universal_guard()),
            Tile::Scalar(ColumnValue::Ints(vec![7]))
        );
        seven.release(tiling.universal_guard());
        assert_eq!(
            seven.read_in_pipeline(tiling.empty_guard()),
            tiling.empty_tile()
        );
    }

    #[test]
    fn nothing_names_no_keys_of_a_collection() {
        let literal = list_literal();
        let nothing = literal.tiling().empty_guard();
        assert_eq!(literal.get(nothing), literal.tiling().empty_tile());
    }
}

/// The variant operators as a `match` over a decision stream uses them: a payload stream is
/// wrapped into a tagged stream (`commit(w)`), the tags are tested (`variant_is`), and each arm
/// projects its payload back out (`variant_project`). A worker pulls each at one morsel.
#[cfg(test)]
mod variant_projection_tests {
    use super::*;
    use crate::ccl::TagMap;
    use crate::interpreter::BaseType;
    use crate::interpreter::tile_operators::test_helpers::{
        GuardLog, ProjectionSpy, assert_conforms, ints_by_position, keys_between,
    };
    use std::sync::{Mutex, mpsc};

    const ROWS: u64 = 8;

    fn commit() -> FieldKey {
        FieldKey::Name("commit".into())
    }

    fn abort() -> FieldKey {
        FieldKey::Name("abort".into())
    }

    /// ``{`commit{Int} | `abort}``, the decision a writer's body answers.
    fn decision_extent() -> Extent {
        Extent::Union(TagMap::from_arms(vec![
            (commit(), Extent::Base(BaseType::Int)),
            (abort(), Extent::Base(BaseType::Unit)),
        ]))
    }

    fn decisions_tiling() -> Tiling {
        Tiling::data_function(Extent::uint_range(ROWS), Tiling::cells(decision_extent()))
    }

    /// `commit(w) for w in ws`: a payload stream wrapped as the `commit` arm.
    fn wrapped_payloads() -> (VariantWrapProducer, GuardLog) {
        let payload_tiling = Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let values: Vec<i64> = (0..ROWS as i64).map(|i| 10 * i).collect();
        let (payloads, pulled, _) =
            ProjectionSpy::new(ints_by_position(&values, true), payload_tiling);
        (
            VariantWrapProducer {
                level: CurryLevel::new(1),
                base: ProducerBase::unowned(VariantWrapProducer::alloc_id(), &decisions_tiling()),
                input: Box::new(payloads),
                tag: commit(),
            },
            pulled,
        )
    }

    fn keys(tile: &Tile) -> Tile {
        let Tile::DataFunction { domain, .. } = tile else {
            panic!("a collection, got {tile:?}")
        };
        *domain.clone()
    }

    #[test]
    fn wrapping_and_projecting_a_sum_follow_only_the_selected_layout() {
        let int = Extent::Base(BaseType::Int);
        let sum = Tiling::Aggregation {
            kind: crate::ccl::AggregateKind::Sum,
            accumulator: Box::new(Tiling::cells(int.clone())),
        };
        for sibling in [
            Tiling::cells(int.clone()),
            Tiling::data_function(Extent::uint_range(1), Tiling::cells(int.clone())),
        ] {
            // The constructor receives extents. A declared integer is a materialized
            // cell even when its producer is a running sum and its sibling is a collection.
            let sum_input = Arc::new(Constant::collection(sum.empty_at_no_rows(), sum.clone()));
            let wrapper = VariantWrap::new_at(
                sum_input,
                commit(),
                TagMap::from_arms(vec![(commit(), int.clone()), (abort(), sibling.extent())]),
                CurryLevel::OUTERMOST,
            );
            let Tiling::Union(arms) = wrapper.tiling() else {
                panic!("expected union layout")
            };
            assert_eq!(arms.get(&commit()), Some(&Tiling::cells(int.clone())));
            for selected in [sum.clone(), Tiling::cells(int.clone())] {
                for terminal in [false, true] {
                    let payload = Tile::Aggregation {
                        kind: crate::ccl::AggregateKind::Sum,
                        accumulator: Box::new(Tile::from_ints(vec![3])),
                        terminal: vec![terminal],
                    };
                    let union = Tiling::Union(TagMap::from_arms(vec![
                        (commit(), selected.clone()),
                        (abort(), sibling.clone()),
                    ]));
                    let (input, _, _) = ProjectionSpy::new(payload.clone(), sum.clone());
                    let wrap = VariantWrapProducer {
                        level: CurryLevel::OUTERMOST,
                        base: ProducerBase::unowned(VariantWrapProducer::alloc_id(), &union),
                        input: Box::new(input),
                        tag: commit(),
                    };
                    let wrapped = wrap.get(union.universal_guard());
                    let Tile::Union(arms) = &wrapped else {
                        panic!("expected a union")
                    };
                    let available = selected == sum || terminal;
                    assert_eq!(!arms.get(&commit()).unwrap().rows.is_empty(), available);
                    let project = VariantProject::new(
                        Arc::new(Constant::collection(wrapped.clone(), union.clone())),
                        commit(),
                        int.clone(),
                    );
                    assert_eq!(project.tiling(), &selected);
                    let (input, _, _) = ProjectionSpy::new(wrapped, union);
                    let reader = VariantProjectProducer {
                        base: ProducerBase::unowned(
                            VariantProjectProducer::alloc_id(),
                            project.tiling(),
                        ),
                        input: Box::new(input),
                        tag: commit(),
                        payload_extent: int.clone(),
                        level: None,
                        empty_level: Some(selected.empty_at_no_rows()),
                    };
                    let answer = reader.get(selected.universal_guard());
                    assert_eq!(
                        answer,
                        if selected == sum {
                            payload
                        } else if terminal {
                            Tile::from_ints(vec![3])
                        } else {
                            Tile::from_ints(vec![])
                        }
                    );
                }
            }
        }
    }

    #[test]
    fn bare_and_record_payloads_wait_for_aggregate_completion() {
        for record in [false, true] {
            for complete in [false, true] {
                let mut input_tiling = Tiling::Aggregation {
                    kind: crate::ccl::AggregateKind::Sum,
                    accumulator: Box::new(Tiling::cells(Extent::Base(BaseType::Int))),
                };
                let mut payload = Tile::Aggregation {
                    kind: crate::ccl::AggregateKind::Sum,
                    accumulator: Box::new(Tile::Scalar(ColumnValue::Ints(vec![7]))),
                    terminal: vec![complete],
                };
                if record {
                    input_tiling = Tiling::Record(HashMap::from([("value".into(), input_tiling)]));
                    payload = Tile::record(HashMap::from([("value".into(), payload)]));
                }
                let extent = input_tiling.extent();
                let arms = TagMap::from_arms(vec![(commit(), extent)]);
                let output = Tiling::cells(Extent::Union(arms.clone()));
                let (input, _, _) = ProjectionSpy::new(payload, input_tiling);
                let wrap = VariantWrapProducer {
                    level: CurryLevel::new(0),
                    base: ProducerBase::unowned(VariantWrapProducer::alloc_id(), &output),
                    input: Box::new(input),
                    tag: commit(),
                };
                assert_eq!(
                    wrap.get(output.universal_guard()).is_terminal(),
                    complete,
                    "record={record}, complete={complete}"
                );
            }
        }
    }

    /// Both collection payloads stream in their arm. Row 0 is complete; row 1 keeps its
    /// partial payload without a completeness claim.
    #[test]
    fn an_open_collection_payload_streams_without_stating_its_row_complete() {
        let tiling = |outer: u64| {
            Tiling::data_function(
                Extent::uint_range(outer),
                Tiling::data_function(
                    Extent::uint_range(4),
                    Tiling::cells(Extent::Base(BaseType::Int)),
                ),
            )
        };
        let payload = Tile::grouped(
            vec![0, 2],
            Tile::Scalar(ColumnValue::UInts(vec![0, 1, 0])),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![1, 2, 3]))),
            Predicate::False,
            BitSet::new(),
        );
        let rows = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(payload.clone()),
            Predicate::exactly(&[Value::UInt(0)]),
            BitSet::new(),
        );
        let (collections, _, _) = ProjectionSpy::new(rows, tiling(2));
        let payload_tiling = tiling(2).values_at(CurryLevel::new(1)).clone();
        let out_tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::Union(TagMap::from_arms(vec![(commit(), payload_tiling)])),
        );
        let mut wrap = VariantWrapProducer {
            level: CurryLevel::new(1),
            base: ProducerBase::unowned(VariantWrapProducer::alloc_id(), &out_tiling),
            input: Box::new(collections),
            tag: commit(),
        };
        let tile = wrap.read_in_pipeline(out_tiling.universal_guard());
        assert_eq!(keys(&tile), Tile::Scalar(ColumnValue::UInts(vec![0, 1])));
        let Tile::DataFunction {
            domain_predicate,
            codomain,
            ..
        } = &tile
        else {
            panic!("a collection, got {tile:?}")
        };
        assert!(
            domain_predicate.contains_path(&[Value::UInt(0)])
                && !domain_predicate.contains_path(&[Value::UInt(1)]),
            "only row 0 is complete: {domain_predicate:?}"
        );
        let Tile::Union(arms) = &**codomain else {
            panic!("collection payloads remain arm tiles: {codomain:?}")
        };
        let arm = arms.get(&commit()).unwrap();
        assert_eq!(arm.rows, vec![0, 1]);
        assert_eq!(
            arm.tile, payload,
            "both payloads retain their known elements"
        );
    }

    /// A record payload is wrapped only once every field has arrived: an operand with no answer
    /// yet leaves its field empty beside a full sibling, and the wrap answers nothing.
    #[test]
    fn a_record_payload_with_a_field_not_arrived_wraps_nothing() {
        let fields = |b: Vec<i64>| {
            Tile::record(HashMap::from([
                (SmolStr::new("a"), Tile::Scalar(ColumnValue::Ints(vec![1]))),
                (SmolStr::new("b"), Tile::Scalar(ColumnValue::Ints(b))),
            ]))
        };
        let record = Extent::Record(
            [("a", BaseType::Int), ("b", BaseType::Int)]
                .into_iter()
                .map(|(name, base)| (SmolStr::new(name), Extent::Base(base)))
                .collect(),
        );
        let out_tiling = Tiling::cells(Extent::Union(TagMap::from_arms(vec![(
            commit(),
            record.clone(),
        )])));
        for (b, wrapped) in [(vec![], false), (vec![2], true)] {
            let payload_tiling = Tiling::Record(HashMap::from(["a", "b"].map(|name| {
                (
                    SmolStr::new(name),
                    Tiling::cells(Extent::Base(BaseType::Int)),
                )
            })));
            let (payload, _, _) = ProjectionSpy::new(fields(b), payload_tiling);
            let mut wrap = VariantWrapProducer {
                level: CurryLevel::OUTERMOST,
                base: ProducerBase::unowned(VariantWrapProducer::alloc_id(), &out_tiling),
                input: Box::new(payload),
                tag: commit(),
            };
            let tile = wrap.read_in_pipeline(out_tiling.universal_guard());
            assert_eq!(!tile.is_empty(), wrapped, "{tile:?}");
        }
    }

    /// A collection field with no keys has arrived: it carries its row start beside the
    /// sibling's row, where a scalar field with no entries has not.
    #[test]
    fn a_record_field_holding_an_empty_collection_has_arrived() {
        let with_b = |b: Tile| {
            Tile::record(HashMap::from([
                (SmolStr::new("a"), Tile::Scalar(ColumnValue::Ints(vec![1]))),
                (SmolStr::new("b"), b),
            ]))
        };
        let empty_collection = Tile::grouped(
            vec![0],
            Tile::Scalar(ColumnValue::UInts(vec![])),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![]))),
            Predicate::True,
            BitSet::new(),
        );
        assert!(fields_arrived(&with_b(empty_collection)));
        assert!(!fields_arrived(&with_b(Tile::Scalar(ColumnValue::Ints(
            vec![]
        )))));
    }

    #[test]
    fn a_wrapped_payload_stream_is_read_at_the_morsel() {
        let (mut wrap, pulled) = wrapped_payloads();
        let morsel = wrap.read_in_pipeline(keys_between(2, 4));
        assert_eq!(
            keys(&morsel),
            Tile::Scalar(ColumnValue::UInts(vec![2, 3, 4]))
        );
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [keys_between(2, 4)]
        );
    }

    #[test]
    fn a_wrapped_morsel_is_the_whole_pull_cut_to_it() {
        for guard in [keys_between(0, 1), keys_between(5, 40)] {
            assert_conforms(|| Box::new(wrapped_payloads().0), guard);
        }
    }

    /// The decisions `commit(0), abort, commit(20), abort, …`: even positions commit their
    /// position times ten, odd positions abort.
    fn decisions() -> Tile {
        let commits: Vec<usize> = (0..ROWS as usize).step_by(2).collect();
        let aborts: Vec<usize> = (1..ROWS as usize).step_by(2).collect();
        let payloads: Vec<i64> = commits.iter().map(|row| 10 * *row as i64).collect();
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts((0..ROWS).collect())),
            Box::new(Tile::Union(TagMap::from_arms(vec![
                (
                    commit(),
                    UnionArm::new(commits, Tile::Scalar(ColumnValue::Ints(payloads))),
                ),
                (
                    abort(),
                    UnionArm::new(
                        aborts.clone(),
                        Tile::Scalar(ColumnValue::Units(aborts.len())),
                    ),
                ),
            ]))),
            Predicate::True,
            BitSet::new(),
        )
    }

    /// One arm of `match d { commit(w) → …; abort → … }`: the payload of the rows carrying
    /// `tag`, read from the decision stream.
    fn arm(tag: FieldKey, payload: Extent) -> (VariantProjectProducer, GuardLog) {
        let out = Tiling::data_function(Extent::uint_range(ROWS), Tiling::cells(payload.clone()));
        let (scrutinee, pulled, _) = ProjectionSpy::new(decisions(), decisions_tiling());
        (
            VariantProjectProducer {
                base: ProducerBase::unowned(VariantProjectProducer::alloc_id(), &out),
                input: Box::new(scrutinee),
                tag,
                payload_extent: payload,
                level: CurryLevel::innermost_of(&out),
                empty_level: None,
            },
            pulled,
        )
    }

    fn commit_arm() -> (VariantProjectProducer, GuardLog) {
        arm(commit(), Extent::Base(BaseType::Int))
    }

    fn abort_arm() -> (VariantProjectProducer, GuardLog) {
        arm(abort(), Extent::Base(BaseType::Unit))
    }

    #[test]
    fn an_arm_reads_its_rows_of_the_morsel_from_the_decision_stream() {
        let (mut commits, pulled) = commit_arm();
        let morsel = commits.read_in_pipeline(keys_between(2, 5));
        let Tile::DataFunction {
            domain, codomain, ..
        } = &morsel
        else {
            panic!("a collection")
        };
        assert_eq!(
            *domain,
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![2, 4])))
        );
        assert_eq!(**codomain, Tile::Scalar(ColumnValue::Ints(vec![20, 40])));
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [keys_between(2, 5)]
        );
    }

    /// The tags partition the stream, so the arms of one `match` pulled at one morsel hold
    /// disjoint keys that together are the morsel's.
    #[test]
    fn the_arms_of_a_match_partition_the_morsel() {
        let morsel = |mut arm: VariantProjectProducer| -> Vec<u64> {
            let Tile::DataFunction { domain, .. } = arm.read_in_pipeline(keys_between(2, 5)) else {
                panic!("a collection of positions")
            };
            let Tile::Scalar(ColumnValue::UInts(keys)) = *domain else {
                panic!("unexpected key type")
            };
            keys
        };
        let (mut held, mut other) = (morsel(commit_arm().0), morsel(abort_arm().0));
        held.append(&mut other);
        held.sort_unstable();
        assert_eq!(held, [2, 3, 4, 5]);
    }

    #[test]
    fn an_arm_morsel_is_the_whole_pull_cut_to_it() {
        for guard in [keys_between(0, 3), keys_between(6, 30)] {
            assert_conforms(|| Box::new(commit_arm().0), guard.clone());
            assert_conforms(|| Box::new(abort_arm().0), guard);
        }
    }

    /// A scrutinee with no keys of its own, a bare union value, supplies positions for them:
    /// it has no projection guard to receive, so it is read whole and the positions are cut
    /// after. A partial release is cut from the answer, and the scrutinee is released whole once
    /// the releases name every position.
    #[test]
    fn a_bare_union_is_read_whole_and_its_positions_cut() {
        let bare_tiling = Tiling::cells(decision_extent());
        let make = || {
            let Tile::DataFunction { codomain, .. } = decisions() else {
                unreachable!("decisions are a stream")
            };
            // The output domain `VariantProject::new` builds over a bare union.
            let out = Tiling::data_function(
                Extent::Base(BaseType::UInt),
                Tiling::cells(Extent::Base(BaseType::Int)),
            );
            let (scrutinee, pulled, released) = ProjectionSpy::new(*codomain, bare_tiling.clone());
            (
                VariantProjectProducer {
                    base: ProducerBase::unowned(VariantProjectProducer::alloc_id(), &out),
                    input: Box::new(scrutinee),
                    tag: commit(),
                    payload_extent: Extent::Base(BaseType::Int),
                    level: CurryLevel::innermost_of(&out),
                    empty_level: None,
                },
                pulled,
                released,
            )
        };
        let (mut commits, pulled, released) = make();
        let probes = commits.base().probes.clone();
        probes.enable();
        let morsel = commits.read_in_pipeline(keys_between(1, 4));
        let Tile::DataFunction { domain, .. } = &morsel else {
            panic!("a collection")
        };
        assert_eq!(
            *domain,
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![2, 4])))
        );
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [bare_tiling.universal_guard()]
        );
        assert_conforms(|| Box::new(make().0), keys_between(1, 4));

        // The consumer releases a morsel. The scrutinee has no keys to take the release, and a
        // pull of every position answers none of the released ones.
        commits.release(keys_between(1, 4));
        let mut rest = commits.read_in_pipeline(commits.tiling().universal_guard());
        let snapshot = probes.snapshot().unwrap();
        let reading = snapshot
            .last_flow(None, commits.producer_id())
            .unwrap()
            .newest;
        assert_eq!(
            reading.obsolete,
            Some(format!("{:?}", commits.obsolete_guard()))
        );
        rest.compact();
        let Tile::DataFunction { domain, .. } = &rest else {
            panic!("a collection")
        };
        assert_eq!(
            *domain,
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![0, 6]))),
            "no released position"
        );
        assert!(
            released
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty(),
            "a morsel's release names no key of a bare union"
        );
        // With the morsel released above, these two releases name every position, though no one
        // of them does alone, and the last releases the scrutinee whole.
        commits.release(keys_between(0, 0));
        commits.release(TileGuard::Function(FunctionGuard::Domain(
            Predicate::True.minus(&Predicate::at_or_below(Value::UInt(4))),
        )));
        assert_eq!(
            *released.read().unwrap_or_else(PoisonError::into_inner),
            [bare_tiling.universal_guard()]
        );
    }

    /// `variant_is(commit)` over the decision stream: the gate a `match` arm is filtered by.
    fn is_commit() -> (VariantIsProducer, GuardLog) {
        let out = Tiling::data_function(
            Extent::uint_range(ROWS),
            Tiling::cells(Extent::Base(BaseType::Bool)),
        );
        let (scrutinee, pulled, _) = ProjectionSpy::new(decisions(), decisions_tiling());
        (
            VariantIsProducer {
                base: ProducerBase::unowned(VariantIsProducer::alloc_id(), &out),
                input: Box::new(scrutinee),
                tag: commit(),
            },
            pulled,
        )
    }

    /// A tag test over a bare union answers a column of `Bool`s with no keys of its own, one per
    /// position of the scrutinee, and a release of the whole answer releases the scrutinee whole.
    #[test]
    fn a_tag_test_over_a_bare_union_answers_a_column_and_releases_it_whole() {
        let Tile::DataFunction { codomain, .. } = decisions() else {
            unreachable!("decisions are a stream")
        };
        let out = Tiling::cells(Extent::Base(BaseType::Bool));
        let (scrutinee, _, released) =
            ProjectionSpy::new(*codomain, Tiling::cells(decision_extent()));
        let is_commit = VariantIsProducer {
            base: ProducerBase::unowned(VariantIsProducer::alloc_id(), &out),
            input: Box::new(scrutinee),
            tag: commit(),
        };
        let Tile::Scalar(ColumnValue::Bools(answers)) = is_commit.get(out.universal_guard()) else {
            panic!("a tag test over a bare union answers a column of Bools")
        };
        assert_eq!(answers.len(), ROWS as usize);
        is_commit.release(out.universal_guard());
        assert!(
            released
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .iter()
                .any(TileGuard::is_universal),
            "the scrutinee is released whole: {:?}",
            released.read().unwrap_or_else(PoisonError::into_inner)
        );
    }

    #[test]
    fn a_keyed_tag_test_omits_a_key_after_its_release_returns() {
        let input = Arc::new(Constant::collection(decisions(), decisions_tiling()));
        let op = Arc::new(VariantIs::new(input, commit()));
        let mut tag = op.clone().subscribe(
            op.tiling().universal_guard(),
            Box::new(|| {}),
            &mut SubscribeContext::new(),
        );
        let keys = keys_between(6, 7);
        let read = |tag: &mut dyn TileProducer| {
            let mut answer = tag.read_in_pipeline(keys.clone());
            answer.compact();
            answer.paths_at(CurryLevel::OUTERMOST)
        };
        assert_eq!(
            read(&mut *tag),
            [vec![Value::UInt(6)], vec![Value::UInt(7)]]
        );
        tag.release(keys_between(7, 7));
        assert_eq!(read(&mut *tag), [vec![Value::UInt(6)]]);
    }

    const TIMEOUT: std::time::Duration = std::time::Duration::from_secs(10);

    struct PausedRelease {
        input: ProjectionSpy,
        guard: TileGuard,
        entered: mpsc::Sender<()>,
        resume: Mutex<mpsc::Receiver<()>>,
    }
    impl TileProducer for PausedRelease {
        fn base(&self) -> &ProducerBase {
            self.input.base()
        }
        fn base_mut(&mut self) -> &mut ProducerBase {
            self.input.base_mut()
        }
        fn get_impl(&self, guard: TileGuard) -> Tile {
            self.input.get_impl(guard)
        }
        fn forward_release(&self, guard: TileGuard) {
            if guard == self.guard {
                self.entered.send(()).unwrap();
                self.resume
                    .lock()
                    .unwrap()
                    .recv_timeout(TIMEOUT)
                    .expect("resume the input release");
            }
            self.input.release(guard);
        }
        fn release_impl(&self, _: TileGuard) {
            unreachable!("release forwards to the input")
        }
    }

    #[test]
    fn a_bare_tag_read_overlapping_release_observes_the_input_and_a_later_read_is_empty() {
        let Tile::DataFunction { codomain, .. } = decisions() else {
            unreachable!("decisions are a stream")
        };
        let input = Tiling::cells(decision_extent());
        let out = Tiling::cells(Extent::Base(BaseType::Bool));
        let (entered, paused) = mpsc::channel();
        let (resume, wait) = mpsc::channel();
        let (spy, _, releases) = ProjectionSpy::new(*codomain, input.clone());
        let tag = VariantIsProducer {
            base: ProducerBase::unowned(VariantIsProducer::alloc_id(), &out),
            input: Box::new(PausedRelease {
                input: spy,
                guard: input.universal_guard(),
                entered,
                resume: Mutex::new(wait),
            }),
            tag: commit(),
        };
        let whole = out.universal_guard();
        tag.release(out.empty_guard());
        std::thread::scope(|threads| {
            let release = threads.spawn(|| tag.release(whole.clone()));
            paused
                .recv_timeout(TIMEOUT)
                .expect("whole release reached the input");
            assert!(tag.obsolete_guard().is_empty());
            assert_eq!(
                tag.get(whole.clone()),
                Tile::Scalar(ColumnValue::Bools(
                    (0..ROWS).map(|row| row % 2 == 0).collect(),
                ))
            );
            resume.send(()).unwrap();
            release.join().unwrap();
        });
        assert_eq!(tag.obsolete_guard(), whole);
        assert_eq!(tag.get(whole), out.empty_tile());
        assert_eq!(
            *releases.read().unwrap(),
            [input.empty_guard(), input.universal_guard()]
        );
    }

    #[test]
    fn disjoint_tag_packages_reach_the_sink_once_while_a_release_is_being_forwarded() {
        use crate::interpreter::{
            DataSink,
            dispatcher::{Dispatcher, PipelineId, in_pipeline_for_test},
            sinks::ProducerSlot,
        };
        use std::sync::RwLock;

        struct Deliveries(mpsc::Sender<Vec<(Value, Value)>>);
        impl DataSink for Deliveries {
            fn process(&self, tile: &Tile) {
                let Tile::DataFunction {
                    domain, codomain, ..
                } = tile
                else {
                    panic!("expected a keyed Boolean")
                };
                self.0
                    .send(
                        (0..domain.len())
                            .map(|i| (domain.index_at(i), codomain.index_at(i)))
                            .collect(),
                    )
                    .unwrap();
            }
        }
        let (entered, paused) = mpsc::channel();
        let (resume, wait) = mpsc::channel();
        let (mut tag, _) = is_commit();
        tag.input = Box::new(PausedRelease {
            guard: keys_between(7, 7),
            input: ProjectionSpy::new(decisions(), decisions_tiling()).0,
            entered,
            resume: Mutex::new(wait),
        });
        let slot: ProducerSlot = Arc::new(RwLock::new(Some(Box::new(tag))));
        let (send, received) = mpsc::channel();
        let sink = SinkBreaker::new(slot.clone(), Arc::new(Deliveries(send)));
        let reader = PipelineId(0);
        let dispatcher = Dispatcher::new(vec![vec![]], 1);
        for key in [7, 6] {
            dispatcher.notify(reader, &keys_between(key, key));
        }
        let consume = || {
            let package = dispatcher
                .claim_of(reader)
                .expect("a claim for a disjoint key");
            in_pipeline_for_test(|| {
                sink.consume_impl(InputId::ONLY, package.guard.clone());
            });
            dispatcher.acknowledge(package);
        };
        std::thread::scope(|threads| {
            threads.spawn(consume);
            paused
                .recv_timeout(TIMEOUT)
                .expect("key 7 reached the input's release");
            // A widened internal pull during forwarding can still see the input's key 7.
            // There is no second sink package for key 7.
            let mut during = in_pipeline_for_test(|| {
                slot.read()
                    .unwrap()
                    .as_ref()
                    .unwrap()
                    .get(keys_between(6, 7))
            });
            during.compact();
            assert_eq!(
                during.paths_at(CurryLevel::OUTERMOST),
                [vec![Value::UInt(6)], vec![Value::UInt(7)]]
            );
            consume();
            assert_eq!(dispatcher.outstanding(reader), 1);
            assert_eq!(
                received.recv_timeout(TIMEOUT).unwrap(),
                [(Value::UInt(7), Value::Bool(false))]
            );
            assert_eq!(
                received.recv_timeout(TIMEOUT).unwrap(),
                [(Value::UInt(6), Value::Bool(true))]
            );
            resume.send(()).unwrap();
        });
        assert_eq!(dispatcher.outstanding(reader), 0);
        assert_eq!(
            sink.input_released(InputId::ONLY),
            keys_between(6, 6).union(&keys_between(7, 7))
        );
        assert!(received.try_recv().is_err());
    }

    #[test]
    fn releasing_one_union_payload_does_not_release_the_tag() {
        let (tag, _) = is_commit();
        let arm = |pred| TileGuard::Scalar(TileGuard::leaf(pred));
        tag.input
            .release(TileGuard::Function(FunctionGuard::Codomain(Box::new(
                TileGuard::Union(TagMap::from_arms(vec![
                    (commit(), arm(true)),
                    (abort(), arm(false)),
                ])),
            ))));
        assert!(tag.obsolete_guard().is_empty());
        tag.release(keys_between(7, 7));
        assert_eq!(tag.obsolete_guard(), keys_between(7, 7));
    }

    #[test]
    fn variant_is_a_nested_release_only_retires_the_key_under_its_parent() {
        let tiling = Tiling::data_function(Extent::uint_range(2), decisions_tiling());
        let nested = Tile::data_function(
            Tile::from_uints(vec![0, 1]),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::from_uints(vec![6, 7, 6, 7]),
                Box::new(Tile::Union(TagMap::from_arms(vec![
                    (
                        commit(),
                        UnionArm::new(vec![0, 3], Tile::Scalar(ColumnValue::Ints(vec![10, 11]))),
                    ),
                    (
                        abort(),
                        UnionArm::new(vec![1, 2], Tile::Scalar(ColumnValue::Units(2))),
                    ),
                ]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let output = change_tiling_result(&tiling, |_| Tiling::cells(Extent::Base(BaseType::Bool)));
        let (spy, _, _) = ProjectionSpy::new(nested, tiling);
        let mut tag = VariantIsProducer {
            base: ProducerBase::unowned(VariantIsProducer::alloc_id(), &output),
            input: Box::new(spy),
            tag: commit(),
        };
        let level = CurryLevel::new(1);
        let path = |parent, key| vec![Value::UInt(parent), Value::UInt(key)];
        tag.release(Projection::keys_at(level, Predicate::exactly(&path(0, 7))).guard(&output));
        let mut answer = tag.read_in_pipeline(output.universal_guard());
        answer.compact();
        assert_eq!(answer.paths_at(level), [path(0, 6), path(1, 6), path(1, 7)]);
        assert_eq!(
            *answer.deepest_values(),
            Tile::Scalar(ColumnValue::Bools(vec![true, false, true]))
        );
    }

    #[test]
    fn a_tag_test_reads_the_decisions_of_the_morsel() {
        let (mut is_commit, pulled) = is_commit();
        let morsel = is_commit.read_in_pipeline(keys_between(2, 5));
        let Tile::DataFunction {
            domain, codomain, ..
        } = &morsel
        else {
            panic!("a collection")
        };
        assert_eq!(
            *domain,
            Box::new(Tile::Scalar(ColumnValue::UInts(vec![2, 3, 4, 5])))
        );
        assert_eq!(
            **codomain,
            Tile::Scalar(ColumnValue::Bools(vec![true, false, true, false]))
        );
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [keys_between(2, 5)]
        );
    }

    #[test]
    fn a_tag_test_morsel_is_the_whole_pull_cut_to_it() {
        for guard in [keys_between(0, 3), keys_between(6, 30)] {
            assert_conforms(|| Box::new(is_commit().0), guard);
        }
    }

    #[test]
    fn nothing_tests_nothing() {
        let (is_commit, pulled) = is_commit();
        let nothing = is_commit.tiling().empty_guard();
        assert_eq!(is_commit.get(nothing), is_commit.tiling().empty_tile());
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }

    #[test]
    fn nothing_projects_nothing() {
        let (commits, pulled) = commit_arm();
        let nothing = commits.tiling().empty_guard();
        assert_eq!(commits.get(nothing), commits.tiling().empty_tile());
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }

    #[test]
    fn nothing_wraps_nothing() {
        let (wrap, pulled) = wrapped_payloads();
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
