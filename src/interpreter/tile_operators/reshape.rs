use crate::interpreter::Tile;
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ReadInPipeline as _;
use smol_str::SmolStr;
use std::collections::HashMap;
#[cfg(test)]
use std::sync::PoisonError;

use super::*;
use crate::interpreter::operator_graph::value;
use crate::interpreter::{Consumer, Extent, Projection, SubscribeContext, tuple_field};

/// An operator that permutes the fields of the domain of a `DataFunction`, according
/// to a specified permutation of field indices.
///
/// For now, this only supports record types that represent tuples, but can
/// be extended if needed.
pub struct PermuteRecordDomain {
    input: Arc<dyn TileOperator>,
    base: OperatorBase,
    permutation: Vec<usize>,
}

fn permute_record<T>(mut input: HashMap<SmolStr, T>, permutation: &[usize]) -> HashMap<SmolStr, T> {
    HashMap::from_iter(permutation.iter().enumerate().map(|(idx, target)| {
        (
            tuple_field(idx),
            input
                .remove(&tuple_field(*target))
                .unwrap_or_else(|| panic!("Input record missing {target}")),
        )
    }))
}

impl PermuteRecordDomain {
    pub fn new(input: Arc<dyn TileOperator>, permutation: Vec<usize>) -> Self {
        let Tiling::DataFunction { domain, codomain } = input.tiling() else {
            panic!(
                "PermuteRecordDomain requires a collection input, got {}",
                input.tiling()
            );
        };
        let Extent::Record(input_fields) = domain else {
            panic!(
                "PermuteRecordDomain requires input with Record keys, got {}",
                input.tiling()
            );
        };
        let tiling = Tiling::DataFunction {
            domain: Extent::Record(permute_record(input_fields.clone(), &permutation)),
            codomain: codomain.clone(),
        };
        Self {
            base: OperatorBase::new(tiling),
            input,
            permutation,
        }
    }
}

impl TileOperator for PermuteRecordDomain {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("input", &*self.input));
    }

    fn subscribe(
        self: Arc<Self>,
        intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        Box::new(PermuteRecordDomainProducer {
            base: ProducerBase::new(
                PermuteRecordDomainProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            input: self.input.clone().subscribe(
                intent_guard,
                {
                    let permutation = self.permutation.clone();
                    // The keys are the input's with their fields renamed, so a region of the
                    // input's keys is the region of the same keys renamed.
                    crate::interpreter::notifications::restating(
                        Box::new(move |region| {
                            at_outermost(region, &|keys| permute_componentwise(keys, &permutation))
                        }),
                        consumer,
                    )
                },
                cx,
            ),
            permutation: self.permutation.clone(),
        })
    }

    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        permute_result_correlation(self.input.result_correlation()?, &self.permutation)
    }
}

/// Translates a `result_correlation` path through a `PermuteRecordDomain` operation.
///
/// The first `Record` step in `corr` names a field in the INPUT domain; after permutation,
/// that field is at the inverse-permuted index in the output domain. An empty path (domain
/// identity) cannot be preserved because the domain is renamed while the codomain is not.
fn permute_result_correlation(
    mut corr: Vec<TilePathStep>,
    permutation: &[usize],
) -> Option<Vec<TilePathStep>> {
    let Some(TilePathStep::Record(f)) = corr.first_mut() else {
        // Empty path means domain == codomain; permuting domain breaks that identity.
        // Non-Record first steps (e.g. Codomain) are unaffected by domain renaming.
        return if corr.is_empty() { None } else { Some(corr) };
    };

    // Input field `_j` is now output field `_{inverse[j]}`.
    *f = tuple_field(inverse_permutation(permutation)[tuple_field_index(f)]);
    Some(corr)
}

struct PermuteRecordDomainProducer {
    base: ProducerBase,
    input: Box<dyn TileProducer>,
    // TODO support non-tuple records
    permutation: Vec<usize>,
}

impl TileProducer for PermuteRecordDomainProducer {
    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    fn visit_input_producers_mut(&mut self, visit: &mut dyn FnMut(&str, &mut dyn TileProducer)) {
        visit("input", &mut *self.input);
    }

    impl_producer_base!();

    /// The keys are renamed fieldwise, so the input is read whole and the answer is cut to the
    /// projection over the permuted keys.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection(&self.name());
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let input_tile = self.input.get(self.input.tiling().universal_guard());
        let Tile::DataFunction {
            row_starts,
            domain,
            codomain,
            domain_predicate,
            deleted,
            ..
        } = input_tile
        else {
            unreachable!();
        };
        let Tile::Record {
            fields: input_fields,
            ..
        } = *domain
        else {
            unreachable!();
        };
        let output_domain = Tile::record(permute_record(input_fields, &self.permutation));
        let output_domain_pred = permute_componentwise(&domain_predicate, &self.permutation);
        // A collection beneath names its paths through this level's keys, which are now
        // permuted.
        let permutation = &self.permutation;
        let mut codomain = codomain;
        codomain.map_level_predicates(&mut |depth, pred| {
            pred.with_component_restated(depth + 1, 0, &|keys| {
                permute_componentwise(keys, permutation)
            })
        });
        let mut permuted = Tile::grouped(
            row_starts,
            output_domain,
            codomain,
            output_domain_pred,
            deleted,
        );
        permuted.restrict_to(&projection, self.tiling());
        permuted
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        let upstream_guard = match obsolete_guard {
            g if g.is_universal() => self.input.tiling().universal_guard(),
            g if g.is_empty() => self.input.tiling().empty_guard(),
            // A release names output keys, whose field `at` is input field `permutation[at]`, so
            // it reaches the input through the inverse permutation.
            TileGuard::Function(FunctionGuard::Domain(pred)) => {
                TileGuard::Function(FunctionGuard::Domain(permute_componentwise(
                    &pred,
                    &inverse_permutation(&self.permutation),
                )))
            }
            g => unreachable!("PermuteRecordDomain cannot honor the release guard {g:?}"),
        };
        self.input.release(upstream_guard);
    }
}

/// The permutation that undoes `permutation`: field `permutation[at]` of its input goes back to
/// field `at`.
fn inverse_permutation(permutation: &[usize]) -> Vec<usize> {
    let mut inverse = vec![0; permutation.len()];
    for (at, &from) in permutation.iter().enumerate() {
        inverse[from] = at;
    }
    inverse
}

/// `pred`, a region of a tuple domain, with its fields permuted.
///
/// A region of records is a union of componentwise predicates, one predicate per field
/// (`src/interpreter/design-operators.md`, "Componentwise predicates and prefixes"), so it permutes
/// one componentwise predicate at a time.
fn permute_componentwise(pred: &Predicate, permutation: &[usize]) -> Predicate {
    match pred.expanded_record().as_ref() {
        Predicate::True | Predicate::False => pred.clone(),
        // A field the record does not name is unconstrained.
        Predicate::Record(fields) => Predicate::Record(
            permutation
                .iter()
                .enumerate()
                .map(|(at, &from)| {
                    let field = fields.get(&tuple_field(from)).cloned();
                    (tuple_field(at), field.unwrap_or(Predicate::True))
                })
                .collect(),
        ),
        Predicate::Or(arms) => Predicate::flatten_or(
            arms.iter()
                .map(|arm| permute_componentwise(arm, permutation))
                .collect(),
        ),
        p => unreachable!(
            "a tuple domain's region is a union of componentwise predicates, got {p:?}"
        ),
    }
}

/// `region` with `restate` applied to what it names of the outermost keys: a key beneath stands
/// under the restated path of the keys above it.
fn at_outermost(region: &Projection, restate: &dyn Fn(&Predicate) -> Predicate) -> Projection {
    match region {
        Projection::Keys { level, keys } => Projection::keys_at(
            *level,
            keys.with_component_restated(level.index(), 0, restate),
        ),
        whole_or_none => whole_or_none.clone(),
    }
}

/// Parses the numeric index from a tuple field name like `"_3"`.
fn tuple_field_index(field: &str) -> usize {
    field
        .strip_prefix('_')
        .and_then(|s| s.parse().ok())
        .unwrap_or_else(|| panic!("non-tuple field name: {field}"))
}

/// Converts a `Predicate` written over a nested-record domain into one over the flat
/// positional-tuple domain produced by `FlattenTupleDomain`.
///
/// `field_map[i]` describes where flat field `_i` came from in the nested record:
/// - `(outer_key, None)` — `_i` is the outer field `outer_key` passed through unchanged.
/// - `(outer_key, Some(inner_key))` — `_i` was flattened out of the sub-record at `outer_key`,
///   specifically its field `inner_key`.
///
/// Example: nested type `{a: {x: T, y: T}, b: T}` flattens to `(_0, _1, _2)` with
/// `field_map = [("a", Some("x")), ("a", Some("y")), ("b", None)]`.
/// A predicate `{a: {x: P1, y: P2}, b: P3}` on the nested domain becomes
/// `{_0: P1, _1: P2, _2: P3}` on the flat domain.
fn flatten_predicate(pred: &Predicate, field_map: &[(SmolStr, Option<SmolStr>)]) -> Predicate {
    match pred.expanded_record().as_ref() {
        Predicate::True | Predicate::False => pred.clone(),
        // A flattened field named by a union of componentwise predicates splices each, so the
        // record is the union of the records with that field taking each arm.
        Predicate::Record(fields)
            if let Some((name, Predicate::RecordTrie(trie))) = field_map
                .iter()
                .filter(|(_, inner)| inner.is_some())
                .find_map(|(name, _)| {
                    fields
                        .get_key_value(name)
                        .filter(|(_, p)| matches!(p, Predicate::RecordTrie(_)))
                }) =>
        {
            Predicate::union_all(
                trie.products()
                    .into_iter()
                    .map(|product| {
                        let mut fields = fields.clone();
                        fields.insert(name.clone(), product);
                        flatten_predicate(&Predicate::Record(fields), field_map)
                    })
                    .collect(),
            )
        }
        Predicate::Record(outer_preds)
            if let Some((outer_k, Predicate::Or(arms))) = field_map
                .iter()
                .filter(|(_, inner)| inner.is_some())
                .find_map(|(outer_k, _)| {
                    outer_preds
                        .get_key_value(outer_k)
                        .filter(|(_, pred)| matches!(pred, Predicate::Or(_)))
                }) =>
        {
            Predicate::flatten_or(
                arms.iter()
                    .map(|arm| {
                        let mut taking = outer_preds.clone();
                        taking.insert(outer_k.clone(), arm.clone());
                        flatten_predicate(&Predicate::Record(taking), field_map)
                    })
                    .collect(),
            )
        }
        // A field the record does not name is unconstrained.
        Predicate::Record(outer_preds) => Predicate::Record(
            field_map
                .iter()
                .enumerate()
                .map(|(out_idx, (outer_k, inner_k_opt))| {
                    let outer_pred = outer_preds.get(outer_k).unwrap_or(&Predicate::True);
                    let out_pred = match inner_k_opt {
                        None => outer_pred.clone(),
                        Some(inner_k) => match outer_pred {
                            Predicate::True => Predicate::True,
                            Predicate::False => Predicate::False,
                            Predicate::Record(inner_preds) => {
                                inner_preds.get(inner_k).cloned().unwrap_or(Predicate::True)
                            }
                            p => unreachable!(
                                "a flattened field of a tuple domain is named field by field, \
                                 got {p:?} for {outer_k}"
                            ),
                        },
                    };
                    (tuple_field(out_idx), out_pred)
                })
                .collect(),
        ),
        // A region of records is a union of componentwise predicates, and flattening acts one
        // componentwise predicate at a time.
        Predicate::Or(arms) => Predicate::flatten_or(
            arms.iter()
                .map(|arm| flatten_predicate(arm, field_map))
                .collect(),
        ),
        p => panic!("FlattenTupleDomain: unsupported domain predicate: {p:?}"),
    }
}

/// Converts a flat-domain `Predicate` back into a nested-tuple `Predicate`.
///
/// Inverse of [`flatten_predicate`]; used when propagating release guards upstream.
fn unflatten_predicate(pred: &Predicate, field_map: &[(SmolStr, Option<SmolStr>)]) -> Predicate {
    match pred.expanded_record().as_ref() {
        Predicate::True | Predicate::False => pred.clone(),
        Predicate::Record(flat_preds) => {
            let mut outer_groups: HashMap<SmolStr, HashMap<SmolStr, Predicate>> = HashMap::new();
            let mut pass_through: HashMap<SmolStr, Predicate> = HashMap::new();
            for (out_idx, (outer_k, inner_k_opt)) in field_map.iter().enumerate() {
                let flat_pred = flat_preds
                    .get(&tuple_field(out_idx))
                    .unwrap_or_else(|| panic!("missing flat field _{out_idx} in predicate"))
                    .clone();
                match inner_k_opt {
                    None => {
                        pass_through.insert(outer_k.clone(), flat_pred);
                    }
                    Some(inner_k) => {
                        outer_groups
                            .entry(outer_k.clone())
                            .or_default()
                            .insert(inner_k.clone(), flat_pred);
                    }
                }
            }
            let mut result: HashMap<SmolStr, Predicate> = pass_through;
            for (outer_k, inner_preds) in outer_groups {
                result.insert(outer_k, Predicate::Record(inner_preds));
            }
            Predicate::Record(result)
        }
        Predicate::Or(preds) => Predicate::flatten_or(
            preds
                .iter()
                .map(|p| unflatten_predicate(p, field_map))
                .collect(),
        ),
        p => panic!("FlattenTupleDomain: unsupported flat predicate: {p:?}"),
    }
}

/// Translates a `result_correlation` path through a [`FlattenTupleDomain`] operation.
///
/// `field_map[i] = (outer_key, inner_key_opt)` describes how the input's nested domain maps to
/// the flat output domain. A two-step `[Record(outer), Record(inner), ...]` path collapses to
/// `[Record(flat_i), ...]` where `flat_i` is the index in `field_map` matching `(outer, Some(inner))`.
/// A single `[Record(outer)]` step is preserved only when `outer` is a pass-through field
/// (`inner_key_opt = None`); flattened outer fields expand to multiple flat fields and cannot
/// be expressed as a single path step, so `None` is returned. An empty path (domain == codomain
/// identity) is also not preservable after flattening and returns `None`.
fn flatten_result_correlation(
    corr: Vec<TilePathStep>,
    field_map: &[(SmolStr, Option<SmolStr>)],
) -> Option<Vec<TilePathStep>> {
    let Some(first) = corr.first() else {
        return None; // empty path: flat domain ≠ nested codomain
    };
    match first {
        TilePathStep::Codomain => Some(corr), // codomain steps are unaffected by domain renaming
        TilePathStep::Record(outer_key) => {
            let outer_key = outer_key.clone();
            match corr.get(1) {
                Some(TilePathStep::Record(inner_key)) => {
                    // Two-level path: collapse [Record(outer), Record(inner)] to [Record(flat_i)].
                    let inner_key = inner_key.clone();
                    let flat_idx = field_map.iter().position(|(ok, ik)| {
                        ok == &outer_key && ik.as_deref() == Some(inner_key.as_str())
                    })?;
                    let mut result = vec![TilePathStep::Record(tuple_field(flat_idx))];
                    result.extend_from_slice(&corr[2..]);
                    Some(result)
                }
                _ => {
                    // Single Record step: valid only for pass-through (non-flattened) outer fields.
                    let flat_idx = field_map
                        .iter()
                        .position(|(ok, ik)| ok == &outer_key && ik.is_none())?;
                    let mut result = vec![TilePathStep::Record(tuple_field(flat_idx))];
                    result.extend_from_slice(&corr[1..]);
                    Some(result)
                }
            }
        }
    }
}

/// Flattens selected fields of a `DataFunction` whose domain is a tuple into a single-level tuple domain.
///
/// Only outer fields whose indices appear in `indices_to_flatten` are expanded; all other outer
/// fields are passed through unchanged. For flattened fields, the inner `Record` fields are
/// spliced in sequence. Only one level is flattened; inner fields that are themselves records
/// are preserved unchanged.
///
/// For example, with domain `(_0: (_0: A, (_0: B, _1: C)), _1: (_0: D), _2: E)` and `indices_to_flatten = [0, 1]`,
/// the output domain is `(_0: A, _1: (_0: B, _1: C), _2: D, _3: E)`.
///
/// The collection flattened can stand beneath enclosing levels ([`FlattenTupleDomain::new_at`]):
/// each enclosing row's group is flattened on its own, and the standing levels stay as they are.
pub struct FlattenTupleDomain {
    /// Output tiling: `DataFunction` with a single-level `Record` domain at `level`, beneath the
    /// standing levels above it.
    base: OperatorBase,
    /// Input operator whose domain is a `Record`.
    input: Arc<dyn TileOperator>,
    /// Maps output field index `i` to `(outer_field_key, inner_field_key_opt)`.
    ///
    /// `inner_field_key_opt = Some(k)` for flattened fields; `None` for pass-through fields.
    field_map: Vec<(SmolStr, Option<SmolStr>)>,
    /// The level whose keys are flattened — see [`FlattenTupleDomain::new_at`].
    level: CurryLevel,
}

impl FlattenTupleDomain {
    /// Create a `FlattenTupleDomain` operator.
    ///
    /// Outer fields whose tuple index is in `indices_to_flatten` must be `Record`-typed and will
    /// be expanded; all other outer fields are passed through as-is. Panics if the input tiling
    /// is not a `DataFunction` with a `Record` domain, or if a field marked for flattening is
    /// not a `Record`.
    pub fn new(input: Arc<dyn TileOperator>, indices_to_flatten: Vec<usize>) -> Self {
        Self::new_at(input, indices_to_flatten, CurryLevel::OUTERMOST)
    }

    /// [`FlattenTupleDomain::new`] at `level`, leaving every level above it standing: the
    /// collection whose keys are flattened is each enclosing row's group there, as an
    /// [`Uncurry`] beneath standing levels pairs each row's group.
    pub fn new_at(
        input: Arc<dyn TileOperator>,
        indices_to_flatten: Vec<usize>,
        level: CurryLevel,
    ) -> Self {
        let Tiling::DataFunction { domain, codomain } = input.tiling().values_at(level) else {
            panic!(
                "FlattenTupleDomain requires a collection input, got {}",
                input.tiling()
            )
        };
        let Extent::Record(outer_fields) = domain else {
            panic!(
                "FlattenTupleDomain requires Record keys, got {}",
                input.tiling()
            )
        };

        let mut sorted_outer: Vec<(&SmolStr, &Extent)> = outer_fields.iter().collect();
        sorted_outer.sort_by_key(|(k, _)| tuple_field_index(k));

        let mut field_map: Vec<(SmolStr, Option<SmolStr>)> = Vec::new();
        let mut flat_extent: HashMap<SmolStr, Extent> = HashMap::new();
        let mut out_idx = 0usize;

        for (outer_key, outer_extent) in sorted_outer {
            let outer_idx = tuple_field_index(outer_key);
            if indices_to_flatten.contains(&outer_idx) {
                let Extent::Record(inner_fields) = outer_extent else {
                    panic!(
                        "FlattenTupleDomain: outer field {outer_key} marked for flattening is not a Record, got {outer_extent}"
                    )
                };
                let mut sorted_inner: Vec<(&SmolStr, &Extent)> = inner_fields.iter().collect();
                sorted_inner.sort_by_key(|(k, _)| tuple_field_index(k));
                for (inner_key, inner_extent) in sorted_inner {
                    field_map.push((outer_key.clone(), Some(inner_key.clone())));
                    flat_extent.insert(tuple_field(out_idx), inner_extent.clone());
                    out_idx += 1;
                }
            } else {
                field_map.push((outer_key.clone(), None));
                flat_extent.insert(tuple_field(out_idx), outer_extent.clone());
                out_idx += 1;
            }
        }

        let flat = Tiling::DataFunction {
            domain: Extent::Record(flat_extent),
            codomain: codomain.clone(),
        };
        Self {
            base: OperatorBase::new(with_values_at(input.tiling(), level, flat)),
            input,
            field_map,
            level,
        }
    }
}

impl TileOperator for FlattenTupleDomain {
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
        Box::new(FlattenTupleDomainProducer {
            base: ProducerBase::new(
                FlattenTupleDomainProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            input: self.input.clone().subscribe(
                self.tiling().universal_guard(),
                {
                    let field_map = self.field_map.clone();
                    let at = self.level;
                    // The keys are the input's with some fields' fields spliced in, so a region
                    // of the input's keys is the region of the same keys spliced.
                    crate::interpreter::notifications::restating(
                        Box::new(move |region| match region {
                            Projection::Keys { level, keys } if *level >= at => {
                                Projection::keys_at(
                                    *level,
                                    keys.with_component_restated(
                                        level.index(),
                                        at.index(),
                                        &|keys| flatten_predicate(keys, &field_map),
                                    ),
                                )
                            }
                            _ => region.clone(),
                        }),
                        consumer,
                    )
                },
                cx,
            ),
            field_map: self.field_map.clone(),
            level: self.level,
            empty_level: self.tiling().values_at(self.level).empty_at_no_rows(),
        })
    }

    fn result_correlation(&self) -> Option<Vec<TilePathStep>> {
        // Beneath standing levels the input is an `Uncurry` there, which states none.
        if self.level != CurryLevel::OUTERMOST {
            return None;
        }
        flatten_result_correlation(self.input.result_correlation()?, &self.field_map)
    }
}

/// Producer for [`FlattenTupleDomain`]: rewrites a nested-tuple domain tile to a flat one.
struct FlattenTupleDomainProducer {
    base: ProducerBase,
    /// Upstream producer whose domain is a tuple of tuples.
    input: Box<dyn TileProducer>,
    /// Maps output field index `i` to `(outer_field_key, inner_field_key_opt)`.
    ///
    /// `inner_field_key_opt = Some(k)` for flattened fields; `None` for pass-through fields.
    field_map: Vec<(SmolStr, Option<SmolStr>)>,
    /// The level whose keys are flattened — see [`FlattenTupleDomain::new_at`].
    level: CurryLevel,
    /// The flattened level to answer with where no enclosing row has been reached.
    empty_level: Tile,
}

impl TileProducer for FlattenTupleDomainProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    fn visit_input_producers_mut(&mut self, visit: &mut dyn FnMut(&str, &mut dyn TileProducer)) {
        visit("input", &mut *self.input);
    }

    /// The keys are restated flat, so the input is read whole and the answer is cut to the
    /// projection over the flat keys.
    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let projection = projection_guard.projection(&self.name());
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let input_tile = self.input.get(self.input.tiling().universal_guard());
        let mut flat = if self.level == CurryLevel::OUTERMOST {
            flatten_level(input_tile, &self.field_map)
        } else {
            // Flatten beneath the standing levels, which stand unchanged: a row's group is a
            // collection in its own right, flattened as a whole tile is.
            input_tile.regroup_beneath(self.level, self.empty_level.clone(), &mut |row| {
                match input_tile.group_at(self.level, row) {
                    Some(group) => flatten_level(group.into_owned(), &self.field_map),
                    None => self.empty_level.clone(),
                }
            })
        };
        flat.restrict_to(&projection, self.tiling());
        flat
    }

    fn release_impl(&self, obsolete_guard: TileGuard) {
        let upstream_guard = self.unflatten_guard(obsolete_guard);
        self.input.release(upstream_guard);
    }
}

/// A collection keyed by tuples of tuples, with the fields `field_map` names spliced into one
/// tuple: the whole of what [`FlattenTupleDomain`] does to a tile that is exactly that
/// collection. Beneath standing levels it is done to each enclosing row's group.
fn flatten_level(tile: Tile, field_map: &[(SmolStr, Option<SmolStr>)]) -> Tile {
    let Tile::DataFunction {
        row_starts,
        domain,
        mut codomain,
        domain_predicate,
        deleted,
        ..
    } = tile
    else {
        panic!("FlattenTupleDomain expected a collection");
    };
    let Tile::Record {
        fields: outer_cols, ..
    } = *domain
    else {
        panic!("FlattenTupleDomain expected Records domain column");
    };

    let flat_domain = Tile::record(
        field_map
            .iter()
            .enumerate()
            .map(|(out_idx, (outer_k, inner_k_opt))| {
                let col = match inner_k_opt {
                    None => outer_cols
                        .get(outer_k)
                        .cloned()
                        .unwrap_or_else(|| panic!("missing outer column {outer_k}")),
                    Some(inner_k) => match outer_cols.get(outer_k) {
                        Some(Tile::Record {
                            fields: inner_map, ..
                        }) => inner_map
                            .get(inner_k)
                            .cloned()
                            .unwrap_or_else(|| panic!("missing inner column {inner_k}")),
                        _ => panic!("outer column {outer_k} is not a Records Tile"),
                    },
                };
                (tuple_field(out_idx), col)
            })
            .collect(),
    );

    let flat_pred = flatten_predicate(&domain_predicate, field_map);
    // A collection beneath names its paths through this level's keys, which are now flat.
    codomain.map_level_predicates(&mut |depth, pred| {
        pred.with_component_restated(depth + 1, 0, &|keys| flatten_predicate(keys, field_map))
    });

    Tile::grouped(row_starts, flat_domain, codomain, flat_pred, deleted)
}

impl FlattenTupleDomainProducer {
    /// The input guard naming what `guard` names over the flat keys: the region of keys
    /// restated over the nested keys, and what it names beneath them restated alike, as
    /// [`get_impl`](TileProducer::get_impl) restated the levels beneath on the way out.
    fn unflatten_guard(&self, guard: TileGuard) -> TileGuard {
        if self.level != CurryLevel::OUTERMOST {
            let at = self.level.index();
            return crate::interpreter::tiling::through_standing_levels(
                guard,
                at,
                self.input.tiling(),
                &mut |arm| self.unflatten_beneath(arm, at),
            );
        }
        let field_map = &self.field_map;
        match guard {
            g if g.is_universal() => self.input.tiling().universal_guard(),
            g if g.is_empty() => self.input.tiling().empty_guard(),
            TileGuard::Function(FunctionGuard::Domain(pred)) => {
                TileGuard::Function(FunctionGuard::Domain(unflatten_predicate(&pred, field_map)))
            }
            TileGuard::Function(FunctionGuard::Codomain(inner)) => {
                TileGuard::Function(FunctionGuard::Codomain(Box::new(
                    inner.map_level_predicates(&mut |depth, pred| {
                        pred.with_component_restated(depth + 1, 0, &|keys| {
                            unflatten_predicate(keys, field_map)
                        })
                    }),
                )))
            }
            // Each arm names its own region, so each is restated on its own.
            TileGuard::Or(arms) => arms
                .into_iter()
                .fold(self.input.tiling().empty_guard(), |all, arm| {
                    all.union(&self.unflatten_guard(arm))
                }),
            g => unreachable!("FlattenTupleDomain's tiling is a collection, released by {g:?}"),
        }
    }

    /// One arm of a guard released at the flattened level `at`, beneath the standing levels,
    /// restated over the nested keys. Paths there name every level from the outermost, so the
    /// restated component is `at`.
    fn unflatten_beneath(&self, arm: TileGuard, at: usize) -> TileGuard {
        let field_map = &self.field_map;
        let unflatten = |keys: &Predicate| unflatten_predicate(keys, field_map);
        match arm {
            TileGuard::Function(FunctionGuard::Domain(pred)) => TileGuard::Function(
                FunctionGuard::Domain(pred.with_component_restated(at, at, &unflatten)),
            ),
            TileGuard::Function(FunctionGuard::Codomain(inner)) => TileGuard::Function(
                FunctionGuard::Codomain(Box::new(inner.map_level_predicates(
                    &mut |depth, pred| pred.with_component_restated(at + 1 + depth, at, &unflatten),
                ))),
            ),
            g => unreachable!(
                "FlattenTupleDomain's tiling is a collection at {}, released by {g:?}",
                self.level
            ),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::TestTileProducer;
    use crate::interpreter::{BaseType, ColumnValue, Extent};
    use bit_set::BitSet;

    // ── FlattenTupleDomain helpers ────────────────────────────────────────────

    /// Build the nested outer `Extent` used by the `FlattenTupleDomain` tests:
    /// `(_0: (Int, Int), _1: (Int,))`.
    fn nested_outer_extent() -> Extent {
        let inner0 = Extent::Record(HashMap::from([
            (tuple_field(0), Extent::Base(BaseType::Int)),
            (tuple_field(1), Extent::Base(BaseType::Int)),
        ]));
        let inner1 = Extent::Record(HashMap::from([(
            tuple_field(0),
            Extent::Base(BaseType::Int),
        )]));
        Extent::Record(HashMap::from([
            (tuple_field(0), inner0),
            (tuple_field(1), inner1),
        ]))
    }

    /// `FlattenTupleDomain::new` produces the correct flat domain tiling.
    ///
    /// Input domain: `(_0: (Int, Int), _1: (Int,))`
    /// Expected output domain: `(_0: Int, _1: Int, _2: Int)`
    #[test]
    fn flatten_tuple_domain_tiling_is_correct() {
        // IterateExtent produces `outer → outer`; the codomain is irrelevant here —
        // FlattenTupleDomain only inspects the domain.
        let input = Arc::new(IterateExtent::new(nested_outer_extent()));
        let op = FlattenTupleDomain::new(input, vec![0, 1]);
        let Tiling::DataFunction { domain, .. } = op.tiling() else {
            panic!("expected a collection tiling");
        };
        let Extent::Record(fields) = domain else {
            panic!("expected a record key extent");
        };
        assert_eq!(fields.len(), 3);
        assert!(matches!(
            fields.get("_0"),
            Some(Extent::Base(BaseType::Int))
        ));
        assert!(matches!(
            fields.get("_1"),
            Some(Extent::Base(BaseType::Int))
        ));
        assert!(matches!(
            fields.get("_2"),
            Some(Extent::Base(BaseType::Int))
        ));
    }

    /// `flatten_predicate` with `Predicate::True` is a no-op (passes through).
    ///
    /// Input domain: `{ _0: { _0: [10, 20], _1: [30, 40] }, _1: { _0: [50, 60] } }`
    /// Expected output columns after flattening: `{ _0: [10,20], _1: [30,40], _2: [50,60] }`.
    #[test]
    fn flatten_tuple_domain_get_flattens_columns() {
        let field_map = vec![
            (tuple_field(0), Some(tuple_field(0))),
            (tuple_field(0), Some(tuple_field(1))),
            (tuple_field(1), Some(tuple_field(0))),
        ];
        let outer_cols = HashMap::from([
            (
                tuple_field(0),
                Tile::record(HashMap::from([
                    (
                        tuple_field(0),
                        Tile::Scalar(ColumnValue::Ints(vec![10, 20])),
                    ),
                    (
                        tuple_field(1),
                        Tile::Scalar(ColumnValue::Ints(vec![30, 40])),
                    ),
                ])),
            ),
            (
                tuple_field(1),
                Tile::record(HashMap::from([(
                    tuple_field(0),
                    Tile::Scalar(ColumnValue::Ints(vec![50, 60])),
                )])),
            ),
        ]);

        let flat_domain: HashMap<SmolStr, Tile> = field_map
            .iter()
            .enumerate()
            .map(|(out_idx, (outer_k, inner_k))| {
                let inner_col = match outer_cols.get(outer_k) {
                    Some(Tile::Record {
                        fields: inner_map, ..
                    }) => inner_map[inner_k.as_ref().unwrap()].clone(),
                    _ => panic!("expected Records for outer field {outer_k}"),
                };
                (tuple_field(out_idx), inner_col)
            })
            .collect();
        assert_eq!(
            flat_domain[&tuple_field(0)],
            Tile::Scalar(ColumnValue::Ints(vec![10, 20]))
        );
        assert_eq!(
            flat_domain[&tuple_field(1)],
            Tile::Scalar(ColumnValue::Ints(vec![30, 40]))
        );
        assert_eq!(
            flat_domain[&tuple_field(2)],
            Tile::Scalar(ColumnValue::Ints(vec![50, 60]))
        );

        assert_eq!(
            flatten_predicate(&Predicate::True, &field_map),
            Predicate::True
        );
    }

    /// `flatten_predicate` expands `Predicate::Record { _0: Record { _0: pA, _1: pB }, _1: Record { _0: pC } }`.
    #[test]
    fn flatten_predicate_expands_nested_record_predicate() {
        let field_map = vec![
            (tuple_field(0), Some(tuple_field(0))),
            (tuple_field(0), Some(tuple_field(1))),
            (tuple_field(1), Some(tuple_field(0))),
        ];
        let pred = Predicate::Record(HashMap::from([
            (
                tuple_field(0),
                Predicate::Record(HashMap::from([
                    (tuple_field(0), Predicate::True),
                    (tuple_field(1), Predicate::False),
                ])),
            ),
            (tuple_field(1), Predicate::True),
        ]));
        let flat = flatten_predicate(&pred, &field_map);
        let Predicate::Record(fields) = flat else {
            panic!("expected Record predicate");
        };
        assert_eq!(fields[&tuple_field(0)], Predicate::True);
        assert_eq!(fields[&tuple_field(1)], Predicate::False);
        assert_eq!(fields[&tuple_field(2)], Predicate::True);
    }

    fn point(key: u64) -> Predicate {
        Predicate::point(Value::UInt(key))
    }

    fn tuple(fields: Vec<Predicate>) -> Predicate {
        Predicate::Record(
            fields
                .into_iter()
                .enumerate()
                .map(|(at, field)| (tuple_field(at), field))
                .collect(),
        )
    }

    /// A field a record predicate does not name is unconstrained, before a permutation and after:
    /// `(_1: 2)` permuted by `[1, 0]` is `(_0: 2, _1: anything)`.
    #[test]
    fn permute_componentwise_reads_a_missing_field_as_any_key() {
        let pred = Predicate::Record(HashMap::from([(tuple_field(1), point(2))]));
        assert_eq!(
            permute_componentwise(&pred, &[1, 0]),
            tuple(vec![point(2), Predicate::True])
        );
    }

    /// A flattened field named by a union splices each arm, a `False` arm splices nothing, and a
    /// pass-through field beside it and a missing field come through as they read: the outer key
    /// `(_0: (1, 2) or nothing, _1: 5)` with `_0` flattened is `(1, 2, 5)`, and without `_1` named
    /// it is `(1, 2, anything)`.
    #[test]
    fn flatten_predicate_splices_each_arm_of_a_flattened_union() {
        let field_map = vec![
            (tuple_field(0), Some(tuple_field(0))),
            (tuple_field(0), Some(tuple_field(1))),
            (tuple_field(1), None),
        ];
        let either = Predicate::Or(vec![tuple(vec![point(1), point(2)]), Predicate::False]);
        assert_eq!(
            flatten_predicate(&tuple(vec![either.clone(), point(5)]), &field_map),
            tuple(vec![point(1), point(2), point(5)])
        );
        let unnamed = Predicate::Record(HashMap::from([(tuple_field(0), either)]));
        assert_eq!(
            flatten_predicate(&unnamed, &field_map),
            tuple(vec![point(1), point(2), Predicate::True])
        );
    }

    #[test]
    fn flatten_predicate_expands_a_union_after_another_flattened_field() {
        let field_map = vec![
            (tuple_field(0), Some(tuple_field(0))),
            (tuple_field(1), Some(tuple_field(0))),
        ];
        let either = Predicate::Or(vec![tuple(vec![point(2)]), tuple(vec![point(3)])]);
        let pred = tuple(vec![tuple(vec![point(1)]), either]);
        let actual = flatten_predicate(&pred, &field_map);
        let expected = Predicate::flatten_or(vec![
            tuple(vec![point(1), point(2)]),
            tuple(vec![point(1), point(3)]),
        ]);
        assert_eq!(actual, expected);
    }

    /// A key beneath the outermost level stands under the restated path of the key above it: key
    /// 5 under `(1, 2)` permuted by `[1, 0]` is key 5 under `(2, 1)`.
    #[test]
    fn at_outermost_restates_the_path_of_a_key_beneath() {
        let beneath = Projection::keys_at(
            CurryLevel::new(1),
            Predicate::qualified(tuple(vec![point(1), point(2)]), point(5)),
        );
        assert_eq!(
            at_outermost(&beneath, &|keys| permute_componentwise(keys, &[1, 0])),
            Projection::keys_at(
                CurryLevel::new(1),
                Predicate::qualified(tuple(vec![point(2), point(1)]), point(5)),
            )
        );
    }

    /// `unflatten_predicate` is the inverse of `flatten_predicate` for Record predicates.
    #[test]
    fn unflatten_predicate_is_inverse_of_flatten() {
        let field_map = vec![
            (tuple_field(0), Some(tuple_field(0))),
            (tuple_field(0), Some(tuple_field(1))),
            (tuple_field(1), Some(tuple_field(0))),
        ];
        let flat = Predicate::Record(HashMap::from([
            (tuple_field(0), Predicate::True),
            (tuple_field(1), Predicate::False),
            (tuple_field(2), Predicate::True),
        ]));
        let nested = unflatten_predicate(&flat, &field_map);
        let Predicate::Record(outer) = nested else {
            panic!("expected Record predicate");
        };
        let Predicate::Record(inner0) = &outer[&tuple_field(0)] else {
            panic!("expected inner Record for _0");
        };
        assert_eq!(inner0[&tuple_field(0)], Predicate::True);
        assert_eq!(inner0[&tuple_field(1)], Predicate::False);
        let Predicate::Record(inner1) = &outer[&tuple_field(1)] else {
            panic!("expected inner Record for _1");
        };
        assert_eq!(inner1[&tuple_field(0)], Predicate::True);
    }

    // ── permute_record ────────────────────────────────────────────────────────

    /// `permute_record` with `[2, 0, 1]`: out_0 ← in_2, out_1 ← in_0, out_2 ← in_1.
    #[test]
    fn permute_record_reorders_fields() {
        let input = HashMap::from([
            (tuple_field(0), 10u32),
            (tuple_field(1), 20u32),
            (tuple_field(2), 30u32),
        ]);
        let result = permute_record(input, &[2, 0, 1]);
        assert_eq!(result[&tuple_field(0)], 30);
        assert_eq!(result[&tuple_field(1)], 10);
        assert_eq!(result[&tuple_field(2)], 20);
    }

    /// Identity permutation leaves every field in place.
    #[test]
    fn permute_record_identity_is_noop() {
        let input = HashMap::from([(tuple_field(0), 10u32), (tuple_field(1), 20u32)]);
        let result = permute_record(input, &[0, 1]);
        assert_eq!(result[&tuple_field(0)], 10);
        assert_eq!(result[&tuple_field(1)], 20);
    }

    // ── FlattenTupleDomainProducer ────────────────────────────────────────────

    /// Returns a nested outer `Tiling` matching `nested_outer_extent()`.
    fn nested_outer_tiling() -> Tiling {
        Tiling::data_function(
            nested_outer_extent(),
            Tiling::cells(Extent::Base(BaseType::Int)),
        )
    }

    /// Returns a flat three-field `Tiling` with all-`Int` domain.
    fn flat_three_int_tiling() -> Tiling {
        Tiling::data_function(
            Extent::Record(HashMap::from([
                (tuple_field(0), Extent::Base(BaseType::Int)),
                (tuple_field(1), Extent::Base(BaseType::Int)),
                (tuple_field(2), Extent::Base(BaseType::Int)),
            ])),
            Tiling::cells(Extent::Base(BaseType::Int)),
        )
    }

    /// `FlattenTupleDomainProducer::get_impl` flattens a nested `Records` domain column.
    ///
    /// Input: `{ _0: { _0: [10,20], _1: [30,40] }, _1: { _0: [50,60] } }`
    /// Expected: `{ _0: [10,20], _1: [30,40], _2: [50,60] }`, predicate unchanged (`True`).
    #[test]
    fn flatten_producer_get_flattens_nested_domain() {
        let field_map = vec![
            (tuple_field(0), Some(tuple_field(0))),
            (tuple_field(0), Some(tuple_field(1))),
            (tuple_field(1), Some(tuple_field(0))),
        ];
        let input_tile = Tile::data_function(
            Tile::record(HashMap::from([
                (
                    tuple_field(0),
                    Tile::record(HashMap::from([
                        (
                            tuple_field(0),
                            Tile::Scalar(ColumnValue::Ints(vec![10, 20])),
                        ),
                        (
                            tuple_field(1),
                            Tile::Scalar(ColumnValue::Ints(vec![30, 40])),
                        ),
                    ])),
                ),
                (
                    tuple_field(1),
                    Tile::record(HashMap::from([(
                        tuple_field(0),
                        Tile::Scalar(ColumnValue::Ints(vec![50, 60])),
                    )])),
                ),
            ])),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![0, 0]))),
            Predicate::True,
            BitSet::new(),
        );
        let flat_tiling = flat_three_int_tiling();
        let mut producer = FlattenTupleDomainProducer {
            base: ProducerBase::unowned(FlattenTupleDomainProducer::alloc_id(), &flat_tiling),
            input: Box::new(TestTileProducer::new(input_tile, nested_outer_tiling())),
            field_map,
            level: CurryLevel::OUTERMOST,
            empty_level: flat_tiling.empty_at_no_rows(),
        };
        let result = producer.read_in_pipeline(producer.tiling().universal_guard());
        let Tile::DataFunction {
            domain,
            domain_predicate,
            ..
        } = result
        else {
            panic!("expected a collection");
        };
        let Tile::Record { fields: cols, .. } = *domain else {
            panic!("expected record keys");
        };
        assert_eq!(
            cols[&tuple_field(0)],
            Tile::Scalar(ColumnValue::Ints(vec![10, 20]))
        );
        assert_eq!(
            cols[&tuple_field(1)],
            Tile::Scalar(ColumnValue::Ints(vec![30, 40]))
        );
        assert_eq!(
            cols[&tuple_field(2)],
            Tile::Scalar(ColumnValue::Ints(vec![50, 60]))
        );
        assert_eq!(domain_predicate, Predicate::True);
    }

    /// `nested_outer_extent` keys under a standing level of two rows, one key each:
    /// `{ _0: { _0: [10,20], _1: [30,40] }, _1: { _0: [50,60] } }`, the first under row 0 and the
    /// second under row 1, and the producer flattening the inner level.
    fn flatten_beneath_a_standing_level() -> FlattenTupleDomainProducer {
        let uint = || Extent::Base(BaseType::UInt);
        let input_tiling = Tiling::data_function(uint(), nested_outer_tiling());
        let flat_tiling = Tiling::data_function(uint(), flat_three_int_tiling());
        let groups = Tile::grouped(
            vec![0, 1],
            Tile::record(HashMap::from([
                (
                    tuple_field(0),
                    Tile::record(HashMap::from([
                        (
                            tuple_field(0),
                            Tile::Scalar(ColumnValue::Ints(vec![10, 20])),
                        ),
                        (
                            tuple_field(1),
                            Tile::Scalar(ColumnValue::Ints(vec![30, 40])),
                        ),
                    ])),
                ),
                (
                    tuple_field(1),
                    Tile::record(HashMap::from([(
                        tuple_field(0),
                        Tile::Scalar(ColumnValue::Ints(vec![50, 60])),
                    )])),
                ),
            ])),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![1, 2]))),
            Predicate::True,
            BitSet::new(),
        );
        let input_tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(groups),
            Predicate::True,
            BitSet::new(),
        );
        let level = CurryLevel::new(1);
        FlattenTupleDomainProducer {
            base: ProducerBase::unowned(FlattenTupleDomainProducer::alloc_id(), &flat_tiling),
            input: Box::new(TestTileProducer::new(input_tile, input_tiling)),
            field_map: vec![
                (tuple_field(0), Some(tuple_field(0))),
                (tuple_field(0), Some(tuple_field(1))),
                (tuple_field(1), Some(tuple_field(0))),
            ],
            level,
            empty_level: flat_tiling.values_at(level).empty_at_no_rows(),
        }
    }

    /// Beneath a standing level each row's group is flattened, and the standing level keeps its
    /// keys and each row its group.
    #[test]
    fn flatten_producer_flattens_each_group_beneath_a_standing_level() {
        let mut producer = flatten_beneath_a_standing_level();
        let result = producer.read_in_pipeline(producer.tiling().universal_guard());
        let Tile::DataFunction {
            domain: rows,
            codomain,
            ..
        } = result
        else {
            panic!("expected a collection");
        };
        assert_eq!(rows, Box::new(Tile::Scalar(ColumnValue::UInts(vec![0, 1]))));
        let Tile::DataFunction {
            row_starts, domain, ..
        } = *codomain
        else {
            panic!("expected a collection beneath the standing level");
        };
        assert_eq!(row_starts, vec![0, 1]);
        let Tile::Record { fields: cols, .. } = *domain else {
            panic!("expected record keys");
        };
        assert_eq!(
            cols[&tuple_field(0)],
            Tile::Scalar(ColumnValue::Ints(vec![10, 20]))
        );
        assert_eq!(
            cols[&tuple_field(1)],
            Tile::Scalar(ColumnValue::Ints(vec![30, 40]))
        );
        assert_eq!(
            cols[&tuple_field(2)],
            Tile::Scalar(ColumnValue::Ints(vec![50, 60]))
        );
    }

    /// A release of flat keys under one standing row names the nested keys under that row; the
    /// standing level passes through.
    #[test]
    fn flatten_release_beneath_a_standing_level_unflattens_under_the_row() {
        let producer = flatten_beneath_a_standing_level();
        let p = |n: i64| Predicate::point(Value::Int(n));
        let flat = Predicate::Record(HashMap::from([
            (tuple_field(0), p(10)),
            (tuple_field(1), p(30)),
            (tuple_field(2), p(50)),
        ]));
        let nested = Predicate::Record(HashMap::from([
            (
                tuple_field(0),
                Predicate::Record(HashMap::from([
                    (tuple_field(0), p(10)),
                    (tuple_field(1), p(30)),
                ])),
            ),
            (
                tuple_field(1),
                Predicate::Record(HashMap::from([(tuple_field(0), p(50))])),
            ),
        ]));
        let under_row = |keys: Predicate| {
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
                FunctionGuard::Domain(Predicate::qualified(Predicate::point(Value::UInt(0)), keys)),
            ))))
        };
        assert_eq!(
            producer.unflatten_guard(under_row(flat)),
            TileGuard::flatten_or(vec![under_row(nested)])
        );
    }

    /// `FlattenTupleDomainProducer::get_impl` passes through non-flattened outer fields unchanged.
    ///
    /// Input: `{ _0: { _0: [10,20] }, _1: [99, 88] }` with field_map `[("_0", Some("_0")), ("_1", None)]`.
    /// Expected: `{ _0: [10,20], _1: [99, 88] }`.
    #[test]
    fn flatten_producer_get_passes_through_non_flattened_field() {
        let field_map = vec![
            (tuple_field(0), Some(tuple_field(0))),
            (tuple_field(1), None),
        ];
        let pass_through_tiling = Tiling::data_function(
            Extent::Record(HashMap::from([
                (
                    tuple_field(0),
                    Extent::Record(HashMap::from([(
                        tuple_field(0),
                        Extent::Base(BaseType::Int),
                    )])),
                ),
                (tuple_field(1), Extent::Base(BaseType::Int)),
            ])),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let input_tile = Tile::data_function(
            Tile::record(HashMap::from([
                (
                    tuple_field(0),
                    Tile::record(HashMap::from([(
                        tuple_field(0),
                        Tile::Scalar(ColumnValue::Ints(vec![10, 20])),
                    )])),
                ),
                (
                    tuple_field(1),
                    Tile::Scalar(ColumnValue::Ints(vec![99, 88])),
                ),
            ])),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![0, 0]))),
            Predicate::True,
            BitSet::new(),
        );
        let out_tiling = Tiling::data_function(
            Extent::Record(HashMap::from([
                (tuple_field(0), Extent::Base(BaseType::Int)),
                (tuple_field(1), Extent::Base(BaseType::Int)),
            ])),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let mut producer = FlattenTupleDomainProducer {
            base: ProducerBase::unowned(FlattenTupleDomainProducer::alloc_id(), &out_tiling),
            input: Box::new(TestTileProducer::new(input_tile, pass_through_tiling)),
            field_map,
            level: CurryLevel::OUTERMOST,
            empty_level: out_tiling.empty_at_no_rows(),
        };
        let result = producer.read_in_pipeline(producer.tiling().universal_guard());
        let Tile::DataFunction { domain, .. } = result else {
            panic!("expected Function");
        };
        let Tile::Record { fields: cols, .. } = *domain else {
            panic!("expected Records domain");
        };
        assert_eq!(
            cols[&tuple_field(0)],
            Tile::Scalar(ColumnValue::Ints(vec![10, 20]))
        );
        assert_eq!(
            cols[&tuple_field(1)],
            Tile::Scalar(ColumnValue::Ints(vec![99, 88]))
        );
    }

    // ── PermuteRecordDomainProducer ───────────────────────────────────────────

    /// Helper: build a three-field `DataFunction` tile and tiling with all-`Int` `Records` domain.
    fn make_three_field_records_tile_and_tiling() -> (Tile, Tiling) {
        let tiling = Tiling::data_function(
            Extent::Record(HashMap::from([
                (tuple_field(0), Extent::Base(BaseType::Int)),
                (tuple_field(1), Extent::Base(BaseType::Int)),
                (tuple_field(2), Extent::Base(BaseType::Int)),
            ])),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let tile = Tile::data_function(
            Tile::record(HashMap::from([
                (tuple_field(0), Tile::Scalar(ColumnValue::Ints(vec![1, 2]))),
                (tuple_field(1), Tile::Scalar(ColumnValue::Ints(vec![3, 4]))),
                (tuple_field(2), Tile::Scalar(ColumnValue::Ints(vec![5, 6]))),
            ])),
            Box::new(Tile::Scalar(ColumnValue::Ints(vec![0, 0]))),
            Predicate::True,
            BitSet::new(),
        );
        (tile, tiling)
    }

    /// `PermuteRecordDomainProducer::get_impl` reorders domain columns by permutation.
    ///
    /// Permutation `[2, 0, 1]`: out_0 ← in_2, out_1 ← in_0, out_2 ← in_1.
    #[test]
    fn permute_producer_get_permutes_domain_fields() {
        let (input_tile, input_tiling) = make_three_field_records_tile_and_tiling();
        let permutation = vec![2usize, 0, 1];
        let mut producer = PermuteRecordDomainProducer {
            base: ProducerBase::unowned(
                PermuteRecordDomainProducer::alloc_id(),
                &flat_three_int_tiling(),
            ),
            input: Box::new(TestTileProducer::new(input_tile, input_tiling)),
            permutation,
        };
        let result = producer.read_in_pipeline(producer.tiling().universal_guard());
        let Tile::DataFunction { domain, .. } = result else {
            panic!("expected Function");
        };
        let Tile::Record { fields: cols, .. } = *domain else {
            panic!("expected Records domain");
        };
        assert_eq!(
            cols[&tuple_field(0)],
            Tile::Scalar(ColumnValue::Ints(vec![5, 6]))
        );
        assert_eq!(
            cols[&tuple_field(1)],
            Tile::Scalar(ColumnValue::Ints(vec![1, 2]))
        );
        assert_eq!(
            cols[&tuple_field(2)],
            Tile::Scalar(ColumnValue::Ints(vec![3, 4]))
        );
    }

    /// `PermuteRecordDomainProducer::get_impl` with identity permutation leaves domain unchanged.
    #[test]
    fn permute_producer_get_identity_permutation_is_noop() {
        let (input_tile, input_tiling) = make_three_field_records_tile_and_tiling();
        let permutation = vec![0usize, 1, 2];
        let mut producer = PermuteRecordDomainProducer {
            base: ProducerBase::unowned(
                PermuteRecordDomainProducer::alloc_id(),
                &flat_three_int_tiling(),
            ),
            input: Box::new(TestTileProducer::new(input_tile, input_tiling)),
            permutation,
        };
        let result = producer.read_in_pipeline(producer.tiling().universal_guard());
        let Tile::DataFunction { domain, .. } = result else {
            panic!("expected Function");
        };
        let Tile::Record { fields: cols, .. } = *domain else {
            panic!("expected Records domain");
        };
        assert_eq!(
            cols[&tuple_field(0)],
            Tile::Scalar(ColumnValue::Ints(vec![1, 2]))
        );
        assert_eq!(
            cols[&tuple_field(1)],
            Tile::Scalar(ColumnValue::Ints(vec![3, 4]))
        );
        assert_eq!(
            cols[&tuple_field(2)],
            Tile::Scalar(ColumnValue::Ints(vec![5, 6]))
        );
    }

    /// `PermuteRecordDomainProducer::get_impl` permutes a `Record` domain predicate.
    ///
    /// Permutation `[2, 0, 1]` on predicate `{_0: True, _1: False, _2: True}` →
    /// `{_0: True, _1: True, _2: False}` (out_0 ← in_2 = True, out_1 ← in_0 = True, out_2 ← in_1 = False).
    #[test]
    fn permute_producer_get_permutes_record_predicate() {
        let (mut input_tile, input_tiling) = make_three_field_records_tile_and_tiling();
        // Override the predicate on the input tile.
        if let Tile::DataFunction {
            ref mut domain_predicate,
            ..
        } = input_tile
        {
            *domain_predicate = Predicate::Record(HashMap::from([
                (tuple_field(0), Predicate::True),
                (tuple_field(1), Predicate::False),
                (tuple_field(2), Predicate::True),
            ]));
        }
        let permutation = vec![2usize, 0, 1];
        let mut producer = PermuteRecordDomainProducer {
            base: ProducerBase::unowned(
                PermuteRecordDomainProducer::alloc_id(),
                &flat_three_int_tiling(),
            ),
            input: Box::new(TestTileProducer::new(input_tile, input_tiling)),
            permutation,
        };
        let result = producer.read_in_pipeline(producer.tiling().universal_guard());
        let Tile::DataFunction {
            domain_predicate, ..
        } = result
        else {
            panic!("expected Function");
        };
        let Predicate::Record(fields) = domain_predicate else {
            panic!("expected Record predicate");
        };
        assert_eq!(fields[&tuple_field(0)], Predicate::True); // in_2 = True
        assert_eq!(fields[&tuple_field(1)], Predicate::True); // in_0 = True
        assert_eq!(fields[&tuple_field(2)], Predicate::False); // in_1 = False
    }

    /// `PermuteRecordDomainProducer::release_impl` restates a `Record` guard over the input's
    /// fields. With permutation `[2, 0, 1]` output field `_1` is input field `_0`, so the release
    /// `{_0: True, _1: (-∞, 1], _2: True}` reaches the input as `{_0: (-∞, 1], _1: True,
    /// _2: True}`.
    #[test]
    fn permute_producer_release_record_guard_is_permuted() {
        use std::sync::mpsc;
        let (tx, rx) = mpsc::channel::<TileGuard>();

        struct SenderProducer {
            base: ProducerBase,
            tile: Tile,
            tx: mpsc::Sender<TileGuard>,
        }
        impl TileProducer for SenderProducer {
            impl_producer_base!();
            fn add_inspect_children(&self, node: InspectNode, _: &VizOptions) -> InspectNode {
                node
            }
            fn get_impl(&self, _: TileGuard) -> Tile {
                self.tile.clone()
            }
            fn release_impl(&self, guard: TileGuard) {
                let _ = self.tx.send(guard);
            }
        }

        let (input_tile, input_tiling) = make_three_field_records_tile_and_tiling();
        let sender = SenderProducer {
            base: ProducerBase::unowned(SenderProducer::alloc_id(), &input_tiling),
            tile: input_tile,
            tx,
        };
        let out_tiling = flat_three_int_tiling();
        let producer = PermuteRecordDomainProducer {
            base: ProducerBase::unowned(PermuteRecordDomainProducer::alloc_id(), &out_tiling),
            input: Box::new(sender),
            permutation: vec![2usize, 0, 1],
        };
        // Every field holds something: a record's fields are an AND, so a field naming
        // nothing would make the whole guard empty, and `release` short-circuits an
        // empty release rather than forwarding it — which tests the short-circuit
        // instead of the permutation this case is about.
        let obsolete =
            TileGuard::Function(FunctionGuard::Domain(Predicate::Record(HashMap::from([
                (tuple_field(0), Predicate::True),
                (tuple_field(1), Predicate::at_or_below(Value::Int(1))),
                (tuple_field(2), Predicate::True),
            ]))));
        producer.release(obsolete);
        // Bounded, so a release that never reaches the input fails this case rather than
        // parking the whole suite on a channel nothing will send to.
        let upstream = rx
            .recv_timeout(std::time::Duration::from_secs(10))
            .expect("release_impl did not send upstream guard");
        let TileGuard::Function(FunctionGuard::Domain(Predicate::Record(fields))) = upstream else {
            panic!("expected Function/Domain/Record guard, got {upstream:?}");
        };
        assert_eq!(
            fields[&tuple_field(0)],
            Predicate::at_or_below(Value::Int(1))
        );
        assert_eq!(fields[&tuple_field(1)], Predicate::True);
        assert_eq!(fields[&tuple_field(2)], Predicate::True);
    }

    // ── permute_result_correlation ────────────────────────────────────────────

    fn tuple_step(idx: usize) -> TilePathStep {
        TilePathStep::Record(tuple_field(idx))
    }

    /// `(A, B) -> A`: correlation `[_0]` with permutation `[1, 0]` → `[_1]`.
    #[test]
    fn permute_result_correlation_swaps_two_fields() {
        let result = permute_result_correlation(vec![tuple_step(0)], &[1, 0]);
        assert_eq!(result, Some(vec![tuple_step(1)]));
    }

    /// Permutation `[2, 0, 1]` with correlation `[_0]`: inv_perm[0] = 1 → `[_1]`.
    #[test]
    fn permute_result_correlation_three_arm() {
        let result = permute_result_correlation(vec![tuple_step(0)], &[2, 0, 1]);
        assert_eq!(result, Some(vec![tuple_step(1)]));
    }

    /// Permutation `[2, 0, 1]` with correlation `[_2]`: inv_perm[2] = 0 → `[_0]`.
    #[test]
    fn permute_result_correlation_three_arm_field_two() {
        let result = permute_result_correlation(vec![tuple_step(2)], &[2, 0, 1]);
        assert_eq!(result, Some(vec![tuple_step(0)]));
    }

    /// Extra path steps after the Record step are passed through unchanged.
    #[test]
    fn permute_result_correlation_preserves_tail() {
        let result =
            permute_result_correlation(vec![tuple_step(0), TilePathStep::Codomain], &[1, 0]);
        assert_eq!(result, Some(vec![tuple_step(1), TilePathStep::Codomain]));
    }

    /// Empty correlation (identity) returns `None` — domain renamed but codomain unchanged.
    #[test]
    fn permute_result_correlation_empty_returns_none() {
        assert_eq!(permute_result_correlation(vec![], &[1, 0]), None);
    }

    /// Non-Record first step passes through unchanged.
    #[test]
    fn permute_result_correlation_codomain_first_step_passes_through() {
        let corr = vec![TilePathStep::Codomain, tuple_step(0)];
        assert_eq!(
            permute_result_correlation(corr.clone(), &[1, 0]),
            Some(corr)
        );
    }

    // ── flatten_result_correlation ────────────────────────────────────────────

    /// field_map for `{ _0: A, _1: (B, C) }` with both flattened:
    /// flat._0 = outer._0 (pass-through), flat._1 = outer._1._0 (B), flat._2 = outer._1._1 (C).
    fn nested_field_map() -> Vec<(SmolStr, Option<SmolStr>)> {
        vec![
            (tuple_field(0), None),
            (tuple_field(1), Some(tuple_field(0))),
            (tuple_field(1), Some(tuple_field(1))),
        ]
    }

    /// `(A, (B, C)) -> B`: `[_1, _0]` → `[_1]` (outer._1, inner._0 = B is at flat._1).
    #[test]
    fn flatten_result_correlation_two_level_collapses_to_flat_index() {
        let result =
            flatten_result_correlation(vec![tuple_step(1), tuple_step(0)], &nested_field_map());
        assert_eq!(result, Some(vec![tuple_step(1)]));
    }

    /// `(A, (B, C)) -> C`: `[_1, _1]` → `[_2]` (outer._1, inner._1 = C is at flat._2).
    #[test]
    fn flatten_result_correlation_two_level_inner_field_one() {
        let result =
            flatten_result_correlation(vec![tuple_step(1), tuple_step(1)], &nested_field_map());
        assert_eq!(result, Some(vec![tuple_step(2)]));
    }

    /// Pass-through outer field: `[_0]` → `[_0]` (outer._0 = A is at flat._0).
    #[test]
    fn flatten_result_correlation_passthrough_field_maps_to_flat_index() {
        let result = flatten_result_correlation(vec![tuple_step(0)], &nested_field_map());
        assert_eq!(result, Some(vec![tuple_step(0)]));
    }

    /// Flattened outer field with single step (no inner step): returns `None`.
    #[test]
    fn flatten_result_correlation_flattened_outer_single_step_returns_none() {
        // outer._1 is flattened; there is no single flat field for the whole of _1.
        let result = flatten_result_correlation(vec![tuple_step(1)], &nested_field_map());
        assert_eq!(result, None);
    }

    /// Empty correlation returns `None`.
    #[test]
    fn flatten_result_correlation_empty_returns_none() {
        assert_eq!(
            flatten_result_correlation(vec![], &nested_field_map()),
            None
        );
    }

    /// `Codomain` first step passes through unchanged.
    #[test]
    fn flatten_result_correlation_codomain_first_step_passes_through() {
        let corr = vec![TilePathStep::Codomain, tuple_step(0)];
        assert_eq!(
            flatten_result_correlation(corr.clone(), &nested_field_map()),
            Some(corr)
        );
    }

    /// Extra path steps after the collapsed pair are preserved.
    #[test]
    fn flatten_result_correlation_preserves_tail_after_two_level() {
        let result = flatten_result_correlation(
            vec![tuple_step(1), tuple_step(0), TilePathStep::Codomain],
            &nested_field_map(),
        );
        assert_eq!(result, Some(vec![tuple_step(1), TilePathStep::Codomain]));
    }

    /// A record key's statement after a subtraction (a withheld key, a released one) is a staircase
    /// of componentwise predicates, an `Or`, which permuting the key's fields permutes one
    /// componentwise predicate at a time.
    #[test]
    fn permuting_a_record_domain_permutes_a_staircase_statement() {
        let (mut input_tile, input_tiling) = make_three_field_records_tile_and_tiling();
        let whole = Predicate::Record(HashMap::from([
            (tuple_field(0), Predicate::at_or_below(Value::Int(3))),
            (tuple_field(1), Predicate::True),
            (tuple_field(2), Predicate::True),
        ]));
        let one_key = Predicate::point(Value::Record(HashMap::from([
            (tuple_field(0), Value::Int(1)),
            (tuple_field(1), Value::Int(3)),
            (tuple_field(2), Value::Int(5)),
        ])));
        let stated = whole.minus(&one_key);
        if let Tile::DataFunction {
            ref mut domain_predicate,
            ..
        } = input_tile
        {
            *domain_predicate = stated.clone();
        }
        let mut producer = PermuteRecordDomainProducer {
            base: ProducerBase::unowned(
                PermuteRecordDomainProducer::alloc_id(),
                &flat_three_int_tiling(),
            ),
            input: Box::new(TestTileProducer::new(input_tile, input_tiling)),
            permutation: vec![2usize, 0, 1],
        };
        let result = producer.read_in_pipeline(producer.tiling().universal_guard());
        let Tile::DataFunction {
            domain_predicate, ..
        } = result
        else {
            panic!("expected Function");
        };
        // (1, 3, 5) permuted by [2, 0, 1] is (5, 1, 3): still excluded; (2, 4, 6) → (6, 2, 4) kept.
        let key = |a: i64, b: i64, c: i64| {
            Value::Record(HashMap::from([
                (tuple_field(0), Value::Int(a)),
                (tuple_field(1), Value::Int(b)),
                (tuple_field(2), Value::Int(c)),
            ]))
        };
        assert!(
            !domain_predicate.contains(&key(5, 1, 3)),
            "{stated:?} -> {domain_predicate:?}"
        );
        assert!(
            domain_predicate.contains(&key(6, 2, 4)),
            "{stated:?} -> {domain_predicate:?}"
        );
    }
}

#[cfg(test)]
mod projection_tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::{GuardLog, ProjectionSpy};
    use crate::interpreter::{BaseType, ColumnValue, Extent, Value};
    use bit_set::BitSet;
    use intervalsets::{Interval, IntervalSet};

    fn uint() -> Extent {
        Extent::Base(BaseType::UInt)
    }

    fn record_of<T>(fields: Vec<T>) -> HashMap<SmolStr, T> {
        fields
            .into_iter()
            .enumerate()
            .map(|(i, field)| (tuple_field(i), field))
            .collect()
    }

    fn uints(values: &[u64]) -> Tile {
        Tile::Scalar(ColumnValue::UInts(values.to_vec()))
    }

    /// The keys whose field `field` is `position`, and nothing about the others.
    fn field_is(field: usize, position: u64, fields: usize) -> TileGuard {
        let only = Predicate::intervals(IntervalSet::from(Interval::closed(
            Value::UInt(position),
            Value::UInt(position),
        )));
        TileGuard::Function(FunctionGuard::Domain(Predicate::Record(
            (0..fields)
                .map(|i| {
                    let admitted = if i == field {
                        only.clone()
                    } else {
                        Predicate::True
                    };
                    (tuple_field(i), admitted)
                })
                .collect(),
        )))
    }

    /// The key columns and values of a record-keyed tile of integers.
    fn keyed_rows(tile: &Tile) -> (Vec<Vec<u64>>, Vec<i64>) {
        let Tile::DataFunction {
            domain, codomain, ..
        } = tile
        else {
            panic!("a collection, got {tile:?}")
        };
        let Tile::Record {
            fields: columns, ..
        } = &**domain
        else {
            panic!("record keys, got {domain:?}")
        };
        let mut names: Vec<_> = columns.keys().cloned().collect();
        names.sort();
        let keys = names
            .iter()
            .map(|name| match &columns[name] {
                Tile::Scalar(ColumnValue::UInts(column)) => column.clone(),
                other => panic!("a column of positions, got {other:?}"),
            })
            .collect();
        let Tile::Scalar(ColumnValue::Ints(values)) = &**codomain else {
            panic!("integer values, got {codomain:?}")
        };
        (keys, values.clone())
    }

    /// `join` keys a collection by the pair `(x, y)`, and a consumer wants it keyed by
    /// `(y, x)`: the pairs `(0,0) (0,1) (1,0) (1,1)` hold `10 11 12 13`.
    fn swapped_pairs() -> (PermuteRecordDomainProducer, GuardLog) {
        let tiling = Tiling::data_function(
            Extent::Record(record_of(vec![uint(), uint()])),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (input, pulled, _) = ProjectionSpy::new(
            Tile::data_function(
                Tile::record(record_of(vec![uints(&[0, 0, 1, 1]), uints(&[0, 1, 0, 1])])),
                Box::new(Tile::Scalar(ColumnValue::Ints(vec![10, 11, 12, 13]))),
                Predicate::True,
                BitSet::new(),
            ),
            tiling.clone(),
        );
        (
            PermuteRecordDomainProducer {
                base: ProducerBase::unowned(PermuteRecordDomainProducer::alloc_id(), &tiling),
                input: Box::new(input),
                permutation: vec![1, 0],
            },
            pulled,
        )
    }

    /// The input is read whole, and the answer keeps the pairs whose first field, after the
    /// swap, is `1`: the pairs `(1, 0)` and `(1, 1)` of the swapped keys.
    #[test]
    fn a_projection_over_the_permuted_keys_cuts_the_swapped_pairs() {
        let (swapped, pulled) = swapped_pairs();
        let cut = swapped.get(field_is(0, 1, 2));
        assert_eq!(
            keyed_rows(&cut),
            (vec![vec![1, 1], vec![0, 1]], vec![11, 13])
        );
        assert!(pulled.read().unwrap_or_else(PoisonError::into_inner)[0].is_universal());
    }

    /// A release names output keys and reaches the input as the same keys under the input's
    /// field names: rotating `(a, b, c)` to `(b, c, a)`, a release of the rows whose output
    /// field `_0` is `1` releases the input rows whose field `_1` is `1`.
    #[test]
    fn a_release_of_rotated_keys_names_the_input_field_each_came_from() {
        let tiling = Tiling::data_function(
            Extent::Record(record_of(vec![uint(), uint(), uint()])),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let (input, _, released) = ProjectionSpy::new(tiling.empty_tile(), tiling.clone());
        let rotated = PermuteRecordDomainProducer {
            base: ProducerBase::unowned(PermuteRecordDomainProducer::alloc_id(), &tiling),
            input: Box::new(input),
            permutation: vec![1, 2, 0],
        };
        rotated.release(field_is(0, 1, 3));
        assert_eq!(
            *released.read().unwrap_or_else(PoisonError::into_inner),
            [field_is(1, 1, 3)]
        );
    }

    #[test]
    fn permuted_pairs_asked_for_nothing_pull_nothing() {
        let (mut swapped, pulled) = swapped_pairs();
        let tile = swapped.read_in_pipeline(swapped.tiling().empty_guard());
        assert_eq!(tile, swapped.tiling().empty_tile());
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }

    /// `((a, b), c)` keys flattened to `(a, b, c)`: the rows `((0,0),0) ((0,1),1) ((1,0),0)`
    /// hold `10 11 12`.
    fn flattened_triples() -> (FlattenTupleDomainProducer, GuardLog) {
        let nested = Extent::Record(record_of(vec![
            Extent::Record(record_of(vec![uint(), uint()])),
            Extent::Record(record_of(vec![uint()])),
        ]));
        let in_tiling = Tiling::data_function(nested, Tiling::cells(Extent::Base(BaseType::Int)));
        let (input, pulled, _) = ProjectionSpy::new(
            Tile::data_function(
                Tile::record(record_of(vec![
                    Tile::record(record_of(vec![uints(&[0, 0, 1]), uints(&[0, 1, 0])])),
                    Tile::record(record_of(vec![uints(&[0, 1, 0])])),
                ])),
                Box::new(Tile::Scalar(ColumnValue::Ints(vec![10, 11, 12]))),
                Predicate::True,
                BitSet::new(),
            ),
            in_tiling,
        );
        let flat = Tiling::data_function(
            Extent::Record(record_of(vec![uint(), uint(), uint()])),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        (
            FlattenTupleDomainProducer {
                base: ProducerBase::unowned(FlattenTupleDomainProducer::alloc_id(), &flat),
                input: Box::new(input),
                field_map: vec![
                    (tuple_field(0), Some(tuple_field(0))),
                    (tuple_field(0), Some(tuple_field(1))),
                    (tuple_field(1), Some(tuple_field(0))),
                ],
                empty_level: flat.values_at(CurryLevel::OUTERMOST).empty_at_no_rows(),
                level: CurryLevel::OUTERMOST,
            },
            pulled,
        )
    }

    #[test]
    fn a_projection_over_the_flat_keys_cuts_the_flattened_triples() {
        let (flat, pulled) = flattened_triples();
        let cut = flat.get(field_is(2, 0, 3));
        assert_eq!(
            keyed_rows(&cut),
            (vec![vec![0, 1], vec![0, 0], vec![0, 0]], vec![10, 12])
        );
        assert!(pulled.read().unwrap_or_else(PoisonError::into_inner)[0].is_universal());
    }

    #[test]
    fn flattened_triples_asked_for_nothing_pull_nothing() {
        let (mut flat, pulled) = flattened_triples();
        let tile = flat.read_in_pipeline(flat.tiling().empty_guard());
        assert_eq!(tile, flat.tiling().empty_tile());
        assert!(
            pulled
                .read()
                .unwrap_or_else(PoisonError::into_inner)
                .is_empty()
        );
    }
}
