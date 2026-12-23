//! Release/intent guards: [`TileGuard`] (per-[`Tile`](crate::interpreter::Tile) region
//! descriptor) and [`FunctionGuard`] (its function-shaped arm).
//!
//! Region algebra and normalization are specified in `src/interpreter/design-operators.md`,
//! "Guard normalization". These operations preserve regions; they do not approximate releases.

#[cfg(test)]
use crate::interpreter::Tile;
use smol_str::SmolStr;
use std::collections::HashMap;

use crate::ccl::TagMap;
use crate::interpreter::{CurryLevel, Extent, Predicate, Tiling, Value};

/// Specifies a sub-region of interest within a [`Tile`](crate::interpreter::Tile), used for
/// demand-driven computation and incremental release.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TileGuard {
    /// A value with no keys of its own, named under the paths that reach it. The predicate
    /// is `True` (under every path), `False` (under none), or `Qualified { enclosing, here:
    /// True }`: under the enclosing paths `enclosing` admits, the value being the one cell
    /// its path ends in ([leaf rows](TileGuard::leaf_rows)).
    Scalar(Predicate),
    Record(HashMap<SmolStr, TileGuard>),
    /// One region per tag of a [`Tiling::Union`], each within the rows carrying that tag, as a
    /// [`Self::Record`] names one per field.
    Union(TagMap<TileGuard>),
    Function(FunctionGuard),
    /// An aggregate's result, named under the paths that reach it as [`Self::Scalar`] is.
    Aggregation(Predicate),
    /// Union of regions that need separate arms, such as outer keys and partial inner regions.
    /// Construct through [`TileGuard::flatten_or`] so arms do not directly nest `Or`.
    /// Record guards instead combine field by field.
    Or(Vec<TileGuard>),
}

/// A guard whose whole rows have been lifted and whose deeper arms exclude
/// the paths already covered above them. Changing the region consumes this proof.
#[derive(Clone)]
#[cfg_attr(test, derive(PartialEq))]
pub struct NormalizedGuard(TileGuard);

impl std::fmt::Debug for NormalizedGuard {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.0, f)
    }
}

#[cfg(test)]
impl PartialEq<TileGuard> for NormalizedGuard {
    fn eq(&self, other: &TileGuard) -> bool {
        self.0 == *other
    }
}

impl From<TileGuard> for NormalizedGuard {
    fn from(guard: TileGuard) -> Self {
        Self(guard.normalized())
    }
}

impl std::ops::Deref for NormalizedGuard {
    type Target = TileGuard;

    fn deref(&self) -> &TileGuard {
        &self.0
    }
}

impl std::borrow::Borrow<TileGuard> for NormalizedGuard {
    fn borrow(&self) -> &TileGuard {
        &self.0
    }
}

impl NormalizedGuard {
    /// Union lifts complete rows and removes covered descendants. Closing the
    /// result over the tiling also accounts for the domain's complete set of tags.
    pub(crate) fn include(&mut self, other: &Self, tiling: &Tiling) {
        self.0 = self.0.union(&other.0).closed_over(tiling);
        debug_assert_eq!(
            self.0,
            self.0.clone().normalized(),
            "accumulated releases stay normalized"
        );
    }

    pub fn into_inner(self) -> TileGuard {
        self.0
    }
}

impl TileGuard {
    /// Enclosing rows whose entire field this guard names. A partial commit-time
    /// region describes versions inside a store rather than the store field itself.
    pub(crate) fn field_rows(&self) -> Option<&Predicate> {
        match self {
            Self::Scalar(p) | Self::Aggregation(p) => Some(Self::leaf_rows(p)),
            Self::Function(FunctionGuard::Domain(p)) => {
                let (rows, here) = p.split_qualification();
                if p.is_false() {
                    Some(&Predicate::False)
                } else {
                    here.is_true().then_some(rows)
                }
            }
            _ => None,
        }
    }

    /// Extract released row fields that a kernel recomputing an enclosing row must omit.
    /// Commit-time releases inside a store still use the store's version reclamation.
    pub(crate) fn released_fields(&self, tiling: &Tiling) -> Option<TileGuard> {
        fn walk(g: &TileGuard, t: &Tiling, under_rows: bool) -> TileGuard {
            match (g, t) {
                (TileGuard::Or(arms), _) => {
                    TileGuard::flatten_or(arms.iter().map(|arm| walk(arm, t, under_rows)).collect())
                }
                (
                    TileGuard::Function(FunctionGuard::Codomain(inner)),
                    Tiling::DataFunction { codomain, .. },
                ) => TileGuard::Function(FunctionGuard::Codomain(Box::new(walk(
                    inner, codomain, true,
                )))),
                (TileGuard::Record(fields), Tiling::Record(types)) => TileGuard::Record(
                    fields
                        .iter()
                        .map(|(name, field)| (name.clone(), walk(field, &types[name], under_rows)))
                        .collect(),
                ),
                (TileGuard::Union(arms), Tiling::Union(types)) => {
                    TileGuard::Union(arms.map(|tag, arm| {
                        walk(
                            arm,
                            types.get(tag).expect("guard fits its union tiling"),
                            under_rows,
                        )
                    }))
                }
                // A keyless field under rows, a scalar, an accumulator or a store, is released at
                // the rows its guard names whole, whether the guard is the field's or one arm of an
                // `Or` of them.
                (leaf, Tiling::Scalar(_) | Tiling::Aggregation { .. } | Tiling::Store { .. })
                    if under_rows && leaf.field_rows().is_some() =>
                {
                    leaf.clone()
                }
                _ => t.empty_guard(),
            }
        }
        let part = walk(self, tiling, false);
        (!part.is_empty()).then_some(part)
    }

    /// A keyless leaf named under every path, or under none.
    pub fn leaf(whole: bool) -> Predicate {
        match whole {
            true => Predicate::True,
            false => Predicate::False,
        }
    }

    /// The enclosing paths a keyless leaf's predicate names it under: `True` for every
    /// path, `False` for none, and `enclosing` for `Qualified { enclosing, here: True }`.
    ///
    /// A leaf has no key of its own, so the only thing its predicate can say is which paths
    /// above it reach a released cell, and only `Qualified` says that.
    pub(crate) fn leaf_rows(pred: &Predicate) -> &Predicate {
        match pred.split_qualification() {
            (_, here) if here.is_false() => &Predicate::False,
            (enclosing, here) => {
                assert!(
                    here.is_true(),
                    "a keyless leaf's predicate names its one cell whole or not at all: {pred:?}"
                );
                enclosing
            }
        }
    }

    /// This guard with every collection level's predicate replaced by `f(depth, predicate)`,
    /// outermost first: the guard's counterpart of
    /// [`Tile::map_level_predicates`](crate::interpreter::Tile), for an operator that
    /// restates the paths a region names when it hands the region to its input.
    pub(crate) fn map_level_predicates(
        &self,
        f: &mut dyn FnMut(usize, &Predicate) -> Predicate,
    ) -> TileGuard {
        fn walk(
            guard: &TileGuard,
            depth: usize,
            f: &mut dyn FnMut(usize, &Predicate) -> Predicate,
        ) -> TileGuard {
            match guard {
                TileGuard::Function(FunctionGuard::Domain(pred)) => {
                    TileGuard::Function(FunctionGuard::Domain(f(depth, pred)))
                }
                TileGuard::Function(FunctionGuard::Codomain(inner)) => TileGuard::Function(
                    FunctionGuard::Codomain(Box::new(walk(inner, depth + 1, f))),
                ),
                // A record stands over the same rows, so a collection in one of its fields
                // is a level at the record's depth.
                TileGuard::Record(fields) => TileGuard::Record(
                    fields
                        .iter()
                        .map(|(name, field)| (name.clone(), walk(field, depth, f)))
                        .collect(),
                ),
                // A union's arms stand over its rows as a record's fields do.
                TileGuard::Union(arms) => TileGuard::Union(arms.map(|_, arm| walk(arm, depth, f))),
                TileGuard::Or(arms) => {
                    TileGuard::flatten_or(arms.iter().map(|arm| walk(arm, depth, f)).collect())
                }
                // A keyless leaf names the paths above it as a key of this depth would, so a
                // qualified one is restated alike. An unqualified one names every path or none.
                TileGuard::Scalar(pred) if pred.qualifies() => TileGuard::Scalar(f(depth, pred)),
                TileGuard::Aggregation(pred) if pred.qualifies() => {
                    TileGuard::Aggregation(f(depth, pred))
                }
                TileGuard::Scalar(_) | TileGuard::Aggregation(_) => guard.clone(),
            }
        }
        walk(self, 0, f)
    }

    /// Whether the guard covers `path`, with one key per collection level, outermost first.
    /// A record path is covered only when every field covers it; partial field release
    /// does not release the row. Use this when reclaiming state indexed by complete paths.
    pub fn covers_path(&self, path: &[Value]) -> bool {
        self.covers_at(path, 0)
    }

    /// [`covers_path`](Self::covers_path) at the level this guard has stepped down to.
    ///
    /// Keep the full path during recursion: qualified predicates need the enclosing keys,
    /// not just the suffix below `level`.
    fn covers_at(&self, path: &[Value], level: usize) -> bool {
        match self {
            TileGuard::Or(arms) => arms.iter().any(|arm| arm.covers_at(path, level)),
            // A domain guard names whole keys, so the key it names covers every path
            // running through it, however much deeper that path goes.
            TileGuard::Function(FunctionGuard::Domain(pred)) => {
                level < path.len() && pred.contains_path(&path[..=level])
            }
            // A key is there only through what it maps to, so a guard naming everything
            // beneath a key names the key.
            TileGuard::Function(FunctionGuard::Codomain(inner)) => match path.len() > level + 1 {
                true => inner.covers_at(path, level + 1),
                false => inner.is_universal(),
            },
            // The fields stand over the same rows, so a row is released only where every
            // field's part of it is. A path does not say which field it runs into, so a
            // deeper one asks every field too.
            TileGuard::Record(fields) => fields.values().all(|g| g.covers_at(path, level)),
            // A path does not say which tag its row carries, so it is covered where every
            // arm covers it.
            TileGuard::Union(arms) => arms.values().all(|g| g.covers_at(path, level)),
            // A keyless leaf at `level` stands under the path of the `level` keys above it.
            TileGuard::Scalar(pred) | TileGuard::Aggregation(pred) => {
                let rows = TileGuard::leaf_rows(pred);
                rows.is_true() || (path.len() >= level && rows.contains_path(&path[..level]))
            }
        }
    }

    /// Outermost keys covered in full after normalization, for reclaiming whole-key state.
    /// Excludes partial value regions; producers must still suppress released cells there.
    pub fn whole_keys(&self) -> Predicate {
        match TileGuard::flatten_or(vec![self.clone()]) {
            TileGuard::Function(FunctionGuard::Domain(pred)) => pred,
            TileGuard::Or(arms) => arms
                .iter()
                .filter_map(|arm| match arm {
                    TileGuard::Function(FunctionGuard::Domain(pred)) => Some(pred.clone()),
                    _ => None,
                })
                .collect(),
            g if g.is_universal() => Predicate::True,
            _ => Predicate::False,
        }
    }

    /// The keys of the outermost level this guard names any part of: a `Domain` arm names its
    /// keys, a `Codomain` arm the keys its path qualifies, or every key where a level beneath the
    /// outermost names no path, and a cell's guard (`Scalar`, `Aggregation`) beneath a level the
    /// keys its rows' paths qualify. A guard of no collection names every key, and an empty
    /// guard none.
    ///
    /// What a reader of a row beneath its outermost keys reads again whole: every chain can be
    /// pulled at its outermost keys (`TileProducer::restates`).
    pub fn touched_keys(&self) -> Predicate {
        // The outermost keys `keys`, the keys of a level `depth` levels beneath the outermost,
        // reach: through the paths that qualify them, or all of them where a level names no path.
        fn outermost(keys: &Predicate, depth: usize) -> Predicate {
            match (keys, depth) {
                (Predicate::False, _) => Predicate::False,
                (keys, 0) => keys.clone(),
                (Predicate::Qualified { enclosing, .. }, depth) => outermost(enclosing, depth - 1),
                (Predicate::Or(arms), depth) => {
                    arms.iter().map(|arm| outermost(arm, depth)).collect()
                }
                _ => Predicate::True,
            }
        }
        fn touched(guard: &TileGuard, depth: usize) -> Predicate {
            match guard {
                TileGuard::Function(FunctionGuard::Domain(keys)) => outermost(keys, depth),
                TileGuard::Function(FunctionGuard::Codomain(inner)) => touched(inner, depth + 1),
                TileGuard::Or(arms) => arms.iter().map(|arm| touched(arm, depth)).collect(),
                TileGuard::Record(fields) => {
                    fields.values().map(|field| touched(field, depth)).collect()
                }
                // A variant's arms stand over the rows of its level, as a record's fields do.
                TileGuard::Union(arms) => arms.values().map(|arm| touched(arm, depth)).collect(),
                // A cell beneath a level is named by the paths of that level's rows.
                TileGuard::Scalar(rows) | TileGuard::Aggregation(rows) => match depth {
                    0 => match rows.is_false() {
                        true => Predicate::False,
                        false => Predicate::True,
                    },
                    depth => {
                        let rows = if rows.qualifies() {
                            TileGuard::leaf_rows(rows)
                        } else {
                            rows
                        };
                        outermost(rows, depth - 1)
                    }
                },
            }
        }
        touched(self, 0)
    }

    /// Whether any predicate constrains an enclosing path. `Tile::remove_guarded` uses this
    /// to avoid constructing paths when the guard can be evaluated against keys alone.
    pub fn names_a_path(&self) -> bool {
        match self {
            TileGuard::Function(FunctionGuard::Domain(pred)) => pred.qualifies(),
            TileGuard::Scalar(pred) | TileGuard::Aggregation(pred) => pred.qualifies(),
            TileGuard::Function(FunctionGuard::Codomain(inner)) => inner.names_a_path(),
            TileGuard::Record(fields) => fields.values().any(TileGuard::names_a_path),
            TileGuard::Union(arms) => arms.values().any(TileGuard::names_a_path),
            TileGuard::Or(arms) => arms.iter().any(TileGuard::names_a_path),
        }
    }
}

/// Lift whole-value regions to domain guards on their enclosing keys; retain partial regions.
/// Recurse when a lifted region covers another enclosing level in full.
/// See `src/interpreter/design-operators.md`, "Guard normalization".
fn lift(mut chain: TileGuard) -> Vec<TileGuard> {
    let mut depth: usize = 0;
    let mut leaf = &mut chain;
    while let TileGuard::Function(FunctionGuard::Codomain(inner)) = leaf {
        depth += 1;
        leaf = inner;
    }
    let Some(above) = depth.checked_sub(1) else {
        return vec![chain];
    };
    if leaf.is_universal() {
        return lift(
            CurryLevel::new(above)
                .wrap_guard(TileGuard::Function(FunctionGuard::Domain(Predicate::True))),
        );
    }
    let pred = match leaf {
        TileGuard::Function(FunctionGuard::Domain(pred)) => pred,
        // A keyless leaf names its cell under the paths above it, which are the keys of the
        // level above, so the cell under a key is that key.
        TileGuard::Scalar(pred) | TileGuard::Aggregation(pred) => {
            let rows = TileGuard::leaf_rows(pred);
            if rows.is_false() {
                return vec![chain];
            }
            return lift(
                CurryLevel::new(above)
                    .wrap_guard(TileGuard::Function(FunctionGuard::Domain(rows.clone()))),
            );
        }
        TileGuard::Record(fields) => return lift_record(std::mem::take(fields), depth),
        TileGuard::Union(arms) => return lift_union(arms, depth),
        _ => return vec![chain],
    };
    if !has_whole_row(pred) {
        return vec![chain];
    }
    let arms = match std::mem::replace(pred, Predicate::False) {
        Predicate::Or(arms) => arms,
        other => vec![other],
    };
    let (whole, part): (Vec<Predicate>, Vec<Predicate>) = arms
        .into_iter()
        .partition(|arm| matches!(arm, Predicate::Qualified { here, .. } if here.is_true()));

    let mut lifted: Vec<TileGuard> = whole
        .into_iter()
        .flat_map(|arm| {
            let Predicate::Qualified { enclosing, .. } = arm else {
                unreachable!("partitioned on the qualified arms")
            };
            lift(
                CurryLevel::new(above)
                    .wrap_guard(TileGuard::Function(FunctionGuard::Domain(*enclosing))),
            )
        })
        .collect();
    if !part.is_empty() {
        lifted.push(
            CurryLevel::new(depth).wrap_guard(TileGuard::Function(FunctionGuard::Domain(
                Predicate::flatten_or(part),
            ))),
        );
    }
    lifted
}

/// A record at `depth` codomain steps, restated with the keys above it that every field
/// names whole as those keys: a key is released once every field under it is.
///
/// What the fields name beyond those keys stays as a record arm, less the keys the lifted
/// arm names, so the two arms do not both name one region.
fn lift_record(fields: HashMap<SmolStr, TileGuard>, depth: usize) -> Vec<TileGuard> {
    let whole = fields.values().fold(Predicate::True, |acc, field| {
        acc.intersect(&whole_rows(field))
    });
    if whole.is_false() {
        return vec![CurryLevel::new(depth).wrap_guard(TileGuard::Record(fields))];
    }
    let mut covered = vec![Predicate::False; depth];
    covered[depth - 1] = whole.clone();
    let mut lifted = lift(
        CurryLevel::new(depth - 1).wrap_guard(TileGuard::Function(FunctionGuard::Domain(whole))),
    );
    let rest = TileGuard::Record(
        fields
            .into_iter()
            .map(|(name, field)| (name, without_covered_keys(field, &covered)))
            .collect(),
    );
    if !rest.is_empty() {
        lifted.push(CurryLevel::new(depth).wrap_guard(rest));
    }
    lifted
}

/// A union at `depth` codomain steps, restated with the keys above it that every arm names
/// whole as those keys, as [`lift_record`] restates a record's.
///
/// A row carries one tag, and a guard does not say which, so a key is named whole for
/// certain only where every arm names it whole. What the arms name beyond those keys stays as
/// a union arm, so the guard still names exactly the region it named.
fn lift_union(arms: &TagMap<TileGuard>, depth: usize) -> Vec<TileGuard> {
    let union = || CurryLevel::new(depth).wrap_guard(TileGuard::Union(arms.clone()));
    let whole = arms
        .values()
        .fold(Predicate::True, |acc, arm| acc.intersect(&whole_rows(arm)));
    if whole.is_false() {
        return vec![union()];
    }
    let mut covered = vec![Predicate::False; depth];
    covered[depth - 1] = whole.clone();
    let mut lifted = lift(
        CurryLevel::new(depth - 1).wrap_guard(TileGuard::Function(FunctionGuard::Domain(whole))),
    );
    let rest = TileGuard::Union(arms.map(|_, arm| without_covered_keys(arm.clone(), &covered)));
    if !rest.is_empty() {
        lifted.push(CurryLevel::new(depth).wrap_guard(rest));
    }
    lifted
}

/// The paths reaching `guard` under which it names everything: for a guard standing under
/// a level, the keys of that level whose whole value it names.
pub(super) fn whole_rows(guard: &TileGuard) -> Predicate {
    match guard {
        g if g.is_universal() => Predicate::True,
        g if g.is_empty() => Predicate::False,
        TileGuard::Scalar(pred) | TileGuard::Aggregation(pred) => {
            TileGuard::leaf_rows(pred).clone()
        }
        TileGuard::Function(FunctionGuard::Domain(pred)) => whole_under(pred),
        TileGuard::Function(FunctionGuard::Codomain(inner)) => whole_under(&whole_rows(inner)),
        TileGuard::Record(fields) => fields.values().fold(Predicate::True, |acc, field| {
            acc.intersect(&whole_rows(field))
        }),
        TileGuard::Union(arms) => arms
            .values()
            .fold(Predicate::True, |acc, arm| acc.intersect(&whole_rows(arm))),
        TileGuard::Or(arms) => arms.iter().map(whole_rows).collect(),
    }
}

/// The enclosing paths under which `pred` admits every key: `True` for `True`, `enclosing`
/// for an arm `Qualified { enclosing, here: True }`, and nothing for an arm admitting only
/// some keys, since the keys still to come are not among them.
fn whole_under(pred: &Predicate) -> Predicate {
    match pred {
        Predicate::Or(arms) => arms.iter().map(whole_under).collect(),
        p if p.is_true() => Predicate::True,
        Predicate::Qualified { enclosing, here } if here.is_true() => (**enclosing).clone(),
        _ => Predicate::False,
    }
}

/// `guard` without what the levels above it name whole, `covered[d]` being the keys of
/// level `d` named whole ([`Predicate::without_covered`]).
fn without_covered_keys(guard: TileGuard, covered: &[Predicate]) -> TileGuard {
    let keep = |pred: Predicate| pred.without_covered(covered).unwrap_or(pred);
    match guard {
        TileGuard::Scalar(pred) => TileGuard::Scalar(keep(pred)),
        TileGuard::Aggregation(pred) => TileGuard::Aggregation(keep(pred)),
        TileGuard::Function(FunctionGuard::Domain(pred)) => {
            TileGuard::Function(FunctionGuard::Domain(keep(pred)))
        }
        TileGuard::Function(FunctionGuard::Codomain(inner)) => {
            let mut deeper = covered.to_vec();
            deeper.push(Predicate::False);
            TileGuard::Function(FunctionGuard::Codomain(Box::new(without_covered_keys(
                *inner, &deeper,
            ))))
        }
        TileGuard::Record(fields) => TileGuard::Record(
            fields
                .into_iter()
                .map(|(name, field)| (name, without_covered_keys(field, covered)))
                .collect(),
        ),
        TileGuard::Union(arms) => {
            TileGuard::Union(arms.map(|_, arm| without_covered_keys(arm.clone(), covered)))
        }
        TileGuard::Or(arms) => TileGuard::flatten_or(
            arms.into_iter()
                .map(|arm| without_covered_keys(arm, covered))
                .collect(),
        ),
    }
}

/// Translate release through `levels` shared collection levels with different values below.
/// Normalization lifts whole-value regions to domain guards on their enclosing shared keys.
/// Those key releases pass through unchanged; empty and universal guards return before the walk.
/// The callback receives only partial value regions, which release no input values. The operator
/// retains those values until the enclosing key or whole value is released.
pub(crate) fn through_shared_levels(guard: TileGuard, levels: usize, input: &Tiling) -> TileGuard {
    through_standing_levels(guard, levels, input, &mut |beneath| {
        let values = input.values_at(CurryLevel::new(levels));
        match beneath.is_universal() {
            true => values.universal_guard(),
            false => values.empty_guard(),
        }
    })
}

/// Translate release through `levels` unchanged collection levels, using `beneath` at their end.
/// Normalize first and preserve domain guards above that depth. Call `beneath` separately for
/// each normalized arm that reaches depth `levels`, including depth zero.
/// Empty and universal guards return the input's corresponding guard without calling `beneath`.
pub(crate) fn through_standing_levels(
    guard: TileGuard,
    levels: usize,
    input: &Tiling,
    beneath: &mut dyn FnMut(TileGuard) -> TileGuard,
) -> TileGuard {
    fn walk(
        guard: TileGuard,
        depth: usize,
        levels: usize,
        beneath: &mut dyn FnMut(TileGuard) -> TileGuard,
    ) -> TileGuard {
        if depth == levels {
            return beneath(guard);
        }
        match guard {
            TileGuard::Function(FunctionGuard::Codomain(inner)) => TileGuard::Function(
                FunctionGuard::Codomain(Box::new(walk(*inner, depth + 1, levels, beneath))),
            ),
            // A canonical arm is a chain of codomain steps, so what ends it above the
            // standing levels' bottom names their keys.
            keys => keys,
        }
    }
    let restated = match guard.normalized() {
        g if g.is_empty() => return input.empty_guard(),
        g if g.is_universal() => return input.universal_guard(),
        g if g.only_keys(levels) => return g,
        TileGuard::Or(arms) => TileGuard::flatten_or(
            arms.into_iter()
                .map(|arm| walk(arm, 0, levels, beneath))
                .collect(),
        ),
        arm => TileGuard::flatten_or(vec![walk(arm, 0, levels, beneath)]),
    };
    match restated {
        // The input's own empty guard, which for a collection is `Domain(False)`, however the
        // walk came to name nothing.
        g if g.is_empty() => input.empty_guard(),
        g => g,
    }
}

/// `guard`, released against a record of fields standing at `level` beneath collection
/// levels every field shares, restated for the operand that holds field `field`: the shared
/// levels pass through, and at the record the operand gets its own field's part.
///
/// A guard at the record naming it whole names every field whole, and a record guard names
/// each field's part by that field. Any other non-empty shape at the record is not a region of
/// a record, and fails rather than being answered with a smaller guard. `operand` is the
/// operand's own tiling.
pub(crate) fn onto_record_field(
    guard: TileGuard,
    level: usize,
    field: &str,
    operand: &Tiling,
) -> TileGuard {
    fn walk(
        guard: TileGuard,
        depth: usize,
        level: usize,
        field: &str,
        operand: &Tiling,
    ) -> TileGuard {
        if depth == level {
            let values = operand.values_at(CurryLevel::new(depth));
            return match guard {
                g if g.is_universal() => values.universal_guard(),
                TileGuard::Record(mut fields) => {
                    fields.remove(field).unwrap_or_else(|| values.empty_guard())
                }
                TileGuard::Or(arms) => TileGuard::flatten_or(
                    arms.into_iter()
                        .map(|arm| walk(arm, depth, level, field, operand))
                        .collect(),
                ),
                g if g.is_empty() => values.empty_guard(),
                g => unreachable!(
                    "a guard at a record of fields is universal, empty, a record or a union of \
                     those, got {g:?} at level {level}"
                ),
            };
        }
        match guard {
            TileGuard::Or(arms) => TileGuard::flatten_or(
                arms.into_iter()
                    .map(|arm| walk(arm, depth, level, field, operand))
                    .collect(),
            ),
            TileGuard::Function(FunctionGuard::Codomain(inner)) => TileGuard::Function(
                FunctionGuard::Codomain(Box::new(walk(*inner, depth + 1, level, field, operand))),
            ),
            other => other,
        }
    }
    match walk(guard.normalized(), 0, level, field, operand) {
        g if g.is_empty() => operand.empty_guard(),
        g => g,
    }
}

/// Whether two guards name the same place — the same nesting, down to the predicate.
fn same_place(a: &TileGuard, b: &TileGuard) -> bool {
    match (a, b) {
        (
            TileGuard::Function(FunctionGuard::Domain(_)),
            TileGuard::Function(FunctionGuard::Domain(_)),
        ) => true,
        (
            TileGuard::Function(FunctionGuard::Codomain(x)),
            TileGuard::Function(FunctionGuard::Codomain(y)),
        ) => same_place(x, y),
        // A record's fields are cells of their own, so two record guards union field by
        // field ([`TileGuard::union`]) whatever each field names.
        (TileGuard::Record(_), TileGuard::Record(_)) => true,
        (TileGuard::Union(_), TileGuard::Union(_)) => true,
        (TileGuard::Scalar(_), TileGuard::Scalar(_))
        | (TileGuard::Aggregation(_), TileGuard::Aggregation(_)) => true,
        _ => false,
    }
}

/// The union of two guards naming the same place, which [`same_place`] has established.
fn union_in_place(a: &TileGuard, b: &TileGuard) -> TileGuard {
    match (a, b) {
        (
            TileGuard::Function(FunctionGuard::Domain(p)),
            TileGuard::Function(FunctionGuard::Domain(q)),
        ) => TileGuard::Function(FunctionGuard::Domain(p.union(q))),
        (
            TileGuard::Function(FunctionGuard::Codomain(x)),
            TileGuard::Function(FunctionGuard::Codomain(y)),
        ) => TileGuard::Function(FunctionGuard::Codomain(Box::new(union_in_place(x, y)))),
        (TileGuard::Record(_), TileGuard::Record(_))
        | (TileGuard::Union(_), TileGuard::Union(_))
        | (TileGuard::Scalar(_), TileGuard::Scalar(_))
        | (TileGuard::Aggregation(_), TileGuard::Aggregation(_)) => a.union(b),
        _ => unreachable!("only two guards naming one place are unioned this way"),
    }
}

/// The domain predicate `arm` names, with how many codomain steps in it sits, where `arm`
/// is a chain of codomain steps ending in a domain guard.
fn domain_at(arm: &TileGuard) -> Option<(usize, &Predicate)> {
    match arm {
        TileGuard::Function(FunctionGuard::Domain(pred)) => Some((0, pred)),
        TileGuard::Function(FunctionGuard::Codomain(inner)) => {
            domain_at(inner).map(|(depth, pred)| (depth + 1, pred))
        }
        _ => None,
    }
}

/// `arm`, a chain [`domain_at`] reads, naming `pred` at its end instead.
fn with_domain(arm: &TileGuard, pred: Predicate) -> TileGuard {
    match arm {
        TileGuard::Function(FunctionGuard::Domain(_)) => {
            TileGuard::Function(FunctionGuard::Domain(pred))
        }
        TileGuard::Function(FunctionGuard::Codomain(inner)) => {
            TileGuard::Function(FunctionGuard::Codomain(Box::new(with_domain(inner, pred))))
        }
        other => unreachable!("only a chain ending in a domain guard is rewritten: {other:?}"),
    }
}

/// `arm`, a chain of codomain steps ending in a record or a keyless leaf, `depth` steps in so far,
/// without the paths the domain arms `above` name whole. `above[d]` is the domain arm at depth `d`.
fn without_covered_beneath(arm: &TileGuard, above: &[Predicate], depth: usize) -> TileGuard {
    match arm {
        TileGuard::Function(FunctionGuard::Codomain(inner)) => TileGuard::Function(
            FunctionGuard::Codomain(Box::new(without_covered_beneath(inner, above, depth + 1))),
        ),
        leaf if depth == 0 => leaf.clone(),
        leaf => {
            let mut levels: Vec<Predicate> = above.iter().take(depth).cloned().collect();
            levels.resize(depth, Predicate::False);
            without_paths(leaf, &levels)
        }
    }
}

/// `guard`, standing `above.len()` levels in, without the paths `above` names whole.
fn without_paths(guard: &TileGuard, above: &[Predicate]) -> TileGuard {
    if Predicate::covered_from(above).is_false() {
        return guard.clone();
    }
    match guard {
        TileGuard::Function(FunctionGuard::Domain(keys)) => {
            TileGuard::Function(FunctionGuard::Domain(beyond(keys, above)))
        }
        TileGuard::Function(FunctionGuard::Codomain(inner)) => {
            let mut deeper = above.to_vec();
            deeper.push(Predicate::False);
            TileGuard::Function(FunctionGuard::Codomain(Box::new(without_paths(
                inner, &deeper,
            ))))
        }
        TileGuard::Record(fields) => TileGuard::Record(
            fields
                .iter()
                .map(|(name, field)| (name.clone(), without_paths(field, above)))
                .collect(),
        ),
        TileGuard::Union(arms) => TileGuard::Union(arms.map(|_, arm| without_paths(arm, above))),
        TileGuard::Scalar(cells) => TileGuard::Scalar(Predicate::qualified(
            leaf_rows_beyond(cells, above),
            Predicate::True,
        )),
        TileGuard::Aggregation(cells) => TileGuard::Aggregation(Predicate::qualified(
            leaf_rows_beyond(cells, above),
            Predicate::True,
        )),
        TileGuard::Or(arms) => {
            let kept: Vec<TileGuard> = arms
                .iter()
                .map(|arm| without_paths(arm, above))
                .filter(|arm| !arm.is_empty())
                .collect();
            match kept.len() {
                0 => without_paths(&arms[0], above),
                1 => kept.into_iter().next().unwrap(),
                _ => TileGuard::Or(kept),
            }
        }
    }
}

/// A deeper domain can only overlap an earlier whole row through its enclosing
/// path. A disjoint component proves separation. Other shapes use exact subtraction.
fn separate_domains(arms: &[TileGuard]) -> bool {
    use intervalsets::Bounding;

    fn apart(left: &Predicate, right: &Predicate, levels: usize) -> bool {
        if levels > 0 {
            return matches!(right, Predicate::Qualified { enclosing, .. }
                if apart(left, enclosing, levels - 1));
        }
        match (left, right) {
            (Predicate::Intervals(a), Predicate::Intervals(b)) => {
                // Canonical runs ascend. A run ending before the opposite run
                // starts cannot touch that run or any later one.
                let mut left = a.intervals().as_slice();
                let mut right = b.intervals().as_slice();
                while let ([x, xs @ ..], [y, ys @ ..]) = (left, right) {
                    if x.rval()
                        .zip(y.lval())
                        .is_some_and(|(end, start)| end < start)
                    {
                        left = xs;
                    } else if y
                        .rval()
                        .zip(x.lval())
                        .is_some_and(|(end, start)| end < start)
                    {
                        right = ys;
                    } else {
                        return false;
                    }
                }
                true
            }
            (
                Predicate::Qualified {
                    enclosing: a,
                    here: x,
                },
                Predicate::Qualified {
                    enclosing: b,
                    here: y,
                },
            ) => apart(a, b, 0) || apart(x, y, 0),
            _ => false,
        }
    }

    for (index, arm) in arms.iter().enumerate() {
        let Some((depth, keys)) = domain_at(arm) else {
            return false;
        };
        for other in &arms[..index] {
            let Some((level, rows)) = domain_at(other) else {
                return false;
            };
            let separate = if depth > level {
                apart(rows, keys, depth - level)
            } else {
                level > depth && apart(keys, rows, level - depth)
            };
            if !separate {
                return false;
            }
        }
    }
    true
}

/// `arms`, each at most one per place, without what a shallower domain arm names whole
/// ([`Predicate::without_covered`]). An arm left naming nothing is dropped, unless every
/// arm is.
fn without_covered_arms(arms: Vec<TileGuard>) -> Vec<TileGuard> {
    if arms.len() < 2 || separate_domains(&arms) {
        return arms;
    }
    let depths: Vec<(usize, Predicate)> = arms
        .iter()
        .filter_map(|arm| domain_at(arm).map(|(depth, pred)| (depth, pred.clone())))
        .collect();
    let Some(deepest) = depths.iter().map(|(depth, _)| *depth).max() else {
        return arms;
    };
    let mut above = vec![Predicate::False; deepest + 1];
    for (depth, pred) in depths {
        above[depth] = pred;
    }
    let pruned: Vec<TileGuard> = arms
        .into_iter()
        .map(|arm| match domain_at(&arm) {
            Some((depth, pred)) if depth > 0 => match pred.without_covered(&above[..depth]) {
                Some(kept) => with_domain(&arm, kept),
                None => arm,
            },
            Some(_) => arm,
            None => without_covered_beneath(&arm, &above, 0),
        })
        .collect();
    match pruned.iter().any(|arm| !arm.is_empty()) {
        true => pruned.into_iter().filter(|arm| !arm.is_empty()).collect(),
        false => pruned.into_iter().take(1).collect(),
    }
}

/// Combine two record guards field by field.
///
/// Both guards describe the same `Tiling::Record`, so they name the same fields;
/// a mismatch means two guards for different tilings met, which no producer can
/// act on.
fn zip_fields(
    m1: &HashMap<SmolStr, TileGuard>,
    m2: &HashMap<SmolStr, TileGuard>,
    combine: impl Fn(&TileGuard, &TileGuard) -> TileGuard,
) -> HashMap<SmolStr, TileGuard> {
    assert_eq!(
        m1.len(),
        m2.len(),
        "Incompatible record guards: {m1:?} vs {m2:?}"
    );
    m1.iter()
        .map(|(k, g)| {
            let other = m2.get(k).unwrap_or_else(|| {
                panic!("Incompatible record guards: {m1:?} vs {m2:?}");
            });
            (k.clone(), combine(g, other))
        })
        .collect()
}

/// Combine two union guards arm by arm, as [`zip_fields`] combines record guards: both describe
/// the same `Tiling::Union`, so they name the same tags.
fn zip_arms(
    a: &TagMap<TileGuard>,
    b: &TagMap<TileGuard>,
    combine: impl Fn(&TileGuard, &TileGuard) -> TileGuard,
) -> TagMap<TileGuard> {
    assert_eq!(
        a.len(),
        b.len(),
        "Incompatible union guards: {a:?} vs {b:?}"
    );
    a.map(|tag, g| {
        let other = b
            .get(tag)
            .unwrap_or_else(|| panic!("Incompatible union guards: {a:?} vs {b:?}"));
        combine(g, other)
    })
}

fn has_whole_row(pred: &Predicate) -> bool {
    pred.arms_or_self()
        .iter()
        .any(|arm| matches!(arm, Predicate::Qualified { here, .. } if here.is_true()))
}

impl TileGuard {
    /// A release that passes through a transform without reaching its values.
    pub(crate) fn shared_keys(&self, levels: usize) -> bool {
        self.only_keys(levels) && !self.is_empty() && !self.is_universal()
    }

    fn stable_domain(&self, above: usize) -> bool {
        domain_at(self).is_some_and(|(depth, pred)| {
            (above == 0 && depth == 0) || (!pred.is_true() && !has_whole_row(pred))
        })
    }

    pub(crate) fn normalized(self) -> Self {
        match self {
            Self::Or(arms)
                if arms.len() > 1
                    && arms.iter().all(|arm| {
                        arm.stable_domain(0) && !arm.is_empty() && !arm.is_universal()
                    })
                    && separate_domains(&arms) =>
            {
                Self::Or(arms)
            }
            Self::Or(arms) => Self::flatten_or(arms),
            guard if guard.stable_domain(0) => guard,
            guard => Self::flatten_or(vec![guard]),
        }
    }

    /// Every arm of this normalized guard ends at a key above the shared value.
    fn only_keys(&self, levels: usize) -> bool {
        match self {
            Self::Or(arms) => arms.iter().all(|arm| arm.only_keys(levels)),
            arm => domain_at(arm).is_some_and(|(depth, _)| depth < levels),
        }
    }

    /// Normalize a nonempty union: distribute codomain steps, lift whole regions, combine
    /// matching shapes and prune covered inner domains. Return one arm without an `Or` wrapper.
    /// Panics for no arms. See `src/interpreter/design-operators.md`, "Guard normalization".
    pub(crate) fn flatten_or(arms: Vec<TileGuard>) -> TileGuard {
        // A single domain has no siblings to merge or subtract. Only a whole
        // row at a nested level can change its depth.
        if let [arm] = arms.as_slice()
            && arm.stable_domain(0)
        {
            return arms.into_iter().next().unwrap();
        }
        // Every arm is a chain of codomain steps ending in one guard, so arms naming the same
        // place merge and the covered ones are found. A codomain step over an `Or` is
        // the `Or` of that step over each arm, which is how it becomes chains.
        fn chains(guard: TileGuard, depth: usize, flat: &mut Vec<TileGuard>) {
            if guard.stable_domain(depth) {
                flat.push(CurryLevel::new(depth).wrap_guard(guard));
                return;
            }
            match guard {
                TileGuard::Or(arms) => {
                    for arm in arms {
                        chains(arm, depth, flat);
                    }
                }
                TileGuard::Function(FunctionGuard::Codomain(inner)) => {
                    chains(*inner, depth + 1, flat)
                }
                other => flat.extend(lift(CurryLevel::new(depth).wrap_guard(other))),
            }
        }
        let mut flat = Vec::with_capacity(arms.len());
        for arm in arms {
            chains(arm, 0, &mut flat);
        }
        if let Some(i) = flat.iter().position(TileGuard::is_universal) {
            return flat.swap_remove(i);
        }
        // Filter empty guards; if all are empty, keep the first as a canonical empty sentinel.
        if flat.iter().any(|g| !g.is_empty()) {
            flat.retain(|g| !g.is_empty());
        } else {
            flat.truncate(1);
        }
        // Two arms naming the same place are one arm over the union of what they name.
        // Leaving them apart would make a guard's shape depend on how it was assembled,
        // and a consumer that matches on the shape reads that as a different guard.
        let mut merged: Vec<TileGuard> = Vec::with_capacity(flat.len());
        let mut combined = false;
        for arm in flat {
            match merged.iter().position(|g| same_place(g, &arm)) {
                Some(i) => {
                    merged[i] = union_in_place(&merged[i], &arm);
                    combined = true;
                }
                None => merged.push(arm),
            }
        }
        // A region beneath a key a shallower arm names whole is already named. A sequential
        // drive releases the rows before the running one whole and the running one's
        // positions beneath, so without this every row it finishes leaves an arm behind and
        // the guard — and every union into it — grows with the number of rows run.
        let merged = without_covered_arms(merged);
        // Combining two arms can make one name everything beneath some keys where neither part
        // did, so the arms are lifted again. Each lift that changes an arm moves part of it to a
        // shallower level, so the recursion ends within the guard's depth.
        if combined {
            let relifted: Vec<TileGuard> = merged.iter().cloned().flat_map(lift).collect();
            if relifted != merged {
                return Self::flatten_or(relifted);
            }
        }
        match merged.len() {
            0 => unreachable!("flatten_or called with no arms"),
            1 => merged.into_iter().next().unwrap(),
            _ => TileGuard::Or(merged),
        }
    }

    pub fn intersect(&self, other: &TileGuard) -> TileGuard {
        self.intersect_at(other, 0)
    }

    /// [`intersect`](Self::intersect) at the level these two guards sit at.
    ///
    /// A predicate names its level by where it sits in the chain, so a meet that has to
    /// write one — a domain guard against a codomain guard — needs to know which level
    /// that is. `covers_at` and `check_from_under` thread it for the same reason.
    fn intersect_at(&self, other: &TileGuard, level: usize) -> TileGuard {
        match (self, other) {
            (TileGuard::Scalar(p), TileGuard::Scalar(q)) => TileGuard::Scalar(p.intersect(q)),
            (TileGuard::Aggregation(p), TileGuard::Aggregation(q)) => {
                TileGuard::Aggregation(p.intersect(q))
            }
            (TileGuard::Function(f1), TileGuard::Function(f2)) => {
                TileGuard::Function(f1.intersect_at(f2, level))
            }
            (TileGuard::Record(m1), TileGuard::Record(m2)) => {
                TileGuard::Record(zip_fields(m1, m2, |a, b| a.intersect_at(b, level)))
            }
            (TileGuard::Union(a1), TileGuard::Union(a2)) => {
                TileGuard::Union(zip_arms(a1, a2, |a, b| a.intersect_at(b, level)))
            }
            // Or distributes over intersect: (A | B) & C = (A & C) | (B & C).
            (TileGuard::Or(arms), g) | (g, TileGuard::Or(arms)) => {
                TileGuard::flatten_or(arms.iter().map(|a| a.intersect_at(g, level)).collect())
            }
            _ => panic!("Intersect on incompatible guards {self:?} and {other:?}"),
        }
    }

    /// Accumulate the regions of two guards for the same tiling.
    /// Panics on incompatible variants or different record field sets.
    /// Function regions that cannot combine into one arm remain a normalized `Or`.
    pub fn union(&self, other: &TileGuard) -> TileGuard {
        match (self, other) {
            (TileGuard::Scalar(p), TileGuard::Scalar(q)) => TileGuard::Scalar(p.union(q)),
            (TileGuard::Aggregation(p), TileGuard::Aggregation(q)) => {
                TileGuard::Aggregation(p.union(q))
            }
            // Two function guards whose shapes have no common arm stay side by side: an
            // `Or` names the union exactly, where an arm invented to hold the pair would
            // have to over- or under-approximate it.
            // A merged arm can come to name everything beneath some keys, which is naming
            // the keys, so it goes through the canonical form.
            (TileGuard::Function(f1), TileGuard::Function(f2)) => match f1.union(f2) {
                Some(merged) => TileGuard::flatten_or(vec![TileGuard::Function(merged)]),
                None => TileGuard::flatten_or(vec![self.clone(), other.clone()]),
            },
            // Field regions combine independently, unlike Predicate::Record's conjunction
            // over components of a record value. Keep the per-field shape consumers use.
            (TileGuard::Record(m1), TileGuard::Record(m2)) => {
                TileGuard::Record(zip_fields(m1, m2, TileGuard::union))
            }
            // Arm regions combine independently, as fields do; whole rows lift through the
            // canonical form ([`lift_union`]).
            (TileGuard::Union(a1), TileGuard::Union(a2)) => {
                TileGuard::flatten_or(vec![TileGuard::Union(zip_arms(a1, a2, TileGuard::union))])
            }
            // Or: accumulate all arms, flattening nested Ors.
            (TileGuard::Or(arms), g) | (g, TileGuard::Or(arms)) => {
                let mut new_arms = arms.clone();
                new_arms.push(g.clone());
                TileGuard::flatten_or(new_arms)
            }
            _ => panic!("Union on incompatible guards {self:?} and {other:?}"),
        }
    }

    /// This guard of `tiling`, closed over what the tiling says of its keys.
    ///
    /// A guard of a union domain's outermost keys is the universal or the empty guard where it
    /// names every tag of the domain whole or names none of it ([`Predicate::over_every_tag`]).
    /// `Predicate::as_bool` answers `None` for `rest: false` with every named tag `True`, because
    /// the predicate does not know the domain's tags; the tiling supplies them, so one guard per
    /// arm adds up to the universal guard. Nested unions close from the inside out, so an
    /// arm can become whole while another is still partial.
    ///
    /// An arm naming keys beneath the outermost collection is dropped where it names no key of
    /// its level's extent. Over a finite range of positions those are the paths of a row past its
    /// last position, which a difference of nested guards leaves (`guard_minus`). Over a union's
    /// tags they are the keys under no tag of the union. A guard every arm of
    /// which is dropped is the empty guard. Any other guard is answered as it is.
    pub fn closed_over(self, tiling: &Tiling) -> TileGuard {
        self.closed_over_tags(tiling)
            .closed_over_levels(tiling, false)
    }

    /// Close a notification over the receiver's keys while preserving positional row ends.
    /// Each arm can land independently, including a field update beside a row end.
    pub(crate) fn closed_keeping_row_ends(self, tiling: &Tiling) -> TileGuard {
        match self {
            TileGuard::Or(arms) => TileGuard::flatten_or(
                arms.into_iter()
                    .map(|arm| arm.closed_keeping_row_ends(tiling))
                    .collect(),
            ),
            arm => arm
                .closed_over_tags(tiling)
                .closed_over_levels(tiling, true),
        }
    }

    /// The arms of this guard that name a key of their level's extent, where the extent is a
    /// finite range of positions beneath the outermost collection
    /// ([`closed_over`](Self::closed_over)).
    fn closed_over_levels(self, tiling: &Tiling, keep_row_ends: bool) -> TileGuard {
        let keep = |arm: &TileGuard| !names_no_key_of_its_level(arm, tiling, 0, keep_row_ends);
        let Self::Or(mut arms) = self else {
            return if keep(&self) {
                self
            } else {
                tiling.empty_guard()
            };
        };
        let before = arms.len();
        arms.retain(keep);
        match arms.len() {
            0 => tiling.empty_guard(),
            n if n == before => Self::Or(arms),
            _ => Self::flatten_or(arms),
        }
    }

    pub(crate) fn closed_over_tags(mut self, tiling: &Tiling) -> TileGuard {
        self.close_tags(tiling);
        self
    }

    fn close_tags(&mut self, tiling: &Tiling) {
        // A record's fields forward releases to independent producers. Close
        // each field over the same tags its producer sees.
        if let (TileGuard::Record(fields), Tiling::Record(types)) = (&mut *self, tiling) {
            for (name, field) in fields {
                field.close_tags(&types[name]);
            }
        }
        if let TileGuard::Function(FunctionGuard::Domain(keys)) = self {
            keys.close_over_tags(tiling);
        }
    }

    pub fn is_universal(&self) -> bool {
        match self {
            TileGuard::Scalar(pred) | TileGuard::Aggregation(pred) => pred.as_bool() == Some(true),
            TileGuard::Record(m) => m.values().all(TileGuard::is_universal),
            TileGuard::Union(arms) => arms.values().all(TileGuard::is_universal),
            TileGuard::Function(g) => g.is_universal(),
            // Or is universal if any arm covers everything.
            TileGuard::Or(arms) => arms.iter().any(TileGuard::is_universal),
        }
    }

    pub fn is_empty(&self) -> bool {
        match self {
            TileGuard::Scalar(pred) | TileGuard::Aggregation(pred) => pred.as_bool() == Some(false),
            // Record: empty only when every field guard is empty — i.e., there
            // is nothing to release from any field.  (Fields are managed
            // independently, so a guard with one empty field is still meaningful
            // for the non-empty fields.)
            TileGuard::Record(m) => m.values().all(TileGuard::is_empty),
            TileGuard::Union(arms) => arms.values().all(TileGuard::is_empty),
            TileGuard::Function(g) => g.is_empty(),
            // Or is empty only when every arm is empty.
            TileGuard::Or(arms) => arms.iter().all(TileGuard::is_empty),
        }
    }

    /// Returns whether this guard is universal, panicking unless it is universal
    /// or empty — for producers that can only reclaim all or nothing. Quietly
    /// dropping a partial guard would leave them free to re-emit the released
    /// region, since a producer records the guard either way. `context` names the
    /// producer in the panic message.
    pub fn expect_universal_or_empty(&self, context: &str) -> bool {
        if self.is_empty() {
            false
        } else if self.is_universal() {
            true
        } else {
            panic!("{context} cannot honor the partial release guard {self:?}")
        }
    }

    /// This guard, over the tiling of a value whose type is a width-subtype of `tiling`'s,
    /// restated over `tiling`, which a consumer reads that value as. A union arm the
    /// narrower value has no tag for holds nothing of it, so the guard names it empty, as a
    /// [`VariantWrap`](crate::interpreter::tile_operators::VariantWrap) names its
    /// other arms. [`Self::narrowed_to`] is the inverse.
    pub fn widened_to(self, tiling: &Tiling) -> TileGuard {
        match (self, tiling) {
            (TileGuard::Or(arms), _) => {
                TileGuard::flatten_or(arms.into_iter().map(|g| g.widened_to(tiling)).collect())
            }
            (TileGuard::Union(arms), Tiling::Union(layouts)) => {
                assert!(
                    arms.iter().all(|(tag, _)| layouts.get(tag).is_some()),
                    "a width-subtype's tags are a subset of the wider union's: {arms:?} vs \
                     {layouts:?}"
                );
                TileGuard::Union(layouts.map(|tag, layout| match arms.get(tag) {
                    Some(g) => g.clone().widened_to(layout),
                    None => layout.empty_guard(),
                }))
            }
            (TileGuard::Record(fields), Tiling::Record(layouts)) => TileGuard::Record(
                fields
                    .into_iter()
                    .map(|(name, g)| {
                        let layout = layouts
                            .get(&name)
                            .unwrap_or_else(|| panic!("no field `{name}` in {layouts:?}"));
                        (name, g.widened_to(layout))
                    })
                    .collect(),
            ),
            (
                TileGuard::Function(FunctionGuard::Codomain(g)),
                Tiling::DataFunction { codomain, .. },
            ) => TileGuard::Function(FunctionGuard::Codomain(Box::new(g.widened_to(codomain)))),
            (g, _) => g,
        }
    }

    /// This guard, over `tiling`'s width-supertype, restated over `tiling`: the inverse of
    /// [`Self::widened_to`]. A union arm `tiling` has no tag for holds nothing of a value of
    /// `tiling`, so dropping it loses nothing.
    pub fn narrowed_to(self, tiling: &Tiling) -> TileGuard {
        match (self, tiling) {
            (TileGuard::Or(arms), _) => {
                TileGuard::flatten_or(arms.into_iter().map(|g| g.narrowed_to(tiling)).collect())
            }
            (TileGuard::Union(arms), Tiling::Union(layouts)) => {
                TileGuard::Union(layouts.map(|tag, layout| {
                    arms.get(tag)
                        .unwrap_or_else(|| {
                            panic!(
                                "a union guard names every tag of its tiling's subtype: {arms:?}"
                            )
                        })
                        .clone()
                        .narrowed_to(layout)
                }))
            }
            (TileGuard::Record(fields), Tiling::Record(layouts)) => TileGuard::Record(
                fields
                    .into_iter()
                    .map(|(name, g)| {
                        let layout = layouts
                            .get(&name)
                            .unwrap_or_else(|| panic!("no field `{name}` in {layouts:?}"));
                        (name, g.narrowed_to(layout))
                    })
                    .collect(),
            ),
            (
                TileGuard::Function(FunctionGuard::Codomain(g)),
                Tiling::DataFunction { codomain, .. },
            ) => TileGuard::Function(FunctionGuard::Codomain(Box::new(g.narrowed_to(codomain)))),
            (g, _) => g,
        }
    }

    /// Check whether this guard is structurally compatible with `tiling`.
    ///
    /// A guard is compatible when its variant matches the shape of the tiling
    /// it was derived from — e.g., a [`TileGuard::Scalar`] guard belongs to a
    /// [`Tiling::Scalar`] tiling.  Used to assert that a guard passed to
    /// [`crate::interpreter::tile_operators::Release::release`] is well-formed.
    pub fn check_from(&self, tiling: &Tiling) -> bool {
        self.check_from_under(tiling, &[])
    }

    /// [`check_from`](Self::check_from), carrying the extents of the levels this guard
    /// already stepped through.
    ///
    /// A predicate naming an enclosing path is checked against that path's extents
    /// ([`Predicate::is_applicable_over`]), so a `Codomain` step has to hand the level it
    /// came from down with it. Checking a qualified predicate against its own level alone
    /// reads it as unqualified and refuses it.
    fn check_from_under(&self, tiling: &Tiling, above: &[&Extent]) -> bool {
        match (self, tiling) {
            // A keyless leaf names the paths above it and nothing of its own.
            (TileGuard::Scalar(pred), Tiling::Scalar(_))
            | (TileGuard::Aggregation(pred), Tiling::Aggregation { .. }) => {
                let rows = TileGuard::leaf_rows(pred);
                rows.as_bool().is_some() || rows.is_applicable_over(above)
            }

            // DataFunction tilings can have domain guards which are always allowed, or
            // codomain guards which match their codomain tiling. A Store shares the
            // function shape: consumers release a prefix of its position domain
            // (a `Domain` guard) — that is its only release form (a store's
            // `to_guard` is `Function(Domain(_))`), so no `Codomain` arm.
            //
            // Its positions are a level like any other, so the levels it was reached
            // through go down with it: an induction store holds one store per row, and a release
            // naming the positions of *one* of them qualifies its predicate by that row.
            // Checked against the store's own domain alone, such a predicate reads as
            // unqualified and is refused.
            (TileGuard::Function(FunctionGuard::Domain(pred)), Tiling::Store { domain, .. }) => {
                let mut levels = above.to_vec();
                levels.push(domain);
                pred.is_applicable_over(&levels)
            }

            // A collection supports a `Domain` guard naming its own keys and a `Codomain`
            // guard naming what sits under them. The guard nests exactly as the tiling does,
            // so stepping in is one recursion with nothing to translate.
            (
                TileGuard::Function(FunctionGuard::Domain(pred)),
                Tiling::DataFunction { domain, .. },
            ) => {
                let mut levels = above.to_vec();
                levels.push(domain);
                pred.is_applicable_over(&levels)
            }
            (
                TileGuard::Function(FunctionGuard::Codomain(g)),
                Tiling::DataFunction { domain, codomain },
            ) => {
                let mut levels = above.to_vec();
                levels.push(domain);
                g.check_from_under(codomain, &levels)
            }

            // Record guards must have the same key set, with each field guard
            // compatible with the corresponding field tiling.
            (TileGuard::Record(guard_fields), Tiling::Record(tiling_fields)) => {
                guard_fields.len() == tiling_fields.len()
                    && guard_fields.iter().all(|(k, g)| {
                        tiling_fields
                            .get(k)
                            .is_some_and(|t| g.check_from_under(t, above))
                    })
            }
            // A union guard names each tag of the tiling, with each arm's guard compatible
            // with that arm's tiling.
            (TileGuard::Union(guard_arms), Tiling::Union(tiling_arms)) => {
                guard_arms.len() == tiling_arms.len()
                    && guard_arms.iter().all(|(tag, g)| {
                        tiling_arms
                            .get(tag)
                            .is_some_and(|t| g.check_from_under(t, above))
                    })
            }
            // All arms of an Or must be compatible with the same tiling.
            (TileGuard::Or(arms), _) => arms.iter().all(|g| g.check_from_under(tiling, above)),
            _ => false,
        }
    }
}

/// Whether `arm`, a guard `depth` levels beneath the outermost collection of `tiling`, is a domain
/// guard beneath it that names no key of its level's extent: no position of a finite range of
/// positions, or no tag of a union's tags.
fn names_no_key_of_its_level(
    arm: &TileGuard,
    tiling: &Tiling,
    depth: usize,
    keep_row_ends: bool,
) -> bool {
    match arm {
        TileGuard::Function(FunctionGuard::Codomain(inner)) => {
            tiling.codomain().is_some_and(|codomain| {
                names_no_key_of_its_level(inner, &codomain, depth + 1, keep_row_ends)
            })
        }
        TileGuard::Function(FunctionGuard::Domain(keys)) if depth > 0 => {
            match tiling.domain_extent() {
                Some(Extent::UIntRange(positions)) if !keep_row_ends => keys
                    .intersect(&Predicate::of_positions(&positions))
                    .is_false(),
                // A predicate qualified by an enclosing path answers no part per tag, and is kept.
                Some(Extent::Union(tags)) => tags
                    .keys()
                    .all(|tag| keys.under_tag(tag).is_some_and(|under| under.is_false())),
                _ => false,
            }
        }
        _ => false,
    }
}

/// A guard on a [`Tile::DataFunction`](crate::interpreter::Tile::DataFunction), naming which
/// part of it is of interest: its own keys, or what those keys hold.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FunctionGuard {
    Domain(Predicate),
    Codomain(Box<TileGuard>),
}

/// Inclusive prefix in nested-key order: whole keys before each component, including the final
/// component's whole subtree. Each inner arm is qualified by its enclosing path.
/// Panics on an empty path. Union keys require domains; use [`domain_prefix_over`].
pub fn domain_prefix(path: Vec<Value>) -> TileGuard {
    domain_prefix_over(path, &[])
}

/// [`domain_prefix`] over the domains of the levels the path runs through, outermost first,
/// which a union key's prefix needs to name the tags before it ([`Predicate::at_or_below_in`]).
/// A level with no domain given takes the bound its key alone spells.
pub fn domain_prefix_over(path: Vec<Value>, levels: &[Extent]) -> TileGuard {
    assert!(
        !path.is_empty(),
        "a path prefix names at least one key; an empty path is neither the empty guard \
         nor the universal one"
    );
    let last = path.len() - 1;
    let arms = path
        .iter()
        .enumerate()
        .map(|(level, key)| {
            // Every level but the last is bounded below its key, that key's own row being
            // only partly done; the last takes its key whole.
            let bound = match (level == last, levels.get(level)) {
                (true, Some(extent)) => Predicate::at_or_below_in(key.clone(), extent),
                (false, Some(extent)) => Predicate::below_in(key.clone(), extent),
                (true, None) => Predicate::at_or_below(key.clone()),
                (false, None) => Predicate::below(key.clone()),
            };
            let at = Predicate::qualified(Predicate::exactly(&path[..level]), bound);
            CurryLevel::new(level).wrap_guard(TileGuard::Function(FunctionGuard::Domain(at)))
        })
        .collect();
    TileGuard::flatten_or(arms)
}

/// `guard`, sitting at `level`, with `p` additionally required of the key at level `at`.
fn require_at(guard: TileGuard, p: &Predicate, at: usize, level: usize) -> TileGuard {
    match guard {
        TileGuard::Function(FunctionGuard::Domain(pred)) => {
            TileGuard::Function(FunctionGuard::Domain(require_level(&pred, p, at, level)))
        }
        TileGuard::Function(FunctionGuard::Codomain(inner)) => TileGuard::Function(
            FunctionGuard::Codomain(Box::new(require_at(*inner, p, at, level + 1))),
        ),
        TileGuard::Or(arms) => TileGuard::flatten_or(
            arms.into_iter()
                .map(|arm| require_at(arm, p, at, level))
                .collect(),
        ),
        // A record stands over the same rows, so a collection in one of its fields is a
        // level at the record's own depth.
        TileGuard::Record(fields) => TileGuard::Record(
            fields
                .into_iter()
                .map(|(name, field)| (name, require_at(field, p, at, level)))
                .collect(),
        ),
        TileGuard::Union(arms) => {
            TileGuard::Union(arms.map(|_, arm| require_at(arm.clone(), p, at, level)))
        }
        // A keyless leaf at `level` is named under the paths above it, so the requirement is
        // conjoined where its chain reaches `at`, as for a key of that level.
        TileGuard::Scalar(pred) => TileGuard::Scalar(require_level(&pred, p, at, level)),
        TileGuard::Aggregation(pred) => TileGuard::Aggregation(require_level(&pred, p, at, level)),
    }
}

/// `pred`, which describes the keys of level `own`, with `p` also required of level `at`.
///
/// A qualification chain runs outermost-first, so the level a component speaks about is
/// its depth in the chain: the requirement is conjoined where the chain reaches `at`,
/// rather than around the whole predicate, which would read `p` against the wrong level.
fn require_level(pred: &Predicate, p: &Predicate, at: usize, own: usize) -> Predicate {
    if let Predicate::Or(arms) = pred {
        return Predicate::flatten_or(
            arms.iter()
                .map(|arm| require_level(arm, p, at, own))
                .collect(),
        );
    }
    let (enclosing, here) = pred.split_qualification();
    // `enclosing` describes the path up to `own - 1`, whose last component is that level.
    match own == at + 1 {
        true => Predicate::qualified(enclosing.intersect(p), here.clone()),
        false => Predicate::qualified(require_level(enclosing, p, at, own - 1), here.clone()),
    }
}

impl FunctionGuard {
    pub fn intersect(&self, other: &FunctionGuard) -> FunctionGuard {
        self.intersect_at(other, 0)
    }

    /// [`intersect`](Self::intersect) at the level these guards sit at.
    fn intersect_at(&self, other: &FunctionGuard, level: usize) -> FunctionGuard {
        match (self, other) {
            (a, _b) | (_b, a) if a.is_empty() => a.clone(),
            (a, b) | (b, a) if a.is_universal() => b.clone(),
            (FunctionGuard::Domain(p1), FunctionGuard::Domain(p2)) => {
                FunctionGuard::Domain(p1.intersect(p2))
            }
            (FunctionGuard::Codomain(p1), FunctionGuard::Codomain(p2)) => {
                FunctionGuard::Codomain(Box::new(p1.intersect_at(p2, level + 1)))
            }
            // Qualify the inner region at this level, not at the root of its path.
            (FunctionGuard::Domain(p), FunctionGuard::Codomain(g))
            | (FunctionGuard::Codomain(g), FunctionGuard::Domain(p)) => {
                FunctionGuard::Codomain(Box::new(require_at((**g).clone(), p, level, level + 1)))
            }
        }
    }

    /// Combine equal shapes after handling empty/universal operands. Return `None` for a
    /// remaining domain/codomain pair; the caller must represent that union with `TileGuard::Or`.
    pub fn union(&self, other: &FunctionGuard) -> Option<FunctionGuard> {
        Some(match (self, other) {
            (a, b) | (b, a) if a.is_empty() => b.clone(),
            (a, _b) | (_b, a) if a.is_universal() => a.clone(),
            (FunctionGuard::Domain(p1), FunctionGuard::Domain(p2)) => {
                FunctionGuard::Domain(p1.union(p2))
            }
            (FunctionGuard::Codomain(p1), FunctionGuard::Codomain(p2)) => {
                FunctionGuard::Codomain(Box::new(p1.union(p2)))
            }
            // A domain guard and a codomain guard name two different places, so no
            // single arm holds their union — `TileGuard::Or` does, and declining is how
            // the caller is told to build one.
            _ => return None,
        })
    }

    pub fn is_universal(&self) -> bool {
        match self {
            FunctionGuard::Domain(p) => p.as_bool() == Some(true),
            FunctionGuard::Codomain(g) => g.is_universal(),
        }
    }

    pub fn is_empty(&self) -> bool {
        match self {
            FunctionGuard::Domain(p) => p.as_bool() == Some(false),
            FunctionGuard::Codomain(g) => g.is_empty(),
        }
    }
}

impl TileGuard {
    /// Whether this guard names every region `other` names, exactly. Both are guards of one
    /// tiling.
    ///
    /// Leaves compare as their predicates do ([`Predicate::subsumes`]), a record field by field,
    /// and a codomain guard one level in. A domain guard names its keys whole, so it also covers
    /// every path beneath them: those paths are taken out of what `other` names deeper before the
    /// arms at that depth are compared. A codomain guard naming everything beneath a key names the
    /// key ([`whole_rows`]). An `Or` on either side is read as the union of its arms.
    pub(crate) fn subsumes(&self, other: &TileGuard) -> bool {
        subsumes_at(Some(self), other, &[])
    }
}

/// [`TileGuard::subsumes`] at the position `above.len()` levels in, where `above[d]` is the
/// region of paths the domain arms of `guard` name whole at level `d`, outermost first. `None`
/// names nothing at this position.
fn subsumes_at(guard: Option<&TileGuard>, other: &TileGuard, above: &[Predicate]) -> bool {
    if other.is_empty() {
        return true;
    }
    if let TileGuard::Or(arms) = other {
        return arms.iter().all(|arm| subsumes_at(guard, arm, above));
    }
    let parts = Parts::of(guard);
    // A codomain arm naming everything beneath some keys names those keys ([`whole_rows`]).
    let whole = match &parts.codomain {
        Some(inner) => parts.domain.union(&whole_rows(inner)),
        None => parts.domain.clone(),
    };
    match other {
        TileGuard::Function(FunctionGuard::Domain(keys)) => {
            let needed = beyond(keys, above);
            whole.subsumes(&needed)
                || parts.codomain.as_ref().is_some_and(|inner| {
                    // A deeper arm for another row can share this level with the
                    // child ranges that together cover the missing parent keys.
                    let children = match inner {
                        TileGuard::Function(FunctionGuard::Domain(children)) => children,
                        TileGuard::Or(_) => &Parts::of(Some(inner)).domain,
                        _ => return false,
                    };
                    children.subsumes(&needed.minus(&whole).descend(1))
                })
        }
        TileGuard::Function(FunctionGuard::Codomain(inner)) => {
            let mut deeper = above.to_vec();
            deeper.push(whole);
            subsumes_at(parts.codomain.as_ref(), inner, &deeper)
        }
        TileGuard::Record(fields) => fields.iter().all(|(name, field)| {
            let own = parts.record.as_ref().map(|record| {
                record.get(name).unwrap_or_else(|| {
                    panic!("guards of one record name the same fields: {record:?} and {fields:?}")
                })
            });
            subsumes_at(own, field, above)
        }),
        TileGuard::Union(arms) => arms.iter().all(|(tag, arm)| {
            let own = parts.union.as_ref().map(|union| {
                union.get(tag).unwrap_or_else(|| {
                    panic!("guards of one variant name the same tags: {union:?} and {arms:?}")
                })
            });
            subsumes_at(own, arm, above)
        }),
        TileGuard::Scalar(cells) => {
            TileGuard::leaf_rows(&parts.scalar).subsumes(&leaf_rows_beyond(cells, above))
        }
        TileGuard::Aggregation(cells) => {
            TileGuard::leaf_rows(&parts.aggregation).subsumes(&leaf_rows_beyond(cells, above))
        }
        TileGuard::Or(_) => unreachable!("an `Or` is read arm by arm above"),
    }
}

/// The arms of a guard at one position, by what they name: keys, what lies one level in, a
/// record's fields, a variant's tags, or a keyless leaf. A guard of one tiling names only kinds
/// its shape has.
pub(super) struct Parts {
    pub(super) domain: Predicate,
    pub(super) codomain: Option<TileGuard>,
    pub(super) record: Option<HashMap<SmolStr, TileGuard>>,
    pub(super) union: Option<TagMap<TileGuard>>,
    pub(super) scalar: Predicate,
    aggregation: Predicate,
}

impl Parts {
    pub(super) fn of(guard: Option<&TileGuard>) -> Parts {
        let mut parts = Parts {
            domain: Predicate::False,
            codomain: None,
            record: None,
            union: None,
            scalar: Predicate::False,
            aggregation: Predicate::False,
        };
        let arms: &[TileGuard] = match guard {
            None => &[],
            Some(TileGuard::Or(arms)) => arms,
            Some(one) => std::slice::from_ref(one),
        };
        for arm in arms {
            match arm {
                TileGuard::Function(FunctionGuard::Domain(keys)) => {
                    parts.domain = parts.domain.union(keys);
                }
                TileGuard::Function(FunctionGuard::Codomain(inner)) => {
                    parts.codomain = Some(match parts.codomain.take() {
                        Some(held) => held.union(inner),
                        None => (**inner).clone(),
                    });
                }
                TileGuard::Record(fields) => {
                    parts.record = Some(match parts.record.take() {
                        Some(held) => zip_fields(&held, fields, TileGuard::union),
                        None => fields.clone(),
                    });
                }
                TileGuard::Union(arms) => {
                    parts.union = Some(match parts.union.take() {
                        Some(held) => zip_arms(&held, arms, TileGuard::union),
                        None => arms.clone(),
                    });
                }
                TileGuard::Scalar(cells) => parts.scalar = parts.scalar.union(cells),
                TileGuard::Aggregation(cells) => {
                    parts.aggregation = parts.aggregation.union(cells);
                }
                TileGuard::Or(_) => unreachable!("`flatten_or` leaves no `Or` inside an `Or`"),
            }
        }
        parts
    }
}

/// `keys`, over the keys of level `above.len()`, without the paths `above` names whole: each
/// arm loses them from the enclosing paths it is qualified by, and an unqualified arm, standing
/// under every enclosing path, is qualified by the paths left.
fn beyond(keys: &Predicate, above: &[Predicate]) -> Predicate {
    let covered = Predicate::covered_from(above);
    if covered.is_false() {
        return keys.clone();
    }
    let arms: &[Predicate] = match keys {
        Predicate::Or(arms) => arms,
        one => std::slice::from_ref(one),
    };
    Predicate::union_all(
        arms.iter()
            .map(|arm| {
                let (enclosing, here) = arm.split_qualification();
                Predicate::qualified(enclosing.minus(&covered), here.clone())
            })
            .collect(),
    )
}

/// The enclosing paths a keyless leaf's `cells` name it under ([`TileGuard::leaf_rows`]), at
/// level `above.len()`, without those `above` names whole.
fn leaf_rows_beyond(cells: &Predicate, above: &[Predicate]) -> Predicate {
    TileGuard::leaf_rows(cells).minus(&Predicate::covered_from(above))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::{AggregateKind, FieldKey, TagMap};
    use crate::interpreter::tiling::tests::*;
    use crate::interpreter::{BaseType, ColumnValue};

    /// A store field released at some rows through an `Or` of its whole-row guards keeps every
    /// arm, as a store field released through one such guard does.
    #[test]
    fn released_fields_keep_every_arm_of_a_store_fields_or() {
        let store = Tiling::Store {
            domain: Extent::UInt,
            codomain: Box::new(Tiling::Record(HashMap::new())),
        };
        let tiling = Tiling::data_function(
            Extent::uint_range(8),
            Tiling::Record(HashMap::from([
                ("s".into(), store),
                ("b".into(), Tiling::cells(Extent::Base(BaseType::Int))),
            ])),
        );
        let rows = |k| {
            TileGuard::Function(FunctionGuard::Domain(Predicate::qualified(
                Predicate::point(Value::UInt(k)),
                Predicate::True,
            )))
        };
        let either = TileGuard::Or(vec![rows(0), rows(2)]);
        let released = TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
            HashMap::from([
                ("s".into(), either.clone()),
                ("b".into(), TileGuard::Scalar(Predicate::False)),
            ]),
        ))));
        let Some(TileGuard::Function(FunctionGuard::Codomain(inner))) =
            released.released_fields(&tiling)
        else {
            panic!("the release names cells beneath the rows")
        };
        let TileGuard::Record(fields) = *inner else {
            panic!("the cells are a record's")
        };
        assert_eq!(fields["s"], TileGuard::flatten_or(vec![either]));
        assert!(!fields["s"].is_empty());
    }

    /// A keyless field's release that is an `Or` of leaves keeps every leaf: each names the rows
    /// whose cell the consumer released, and a recomputed row omits those cells.
    #[test]
    fn released_fields_keep_every_leaf_of_an_or() {
        let int = || Tiling::cells(Extent::Base(BaseType::Int));
        let tiling = Tiling::data_function(
            Extent::uint_range(8),
            Tiling::Record(HashMap::from([("a".into(), int()), ("b".into(), int())])),
        );
        let row = |k| Predicate::qualified(Predicate::point(Value::UInt(k)), Predicate::True);
        let either = TileGuard::Or(vec![TileGuard::Scalar(row(0)), TileGuard::Scalar(row(2))]);
        let released = TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
            HashMap::from([
                ("a".into(), either.clone()),
                ("b".into(), TileGuard::Scalar(Predicate::False)),
            ]),
        ))));
        let Some(TileGuard::Function(FunctionGuard::Codomain(inner))) =
            released.released_fields(&tiling)
        else {
            panic!("the release names cells beneath the rows")
        };
        let TileGuard::Record(fields) = *inner else {
            panic!("the cells are a record's")
        };
        assert_eq!(fields["a"], TileGuard::flatten_or(vec![either]));
        assert!(!fields["a"].is_empty());
    }

    fn keyed_by(arms: TagMap<Extent>) -> Tiling {
        Tiling::data_function(
            Extent::Union(arms),
            Tiling::cells(Extent::Base(BaseType::Int)),
        )
    }

    fn keys(tags: Vec<(FieldKey, Predicate)>, rest: bool) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::tagged(
            TagMap::from_arms(tags),
            rest,
        )))
    }

    fn name(tag: &str) -> FieldKey {
        FieldKey::Name(tag.into())
    }

    /// The outermost keys a guard touches: its domain arm's keys, the keys its codomain arm's path
    /// qualifies, every key where a codomain arm names no path, the rows a record's cell names, and
    /// no key for an empty guard.
    #[test]
    fn touched_keys_are_the_outermost_keys_a_guard_names_any_part_of() {
        let point = |key: u64| Predicate::point(Value::UInt(key));
        let beneath = |keys: Predicate| {
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
                FunctionGuard::Domain(keys),
            ))))
        };
        let qualified = beneath(Predicate::qualified(point(1), point(5)));
        assert_eq!(qualified.touched_keys(), point(1));
        let unqualified = beneath(point(5));
        assert_eq!(unqualified.touched_keys(), Predicate::True);
        let both = TileGuard::Or(vec![
            TileGuard::Function(FunctionGuard::Domain(point(0))),
            qualified,
        ]);
        assert_eq!(both.touched_keys(), point(0).union(&point(1)));
        let cell = TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
            HashMap::from([(SmolStr::from("a"), TileGuard::Scalar(point(1)))]),
        ))));
        assert_eq!(cell.touched_keys(), point(1));
        assert_eq!(beneath(Predicate::False).touched_keys(), Predicate::False);
    }

    #[test]
    fn consumed_prefixes_close_only_after_the_last_unit_tag() {
        let unit = Extent::Base(BaseType::Unit);
        let tiling = keyed_by(TagMap::from_arms(vec![
            (name("a"), unit.clone()),
            (name("b"), unit),
        ]));
        let domain = tiling.domain_extent().unwrap();
        let mut complete = Predicate::False;
        for (tag, last) in [("a", false), ("b", true)] {
            let key = Value::Union {
                tag: name(tag),
                inner: Box::new(Value::Unit),
            };
            complete = complete.union(&Predicate::at_or_below_in(key.clone(), &domain));
            complete.close_over_tags(&tiling);
            assert_eq!(complete.is_true(), last);
            let released = domain_prefix_over(vec![key], std::slice::from_ref(&domain));
            assert_eq!(released.closed_over(&tiling).whole_keys(), complete);
        }
    }

    #[test]
    fn a_consumed_prefix_can_stop_inside_the_last_tag() {
        let tiling = keyed_by(TagMap::from_arms(vec![
            (name("a"), Extent::Base(BaseType::Unit)),
            (name("b"), Extent::Base(BaseType::Int)),
        ]));
        let domain = tiling.domain_extent().unwrap();
        let key = |n| Value::Union {
            tag: name("b"),
            inner: Box::new(Value::int(n)),
        };
        let mut complete = Predicate::at_or_below_in(key(5), &domain);
        complete.close_over_tags(&tiling);
        let expected = Predicate::over_every_tag(TagMap::from_arms(vec![
            (name("a"), Predicate::True),
            (name("b"), Predicate::at_or_below(Value::int(5))),
        ]));
        assert_eq!(complete, expected);
        let payload = complete.under_tag(&name("b")).unwrap();
        assert!(payload.contains(&Value::int(5)));
        assert!(!payload.contains(&Value::int(6)));
        let released = domain_prefix_over(vec![key(5)], &[domain]);
        assert_eq!(released.closed_over(&tiling).whole_keys(), expected);
    }

    /// A guard naming every named tag of the domain whole closes to the universal guard, and one
    /// naming every tag nothing closes to the empty guard.
    #[test]
    fn a_guard_of_every_named_tag_closes_over_the_domain() {
        let int = || Extent::Base(BaseType::Int);
        let tiling = keyed_by(TagMap::from_arms(vec![
            (name("a"), int()),
            (name("b"), int()),
        ]));
        let whole = keys(
            vec![(name("a"), Predicate::True), (name("b"), Predicate::True)],
            false,
        );
        assert!(!whole.is_universal(), "{whole:?}");
        assert!(whole.clone().closed_over(&tiling).is_universal());
        let record = Tiling::Record(HashMap::from([("xs".into(), tiling.clone())]));
        let guard = TileGuard::Record(HashMap::from([("xs".into(), whole)]));
        assert!(guard.closed_over(&record).is_universal());
        let nothing = keys(
            vec![(name("a"), Predicate::False), (name("b"), Predicate::False)],
            true,
        );
        assert!(!nothing.is_empty(), "{nothing:?}");
        assert!(nothing.closed_over(&tiling).is_empty());
    }

    /// A guard over a width-subtype names the wider union's other tags empty, nested unions
    /// included, and narrowing it back recovers it.
    #[test]
    fn a_widened_guard_names_the_tags_it_lacks_empty() {
        let unit = || Tiling::cells(Extent::Base(BaseType::Unit));
        let site = |tags: &[&str]| {
            Tiling::Union(TagMap::from_arms(
                tags.iter().map(|tag| (name(tag), unit())).collect(),
            ))
        };
        let reference =
            |address: Tiling| Tiling::Union(TagMap::from_arms(vec![(name("address"), address)]));
        let narrow = reference(site(&["reserve"]));
        let wide = reference(site(&["reserve", "stock"]));
        let released = narrow.universal_guard();
        let widened = released.clone().widened_to(&wide);
        assert!(widened.check_from(&wide), "{widened:?}");
        let expected = TileGuard::Union(TagMap::from_arms(vec![(
            name("address"),
            TileGuard::Union(TagMap::from_arms(vec![
                (name("reserve"), TileGuard::Scalar(Predicate::True)),
                (name("stock"), TileGuard::Scalar(Predicate::False)),
            ])),
        )]));
        assert_eq!(widened, expected);
        assert_eq!(widened.narrowed_to(&narrow), released);
        // Over equal tilings both are the identity.
        assert_eq!(released.clone().widened_to(&narrow), released);
        assert_eq!(
            wide.universal_guard().narrowed_to(&wide),
            wide.universal_guard()
        );
    }

    #[test]
    fn a_complete_inner_union_closes_before_its_sibling() {
        let int = Extent::Base(BaseType::Int);
        let inner = TagMap::from_arms(vec![(name("x"), int.clone()), (name("y"), int.clone())]);
        let tiling = keyed_by(TagMap::from_arms(vec![
            (name("a"), Extent::Union(inner)),
            (name("b"), int),
        ]));
        let arm = |tag| {
            keys(
                vec![(
                    name("a"),
                    Predicate::tagged(TagMap::from_arms(vec![(name(tag), Predicate::True)]), false),
                )],
                false,
            )
        };
        assert_eq!(
            arm("x").union(&arm("y")).closed_over(&tiling),
            keys(vec![(name("a"), Predicate::True)], false)
        );
    }

    /// A guard with one tag named in part is answered as it is.
    #[test]
    fn a_guard_of_one_tag_in_part_stays_partial() {
        let int = || Extent::Base(BaseType::Int);
        let tiling = keyed_by(TagMap::from_positional(vec![int(), int()]));
        let partial = Predicate::from_column_value(&Tile::Scalar(ColumnValue::ints(vec![1])));
        let guard = keys(vec![(FieldKey::Index(0), partial.clone())], true);
        assert_eq!(guard.clone().closed_over(&tiling), guard);
    }

    /// A guard of a domain that is not union-keyed is answered unchanged.
    #[test]
    fn a_guard_of_another_domain_is_unchanged() {
        let tiling = Tiling::data_function(
            Extent::Base(BaseType::Int),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let guard = TileGuard::Function(FunctionGuard::Domain(Predicate::from_column_value(
            &Tile::Scalar(ColumnValue::ints(vec![1])),
        )));
        assert_eq!(guard.clone().closed_over(&tiling), guard);
    }

    /// A record arm one level in, naming a field's key only beneath a key a domain arm names whole,
    /// is dropped by normalization; beneath another key it stays.
    #[test]
    fn flatten_or_drops_a_record_arm_beneath_a_key_named_whole() {
        let field_under = |row: u64| {
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
                HashMap::from([(
                    "xs".into(),
                    TileGuard::Function(FunctionGuard::Domain(Predicate::qualified(
                        Predicate::point(Value::UInt(row)),
                        Predicate::point(Value::UInt(5)),
                    ))),
                )]),
            ))))
        };
        let key_0 = TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(0))));
        assert_eq!(
            TileGuard::flatten_or(vec![key_0.clone(), field_under(0)]),
            key_0
        );
        assert!(matches!(
            TileGuard::flatten_or(vec![key_0, field_under(1)]),
            TileGuard::Or(_)
        ));
    }

    /// Two arms beneath the same keys that together name everything beneath them name the
    /// keys, as one arm naming everything beneath them does.
    #[test]
    fn flatten_or_lifts_arms_whose_merge_names_whole_rows() {
        let rows = || Predicate::point(Value::UInt(1)).union(&Predicate::point(Value::UInt(2)));
        let beneath = |here: Predicate| {
            TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Function(
                FunctionGuard::Domain(Predicate::qualified(rows(), here)),
            ))))
        };
        let low = Predicate::at_or_below(Value::UInt(20));
        let high = Predicate::True.minus(&low);
        let key_0 = TileGuard::Function(FunctionGuard::Domain(Predicate::point(Value::UInt(0))));
        let keys_0_to_2 = TileGuard::Function(FunctionGuard::Domain(
            Predicate::point(Value::UInt(0)).union(&rows()),
        ));
        let assembled = TileGuard::flatten_or(vec![key_0.clone(), beneath(low.clone())])
            .union(&beneath(high.clone()));
        assert!(assembled.subsumes(&keys_0_to_2) && keys_0_to_2.subsumes(&assembled));
        assert!(
            matches!(&assembled, TileGuard::Function(FunctionGuard::Domain(_))),
            "{assembled:?}"
        );
        assert_eq!(
            TileGuard::flatten_or(vec![key_0, beneath(low), beneath(high)]),
            assembled
        );
    }

    mod subsumes {
        use super::*;

        fn keys(values: &[u64]) -> Predicate {
            values.iter().fold(Predicate::False, |all, &v| {
                all.union(&Predicate::point(Value::UInt(v)))
            })
        }

        /// `here` under the one enclosing path `path`.
        fn under(path: &[u64], here: Predicate) -> Predicate {
            let path: Vec<Value> = path.iter().map(|&k| Value::UInt(k)).collect();
            Predicate::qualified(Predicate::exactly(&path), here)
        }

        #[test]
        fn complementary_child_ranges_can_cover_a_parent_across_qualified_arms() {
            let low = Predicate::at_or_below(Value::UInt(2));
            let high = Predicate::True.minus(&low);
            let ranges = Predicate::qualified(keys(&[1, 2]), low)
                .union(&Predicate::qualified(keys(&[1]), high));
            let guard = TileGuard::Function(FunctionGuard::Codomain(Box::new(
                TileGuard::Function(FunctionGuard::Domain(ranges)),
            )));
            assert!(guard.subsumes(&domain(keys(&[1]))));
            assert!(!guard.subsumes(&domain(keys(&[2]))));
        }

        #[test]
        fn a_grandchild_in_another_row_preserves_coverage_by_child_ranges() {
            let low = Predicate::at_or_below(Value::UInt(1));
            let high = Predicate::True.minus(&low);
            let ranges = Predicate::qualified(keys(&[0, 1]), high).union(&under(&[0], low));
            let children = codomain(domain(ranges));
            let grandchild = codomain(codomain(domain(under(&[1, 0], keys(&[0])))));
            let guard = children.union(&grandchild);
            assert!(guard.subsumes(&domain(keys(&[0]))));
            assert!(!guard.subsumes(&domain(keys(&[1]))));
        }

        /// Two domain guards compare as their predicates.
        #[test]
        fn a_domain_guard_subsumes_the_keys_its_predicate_does() {
            assert!(domain(keys(&[1, 2])).subsumes(&domain(keys(&[1]))));
            assert!(!domain(keys(&[1])).subsumes(&domain(keys(&[1, 2]))));
        }

        /// A key named whole covers every path beneath it, and no other.
        #[test]
        fn a_domain_guard_subsumes_what_lies_beneath_its_keys() {
            let beneath_1 = codomain(domain(under(&[1], keys(&[5]))));
            assert!(domain(keys(&[1])).subsumes(&beneath_1));
            assert!(!domain(keys(&[2])).subsumes(&beneath_1));
            // Keys under every row are covered only where every row is named whole.
            let under_every_row = codomain(domain(keys(&[5])));
            assert!(!domain(keys(&[1])).subsumes(&under_every_row));
            assert!(domain(Predicate::True).subsumes(&under_every_row));
        }

        /// A region no single arm covers is covered by a whole key and an arm one level in
        /// together.
        #[test]
        fn arms_at_two_depths_subsume_a_region_together() {
            let both_rows = codomain(domain(
                under(&[1], keys(&[5])).union(&under(&[2], keys(&[5]))),
            ));
            let together = TileGuard::flatten_or(vec![
                domain(keys(&[1])),
                codomain(domain(under(&[2], keys(&[5])))),
            ]);
            assert!(together.subsumes(&both_rows));
            assert!(!domain(keys(&[1])).subsumes(&both_rows));
            assert!(!codomain(domain(under(&[2], keys(&[5])))).subsumes(&both_rows));
        }

        /// A record compares field by field, and a whole key above it covers its fields.
        #[test]
        fn a_record_guard_subsumes_field_by_field() {
            let record = |xs: Predicate| {
                codomain(TileGuard::Record(HashMap::from([(
                    "xs".into(),
                    domain(xs),
                )])))
            };
            assert!(record(keys(&[5, 6])).subsumes(&record(keys(&[5]))));
            assert!(!record(keys(&[5])).subsumes(&record(keys(&[5, 6]))));
            let beneath_1 = record(under(&[1], keys(&[5])));
            assert!(domain(keys(&[1])).subsumes(&beneath_1));
            assert!(!domain(keys(&[2])).subsumes(&beneath_1));
        }

        /// A key named whole covers paths two levels beneath it, and a codomain arm naming keys
        /// beneath one path covers deeper paths through those keys only.
        #[test]
        fn coverage_reaches_two_levels_down() {
            let two_down =
                |path: &[u64], here: &[u64]| codomain(codomain(domain(under(path, keys(here)))));
            assert!(domain(keys(&[1])).subsumes(&two_down(&[1, 7], &[2])));
            assert!(!domain(keys(&[1])).subsumes(&two_down(&[2, 7], &[2])));
            let seven_under_1 = codomain(domain(under(&[1], keys(&[7]))));
            assert!(seven_under_1.subsumes(&two_down(&[1, 7], &[2])));
            assert!(!seven_under_1.subsumes(&two_down(&[1, 6], &[2])));
            // Keys two levels in under every path are covered only where every path is.
            let under_every_path = codomain(codomain(domain(keys(&[2]))));
            assert!(!domain(keys(&[1])).subsumes(&under_every_path));
        }

        /// A codomain arm naming everything beneath a key names the key.
        #[test]
        fn everything_beneath_a_key_subsumes_the_key() {
            assert!(codomain(domain(Predicate::True)).subsumes(&domain(keys(&[1]))));
            let all_under_1 = codomain(domain(under(&[1], Predicate::True)));
            assert!(all_under_1.subsumes(&domain(keys(&[1]))));
            assert!(!all_under_1.subsumes(&domain(keys(&[2]))));
        }

        /// An `Or` on the other side is subsumed when each of its arms is.
        #[test]
        fn an_or_is_subsumed_arm_by_arm() {
            let both = TileGuard::Or(vec![
                domain(keys(&[1])),
                codomain(domain(under(&[2], keys(&[5])))),
            ]);
            let wide = TileGuard::flatten_or(vec![
                domain(keys(&[1, 3])),
                codomain(domain(under(&[2], keys(&[5, 6])))),
            ]);
            assert!(wide.subsumes(&both));
            assert!(!domain(keys(&[1, 3])).subsumes(&both));
        }

        /// An aggregation's result compares as a scalar leaf does.
        #[test]
        fn an_aggregation_compares_by_the_rows_it_is_named_under() {
            let result_under =
                |row: u64| codomain(TileGuard::Aggregation(under(&[row], Predicate::True)));
            assert!(domain(keys(&[1])).subsumes(&result_under(1)));
            assert!(!domain(keys(&[1])).subsumes(&result_under(2)));
            assert!(codomain(TileGuard::Aggregation(Predicate::True)).subsumes(&result_under(2)));
        }

        /// A keyless leaf beneath a key named whole is covered with that key.
        #[test]
        fn a_leaf_beneath_a_key_named_whole_is_subsumed() {
            let cell_under_1 = codomain(TileGuard::Scalar(under(&[1], Predicate::True)));
            assert!(domain(keys(&[1])).subsumes(&cell_under_1));
            assert!(!domain(keys(&[2])).subsumes(&cell_under_1));
            assert!(codomain(TileGuard::Scalar(Predicate::True)).subsumes(&cell_under_1));
        }
    }

    /// `domain_prefix` names every row before its head whole and the head's row up to its
    /// tail, and a later prefix absorbs the earlier one's arm beneath a row now whole.
    #[test]
    fn a_domain_prefix_names_everything_up_to_its_path() {
        let g = domain_prefix(vec![Value::UInt(1), Value::UInt(2)]);
        let covers = |a: u64, b: u64| g.covers_path(&[Value::UInt(a), Value::UInt(b)]);
        assert!(
            covers(0, 0) && covers(0, 99),
            "rows before the head, whole: {g:?}"
        );
        assert!(
            covers(1, 0) && covers(1, 2),
            "the head's row up to the tail: {g:?}"
        );
        assert!(!covers(1, 3), "past the tail: {g:?}");
        assert!(!covers(2, 0), "rows after the head: {g:?}");
        // A later prefix absorbs the earlier one's arm beneath a now-whole row.
        let later = g.union(&domain_prefix(vec![Value::UInt(2), Value::UInt(0)]));
        assert_eq!(
            later,
            TileGuard::Or(vec![
                domain(Predicate::below(Value::UInt(2))),
                codomain(domain(at(2, Predicate::at_or_below(Value::UInt(0))))),
            ])
        );
    }

    // ── TileGuard::covers_path: a key is there only through its values ───────

    /// A guard naming everything beneath a key names the key; one naming part of what lies
    /// beneath names only that part.
    #[test]
    fn a_codomain_guard_covers_a_key_only_when_it_names_everything_beneath() {
        let k = [Value::UInt(2)];
        let beneath = |j| [Value::UInt(2), Value::UInt(j)];
        let everything = codomain(domain(Predicate::True));
        assert!(everything.is_universal());
        assert!(everything.covers_path(&k));
        let part = codomain(domain(Predicate::at_or_below(Value::UInt(5))));
        assert!(!part.covers_path(&k));
        assert!(part.covers_path(&beneath(3)));
        assert!(!part.covers_path(&beneath(9)));
    }

    /// A record's fields stand over the same rows, so a row is released only where every
    /// field's part of it is.
    #[test]
    fn a_record_guard_covers_a_row_only_where_every_field_does() {
        let k = [Value::UInt(0)];
        let record = |xs: TileGuard| {
            codomain(TileGuard::Record(HashMap::from([
                ("n".into(), TileGuard::Scalar(Predicate::True)),
                ("xs".into(), xs),
            ])))
        };
        assert!(!record(domain(Predicate::False)).covers_path(&k));
        assert!(record(domain(Predicate::True)).covers_path(&k));
    }

    // ── Canonical form: an arm naming everything beneath keys names the keys ──

    /// A codomain arm naming everything beneath some keys is those keys, at every depth,
    /// and an arm naming part of what lies beneath stays where it is.
    #[test]
    fn a_region_whole_beneath_keys_lifts_to_the_keys() {
        let lifted = |g: TileGuard| TileGuard::flatten_or(vec![g]);
        assert_eq!(
            lifted(codomain(domain(Predicate::True))),
            domain(Predicate::True)
        );
        assert_eq!(
            lifted(codomain(domain(at(2, Predicate::True)))),
            domain(Predicate::point(Value::UInt(2)))
        );
        let part = at(3, Predicate::at_or_below(Value::UInt(1)));
        assert_eq!(
            lifted(codomain(domain(Predicate::flatten_or(vec![
                at(2, Predicate::True),
                part.clone()
            ])))),
            TileGuard::Or(vec![
                domain(Predicate::point(Value::UInt(2))),
                codomain(domain(part.clone())),
            ])
        );
        assert_eq!(
            lifted(codomain(domain(part.clone()))),
            codomain(domain(part))
        );
        // Whole beneath key 5 of row 0, two levels in, is key 5 of row 0 one level in.
        let row0_key5 = at(0, Predicate::point(Value::UInt(5)));
        assert_eq!(
            lifted(codomain(codomain(domain(Predicate::qualified(
                row0_key5.clone(),
                Predicate::True
            ))))),
            codomain(domain(row0_key5))
        );
    }

    /// Two releases that together name everything beneath a key name the key.
    #[test]
    fn releases_that_together_name_a_whole_group_name_its_key() {
        let low = codomain(domain(at(0, Predicate::at_or_below(Value::UInt(1)))));
        let high = codomain(domain(at(
            0,
            Predicate::True.minus(&Predicate::at_or_below(Value::UInt(1))),
        )));
        let both = low.union(&high);
        assert_eq!(both, domain(Predicate::point(Value::UInt(0))));
        assert!(both.covers_path(&[Value::UInt(0)]));
    }

    // ── TileGuard::union: absorbing what a shallower arm names whole ─────────

    fn at(row: u64, positions: Predicate) -> Predicate {
        Predicate::qualified(Predicate::point(Value::UInt(row)), positions)
    }

    fn domain(pred: Predicate) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(pred))
    }

    fn codomain(inner: TileGuard) -> TileGuard {
        TileGuard::Function(FunctionGuard::Codomain(Box::new(inner)))
    }

    #[test]
    fn normalizing_a_partial_row_reuses_its_predicates() {
        let partial = codomain(domain(at(7, Predicate::at_or_below(Value::UInt(3)))));
        let arms = vec![partial.clone()];
        let allocations = crate::it::alloc_probe::allocations(|| {
            assert_eq!(TileGuard::flatten_or(arms), partial);
        });
        assert_eq!(
            allocations, 0,
            "a single partial row needs no new guard storage"
        );
    }

    #[test]
    fn separate_release_domains_reuse_their_storage_at_three_depths() {
        let point = |n| Predicate::point(Value::UInt(n));
        let arms = vec![
            domain(Predicate::at_or_below(Value::UInt(6))),
            codomain(domain(at(7, point(2)))),
            codomain(codomain(domain(Predicate::qualified(
                at(7, point(3)),
                point(4),
            )))),
        ];
        let mut reverse = arms.clone();
        reverse.reverse();
        for order in [arms, reverse] {
            let expected = TileGuard::Or(order.clone());
            let raw = TileGuard::Or(order);
            let count = crate::it::alloc_probe::allocations(|| {
                let proof = NormalizedGuard::from(raw);
                assert_eq!(proof.into_inner(), expected);
            });
            assert_eq!(
                count, 0,
                "disjoint key domains need no subtraction or rebuilding"
            );
        }
    }

    #[test]
    fn a_partial_row_can_fall_between_or_inside_released_runs() {
        let point = |n| Predicate::point(Value::UInt(n));
        let outside = domain(point(0).union(&point(32)));
        let row = |n| codomain(domain(at(n, point(1))));
        let raw = TileGuard::Or(vec![outside.clone(), row(7)]);
        let expected = raw.clone();
        let count = crate::it::alloc_probe::allocations(|| {
            assert_eq!(NormalizedGuard::from(raw).into_inner(), expected);
        });
        assert_eq!(count, 0, "a row in the gap needs no coverage subtraction");
        let covered = TileGuard::Or(vec![outside.clone(), row(32)]);
        assert_eq!(NormalizedGuard::from(covered).into_inner(), outside);
    }

    #[test]
    fn a_shared_endpoint_still_needs_coverage_subtraction() {
        let outer = domain(Predicate::at_or_below(Value::UInt(7)));
        let inner = codomain(domain(at(7, Predicate::point(Value::UInt(3)))));
        let normalized = NormalizedGuard::from(TileGuard::Or(vec![inner, outer.clone()]));
        assert_eq!(normalized.into_inner(), outer);
    }

    #[test]
    fn normalized_releases_preserve_membership_across_three_levels() {
        let point = |n| Predicate::point(Value::UInt(n));
        for row in 0..3 {
            for next in 0..3 {
                for col in 0..3 {
                    let mut arms = vec![
                        domain(Predicate::at_or_below(Value::UInt(row))),
                        codomain(domain(at(next, point(1)))),
                        codomain(codomain(domain(Predicate::qualified(
                            at(2, point(col)),
                            point(0),
                        )))),
                    ];
                    for _ in 0..3 {
                        arms.rotate_left(1);
                        let raw = TileGuard::Or(arms.clone());
                        let release = NormalizedGuard::from(raw.clone());
                        for x in 0..3 {
                            for y in 0..3 {
                                for z in 0..2 {
                                    let path = [Value::UInt(x), Value::UInt(y), Value::UInt(z)];
                                    assert_eq!(
                                        release.covers_path(&path),
                                        raw.covers_path(&path),
                                        "normalization preserves membership at {path:?} in {raw:?}"
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn an_owned_partial_release_keeps_its_storage_across_shared_levels() {
        let guard = codomain(domain(at(7, Predicate::at_or_below(Value::UInt(3)))));
        let allocations = crate::it::alloc_probe::allocations(|| {
            let forwarded = guard.normalized();
            assert!(forwarded.shared_keys(2));
            assert!(!forwarded.shared_keys(1));
        });
        assert_eq!(
            allocations, 0,
            "forwarding shared keys needs no temporary union"
        );
    }

    #[test]
    fn a_release_reaches_only_the_values_below_the_shared_keys() {
        let rows = domain(Predicate::at_or_below(Value::UInt(6)));
        let positions = codomain(domain(at(7, Predicate::at_or_below(Value::UInt(3)))));
        let both = rows.union(&positions);
        let collection = |values| Tiling::data_function(Extent::Base(BaseType::Int), values);
        let input = collection(collection(Tiling::cells(Extent::Base(BaseType::Int))));
        let unchanged = through_standing_levels(both.clone(), 2, &input, &mut |_| {
            panic!("a release of shared keys never reaches the value")
        });
        assert_eq!(unchanged, both);
        let mut calls = 0;
        let projected = through_standing_levels(both, 1, &input, &mut |value| {
            assert_eq!(codomain(value), positions);
            calls += 1;
            domain(Predicate::False)
        });
        assert_eq!(calls, 1);
        assert_eq!(projected, rows);
    }

    /// What a sequential drive releases: the rows before the running one whole, and the
    /// running one's positions. Once row 0 is named whole, its positions add nothing, and a
    /// row not yet named whole keeps its own.
    #[test]
    fn union_drops_a_region_beneath_a_key_named_whole() {
        let rows_done = domain(Predicate::at_or_below(Value::UInt(1)));
        let positions = codomain(domain(Predicate::flatten_or(vec![
            at(0, Predicate::at_or_below(Value::UInt(1))),
            at(2, Predicate::at_or_below(Value::UInt(0))),
        ])));
        let expected = TileGuard::Or(vec![
            domain(Predicate::at_or_below(Value::UInt(1))),
            codomain(domain(at(2, Predicate::at_or_below(Value::UInt(0))))),
        ]);
        assert_eq!(rows_done.union(&positions), expected);
        // An `Or` keeps its arms in the order they arrived, so the other order is the same
        // two arms reversed.
        let TileGuard::Or(arms) = expected else {
            unreachable!()
        };
        assert_eq!(
            positions.union(&rows_done),
            TileGuard::Or(arms.into_iter().rev().collect())
        );
    }

    /// The region beneath a covered key goes however deep it sits: a key named whole at
    /// the outermost level covers the paths two levels in that run through it.
    #[test]
    fn union_drops_a_covered_region_two_levels_in() {
        let path = |outer: u64, middle: u64| {
            Predicate::qualified(
                Predicate::qualified(
                    Predicate::point(Value::UInt(outer)),
                    Predicate::point(Value::UInt(middle)),
                ),
                Predicate::at_or_below(Value::UInt(1)),
            )
        };
        let rows_done = domain(Predicate::at_or_below(Value::UInt(0)));
        let deep = codomain(codomain(domain(Predicate::flatten_or(vec![
            path(0, 1),
            path(1, 0),
        ]))));
        assert_eq!(
            rows_done.union(&deep),
            TileGuard::Or(vec![
                domain(Predicate::at_or_below(Value::UInt(0))),
                codomain(codomain(domain(path(1, 0)))),
            ])
        );
    }

    /// Nothing named whole, nothing dropped.
    #[test]
    fn union_keeps_regions_no_key_covers() {
        let positions = codomain(domain(at(0, Predicate::at_or_below(Value::UInt(1)))));
        let other = codomain(domain(at(1, Predicate::at_or_below(Value::UInt(0)))));
        let union = positions.union(&other);
        assert!(union.covers_path(&[Value::UInt(0), Value::UInt(1)]));
        assert!(union.covers_path(&[Value::UInt(1), Value::UInt(0)]));
    }

    // ── TileGuard::intersect ──────────────────────────────────────────────────

    #[test]
    fn guard_intersect_scalar_universal_universal() {
        let g = TileGuard::Scalar(Predicate::True).intersect(&TileGuard::Scalar(Predicate::True));
        assert!(g.is_universal());
    }

    #[test]
    fn guard_intersect_scalar_universal_empty() {
        let g = TileGuard::Scalar(Predicate::True).intersect(&TileGuard::Scalar(Predicate::False));
        assert!(g.is_empty());
    }

    #[test]
    fn guard_intersect_aggregation() {
        let g = TileGuard::Aggregation(Predicate::True)
            .intersect(&TileGuard::Aggregation(Predicate::True));
        assert!(g.is_universal());
    }

    #[test]
    fn guard_intersect_one_level_universal_universal() {
        let g = TileGuard::Function(FunctionGuard::Domain(Predicate::True))
            .intersect(&TileGuard::Function(FunctionGuard::Domain(Predicate::True)));
        assert!(g.is_universal());
    }

    #[test]
    fn guard_intersect_one_level_empty_dominates() {
        let g = TileGuard::Function(FunctionGuard::Domain(Predicate::True)).intersect(
            &TileGuard::Function(FunctionGuard::Domain(Predicate::False)),
        );
        assert!(g.is_empty());
    }

    // ── A domain guard meeting a codomain guard ───────────────────────────────
    //
    // The two name regions of different shapes: whole keys of one level, and a region one
    // level in read against every row of it. Their meet is that region with those keys
    // additionally required of it, which is a **qualified** predicate, the arm that makes
    // this expressible.

    /// The meet keeps the codomain's region and qualifies it by the domain's keys, so it
    /// admits a path exactly where both halves do. Read against the key alone it would be
    /// the codomain's region unchanged, which is the over-claim the qualification prevents.
    #[test]
    fn guard_intersect_domain_with_codomain_qualifies_the_inner_region() {
        let rows = upto(0);
        let inner = inner_upto(1);
        let met = rows.intersect(&inner);

        // Under row 0 the inner bound stands.
        assert!(met.covers_path(&[Value::UInt(0), Value::UInt(0)]));
        assert!(met.covers_path(&[Value::UInt(0), Value::UInt(1)]));
        // The inner bound alone would admit these; the domain half does not.
        assert!(!met.covers_path(&[Value::UInt(1), Value::UInt(0)]));
        // Neither half admits this one.
        assert!(!met.covers_path(&[Value::UInt(1), Value::UInt(2)]));
        // Nor does the inner half, under any row.
        assert!(!met.covers_path(&[Value::UInt(0), Value::UInt(2)]));
    }

    /// The meet is symmetric, however the two are written.
    #[test]
    fn guard_intersect_domain_with_codomain_is_symmetric() {
        let rows = upto(0);
        let inner = inner_upto(1);
        for path in [
            [Value::UInt(0), Value::UInt(1)],
            [Value::UInt(1), Value::UInt(1)],
            [Value::UInt(0), Value::UInt(2)],
        ] {
            assert_eq!(
                rows.intersect(&inner).covers_path(&path),
                inner.intersect(&rows).covers_path(&path),
                "the meet is symmetric at {path:?}"
            );
        }
    }

    /// An empty half empties the meet, and a universal one leaves the other standing —
    /// the two arms that run before the shapes are compared at all.
    #[test]
    fn guard_intersect_domain_with_codomain_respects_the_trivial_guards() {
        let inner = inner_upto(1);
        assert!(
            domain_guard(Predicate::False).intersect(&inner).is_empty(),
            "an empty domain guard empties the meet"
        );
        assert_eq!(
            domain_guard(Predicate::True).intersect(&inner),
            inner,
            "a universal domain guard leaves the codomain's region standing"
        );
    }

    /// A meet **beneath a standing level** qualifies at that level's place in the chain
    /// rather than at the top. The guards sit one level in, so the keys the domain half
    /// names are the second component of a path and not the first.
    #[test]
    fn guard_intersect_domain_with_codomain_under_a_standing_level() {
        let rows = codomain_guard(upto(0));
        let inner = codomain_guard(inner_upto(1));
        let met = rows.intersect(&inner);

        // Standing row 9 is named by neither half, so it constrains nothing: what the meet
        // says is about the two levels beneath it.
        assert!(met.covers_path(&[Value::UInt(9), Value::UInt(0), Value::UInt(1)]));
        assert!(!met.covers_path(&[Value::UInt(9), Value::UInt(1), Value::UInt(1)]));
        assert!(!met.covers_path(&[Value::UInt(9), Value::UInt(0), Value::UInt(2)]));
    }

    /// A meet is well formed against the tiling it was built for — the check a release
    /// makes before it is honoured, and the one a qualified predicate read against a
    /// single level would fail.
    #[test]
    fn guard_intersect_domain_with_codomain_checks_from_its_tiling() {
        let met = upto(0).intersect(&inner_upto(1));
        let tiling = Tiling::data_function(
            Extent::UInt,
            Tiling::data_function(Extent::UInt, Tiling::cells(Extent::Base(BaseType::Int))),
        );
        assert!(met.check_from(&tiling), "{met:?} against {tiling}");
    }

    // ── TileGuard::union (Record / Or) ────────────────────────────────────────

    /// Helper: build a Record TileGuard from a slice of (field, guard) pairs.
    fn record_guard(fields: &[(&str, TileGuard)]) -> TileGuard {
        TileGuard::Record(
            fields
                .iter()
                .map(|(k, g)| (SmolStr::from(*k), g.clone()))
                .collect(),
        )
    }

    /// A domain guard over the positions up to and including `bound`.
    fn upto(bound: u64) -> TileGuard {
        domain_guard(Predicate::at_or_below(Value::UInt(bound)))
    }

    /// `upto` one level in, so an `Or` of the two has an arm per level.
    fn inner_upto(bound: u64) -> TileGuard {
        codomain_guard(upto(bound))
    }

    /// Two record guards union field by field, to a record guard.
    #[test]
    fn guard_union_record_is_field_wise() {
        let g1 = record_guard(&[
            ("a", TileGuard::Scalar(Predicate::True)),
            ("b", TileGuard::Scalar(Predicate::False)),
        ]);
        let g2 = record_guard(&[
            ("a", TileGuard::Scalar(Predicate::False)),
            ("b", TileGuard::Scalar(Predicate::True)),
        ]);
        assert_eq!(
            g1.union(&g2),
            record_guard(&[
                ("a", TileGuard::Scalar(Predicate::True)),
                ("b", TileGuard::Scalar(Predicate::True)),
            ]),
        );
    }

    /// A field unions as that field's own shape does. A collection field released
    /// in pieces therefore accumulates the positions it has handed over, which is
    /// what a consumer reading one field of a growing product does every pull.
    #[test]
    fn guard_union_record_accumulates_a_function_field() {
        let first = record_guard(&[("n", TileGuard::Scalar(Predicate::False)), ("xs", upto(0))]);
        let second = record_guard(&[("n", TileGuard::Scalar(Predicate::False)), ("xs", upto(2))]);
        assert_eq!(
            first.union(&second),
            record_guard(&[("n", TileGuard::Scalar(Predicate::False)), ("xs", upto(2))]),
        );
    }

    #[test]
    fn guard_union_record_identical_is_that_record() {
        let g = record_guard(&[
            ("x", TileGuard::Scalar(Predicate::True)),
            ("y", TileGuard::Scalar(Predicate::True)),
        ]);
        assert_eq!(g.union(&g), g);
    }

    #[test]
    fn guard_union_record_is_universal_when_every_field_is() {
        let universal = record_guard(&[
            ("a", TileGuard::Scalar(Predicate::True)),
            ("b", TileGuard::Scalar(Predicate::True)),
        ]);
        let empty = record_guard(&[
            ("a", TileGuard::Scalar(Predicate::False)),
            ("b", TileGuard::Scalar(Predicate::False)),
        ]);
        assert!(empty.union(&universal).is_universal());
    }

    #[test]
    fn guard_union_record_is_empty_when_every_field_is() {
        let empty = record_guard(&[
            ("a", TileGuard::Scalar(Predicate::False)),
            ("b", TileGuard::Scalar(Predicate::False)),
        ]);
        assert!(empty.union(&empty).is_empty());
    }

    // ── TileGuard::Or ─────────────────────────────────────────────────────────
    //
    // Construct arms directly to isolate normalization and distribution from producer behavior.

    /// Arms stay flat: a union against an existing `Or` appends rather than nests.
    #[test]
    fn guard_or_accumulates_arms() {
        let or = TileGuard::Or(vec![upto(0), inner_upto(1)]);
        let result = or.union(&codomain_guard(inner_upto(2)));
        let TileGuard::Or(arms) = &result else {
            panic!("expected Or, got {result:?}");
        };
        assert_eq!(arms.len(), 3, "should be flat, not nested");
    }

    /// Arms naming one level are one arm: the `Or` carries a predicate per level, so two
    /// at the same level are that level's union. Without this a guard's shape would depend
    /// on how it was assembled, and a consumer that matches on the shape would read two
    /// spellings of one region as different guards.
    #[test]
    fn guard_or_merges_arms_at_one_level() {
        let result = TileGuard::Or(vec![upto(0), upto(1)]).union(&upto(2));
        assert_eq!(result, upto(2));
    }

    /// `Or` distributes through `intersect`: `(A | B) & C = (A & C) | (B & C)`, which for
    /// arms at one level is that level's union — here `upto(1) | upto(3)`.
    #[test]
    fn guard_or_intersect_distributes() {
        let or = TileGuard::Or(vec![upto(1), upto(5)]);
        assert_eq!(or.intersect(&upto(3)), upto(3));
    }

    /// An `Or` is universal when any arm is, and empty only when every arm is.
    #[test]
    fn guard_or_is_universal_when_any_arm_is() {
        let with_universal = TileGuard::Or(vec![
            upto(1),
            TileGuard::Function(FunctionGuard::Domain(Predicate::True)),
        ]);
        assert!(with_universal.is_universal());
        assert!(!TileGuard::Or(vec![upto(1), upto(2)]).is_universal());
    }

    // ── FunctionGuard::intersect ───────────────────────────────────

    #[test]
    fn function_guard_intersect_empty_dominates() {
        let result = FunctionGuard::Domain(Predicate::True)
            .intersect(&FunctionGuard::Domain(Predicate::False));
        assert!(matches!(result, FunctionGuard::Domain(Predicate::False)));
    }

    #[test]
    fn function_guard_intersect_universal_is_identity() {
        let result = FunctionGuard::Domain(Predicate::True)
            .intersect(&FunctionGuard::Domain(Predicate::True));
        assert!(matches!(result, FunctionGuard::Domain(Predicate::True)));
    }

    #[test]
    fn function_guard_intersect_domain_domain() {
        let result = FunctionGuard::Domain(Predicate::True)
            .intersect(&FunctionGuard::Domain(Predicate::False));
        assert!(matches!(result, FunctionGuard::Domain(Predicate::False)));
    }

    #[test]
    fn function_guard_intersect_codomain_codomain() {
        let result = FunctionGuard::Codomain(Box::new(TileGuard::Scalar(Predicate::True)))
            .intersect(&FunctionGuard::Codomain(Box::new(TileGuard::Scalar(
                Predicate::False,
            ))));
        assert_eq!(
            result,
            FunctionGuard::Codomain(Box::new(TileGuard::Scalar(Predicate::False)))
        );
    }

    // ── TileGuard::check_from ─────────────────────────────────────────────────

    fn domain_guard(p: Predicate) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(p))
    }

    fn codomain_guard(inner: TileGuard) -> TileGuard {
        TileGuard::Function(FunctionGuard::Codomain(Box::new(inner)))
    }

    fn agg_tiling() -> Tiling {
        Tiling::Aggregation {
            kind: AggregateKind::Sum,
            accumulator: Box::new(Tiling::cells(int())),
        }
    }

    #[test]
    fn check_from_scalar_matches_scalar_tiling() {
        assert!(TileGuard::Scalar(Predicate::True).check_from(&Tiling::Scalar(int())));
        assert!(TileGuard::Scalar(Predicate::False).check_from(&Tiling::Scalar(int())));
    }

    #[test]
    fn check_from_scalar_rejects_non_scalar_tiling() {
        assert!(
            !TileGuard::Scalar(Predicate::True).check_from(&scalar_function(int(), bool_ext()))
        );
        assert!(!TileGuard::Scalar(Predicate::True).check_from(&agg_tiling()));
    }

    #[test]
    fn check_from_aggregation_matches_aggregation_tiling() {
        assert!(TileGuard::Aggregation(Predicate::True).check_from(&agg_tiling()));
        assert!(TileGuard::Aggregation(Predicate::False).check_from(&agg_tiling()));
    }

    #[test]
    fn check_from_aggregation_rejects_non_aggregation_tiling() {
        assert!(!TileGuard::Aggregation(Predicate::True).check_from(&Tiling::Scalar(int())));
        assert!(
            !TileGuard::Aggregation(Predicate::True)
                .check_from(&scalar_function(int(), bool_ext()))
        );
    }

    #[test]
    fn check_from_function_domain_matches_a_one_level_tiling() {
        assert!(domain_guard(Predicate::True).check_from(&scalar_function(int(), bool_ext())));
        assert!(domain_guard(Predicate::False).check_from(&scalar_function(int(), bool_ext())));
    }

    #[test]
    fn check_from_function_codomain_matches_a_one_level_tiling() {
        // A Codomain(Domain(_)) guard is valid against a Function whose
        // codomain is itself a function tiling.
        let nested = scalar_function(int(), bool_ext());
        let outer = Tiling::data_function(int(), nested);
        let g = codomain_guard(domain_guard(Predicate::True));
        assert!(g.check_from(&outer));
    }

    #[test]
    fn check_from_function_codomain_scalar_against_a_one_level_tiling() {
        // Codomain(Scalar) is valid when the function's codomain is a scalar.
        let g = codomain_guard(TileGuard::Scalar(Predicate::True));
        assert!(g.check_from(&scalar_function(int(), bool_ext())));
    }

    #[test]
    fn check_from_function_codomain_wrong_shape_against_a_one_level_tiling() {
        // Codomain(Aggregation) against a function with scalar codomain must fail.
        let g = codomain_guard(TileGuard::Aggregation(Predicate::True));
        assert!(!g.check_from(&scalar_function(int(), bool_ext())));
    }

    #[test]
    fn check_from_function_domain_matches_a_two_level_tiling() {
        assert!(domain_guard(Predicate::True).check_from(&two_level(range(4), int(), int())));
    }

    #[test]
    fn check_from_function_codomain_domain_matches_a_two_level_tiling() {
        // Codomain(Domain(_)) is the canonical way to address the inner domain of
        // a Function.
        let g = codomain_guard(domain_guard(Predicate::True));
        assert!(g.check_from(&two_level(range(4), int(), int())));
    }

    #[test]
    fn check_from_function_codomain_scalar_rejects_a_two_level_tiling() {
        // Codomain(Scalar) is not a valid guard shape for a Function.
        let g = codomain_guard(TileGuard::Scalar(Predicate::True));
        assert!(!g.check_from(&two_level(range(4), int(), int())));
    }

    #[test]
    fn check_from_function_guard_rejects_scalar_tiling() {
        assert!(!domain_guard(Predicate::True).check_from(&Tiling::Scalar(int())));
        assert!(!codomain_guard(domain_guard(Predicate::True)).check_from(&Tiling::Scalar(int())));
    }

    #[test]
    fn check_from_record_matches_record_tiling_with_same_keys() {
        let tiling = record_tiling(&[("x", Tiling::cells(int())), ("y", agg_tiling())]);
        let guard = TileGuard::Record(
            [
                ("x".into(), TileGuard::Scalar(Predicate::True)),
                ("y".into(), TileGuard::Aggregation(Predicate::False)),
            ]
            .into(),
        );
        assert!(guard.check_from(&tiling));
    }

    #[test]
    fn check_from_record_rejects_missing_key() {
        let tiling = record_tiling(&[("x", Tiling::cells(int())), ("y", Tiling::cells(int()))]);
        // Guard only has "x", not "y".
        let guard = TileGuard::Record([("x".into(), TileGuard::Scalar(Predicate::True))].into());
        assert!(!guard.check_from(&tiling));
    }

    #[test]
    fn check_from_record_rejects_wrong_field_shape() {
        let tiling = record_tiling(&[("x", Tiling::cells(int()))]);
        // "x" field guard is Aggregation but tiling says Scalar.
        let guard =
            TileGuard::Record([("x".into(), TileGuard::Aggregation(Predicate::True))].into());
        assert!(!guard.check_from(&tiling));
    }

    #[test]
    fn check_from_record_rejects_extra_key() {
        let tiling = record_tiling(&[("x", Tiling::cells(int()))]);
        let guard = TileGuard::Record(
            [
                ("x".into(), TileGuard::Scalar(Predicate::True)),
                ("y".into(), TileGuard::Scalar(Predicate::True)),
            ]
            .into(),
        );
        assert!(!guard.check_from(&tiling));
    }

    #[test]
    fn check_from_or_all_arms_compatible() {
        let tiling = Tiling::cells(int());
        let guard = TileGuard::Or(vec![
            TileGuard::Scalar(Predicate::True),
            TileGuard::Scalar(Predicate::False),
        ]);
        assert!(guard.check_from(&tiling));
    }

    #[test]
    fn check_from_or_rejects_when_any_arm_incompatible() {
        let tiling = Tiling::cells(int());
        // Second arm is an Aggregation guard, which does not match a Scalar tiling.
        let guard = TileGuard::Or(vec![
            TileGuard::Scalar(Predicate::True),
            TileGuard::Aggregation(Predicate::True),
        ]);
        assert!(!guard.check_from(&tiling));
    }

    /// Two selectors' releases of one product beneath a level meet exactly: `a`'s cell under
    /// row 0, named by the row above it, and the `xs` keys released under row 0.
    #[test]
    fn a_keyless_field_meets_under_the_rows_above_it() {
        let row0 = Predicate::at_or_below(Value::UInt(0));
        let xs_keys = at(0, Predicate::at_or_below(Value::String("b".into())));
        let a_reader = TileGuard::flatten_or(vec![
            domain(row0.clone()),
            codomain(record_guard(&[
                ("a", TileGuard::Scalar(Predicate::False)),
                ("xs", domain(Predicate::True)),
            ])),
        ]);
        let xs_reader = codomain(record_guard(&[
            ("a", TileGuard::Scalar(Predicate::True)),
            ("xs", domain(xs_keys.clone())),
        ]));
        assert_eq!(
            a_reader.intersect(&xs_reader),
            codomain(record_guard(&[
                (
                    "a",
                    TileGuard::Scalar(Predicate::qualified(row0, Predicate::True))
                ),
                ("xs", domain(xs_keys)),
            ])),
        );
    }

    /// A record whose every field is whole under a row names that row: a key is released
    /// once every field under it is.
    #[test]
    fn a_record_whole_under_a_row_is_that_row() {
        let row0 = Predicate::at_or_below(Value::UInt(0));
        let whole_under_row0 = Predicate::qualified(row0.clone(), Predicate::True);
        let g = codomain(record_guard(&[
            ("a", TileGuard::Scalar(whole_under_row0.clone())),
            ("xs", domain(whole_under_row0)),
        ]));
        assert_eq!(TileGuard::flatten_or(vec![g]), domain(row0));
    }
}
