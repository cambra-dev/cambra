//! The projection guards a producer restates: [`Projection`].
//! See `src/interpreter/design-operators.md`, "Projection guards".

use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap};

use smol_str::SmolStr;

use crate::ccl::{FieldKey, TagMap};
#[cfg(test)]
use crate::interpreter::tile_operators::test_helpers::ReadInPipeline as _;
use crate::interpreter::{
    CurryLevel, Extent, FunctionGuard, Predicate, Tile, TileGuard, Tiling, Value,
};
#[cfg(test)]
use std::sync::PoisonError;

/// The part of a producer's tile that a `get` asks for.
///
/// A projection guard is any [`TileGuard`], and a projection is the shapes a pipeline cuts a
/// tile with, including collection keys, record fields, and the payloads of tagged values.
/// Anything else is a gap the producer reports
/// rather than answers with a smaller region (`src/interpreter/design-operators.md`, "Guard
/// operations are exact").
#[derive(Clone, Debug, PartialEq)]
pub enum Projection {
    /// The producer's whole tile.
    Everything,
    /// No part of it.
    Nothing,
    /// The keys of `level` that `keys` admits, each with the value under it, and the keys above
    /// them that an admitted path runs through.
    ///
    /// At the outermost level `keys` names no enclosing path. Beneath it, `keys` admits whole
    /// paths ([`Predicate::contains_path`]), and an unqualified arm admits its keys under every
    /// path. `keys` is neither `True` nor `False`, and is not every key beneath some keys of the
    /// level above, which that level spells ([`Projection::keys_at`]).
    Keys { level: CurryLevel, keys: Predicate },
    /// A record of values, each field's part named by its own projection: `fields` for the fields
    /// it lists, and `rest` for every field it does not. A record has no keys, so this is how a
    /// region of a record names part of it.
    ///
    /// Construct through [`Projection::fields`]: no listed field's projection equals `rest`, and
    /// at least one field is listed.
    Fields {
        fields: BTreeMap<SmolStr, Projection>,
        rest: Box<Projection>,
    },
    /// The keys of `level` that `keys` admits, and of the value under each the part `values`
    /// names, `values` being a projection of the values at `level`'s keys: a record whose
    /// collection field is complete through some rows names the record's fields this way.
    ///
    /// Construct through [`Projection::within`]: `values` is neither everything, which is
    /// [`Keys`](Self::Keys), nor nothing.
    Within {
        level: CurryLevel,
        keys: Predicate,
        values: Box<Projection>,
    },
    /// The part requested from each constructor of a tagged value, keyed by its tag.
    Arms(TagMap<Projection>),
    /// The union of regions no one projection names, as keys of one level with different parts of
    /// their values. Construct through [`Projection::any_of`]: two or more arms, none an `Or`,
    /// everything or nothing, and no two arms one projection names.
    Or(Vec<Projection>),
}

/// `keys`, admitting paths whose last key stands at `depth` beneath an arm of a tagged union, as
/// paths of the union: each path's outermost key under `tag`. A part unqualified below the
/// outermost level stands under every enclosing path of the arm, which is every path headed by a
/// key under `tag`. The outermost keys are tagged whole, so they stay one union predicate, the
/// shape a tagged union reads its outermost keys in.
fn tagged_at(keys: &Predicate, depth: usize, tag: &FieldKey) -> Predicate {
    match keys {
        _ if keys.is_false() => Predicate::False,
        Predicate::Or(arms) if depth > 0 => {
            arms.iter().map(|arm| tagged_at(arm, depth, tag)).collect()
        }
        Predicate::Qualified { enclosing, here } if depth > 0 => {
            Predicate::qualified(tagged_at(enclosing, depth - 1, tag), (**here).clone())
        }
        unqualified if depth > 0 => Predicate::qualified(
            tagged_at(&Predicate::True, depth - 1, tag),
            unqualified.clone(),
        ),
        outermost => Predicate::tagged(
            TagMap::from_arms(vec![(tag.clone(), outermost.clone())]),
            false,
        ),
    }
}

impl Projection {
    /// Panic for `reader`, which answers whole values at keys, given `part`: a
    /// [`Within`](Projection::Within) or an [`Or`](Projection::Or), which names part of some values.
    /// A reader that only a projection of keys reaches states that no such projection reaches it.
    #[track_caller]
    pub(crate) fn refuse_part_of_values(reader: &str, part: &Projection) -> ! {
        panic!(
            "{reader} answers whole values at keys, and {part:?} names part of some values: a \
             projection within values or an `Or` reaches it"
        )
    }

    /// The projection `guard` names, or why the guard is not one.
    ///
    /// A domain guard names the keys of the outermost collection, and one inside `𝑛` codomain
    /// guards the keys of level `𝑛` ([`CurryLevel::wrap_guard`]). An `Or` of such arms names
    /// their union at the deepest of their levels.
    pub fn of(guard: &TileGuard) -> Result<Self, String> {
        if guard.is_universal() {
            return Ok(Projection::Everything);
        }
        if guard.is_empty() {
            return Ok(Projection::Nothing);
        }
        let arms = match guard {
            TileGuard::Or(arms) => arms.as_slice(),
            single => std::slice::from_ref(single),
        };
        arms.iter().try_fold(Projection::Nothing, |all, arm| {
            Ok(all.union(&Projection::of_arm(arm, guard)?))
        })
    }

    /// Whole collection keys named by a release, including collections inside record fields.
    /// A release of individual scalar cells beneath a row does not announce the row. A
    /// universal release announces the whole subscription, including a keyless output.
    pub fn keys_named_whole(guard: &TileGuard, tiling: &Tiling) -> Self {
        if guard.is_universal() {
            return Projection::Everything;
        }
        if guard.is_empty() {
            return Self::Nothing;
        }
        Self::released_keys_at(&TileGuard::flatten_or(vec![guard.clone()]), tiling, 0)
    }

    fn released_keys_at(guard: &TileGuard, tiling: &Tiling, depth: usize) -> Self {
        // Store domains name versions, not collection keys. Only the entire store field
        // is a whole value a replacement can acknowledge without reading any version.
        if matches!(tiling, Tiling::Store { .. }) {
            return if depth > 0 {
                within_of_cells(guard, CurryLevel::new(depth - 1), |part| {
                    Some(Self::released_keys_at(part, tiling, 0))
                })
                .expect("store versions lie beneath their enclosing rows")
            } else if guard.is_universal() {
                Self::Everything
            } else {
                Self::Nothing
            };
        }
        match guard {
            TileGuard::Function(FunctionGuard::Domain(keys)) => {
                Self::keys_at(CurryLevel::new(depth), keys.clone())
            }
            TileGuard::Function(FunctionGuard::Codomain(inner)) => {
                let Tiling::DataFunction { codomain, .. } = tiling else {
                    unreachable!("only a collection is traversed by codomain")
                };
                Self::released_keys_at(inner, codomain, depth + 1)
            }
            TileGuard::Or(arms) => Self::any_of(
                arms.iter()
                    .map(|arm| Self::released_keys_at(arm, tiling, depth)),
            ),
            TileGuard::Record(fields) if depth == 0 => {
                let Tiling::Record(types) = tiling else {
                    unreachable!("record release without record tiling")
                };
                Self::fields(
                    fields
                        .iter()
                        .map(|(name, field)| {
                            (name.clone(), Self::released_keys_at(field, &types[name], 0))
                        })
                        .collect(),
                    Self::Nothing,
                )
            }
            TileGuard::Union(arms) if depth == 0 => {
                let Tiling::Union(types) = tiling else {
                    unreachable!("variant release without variant tiling")
                };
                Self::of_arms(arms.map(|tag, arm| {
                    Self::released_keys_at(
                        arm,
                        types.get(tag).expect("guard arm belongs to its tiling"),
                        0,
                    )
                }))
            }
            TileGuard::Union(_) | TileGuard::Record(_) => {
                within_of_cells(guard, CurryLevel::new(depth - 1), |part| {
                    Some(Self::released_keys_at(part, tiling, 0))
                })
                .expect("released keys lie within their enclosing rows")
            }
            TileGuard::Scalar(_) | TileGuard::Aggregation(_) => Self::Nothing,
        }
    }

    /// Whether [`of`](Self::of) may answer the keys of a level beneath the outermost for
    /// `guard`. It answers such keys only through an arm inside a codomain guard, so `false`
    /// where no arm of `guard` is one; the test copies no predicate, unlike `of`.
    pub fn may_name_inner_level(guard: &TileGuard) -> bool {
        let arms = match guard {
            TileGuard::Or(arms) => arms.as_slice(),
            single => std::slice::from_ref(single),
        };
        arms.iter()
            .any(|arm| matches!(arm, TileGuard::Function(FunctionGuard::Codomain(_))))
    }

    /// The projection one arm of `guard` names: a domain guard, at the level the codomain guards
    /// around it step to.
    fn of_arm(arm: &TileGuard, guard: &TileGuard) -> Result<Self, String> {
        if let TileGuard::Union(arms) = arm {
            return Ok(Projection::of_arms(
                arms.iter()
                    .map(|(tag, arm)| Ok((tag.clone(), Projection::of(arm)?)))
                    .collect::<Result<_, String>>()?,
            ));
        }
        if let TileGuard::Record(fields) = arm {
            let fields = fields
                .iter()
                .map(|(name, field)| Ok((name.clone(), Projection::of(field)?)))
                .collect::<Result<BTreeMap<_, _>, String>>()?;
            return Ok(Projection::fields(fields, Projection::Nothing));
        }
        let mut level = 0;
        let mut node = arm;
        while let TileGuard::Function(FunctionGuard::Codomain(inner)) = node {
            level += 1;
            node = inner;
        }
        // Cells beneath keys, as a record whose collection field is complete through some rows:
        // the keys of the level above, each within the part of its values the cells name.
        if level > 0 && matches!(node, TileGuard::Record(_) | TileGuard::Scalar(_)) {
            return within_of_cells(node, CurryLevel::new(level - 1), |part| Self::of(part).ok())
                .ok_or_else(|| format!("{guard:?} names cells this projection has no part for"));
        }
        match node {
            TileGuard::Function(FunctionGuard::Domain(keys)) if qualifying_levels(keys) > level => {
                Err(format!(
                    "a projection guard names keys under enclosing paths only as many levels \
                     deep as it steps into, got {guard:?}"
                ))
            }
            TileGuard::Function(FunctionGuard::Domain(keys)) => {
                Ok(Projection::keys_at(CurryLevel::new(level), keys.clone()))
            }
            _ => Err(format!(
                "a projection guard is everything, nothing, the keys of a collection level or a \
                 projection per field of a record of values, got {guard:?}"
            )),
        }
    }

    /// The guard this projection names for a producer with `tiling`.
    ///
    /// Each arm of the keys is spelled at the shallowest level it is every key beneath, one
    /// domain guard inside a codomain guard per level above it, as `domain_prefix` spells a
    /// release.
    ///
    /// # Panics
    ///
    /// Where a [`Within`](Projection::Within) names a part of the values at its keys that
    /// `tiling` has no spelling of.
    pub fn guard(&self, tiling: &Tiling) -> TileGuard {
        match self {
            Projection::Everything => tiling.universal_guard(),
            Projection::Nothing => tiling.empty_guard(),
            Projection::Keys { level, keys } => spell(*level, keys),
            Projection::Within {
                level,
                keys,
                values,
            } => {
                let Tiling::DataFunction { codomain, .. } = tiling.values_at(*level) else {
                    panic!("{self:?} names keys of {level}, and {tiling} has no collection there")
                };
                assert!(
                    values.fits(codomain),
                    "{self:?} names a part of the values at its keys that {codomain} has no \
                     spelling of, and a guard names exactly its region"
                );
                let inner = guard_beneath_keys(&values.guard(codomain), keys, 0);
                CurryLevel::new(level.index() + 1).wrap_guard(inner)
            }
            Projection::Or(arms) => {
                TileGuard::flatten_or(arms.iter().map(|arm| arm.guard(tiling)).collect())
            }
            Projection::Arms(parts) => {
                let Tiling::Union(arms) = tiling else {
                    panic!("{self:?} names arms of {tiling}")
                };
                assert!(
                    parts.keys().eq(arms.keys()),
                    "arm projections match their union"
                );
                TileGuard::Union(arms.map(|tag, ty| parts.get(tag).unwrap().guard(ty)))
            }
            Projection::Fields { fields: listed, .. } => {
                let Tiling::Record(fields) = tiling else {
                    panic!("{self:?} names the fields of a record, and {tiling} is none")
                };
                debug_assert!(
                    listed.keys().all(|name| fields.contains_key(name)),
                    "{self:?} names only fields of {tiling}"
                );
                TileGuard::Record(
                    fields
                        .iter()
                        .map(|(name, field)| (name.clone(), self.field(name).guard(field)))
                        .collect(),
                )
            }
        }
    }

    /// The guard this projection names for a collection, whose universal guard is the domain
    /// guard admitting every key ([`guard`](Self::guard) where no tiling is at hand).
    pub(crate) fn collection_guard(&self) -> TileGuard {
        match self {
            Projection::Everything => TileGuard::Function(FunctionGuard::Domain(Predicate::True)),
            Projection::Nothing => TileGuard::Function(FunctionGuard::Domain(Predicate::False)),
            Projection::Keys { level, keys } => spell(*level, keys),
            Projection::Or(arms) => {
                TileGuard::flatten_or(arms.iter().map(Projection::collection_guard).collect())
            }
            Projection::Within { .. } => {
                panic!(
                    "{self:?} names part of some values, which no guard spells without their tiling"
                )
            }
            Projection::Fields { .. } | Projection::Arms(_) => {
                panic!("{self:?} names parts of a value with no collection keys")
            }
        }
    }

    /// The projection of a record of values naming `fields` per listed field and `rest` for every
    /// other field, normalized: a listed field whose projection is `rest` is dropped, and with no
    /// field listed it is `rest`. It knows no field list, so a projection naming every field of the
    /// record whole is not [`Everything`](Self::Everything); [`over_fields`](Self::over_fields)
    /// normalizes against the record's fields.
    pub(crate) fn fields(fields: BTreeMap<SmolStr, Projection>, rest: Projection) -> Projection {
        let fields: BTreeMap<_, _> = fields
            .into_iter()
            .filter(|(_, field)| *field != rest)
            .collect();
        match fields.is_empty() {
            true => rest,
            false => Projection::Fields {
                fields,
                rest: Box::new(rest),
            },
        }
    }

    /// The projection of a record of values naming `field` of the field `name` and nothing of
    /// any other field.
    pub(crate) fn of_field(name: &str, field: Projection) -> Projection {
        Projection::fields(BTreeMap::from([(name.into(), field)]), Projection::Nothing)
    }

    /// This projection of a record of values whose fields are `names`, normalized against them:
    /// [`Everything`](Self::Everything) where it names every field whole and
    /// [`Nothing`](Self::Nothing) where it names none of any.
    pub(crate) fn over_fields<'a>(
        self,
        names: impl IntoIterator<Item = &'a SmolStr>,
    ) -> Projection {
        let Projection::Fields { .. } = self else {
            return self;
        };
        let parts: Vec<Projection> = names.into_iter().map(|name| self.field(name)).collect();
        if parts.iter().all(|part| *part == Projection::Everything) {
            Projection::Everything
        } else if parts.iter().all(|part| *part == Projection::Nothing) {
            Projection::Nothing
        } else {
            self
        }
    }

    /// The part of the field `name` this projection of a record of values names.
    ///
    /// # Panics
    ///
    /// For a projection of keys, which no record of values is pulled at, and for a
    /// [`Within`](Projection::Within) or an [`Or`](Projection::Or).
    pub(crate) fn field(&self, name: &str) -> Projection {
        match self {
            part @ (Projection::Within { .. } | Projection::Or(_) | Projection::Arms(_)) => {
                Projection::refuse_part_of_values("Projection::field", part)
            }
            Projection::Everything | Projection::Nothing => self.clone(),
            Projection::Fields { fields, rest } => fields
                .get(name)
                .cloned()
                .unwrap_or_else(|| (**rest).clone()),
            Projection::Keys { .. } => {
                panic!("{self:?} names keys, and a record of values has none")
            }
        }
    }

    /// `op` applied field by field to two projections of one record of values, either of which
    /// may be everything or nothing.
    fn field_by_field(
        &self,
        other: &Projection,
        op: impl Fn(&Projection, &Projection) -> Projection,
    ) -> Projection {
        let rest = |projection: &Projection| match projection {
            Projection::Fields { rest, .. } => (**rest).clone(),
            whole => whole.clone(),
        };
        let listed = |projection: &Projection| match projection {
            Projection::Fields { fields, .. } => fields.keys().cloned().collect(),
            _ => Vec::new(),
        };
        let mut names = listed(self);
        names.extend(listed(other));
        let fields = names
            .into_iter()
            .map(|name| {
                let field = op(&self.field(&name), &other.field(&name));
                (name, field)
            })
            .collect();
        Projection::fields(fields, op(&rest(self), &rest(other)))
    }

    /// Whether either of `self` and `other` names fields of a record of values: their union,
    /// intersection and difference then go field by field.
    fn either_names_fields(&self, other: &Projection) -> bool {
        matches!(self, Projection::Fields { .. }) || matches!(other, Projection::Fields { .. })
    }

    /// The keys above `level` that this projection names, for an operator whose input lacks
    /// `level`: itself where it names keys above `level`, and otherwise the keys of the level just
    /// above that its paths run through, or everything where `level` is the outermost.
    ///
    /// The operator pulls its input there and cuts its answer to this projection after; pulling
    /// more is sound for a `get`.
    pub fn above(&self, level: CurryLevel) -> Projection {
        match self {
            Projection::Or(arms) => Projection::any_of(arms.iter().map(|arm| arm.above(level))),
            Projection::Keys { level: own, keys }
            | Projection::Within {
                level: own, keys, ..
            } if *own >= level => match level.enclosing() {
                None => Projection::Everything,
                Some(enclosing) => {
                    Projection::keys_at(enclosing, through_at(keys, *own, enclosing))
                }
            },
            // A part of the values at `level`, which the operator computes anew from them, names
            // the whole value at its keys.
            Projection::Within {
                level: own, keys, ..
            } if own.index() + 1 >= level.index() => Projection::keys_at(*own, keys.clone()),
            other => other.clone(),
        }
    }

    /// This projection where `restates` does not refuse the level it names, and otherwise the
    /// keys its paths run through at the nearest level above that `restates` does not refuse
    /// ([`above`](Self::above)); everything where an arm names its keys under every key of
    /// that level.
    ///
    /// Where a producer does not restate the level this projection names, `TileProducer::get`
    /// pulls it at the projection this function returns and cuts the answer to this projection;
    /// pulling more is sound for a `get`.
    pub fn restated_by(&self, restates: &Restates) -> Projection {
        let Some(own) = self.level() else {
            return self.clone();
        };
        let restated = restates.nearest(own);
        let mut pulled = self.clone();
        while let Some(level) = pulled.level()
            && level > restated
        {
            pulled = pulled.above(level);
        }
        pulled
    }

    fn of_arms(parts: TagMap<Projection>) -> Projection {
        if parts.values().all(|part| *part == Projection::Nothing) {
            Projection::Nothing
        } else if parts.values().all(|part| *part == Projection::Everything) {
            Projection::Everything
        } else {
            Projection::Arms(parts)
        }
    }

    fn arm(&self, tag: &FieldKey) -> &Projection {
        match self {
            Projection::Arms(parts) => parts
                .get(tag)
                .expect("a projection covers its union's tags"),
            Projection::Everything | Projection::Nothing => self,
            _ => panic!("{self:?} is not a projection of a tagged value"),
        }
    }

    fn over_arms(
        &self,
        other: &Projection,
        op: fn(&Projection, &Projection) -> Projection,
    ) -> Option<Projection> {
        let parts = match (self, other) {
            (Projection::Arms(a), Projection::Arms(b)) => {
                assert!(
                    a.keys().eq(b.keys()),
                    "both projections address the same union"
                );
                a
            }
            (Projection::Arms(parts), _) | (_, Projection::Arms(parts)) => parts,
            _ => return None,
        };
        Some(Projection::of_arms(
            parts.map(|tag, _| op(self.arm(tag), other.arm(tag))),
        ))
    }

    /// The level whose keys this projection names, `None` for everything and nothing.
    pub fn level(&self) -> Option<CurryLevel> {
        match self {
            Projection::Keys { level, .. } | Projection::Within { level, .. } => Some(*level),
            Projection::Or(arms) => arms.iter().filter_map(Projection::level).max(),
            _ => None,
        }
    }

    /// The projection of `self` within `other`: what both name.
    pub fn intersect(&self, other: &Projection) -> Projection {
        if let Some(part) = self.over_arms(other, Projection::intersect) {
            return part;
        }
        if self.names_part_of_values()
            || other.names_part_of_values()
            || matches!(self, Projection::Or(_))
            || matches!(other, Projection::Or(_))
        {
            return self.intersect_parts(other);
        }
        if self.either_names_fields(other) {
            return self.field_by_field(other, Projection::intersect);
        }
        let level = self.deepest(other);
        Projection::keys_at(level, self.at(level).intersect(&other.at(level)))
    }

    /// What `self` names that `other` does not: the region still unread after a read at `other`.
    pub fn minus(&self, other: &Projection) -> Projection {
        if let Some(part) = self.over_arms(other, Projection::minus) {
            return part;
        }
        if self.names_part_of_values()
            || other.names_part_of_values()
            || matches!(self, Projection::Or(_))
            || matches!(other, Projection::Or(_))
        {
            return self.minus_parts(other);
        }
        if self.either_names_fields(other) {
            return self.field_by_field(other, Projection::minus);
        }
        let level = self.deepest(other);
        Projection::keys_at(level, self.at(level).minus(&other.at(level)))
    }

    /// The projection naming what either names: the region a memo has read or must read
    /// again.
    pub fn union(&self, other: &Projection) -> Projection {
        if let Some(part) = self.over_arms(other, Projection::union) {
            return part;
        }
        if self.names_part_of_values()
            || other.names_part_of_values()
            || matches!(self, Projection::Or(_))
            || matches!(other, Projection::Or(_))
        {
            return Projection::any_of([self.clone(), other.clone()]);
        }
        if self.either_names_fields(other) {
            return self.field_by_field(other, Projection::union);
        }
        let level = self.deepest(other);
        Projection::keys_at(level, self.at(level).union(&other.at(level)))
    }

    /// The deeper of the levels `self` and `other` name keys of, the outermost where neither
    /// names keys.
    fn deepest(&self, other: &Projection) -> CurryLevel {
        [self.level(), other.level()]
            .into_iter()
            .flatten()
            .max()
            .unwrap_or(CurryLevel::OUTERMOST)
    }

    /// This projection as the paths of `level` it names, `level` being at or beneath its own:
    /// a key of a level above names every path beneath it.
    fn at(&self, level: CurryLevel) -> Predicate {
        match self {
            part @ (Projection::Within { .. } | Projection::Or(_)) => {
                Projection::refuse_part_of_values("Projection::at", part)
            }
            Projection::Everything => Predicate::True,
            Projection::Nothing => Predicate::False,
            Projection::Keys { level: own, keys } => {
                let beneath = level
                    .index()
                    .checked_sub(own.index())
                    .unwrap_or_else(|| panic!("{self:?} is read at {level}, above its own level"));
                keys.descend(beneath)
            }
            Projection::Fields { .. } | Projection::Arms(_) => {
                panic!("{self:?} names parts of a value with no level of keys")
            }
        }
    }

    /// The whole keys this selection covers at `level`. A key above the selected level is
    /// whole exactly when no path outside the selection runs through it.
    pub(crate) fn whole_keys_at(&self, level: CurryLevel) -> Predicate {
        match self {
            Projection::Keys { level: own, keys } if level < *own => {
                let missing = Predicate::True.minus(keys);
                Predicate::True.minus(&through_at(&missing, *own, level))
            }
            selection => selection.at(level),
        }
    }

    /// The region of a tagged union that `self`, a region of the union's arm under `tag`, names:
    /// the same paths with their outermost key under the tag. The arm's
    /// [`Everything`](Self::Everything) is every key under the tag, and no key under another.
    pub fn tagged(&self, tag: &FieldKey) -> Projection {
        match self {
            Projection::Or(arms) => Projection::any_of(arms.iter().map(|arm| arm.tagged(tag))),
            // The tag stands on the keys, so the part of the values beneath them is unchanged.
            Projection::Within {
                level,
                keys,
                values,
            } => Projection::within(
                *level,
                tagged_at(keys, level.index(), tag),
                (**values).clone(),
            ),
            Projection::Nothing => Projection::Nothing,
            Projection::Everything => Projection::admitting(tagged_at(&Predicate::True, 0, tag)),
            Projection::Keys { level, keys } => {
                Projection::keys_at(*level, tagged_at(keys, level.index(), tag))
            }
            Projection::Fields { .. } | Projection::Arms(_) => {
                panic!("{self:?} names parts of a value with no keys to tag")
            }
        }
    }

    /// The projection naming the outermost keys `keys` admits ([`keys_at`](Self::keys_at) at the
    /// outermost level).
    pub fn admitting(keys: Predicate) -> Projection {
        Projection::keys_at(CurryLevel::OUTERMOST, keys)
    }

    /// The projection of the one path `path`, a key per level from the outermost: the key of its
    /// last level under the keys above it.
    ///
    /// # Panics
    ///
    /// For an empty path, which names no level.
    pub fn of_path(path: &[Value]) -> Projection {
        let (last, above) = path.split_last().expect("a path names a key at its level");
        let enclosing = above.iter().fold(Predicate::True, |enclosing, key| {
            Predicate::qualified(enclosing, Predicate::point(key.clone()))
        });
        Projection::keys_at(
            CurryLevel::new(above.len()),
            Predicate::qualified(enclosing, Predicate::point(last.clone())),
        )
    }

    /// The projection naming the keys of `level` that `keys` admits, normalized: to
    /// [`Everything`](Self::Everything) or [`Nothing`](Self::Nothing) where it admits all or
    /// none, and to the level above where it is every key beneath keys of that level.
    ///
    /// # Panics
    ///
    /// For keys that name a path through more levels than lie above `level`.
    pub fn keys_at(level: CurryLevel, keys: Predicate) -> Projection {
        assert!(
            qualifying_levels(&keys) <= level.index(),
            "keys at {level} name a path through at most {} levels above: {keys:?}",
            level.index()
        );
        let (mut level, mut keys) = (level, keys);
        loop {
            if keys.is_true() {
                return Projection::Everything;
            }
            if keys.is_false() {
                return Projection::Nothing;
            }
            match (level.enclosing(), every_key_beneath(&keys)) {
                (Some(above), Some(whole)) => (level, keys) = (above, whole),
                _ => break,
            }
        }
        Projection::Keys { level, keys }
    }
}

impl Projection {
    /// The keys of `level` that `keys` admits with the part `values` names of each one's value,
    /// normalized: nothing where either names nothing, and [`keys_at`](Self::keys_at) where
    /// `values` is everything.
    pub fn within(level: CurryLevel, keys: Predicate, values: Projection) -> Projection {
        match values {
            _ if keys.is_false() => Projection::Nothing,
            Projection::Nothing => Projection::Nothing,
            Projection::Everything => Projection::keys_at(level, keys),
            values => Projection::Within {
                level,
                keys,
                values: Box::new(values),
            },
        }
    }

    /// The union of `arms`, normalized: an `Or` is flattened, nothing dropped, everything absorbs
    /// the rest, and a single arm is itself. Arms one projection names are merged until no two
    /// are: arms of keys at one level, arms within the same values at one level, arms within the
    /// values of the same keys at one level (their values unioned), and projections of a record
    /// of values (field by field, [`union`](Self::union)). An `Or` therefore never holds a
    /// projection of a record of values, which names no keys for its arms to be split by.
    ///
    /// # Panics
    ///
    /// Where a projection of a record of values is unioned with keys or a part of the values at
    /// keys, which no one tile has both of.
    pub fn any_of(arms: impl IntoIterator<Item = Projection>) -> Projection {
        let mut pending: std::collections::VecDeque<Projection> = arms.into_iter().collect();
        let mut merged: Vec<Projection> = Vec::new();
        while let Some(arm) = pending.pop_front() {
            let arm = match arm {
                Projection::Or(inner) => {
                    for (at, inner) in inner.into_iter().enumerate() {
                        pending.insert(at, inner);
                    }
                    continue;
                }
                Projection::Nothing => continue,
                Projection::Everything => return Projection::Everything,
                other => other,
            };
            let partner = merged
                .iter()
                .position(|other| Projection::merges_with(other, &arm));
            match partner {
                Some(at) => {
                    let other = merged.remove(at);
                    pending.push_front(Projection::merged(other, arm));
                }
                None => merged.push(arm),
            }
        }
        assert!(
            merged.len() < 2
                || !merged
                    .iter()
                    .any(|arm| matches!(arm, Projection::Fields { .. } | Projection::Arms(_))),
            "a union names fields or tags beside another shape, which no \
             one tile has both of: {merged:?}"
        );
        match merged.len() {
            0 => Projection::Nothing,
            1 => merged.pop().expect("one arm"),
            _ => Projection::Or(merged),
        }
    }

    /// Whether one projection names the union of the arms `a` and `b`, neither an `Or`
    /// ([`any_of`](Self::any_of)).
    fn merges_with(a: &Projection, b: &Projection) -> bool {
        match (a, b) {
            (Projection::Keys { level: la, .. }, Projection::Keys { level: lb, .. }) => la == lb,
            (
                Projection::Within {
                    level: la,
                    keys: ka,
                    values: va,
                },
                Projection::Within {
                    level: lb,
                    keys: kb,
                    values: vb,
                },
            ) => la == lb && (va == vb || ka == kb),
            (Projection::Fields { .. }, Projection::Fields { .. })
            | (Projection::Arms(_), Projection::Arms(_)) => true,
            _ => false,
        }
    }

    /// The one projection naming the union of `a` and `b`, which
    /// [`merges_with`](Self::merges_with) accepts.
    fn merged(a: Projection, b: Projection) -> Projection {
        match (a, b) {
            (Projection::Keys { level, keys: a }, Projection::Keys { keys: b, .. }) => {
                Projection::keys_at(level, a.union(&b))
            }
            (
                Projection::Within {
                    level,
                    keys: ka,
                    values: va,
                },
                Projection::Within {
                    keys: kb,
                    values: vb,
                    ..
                },
            ) => match va == vb {
                true => Projection::within(level, ka.union(&kb), *va),
                false => Projection::within(level, ka, va.union(&vb)),
            },
            (a @ Projection::Arms(_), b @ Projection::Arms(_)) => a.union(&b),
            (a @ Projection::Fields { .. }, b @ Projection::Fields { .. }) => {
                a.field_by_field(&b, Projection::union)
            }
            (a, b) => unreachable!("only arms one projection names merge: {a:?} and {b:?}"),
        }
    }

    /// Whether this projection of some values names only parts `tiling` has: fields of a record it
    /// is, and keys of a collection it is.
    fn fits(&self, tiling: &Tiling) -> bool {
        match (self, tiling) {
            (Projection::Everything | Projection::Nothing, _) => true,
            (Projection::Arms(parts), Tiling::Union(arms)) => {
                parts.keys().eq(arms.keys())
                    && parts.iter().all(|(tag, p)| p.fits(arms.get(tag).unwrap()))
            }
            (Projection::Fields { fields, .. }, Tiling::Record(record)) => fields
                .iter()
                .all(|(name, part)| record.get(name).is_some_and(|field| part.fits(field))),
            (Projection::Fields { .. }, _) => false,
            (Projection::Keys { .. }, Tiling::DataFunction { .. }) => true,
            (Projection::Within { level, values, .. }, Tiling::DataFunction { .. }) => {
                match tiling.values_at(*level) {
                    Tiling::DataFunction { codomain, .. } => values.fits(codomain),
                    _ => false,
                }
            }
            (Projection::Or(arms), _) => arms.iter().all(|arm| arm.fits(tiling)),
            _ => false,
        }
    }

    /// The arms of this projection, which an `Or` holds and any other is one of.
    fn arms(&self) -> Vec<Projection> {
        match self {
            Projection::Or(arms) => arms.clone(),
            single => vec![single.clone()],
        }
    }

    /// Whether this projection names part of some value: a [`Within`](Self::Within) or an `Or`
    /// with one.
    pub fn names_part_of_values(&self) -> bool {
        match self {
            Projection::Within { .. } => true,
            Projection::Or(arms) => arms.iter().any(Projection::names_part_of_values),
            _ => false,
        }
    }

    /// The enclosing keys a whole-value kernel may pull before cutting its answer.
    pub fn rows(&self) -> Projection {
        Projection::any_of(self.arms().into_iter().map(|arm| match arm {
            Projection::Within { level, keys, .. } => Projection::keys_at(level, keys),
            other => other,
        }))
    }

    /// One arm, never an `Or`, at `level` beneath its own where it names whole keys: the same
    /// paths as keys of the deeper level. `None` for an arm within some values, which names part
    /// of the values beneath its keys.
    fn whole_at(&self, level: CurryLevel) -> Option<Projection> {
        match self {
            Projection::Everything => Some(Projection::Everything),
            Projection::Nothing => Some(Projection::Nothing),
            Projection::Keys { level: own, keys } if *own <= level => Some(Projection::Keys {
                level,
                keys: keys.descend(level.index() - own.index()),
            }),
            _ => None,
        }
    }

    /// `op` on two arms of keys or within values, neither an `Or` nor a record of values, at the
    /// deeper of their levels: `keys` combines the keys, `values` the parts of the values.
    ///
    /// # Panics
    ///
    /// Where one arm names part of the values at a level above the other's keys: the deeper keys
    /// stand inside those values, and this algebra has no spelling for keys inside a part.
    fn arm_op(
        a: &Projection,
        b: &Projection,
        keys: impl Fn(&Predicate, &Predicate) -> Predicate,
        values: impl Fn(&Projection, &Projection) -> Projection,
    ) -> (CurryLevel, Predicate, Projection) {
        let level = [a.level(), b.level()]
            .into_iter()
            .flatten()
            .max()
            .unwrap_or(CurryLevel::OUTERMOST);
        let at = |arm: &Projection| -> (Predicate, Projection) {
            match arm {
                Projection::Within {
                    level: own,
                    keys,
                    values,
                } if *own == level => (keys.clone(), (**values).clone()),
                Projection::Within { .. } => panic!(
                    "the projection algebra has no region of {a:?} and {b:?}: keys at {level} stand \
                     inside part of the values above them"
                ),
                whole => match whole.whole_at(level).expect("an arm of whole keys") {
                    Projection::Everything => (Predicate::True, Projection::Everything),
                    Projection::Nothing => (Predicate::False, Projection::Everything),
                    Projection::Keys { keys, .. } => (keys, Projection::Everything),
                    _ => unreachable!("whole_at answers whole keys"),
                },
            }
        };
        let ((ka, va), (kb, vb)) = (at(a), at(b));
        (level, keys(&ka, &kb), values(&va, &vb))
    }

    /// The intersection of two projections, either of which may name part of some values.
    fn intersect_parts(&self, other: &Projection) -> Projection {
        Projection::any_of(self.arms().iter().flat_map(|a| {
            other.arms().into_iter().map(move |b| {
                let (level, keys, values) =
                    Projection::arm_op(a, &b, Predicate::intersect, Projection::intersect);
                Projection::within(level, keys, values)
            })
        }))
    }

    /// What `self` names that `other` does not, either of which may name part of some values: of
    /// the keys both name, the part of the values `self` names and `other` does not.
    fn minus_parts(&self, other: &Projection) -> Projection {
        Projection::any_of(self.arms().into_iter().map(|a| {
            other.arms().iter().fold(a, |left, b| {
                Projection::any_of(left.arms().into_iter().map(|arm| {
                    let (level, only, _) =
                        Projection::arm_op(&arm, b, Predicate::minus, |va, _| va.clone());
                    let (_, both, values) =
                        Projection::arm_op(&arm, b, Predicate::intersect, Projection::minus);
                    Projection::any_of([
                        Projection::within(level, only, arm_values(&arm, level)),
                        Projection::within(level, both, values),
                    ])
                }))
            })
        }))
    }
}

/// The part of the values beneath `level`'s keys `arm` names: everything for whole keys.
fn arm_values(arm: &Projection, level: CurryLevel) -> Projection {
    match arm {
        Projection::Within {
            level: own, values, ..
        } if *own == level => (**values).clone(),
        _ => Projection::Everything,
    }
}

/// The pairs of keys and paths beneath them `paths` admits, `paths` being over paths `relative`
/// levels beneath keys of some level: each arm split into the keys above and the paths beneath
/// them, the inverse of [`beneath_keys`]. An unqualified arm stands beneath every key.
fn split_beneath_keys(paths: &Predicate, relative: usize) -> Vec<(Predicate, Predicate)> {
    match paths {
        Predicate::False => Vec::new(),
        Predicate::Or(arms) => arms
            .iter()
            .flat_map(|arm| split_beneath_keys(arm, relative))
            .collect(),
        Predicate::Qualified { enclosing, here } if relative == 0 => {
            vec![((**enclosing).clone(), (**here).clone())]
        }
        Predicate::Qualified { enclosing, here } => split_beneath_keys(enclosing, relative - 1)
            .into_iter()
            .map(|(keys, above)| (keys, Predicate::qualified(above, (**here).clone())))
            .collect(),
        unqualified => vec![(Predicate::True, unqualified.clone())],
    }
}

/// Invert `guard_beneath_keys`: partition the enclosing keys wherever a field's
/// selection changes, then decode the value guard relative to each partition.
fn within_of_cells(
    node: &TileGuard,
    level: CurryLevel,
    decode: impl Fn(&TileGuard) -> Option<Projection>,
) -> Option<Projection> {
    fn partition(guard: &TileGuard, depth: usize, regions: &mut Vec<Predicate>) {
        match guard {
            TileGuard::Record(fields) => {
                for field in fields.values() {
                    partition(field, depth, regions);
                }
            }
            TileGuard::Union(arms) => {
                for arm in arms.values() {
                    partition(arm, depth, regions);
                }
            }
            TileGuard::Function(FunctionGuard::Codomain(inner)) => {
                partition(inner, depth + 1, regions)
            }
            TileGuard::Or(arms) => {
                for arm in arms {
                    partition(arm, depth, regions);
                }
            }
            TileGuard::Scalar(paths)
            | TileGuard::Aggregation(paths)
            | TileGuard::Function(FunctionGuard::Domain(paths)) => {
                for (rows, _) in split_beneath_keys(paths, depth) {
                    if rows.is_true() {
                        continue;
                    }
                    // Newly appended partitions already lie wholly outside these rows.
                    for at in 0..regions.len() {
                        let inside = regions[at].intersect(&rows);
                        if inside.is_false() {
                            continue;
                        }
                        let outside = regions[at].minus(&rows);
                        if !outside.is_false() {
                            regions[at] = inside;
                            regions.push(outside);
                        }
                    }
                }
            }
        }
    }
    let mut regions = vec![Predicate::True];
    partition(node, 0, &mut regions);
    let mut arms = Vec::new();
    for rows in regions {
        if qualifying_levels(&rows) > level.index() {
            return None;
        }
        let values = node.map_level_predicates(&mut |depth, paths| {
            Predicate::union_all(
                split_beneath_keys(paths, depth)
                    .into_iter()
                    .filter_map(|(above, part)| above.subsumes(&rows).then_some(part))
                    .collect(),
            )
        });
        let part = decode(&values)?;
        arms.push(Projection::within(level, rows, part));
    }
    Some(Projection::any_of(arms))
}

/// `paths`, a predicate over paths `relative` levels beneath keys of some level, read beneath the
/// keys `keys` admits: the same paths with those keys above them.
pub(crate) fn beneath_keys(paths: &Predicate, keys: &Predicate, relative: usize) -> Predicate {
    match paths {
        Predicate::False => Predicate::False,
        Predicate::Or(arms) => arms
            .iter()
            .map(|arm| beneath_keys(arm, keys, relative))
            .collect(),
        _ if relative == 0 => Predicate::qualified(keys.clone(), paths.clone()),
        Predicate::Qualified { enclosing, here } => Predicate::qualified(
            beneath_keys(enclosing, keys, relative - 1),
            (**here).clone(),
        ),
        unqualified => Predicate::qualified(
            beneath_keys(&Predicate::True, keys, relative - 1),
            unqualified.clone(),
        ),
    }
}

/// `guard`, a guard of some values, with each predicate it holds read beneath the keys `keys`
/// admits ([`beneath_keys`]), `depth` codomain guards deep within the values.
fn guard_beneath_keys(guard: &TileGuard, keys: &Predicate, depth: usize) -> TileGuard {
    match guard {
        TileGuard::Or(arms) => TileGuard::flatten_or(
            arms.iter()
                .map(|arm| guard_beneath_keys(arm, keys, depth))
                .collect(),
        ),
        TileGuard::Function(FunctionGuard::Codomain(inner)) => TileGuard::Function(
            FunctionGuard::Codomain(Box::new(guard_beneath_keys(inner, keys, depth + 1))),
        ),
        TileGuard::Function(FunctionGuard::Domain(paths)) => {
            TileGuard::Function(FunctionGuard::Domain(beneath_keys(paths, keys, depth)))
        }
        TileGuard::Record(fields) => TileGuard::Record(
            fields
                .iter()
                .map(|(name, field)| (name.clone(), guard_beneath_keys(field, keys, depth)))
                .collect(),
        ),
        TileGuard::Union(arms) => {
            TileGuard::Union(arms.map(|_, arm| guard_beneath_keys(arm, keys, depth)))
        }
        TileGuard::Scalar(paths) => TileGuard::Scalar(beneath_keys(paths, keys, depth)),
        TileGuard::Aggregation(paths) => TileGuard::Aggregation(beneath_keys(paths, keys, depth)),
    }
}

/// The shape of the collection levels, record fields and variant arms `guards` name, as a tiling
/// whose extents are placeholders, for a difference that reads leaves ([`Leaves`]) where no tiling
/// is at hand. A record guard closed over its tiling lists every field, so the fields read off one
/// are the record's. `None` where two guards disagree on the shape at some step.
pub(crate) fn skeleton(guards: &[&TileGuard]) -> Option<Tiling> {
    fn placeholder() -> Tiling {
        Tiling::cells(Extent::Base(crate::interpreter::BaseType::Int))
    }
    fn merge(shape: Option<Tiling>, guard: &TileGuard) -> Option<Option<Tiling>> {
        Some(match guard {
            TileGuard::Or(arms) => {
                let mut shape = shape;
                for arm in arms {
                    shape = merge(shape, arm)?;
                }
                shape
            }
            TileGuard::Function(FunctionGuard::Domain(_)) => match shape {
                None => Some(Tiling::DataFunction {
                    domain: Extent::Base(crate::interpreter::BaseType::UInt),
                    codomain: Box::new(placeholder()),
                }),
                Some(Tiling::DataFunction { .. }) => shape,
                Some(_) => return None,
            },
            TileGuard::Function(FunctionGuard::Codomain(inner)) => match shape {
                None => Some(Tiling::DataFunction {
                    domain: Extent::Base(crate::interpreter::BaseType::UInt),
                    codomain: Box::new(merge(None, inner)?.unwrap_or_else(placeholder)),
                }),
                Some(Tiling::DataFunction { domain, codomain }) => {
                    let known = match *codomain {
                        Tiling::Scalar(_) => None,
                        other => Some(other),
                    };
                    Some(Tiling::DataFunction {
                        domain,
                        codomain: Box::new(merge(known, inner)?.unwrap_or_else(placeholder)),
                    })
                }
                Some(_) => return None,
            },
            TileGuard::Record(parts) => {
                let mut fields = match shape {
                    None => HashMap::new(),
                    Some(Tiling::Record(fields)) => fields,
                    Some(_) => return None,
                };
                for (name, part) in parts {
                    let known = fields.remove(name);
                    let known = match known {
                        Some(Tiling::Scalar(_)) => None,
                        other => other,
                    };
                    fields.insert(
                        name.clone(),
                        merge(known, part)?.unwrap_or_else(placeholder),
                    );
                }
                Some(Tiling::Record(fields))
            }
            TileGuard::Union(parts) => {
                let mut arms = match shape {
                    None => TagMap::new(),
                    Some(Tiling::Union(arms)) => arms,
                    Some(_) => return None,
                };
                for (tag, part) in parts.iter() {
                    let known = match arms.get(tag) {
                        Some(Tiling::Scalar(_)) | None => None,
                        Some(other) => Some(other.clone()),
                    };
                    let merged = merge(known, part)?.unwrap_or_else(placeholder);
                    *arms.get_or_insert_with(tag.clone(), placeholder) = merged;
                }
                Some(Tiling::Union(arms))
            }
            TileGuard::Scalar(_) => Some(shape.unwrap_or_else(placeholder)),
            TileGuard::Aggregation(_) => match shape {
                None => Some(Tiling::Aggregation {
                    kind: crate::ccl::AggregateKind::Sum,
                    accumulator: Box::new(placeholder()),
                }),
                Some(Tiling::Aggregation { .. }) => shape,
                Some(_) => return None,
            },
        })
    }
    let mut shape = None;
    for guard in guards {
        shape = merge(shape, guard)?;
    }
    shape
}

/// The collection levels whose keys a producer restates: the levels at which a projection guard
/// sent to its `get` may name keys ([`TileProducer::restates`]).
///
/// [`TileProducer::restates`]: crate::interpreter::tile_operators::TileProducer::restates
pub enum Restates {
    /// The outermost collection's keys only.
    Outermost,
    /// The outermost collection's keys and the keys of every level above the given one. A
    /// producer that keeps its input's keys above its own level and computes the values beneath
    /// them declares its own level, since the keys at and beneath it are inside those values.
    Above(CurryLevel),
    /// The keys of every level.
    Every,
}

impl Restates {
    /// Whether a projection of the keys of `level` names keys this declaration excludes.
    pub fn refuses(&self, level: CurryLevel) -> bool {
        match self {
            Restates::Outermost => level != CurryLevel::OUTERMOST,
            Restates::Above(own) => level != CurryLevel::OUTERMOST && level >= *own,
            Restates::Every => false,
        }
    }

    /// The deepest level at or above `level` this declaration does not refuse: the level
    /// [`Projection::restated_by`] pulls a projection of `level`'s keys at. Every declaration
    /// restates the outermost keys, and one that refuses a level refuses every level beneath it,
    /// so every level beneath the answer down to `level` is refused.
    pub fn nearest(&self, level: CurryLevel) -> CurryLevel {
        let mut nearest = level;
        while self.refuses(nearest) {
            nearest = nearest
                .enclosing()
                .unwrap_or_else(|| unreachable!("every declaration restates the outermost keys"));
        }
        nearest
    }
}

impl std::fmt::Display for Restates {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Restates::Outermost => write!(f, "the outermost keys only"),
            Restates::Above(own) => write!(f, "the outermost keys and the keys above {own}"),
            Restates::Every => write!(f, "the keys of every level"),
        }
    }
}

/// How many levels above its own `keys` names a path through: the length of its longest
/// qualification chain.
pub(super) fn qualifying_levels(keys: &Predicate) -> usize {
    match keys {
        Predicate::Qualified { enclosing, .. } => 1 + qualifying_levels(enclosing),
        Predicate::Or(arms) => arms.iter().map(qualifying_levels).max().unwrap_or(0),
        _ => 0,
    }
}

/// The arms of `keys`, which an `Or` holds and any other predicate is one of.
fn arms_of(keys: &Predicate) -> &[Predicate] {
    match keys {
        Predicate::Or(arms) => arms,
        single => std::slice::from_ref(single),
    }
}

/// The keys of the level above that `keys`, a region of paths, is every key beneath, where each
/// of its arms is: `Qualified { enclosing, here: True }`, every key under the paths `enclosing`
/// admits.
fn every_key_beneath(keys: &Predicate) -> Option<Predicate> {
    arms_of(keys)
        .iter()
        .map(|arm| match arm {
            Predicate::Qualified { enclosing, here } if here.is_true() => {
                Some((**enclosing).clone())
            }
            _ => None,
        })
        .collect()
}

/// The guard naming the keys of `level` that `keys` admits, in the spelling
/// `TileGuard::flatten_or` gives every guard: each arm at the shallowest level it is every key
/// beneath, inside a codomain guard per level above that one.
fn spell(level: CurryLevel, keys: &Predicate) -> TileGuard {
    TileGuard::flatten_or(vec![
        level.wrap_guard(TileGuard::Function(FunctionGuard::Domain(keys.clone()))),
    ])
}

/// The keys of level `to` that some path `keys` admits runs through. `keys` is a region of paths
/// at level `from`, beneath `to`; an unqualified arm runs through every key above it.
fn through_at(keys: &Predicate, from: CurryLevel, to: CurryLevel) -> Predicate {
    fn up(keys: &Predicate, levels: usize) -> Predicate {
        if keys.is_false() {
            return Predicate::False;
        }
        match levels {
            0 => keys.clone(),
            _ => arms_of(keys)
                .iter()
                .map(|arm| up(arm.split_qualification().0, levels - 1))
                .collect(),
        }
    }
    up(keys, from.index() - to.index())
}

/// Per level above `level`, the keys every path beneath which `keys` admits. Each arm of the
/// guard [`spell`] gives `keys` that sits above `level` names such keys at its own level, and the
/// paths beneath them at every level down to `level`.
fn whole_above(level: CurryLevel, keys: &Predicate) -> Vec<Predicate> {
    let mut whole = vec![Predicate::False; level.index()];
    let guard = spell(level, keys);
    let arms = match &guard {
        TileGuard::Or(arms) => arms.as_slice(),
        single => std::slice::from_ref(single),
    };
    for arm in arms {
        let mut depth = 0;
        let mut node = arm;
        while let TileGuard::Function(FunctionGuard::Codomain(inner)) = node {
            depth += 1;
            node = inner;
        }
        let TileGuard::Function(FunctionGuard::Domain(region)) = node else {
            unreachable!("a projection's guard is domain guards beneath codomain guards: {guard:?}")
        };
        for (at, whole) in whole.iter_mut().enumerate().skip(depth) {
            *whole = whole.union(&region.descend(at - depth));
        }
    }
    whole
}

/// `stated`, a statement about the keys `depth` levels in, cut to the paths of `level` that
/// `keys` admits, `depth` being at or beneath `level`.
///
/// At `level` that is the intersection. Beneath it a statement names its groups by the paths
/// that reach them, so it is qualified by the keys: one made of every group, the unqualified
/// kind, is about the groups of the paths kept and no others.
fn within_paths(stated: &Predicate, keys: &Predicate, level: usize, depth: usize) -> Predicate {
    match stated {
        Predicate::False => Predicate::False,
        Predicate::Or(arms) => arms
            .iter()
            .map(|arm| within_paths(arm, keys, level, depth))
            .collect(),
        at_level if depth == level => {
            assert!(
                depth > 0 || !at_level.qualifies(),
                "the outermost level names no enclosing path: {stated:?}"
            );
            at_level.intersect(keys)
        }
        Predicate::Qualified { enclosing, here } => Predicate::qualified(
            within_paths(enclosing, keys, level, depth - 1),
            (**here).clone(),
        ),
        unqualified => Predicate::qualified(
            within_paths(&Predicate::True, keys, level, depth - 1),
            unqualified.clone(),
        ),
    }
}

impl TileGuard {
    /// Adapt a partial-value pull for operator kernels that read complete values.
    pub(crate) fn enclosing_rows(&self) -> Option<Self> {
        match self {
            TileGuard::Function(FunctionGuard::Codomain(_)) => {
                let asked = Projection::of(self).ok()?;
                asked
                    .names_part_of_values()
                    .then(|| asked.rows().collection_guard())
            }
            TileGuard::Record(fields) => {
                let mut wide = None;
                for (name, field) in fields {
                    if let Some(rows) = field.enclosing_rows() {
                        wide.get_or_insert_with(|| fields.clone())
                            .insert(name.clone(), rows);
                    }
                }
                wide.map(TileGuard::Record)
            }
            TileGuard::Or(arms) => {
                let mut wide = None;
                for (i, arm) in arms.iter().enumerate() {
                    if let Some(rows) = arm.enclosing_rows() {
                        wide.get_or_insert_with(|| arms.clone())[i] = rows;
                    }
                }
                wide.map(TileGuard::flatten_or)
            }
            _ => None,
        }
    }

    /// The projection this guard names, for a producer that restates the outermost keys only
    /// ([`Restates::Outermost`]), or a panic naming `producer` and the guard.
    pub fn projection(&self, producer: &str) -> Projection {
        self.projection_restating(&Restates::Outermost, || producer.to_owned())
    }

    /// The projection this guard names, for `producer`, at the levels its
    /// [`restates`](crate::interpreter::tile_operators::TileProducer::restates) declares, or a
    /// panic naming `producer` and the guard.
    pub fn projection_for(
        &self,
        producer: &(impl crate::interpreter::tile_operators::TileProducer + ?Sized),
    ) -> Projection {
        self.projection_restating(&producer.restates(), || producer.name())
    }

    /// The projection this guard names, or a panic naming the producer and the guard where the
    /// guard names no projection or names keys at a level `restates` refuses: a consumer that
    /// sends a shape the producer does not restate has a bug, and answering a smaller region
    /// would hide it.
    fn projection_restating(
        &self,
        restates: &Restates,
        producer: impl Fn() -> String,
    ) -> Projection {
        let projection = Projection::of(self).unwrap_or_else(|why| panic!("{}: {why}", producer()));
        if let Some(level) = projection.level()
            && restates.refuses(level)
        {
            let producer = producer();
            panic!(
                "{producer}: a projection guard names keys at {level}, and {producer} restates \
                 {restates}: {self:?}"
            );
        }
        projection
    }
}

impl Tile {
    /// Keep the outermost collection's keys that `keys` admits, each with the value under it,
    /// and state complete only the region the predicate names.
    ///
    /// The tile is the producer's answer to the universal projection, so every key it holds is
    /// one the producer has answered. A key outside `keys` is dropped with its value, and the
    /// completeness the tile states is cut to the admitted region at every level: a producer
    /// asked for part of its keys says nothing about the rest, and a statement about the
    /// groups beneath the keys is about the groups of the keys kept.
    ///
    /// # Panics
    ///
    /// For a tile with no outermost collection, which has no keys to cut at.
    pub fn restrict_to_keys(&mut self, keys: &Predicate) {
        self.restrict_to_paths(CurryLevel::OUTERMOST, keys);
    }

    /// Keep the keys of `level` whose path `keys` admits, each with the value under it, and the
    /// keys above them that an admitted path runs through; and state complete only the region
    /// the predicate names.
    ///
    /// A statement beneath `level` is cut to the paths kept. Above `level`, each collection
    /// keeps the keys selected whole and passes completion down to the next level for keys
    /// selected in part. A partial read of a row can still select whole groups within it.
    ///
    /// # Panics
    ///
    /// For a tile with no collection at `level`.
    pub fn restrict_to_paths(&mut self, level: CurryLevel, keys: &Predicate) {
        let tile = self.take();
        *self = Self::gather_keys(Cow::Owned(tile), level, keys);
        self.restrict_statements(level, keys);
    }

    fn gather_keys(tile: Cow<'_, Tile>, level: CurryLevel, keys: &Predicate) -> Tile {
        tile.select_path_keys(level, keys)
            .unwrap_or_else(|| tile.into_owned())
    }

    fn restricted_to_paths(&self, level: CurryLevel, keys: &Predicate) -> Tile {
        let mut answer = Self::gather_keys(Cow::Borrowed(self), level, keys);
        answer.restrict_statements(level, keys);
        answer
    }

    fn restrict_statements(&mut self, level: CurryLevel, keys: &Predicate) {
        self.state_derived();
        let whole = if level == CurryLevel::OUTERMOST {
            Vec::new()
        } else {
            whole_above(level, keys)
        };
        cut_statements(self, 0, level.index(), keys, &whole, Predicate::False);
    }

    /// A replacement only when a row or key is removed. Walk each kept parent's own run,
    /// so identical child keys under different parents stay distinct.
    fn select_path_keys(&self, level: CurryLevel, keys: &Predicate) -> Option<Tile> {
        let mut levels: Vec<_> = (0..level.index())
            .map(|depth| through_at(keys, level, CurryLevel::new(depth)))
            .collect();
        levels.push(keys.clone());
        let parents = (0..self.rows())
            .map(|row| (row, Vec::new()))
            .collect::<Vec<_>>();
        self.select_path_runs(&parents, &levels)
    }

    fn select_path_runs(
        &self,
        parents: &[(usize, Vec<Value>)],
        levels: &[Predicate],
    ) -> Option<Tile> {
        let Tile::DataFunction {
            row_starts,
            domain,
            codomain,
            domain_predicate,
            deleted,
            keys_follow_beneath,
        } = self
        else {
            panic!("only a collection has key runs to restrict")
        };
        let mut starts = Vec::with_capacity(parents.len());
        let mut picked = Vec::new();
        let mut children = Vec::new();
        let keys = &levels[0];
        let qualified = keys.qualifies();
        for (row, path) in parents {
            starts.push(picked.len());
            let (start, end) = self.row_run(*row);
            let first = picked.len();
            let local;
            let predicate = if qualified {
                local = keys.within(path, 0);
                &local
            } else {
                keys
            };
            select_run(domain, start..end, predicate, &mut picked);
            if levels.len() > 1 {
                children.extend(picked[first..].iter().map(|&index| {
                    let mut child = path.clone();
                    child.push(domain.index_at(index));
                    (index, child)
                }));
            }
        }
        let same = parents.len() == row_starts.len() && picked.len() == domain.len();
        let below = if levels.len() > 1 {
            codomain.select_path_runs(&children, &levels[1..])
        } else {
            None
        };
        if same && below.is_none() {
            return None;
        }
        let moved = picked
            .iter()
            .enumerate()
            .filter_map(|(to, &from)| deleted.contains(from).then_some(to))
            .collect();
        Some(Tile::DataFunction {
            row_starts: starts,
            domain: Box::new(domain.select_indices(picked.iter().copied(), picked.len())),
            codomain: Box::new(below.unwrap_or_else(|| codomain.select_rows(&picked))),
            domain_predicate: domain_predicate.clone(),
            deleted: moved,
            keys_follow_beneath: *keys_follow_beneath,
        })
    }

    /// Whether this tile holds only what `projection` names, or why it does not.
    ///
    /// A producer answers a pull with a tile inside the projection, so a cell outside it is a
    /// producer that ignored the guard. Rows deleted but not yet compacted are released, so
    /// they are not part of the answer.
    ///
    /// The completeness the tile states is bounded the same way: at each level it lies within what
    /// [`restrict_to`](Self::restrict_to) would leave stated there. A statement that a key outside
    /// the projection is complete, or absent, is one the pull did not ask for, and a consumer that
    /// merges answers would take it as settling a key it has not read.
    pub fn within(&self, projection: &Projection) -> Result<(), String> {
        self.cells_within(projection)?;
        self.statements_within(projection, None)
    }

    /// [`within`](Self::within) for a tile of a producer with `tiling`, whose outermost keys the
    /// tiling bounds: a statement of the outermost level outside the projection lies outside it
    /// only where it names a key of the tiling's domain. A union's domain carries its tags, so a
    /// statement of the arms past them names no key.
    pub fn within_over(&self, projection: &Projection, tiling: &Tiling) -> Result<(), String> {
        if let (Projection::Arms(parts), Tile::Union(arms), Tiling::Union(types)) =
            (projection, self, tiling)
        {
            for (tag, arm) in arms.iter() {
                let part = parts
                    .get(tag)
                    .expect("a projection covers the union's tags");
                if *part == Projection::Nothing && !arm.rows.is_empty() {
                    return Err(format!(
                        "the answer holds rows of the unrequested arm {tag:?}"
                    ));
                }
                arm.tile.within_over(
                    part,
                    types.get(tag).expect("tile arm belongs to its tiling"),
                )?;
            }
            return Ok(());
        }
        if projection.names_part_of_values() || matches!(projection, Projection::Or(_)) {
            return self.within_part(projection, tiling);
        }
        if matches!(projection, Projection::Fields { .. })
            && let Tiling::Record(types) = tiling
        {
            let Tile::Record { fields, .. } = self else {
                return Err("it has no fields to project".into());
            };
            return fields.iter().try_for_each(|(name, field)| {
                field
                    .within_over(&projection.field(name), &types[name])
                    .map_err(|why| format!("its field {name}: {why}"))
            });
        }
        self.cells_within(projection)?;
        self.statements_within(projection, Some(tiling))
    }

    /// A partial-value answer is unchanged by cutting its cells and statements to the request.
    fn within_part(&self, projection: &Projection, tiling: &Tiling) -> Result<(), String> {
        let mut live = self.clone();
        live.compact();
        let cut = projection.apply(&live, tiling);
        if live == cut {
            Ok(())
        } else {
            Err(format!("the answer extends beyond {projection:?}"))
        }
    }

    fn cells_within(&self, projection: &Projection) -> Result<(), String> {
        match projection {
            part @ (Projection::Within { .. } | Projection::Or(_) | Projection::Arms(_)) => {
                // Standalone validation has no declared extents. Spelling a projection guard
                // needs just the layout of collections, record fields, and leaves.
                fn layout(tile: &Tile) -> Tiling {
                    let extent = || Extent::Base(crate::interpreter::BaseType::Int);
                    match tile {
                        Tile::Scalar(_) => Tiling::cells(extent()),
                        Tile::Union(arms) => Tiling::Union(arms.map(|_, arm| layout(&arm.tile))),
                        Tile::Record { fields, .. } => Tiling::Record(
                            fields.iter().map(|(n, f)| (n.clone(), layout(f))).collect(),
                        ),
                        Tile::DataFunction { codomain, .. } => {
                            Tiling::data_function(extent(), layout(codomain))
                        }
                        Tile::Aggregation {
                            kind, accumulator, ..
                        } => Tiling::Aggregation {
                            kind: *kind,
                            accumulator: Box::new(layout(accumulator)),
                        },
                        Tile::Store { seed, .. } => Tiling::Store {
                            domain: extent(),
                            codomain: Box::new(layout(seed)),
                        },
                    }
                }
                self.within_part(part, &layout(self))
            }
            Projection::Everything => Ok(()),
            Projection::Fields { .. } => self.each_field_within(projection, Tile::cells_within),
            Projection::Nothing => {
                let mut live = self.clone();
                live.compact();
                match live.cell_count() {
                    0 => Ok(()),
                    _ => Err("it holds cells, and the projection names none".into()),
                }
            }
            Projection::Keys { level, keys } if *level == CurryLevel::OUTERMOST => {
                let Tile::DataFunction {
                    domain, deleted, ..
                } = self
                else {
                    return Err("it is not a collection, so it has no keys to project".into());
                };
                match (0..domain.len())
                    .filter(|row| !deleted.contains(*row))
                    .map(|row| domain.index_at(row))
                    .find(|key| !keys.contains(key))
                {
                    None => Ok(()),
                    Some(key) => Err(format!("it holds the key {key:?}, which {keys:?} omits")),
                }
            }
            Projection::Keys { level, keys } => {
                if self.levels_held() <= level.index() {
                    return Err(format!(
                        "it has no collection at {level}, so it has no keys to project there"
                    ));
                }
                let mut live = self.clone();
                live.compact();
                // A collection field has one group per enclosing record. Its projection
                // names paths relative to each of those groups.
                let mut paths = vec![Vec::new(); live.rows()];
                for depth in 0..=level.index() {
                    let at = CurryLevel::new(depth);
                    paths = live.values_at(at).key_paths(&paths);
                    let admits = match at == *level {
                        true => keys.clone(),
                        false => through_at(keys, *level, at),
                    };
                    if let Some(path) = paths.iter().find(|path| !admits.contains_path(path)) {
                        return Err(format!(
                            "it holds the path {path:?}, which {admits:?} omits"
                        ));
                    }
                }
                Ok(())
            }
        }
    }

    /// [`within`](Self::within) for the completeness the tile states, closing the outermost
    /// level's over `tiling` where one is given ([`within_over`](Self::within_over)).
    fn statements_within(
        &self,
        projection: &Projection,
        tiling: Option<&Tiling>,
    ) -> Result<(), String> {
        if let Projection::Fields { .. } = projection {
            return self.each_field_within(projection, |field, projection| {
                field.statements_within(projection, None)
            });
        }
        let stated = self.stated_completeness();
        let allowed = match projection {
            // cells_within checked the complete cut, including every statement, for partial values.
            Projection::Within { .. } | Projection::Or(_) | Projection::Arms(_) => return Ok(()),
            Projection::Everything => return Ok(()),
            Projection::Fields { .. } => unreachable!("a projection of fields returned above"),
            Projection::Nothing => vec![Predicate::False; stated.len()],
            Projection::Keys { level, keys } => {
                self.restricted_to_paths(*level, keys).stated_completeness()
            }
        };
        debug_assert_eq!(
            stated.len(),
            allowed.len(),
            "a restriction keeps every collection level of the tile"
        );
        let outside = stated
            .iter()
            .zip(&allowed)
            .enumerate()
            .filter(|(_, (stated, allowed))| !allowed.subsumes(stated))
            .map(|(at, (stated, allowed))| (at, stated.minus(allowed)))
            .find(|(at, outside)| match (at, tiling) {
                (0, Some(tiling)) => names_a_key_of(outside, tiling),
                _ => true,
            });
        match outside {
            None => Ok(()),
            Some((_, outside)) => Err(format!(
                "it states {outside:?} complete, which the projection omits"
            )),
        }
    }

    /// `check` of each field of this record of values against the part of it `projection` names.
    fn each_field_within(
        &self,
        projection: &Projection,
        check: impl Fn(&Tile, &Projection) -> Result<(), String>,
    ) -> Result<(), String> {
        let Tile::Record { fields, .. } = self else {
            return Err("it is not a record, so it has no fields to project".into());
        };
        fields.iter().try_for_each(|(name, field)| {
            check(field, &projection.field(name)).map_err(|why| format!("its field {name}: {why}"))
        })
    }

    /// The completeness each collection level of this tile states, outermost first and a record's
    /// fields in name order.
    fn stated_completeness(&self) -> Vec<Predicate> {
        fn walk(tile: &Tile, out: &mut Vec<Predicate>) {
            match tile {
                Tile::DataFunction {
                    domain_predicate,
                    codomain,
                    ..
                } => {
                    out.push(domain_predicate.clone());
                    walk(codomain, out);
                }
                Tile::Record { fields, .. } => {
                    let mut names: Vec<_> = fields.keys().collect();
                    names.sort();
                    for name in names {
                        walk(&fields[name], out);
                    }
                }
                _ => {}
            }
        }
        let mut out = Vec::new();
        walk(self, &mut out);
        out
    }

    /// How many collection levels this tile holds from its root down.
    fn levels_held(&self) -> usize {
        match self {
            Tile::DataFunction { codomain, .. } => 1 + codomain.levels_held(),
            _ => 0,
        }
    }

    /// A partial record can select different leaves in different rows. Walk one guard over the
    /// columns, keeping the parent paths and pushing ancestor completeness only into selected
    /// leaves.
    fn cut_guard(
        &mut self,
        guard: Option<&TileGuard>,
        tiling: &Tiling,
        rows: &[Vec<Value>],
        whole: &Predicate,
        closed: &Predicate,
    ) -> Vec<bool> {
        use super::guard::Parts;
        let parts = Parts::of(guard);
        match (self, tiling) {
            (
                tile @ Tile::DataFunction { .. },
                Tiling::DataFunction {
                    codomain: values, ..
                },
            ) => {
                let paths = tile.key_paths(rows);
                let Tile::DataFunction {
                    codomain,
                    domain_predicate,
                    ..
                } = tile
                else {
                    unreachable!()
                };
                let complete = domain_predicate.union(&closed.descend(1));
                let selected = parts.domain.union(&whole.descend(1));
                *domain_predicate = complete.intersect(&selected);
                let child = codomain.cut_guard(
                    parts.codomain.as_ref(),
                    values,
                    &paths,
                    &selected,
                    &complete.minus(&selected),
                );
                let keep: Vec<_> = paths
                    .iter()
                    .zip(child)
                    .map(|(path, child)| selected.contains_path(path) || child)
                    .collect();
                if keep.contains(&false) {
                    tile.retain_keys(&keep);
                }
                // An existing parent still holds the selected collection if its group is empty.
                let addressed = guard.map_or(Predicate::False, TileGuard::touched_keys);
                let parents =
                    through_at(&addressed, CurryLevel::new(1), CurryLevel::OUTERMOST).union(whole);
                rows.iter()
                    .map(|path| parents.contains_path(path))
                    .collect()
            }
            (Tile::Record { fields, absent }, Tiling::Record(types)) => {
                let mut held = vec![false; rows.len()];
                for (name, field) in fields {
                    let part = parts.record.as_ref().and_then(|fields| fields.get(name));
                    if field.is_row_field() {
                        let missing = absent.entry(name.clone()).or_default();
                        let mask: Vec<bool> = if matches!(field, Tile::Union(_)) {
                            // The tagged column is packed. Cut each payload using its original
                            // row path, then put the selection back at the record's positions.
                            let paths: Vec<_> = rows
                                .iter()
                                .enumerate()
                                .filter(|(row, _)| !missing.contains(*row))
                                .map(|(_, path)| path.clone())
                                .collect();
                            let whole = part.map_or_else(
                                || whole.clone(),
                                |g| whole.union(&super::guard::whole_rows(g)),
                            );
                            let selected =
                                field.cut_guard(part, &types[name], &paths, &whole, closed);
                            let mut selected = selected.into_iter();
                            (0..rows.len())
                                .map(|row| !missing.contains(row) && selected.next().unwrap())
                                .collect()
                        } else {
                            let selected = whole.union(
                                part.and_then(TileGuard::field_rows)
                                    .unwrap_or(&Predicate::False),
                            );
                            rows.iter().map(|p| selected.contains_path(p)).collect()
                        };
                        if let Tile::Store { closures, .. } = field
                            && !closed.is_false()
                        {
                            let settled: Vec<_> = rows
                                .iter()
                                .enumerate()
                                .filter(|(row, _)| !missing.contains(*row))
                                .map(|(_, path)| closed.contains_path(path))
                                .collect();
                            closures.close_rows(&settled);
                        }
                        let present = field.retain_field_rows(missing, &mask);
                        for (held, present) in held.iter_mut().zip(present) {
                            *held |= present;
                        }
                        if missing.is_empty() {
                            absent.remove(name);
                        }
                    } else {
                        let present = field.cut_guard(part, &types[name], rows, whole, closed);
                        for (held, present) in held.iter_mut().zip(present) {
                            *held |= present;
                        }
                    }
                }
                held
            }
            (Tile::Union(arms), Tiling::Union(types)) => {
                let mut held = vec![false; rows.len()];
                for (tag, arm) in arms.iter_mut() {
                    let paths = arm
                        .rows
                        .iter()
                        .map(|&r| rows[r].clone())
                        .collect::<Vec<_>>();
                    let part = parts.union.as_ref().and_then(|arms| arms.get(tag));
                    let payload = types.get(tag).expect("tile arm belongs to its tiling");
                    for (&r, keep) in arm
                        .rows
                        .iter()
                        .zip(arm.tile.cut_guard(part, payload, &paths, whole, closed))
                    {
                        held[r] = keep || whole.contains_path(&rows[r]);
                    }
                }
                held
            }
            (Tile::Scalar(_), Tiling::Scalar(_)) => {
                let selected = whole.union(TileGuard::leaf_rows(&parts.scalar));
                rows.iter().map(|p| selected.contains_path(p)).collect()
            }
            (_, Tiling::Aggregation { .. } | Tiling::Store { .. }) => {
                rows.iter().map(|p| whole.contains_path(p)).collect()
            }
            _ => unreachable!("a projected tile conforms to its producer's tiling"),
        }
    }

    /// Keep original key paths and completion statements for the guard-based value cut.
    /// A union of requests can touch fewer outer rows even if it has no single key range.
    fn rows_for_partial_projection(&self, projection: &Projection, tiling: &Tiling) -> Tile {
        let selection = match projection {
            Projection::Within { level, keys, .. } => self.select_path_keys(*level, keys),
            Projection::Or(_) if self.is_data_function() => {
                let touched = projection.guard(tiling).touched_keys();
                if touched.is_true() {
                    None
                } else {
                    self.select_path_keys(CurryLevel::OUTERMOST, &touched)
                }
            }
            _ => None,
        };
        selection.unwrap_or_else(|| self.clone())
    }

    /// A snapshot whose released data must be removed before its projection is answered.
    /// Key selection preserves the paths that release names, including logically deleted
    /// keys. For a partial value, release on the original shape before cutting its fields.
    pub(crate) fn restricted_after_release(
        &self,
        projection: &Projection,
        tiling: &Tiling,
        released: TileGuard,
    ) -> Tile {
        if released.is_empty() || *projection == Projection::Nothing {
            return projection.apply(self, tiling);
        }
        if matches!(projection, Projection::Keys { .. } | Projection::Everything) {
            let mut answer = projection.apply(self, tiling);
            answer.remove_guarded(released);
            return answer;
        }
        let mut answer = self.rows_for_partial_projection(projection, tiling);
        answer.remove_guarded(released);
        answer.restrict_to(projection, tiling);
        answer
    }

    /// Cut this tile to the requested values and the completeness it can restate there.
    pub fn restrict_to(&mut self, projection: &Projection, tiling: &Tiling) {
        *self = projection.apply(self.take(), tiling);
    }
}

impl<'a> From<&'a Tile> for Cow<'a, Tile> {
    fn from(tile: &'a Tile) -> Self {
        Cow::Borrowed(tile)
    }
}

impl From<Tile> for Cow<'_, Tile> {
    fn from(tile: Tile) -> Self {
        Cow::Owned(tile)
    }
}

impl Projection {
    /// An owned tile contributes its existing buffers; a borrowed tile contributes the
    /// requested cells. Both obey the same projection and completion rules.
    pub fn apply<'a>(&self, tile: impl Into<Cow<'a, Tile>>, tiling: &Tiling) -> Tile {
        let mut answer = self.gather(tile.into(), tiling);
        self.finish(&mut answer, tiling);
        answer
    }

    /// Take an owned copy of the requested data before doing guard and statement work.
    /// A Memo can release its cache read lock between these two phases.
    pub(crate) fn gather(&self, tile: Cow<'_, Tile>, tiling: &Tiling) -> Tile {
        match self {
            Self::Everything => tile.into_owned(),
            Self::Nothing => tiling.empty_tile(),
            Self::Keys { level, keys } => Tile::gather_keys(tile, *level, keys),
            Self::Within { .. } | Self::Or(_) => match tile {
                Cow::Borrowed(source) => source.rows_for_partial_projection(self, tiling),
                Cow::Owned(source) => source,
            },
            Self::Fields { .. } => {
                let Tiling::Record(types) = tiling else {
                    panic!("field projection requires a record")
                };
                let gather = |name: &SmolStr, field| self.field(name).gather(field, &types[name]);
                match tile {
                    Cow::Owned(Tile::Record { mut fields, absent }) => {
                        for (name, field) in &mut fields {
                            *field = gather(name, Cow::Owned(field.take()));
                        }
                        Tile::Record { fields, absent }
                    }
                    Cow::Borrowed(Tile::Record { fields, absent }) => Tile::Record {
                        fields: fields
                            .iter()
                            .map(|(name, field)| (name.clone(), gather(name, Cow::Borrowed(field))))
                            .collect(),
                        absent: absent.clone(),
                    },
                    _ => panic!("field projection requires a record"),
                }
            }
            Self::Arms(parts) => {
                let (Tile::Union(arms), Tiling::Union(types)) = (&*tile, tiling) else {
                    panic!("arm projection requires a tagged tile")
                };
                let keep = kept_arm_rows(arms, parts);
                let renumber = keep
                    .contains(&false)
                    .then(|| super::tile::kept_row_numbers(&keep));
                let gather = |tag: &FieldKey, rows: Cow<'_, [usize]>, payload: Cow<'_, Tile>| {
                    let part = parts.get(tag).expect("a projection covers its union");
                    let ty = types.get(tag).expect("tile arm belongs to its tiling");
                    if *part == Self::Nothing {
                        return crate::interpreter::UnionArm {
                            rows: Vec::new(),
                            tile: ty.empty_at_no_rows(),
                        };
                    }
                    let rows = match &renumber {
                        Some(numbers) => rows
                            .iter()
                            .map(|&row| numbers[row].expect("selected arm"))
                            .collect(),
                        None => rows.into_owned(),
                    };
                    crate::interpreter::UnionArm {
                        rows,
                        tile: part.gather(payload, ty),
                    }
                };
                match tile {
                    Cow::Owned(Tile::Union(mut arms)) => {
                        for (tag, arm) in arms.iter_mut() {
                            *arm = gather(
                                tag,
                                Cow::Owned(std::mem::take(&mut arm.rows)),
                                Cow::Owned(arm.tile.take()),
                            );
                        }
                        Tile::Union(arms)
                    }
                    Cow::Borrowed(Tile::Union(arms)) => Tile::Union(arms.map(|tag, arm| {
                        gather(tag, Cow::Borrowed(&arm.rows), Cow::Borrowed(&arm.tile))
                    })),
                    _ => unreachable!(),
                }
            }
        }
    }

    /// Finish on the owned answer. Nested cuts, including those inside records and
    /// union arms, run after the Memo read lock is dropped.
    pub(crate) fn finish(&self, answer: &mut Tile, tiling: &Tiling) {
        match self {
            Self::Everything | Self::Nothing => {}
            Self::Keys { level, keys } => answer.restrict_statements(*level, keys),
            Self::Within { .. } | Self::Or(_) => {
                answer.state_derived();
                answer.cut_guard(
                    Some(&self.guard(tiling)),
                    tiling,
                    &[Vec::new()],
                    &Predicate::False,
                    &Predicate::False,
                );
            }
            Self::Fields { .. } => {
                let (Tile::Record { fields, .. }, Tiling::Record(types)) = (answer, tiling) else {
                    unreachable!()
                };
                for (name, field) in fields {
                    self.field(name).finish(field, &types[name]);
                }
            }
            Self::Arms(parts) => {
                let (Tile::Union(arms), Tiling::Union(types)) = (answer, tiling) else {
                    unreachable!()
                };
                for (tag, arm) in arms.iter_mut() {
                    parts
                        .get(tag)
                        .unwrap()
                        .finish(&mut arm.tile, types.get(tag).unwrap());
                }
            }
        }
    }
}

/// Whether `keys`, a region of the outermost keys of a producer with `tiling`, names a key its
/// domain has: under a union domain, a key of one of the tags it carries.
fn names_a_key_of(keys: &Predicate, tiling: &Tiling) -> bool {
    match (keys, tiling.domain_extent()) {
        (Predicate::Union { .. }, Some(Extent::Union(arms))) => arms
            .keys()
            .any(|tag| keys.under_tag(tag).is_none_or(|under| !under.is_false())),
        _ => !keys.is_false(),
    }
}

/// The rows of the arms included by a union projection, in the union's row order.
fn kept_arm_rows(
    arms: &TagMap<crate::interpreter::UnionArm>,
    parts: &TagMap<Projection>,
) -> Vec<bool> {
    let mut keep = vec![false; arms.values().map(|arm| arm.rows.len()).sum()];
    for (tag, arm) in arms.iter() {
        if *parts
            .get(tag)
            .expect("a projection covers its union's tags")
            != Projection::Nothing
        {
            for &row in &arm.rows {
                keep[row] = true;
            }
        }
    }
    keep
}

/// Keys within a group are unique but may arrive in any order.
fn select_run(
    domain: &Tile,
    run: std::ops::Range<usize>,
    keys: &Predicate,
    picked: &mut Vec<usize>,
) {
    if keys.is_false() {
        return;
    }
    if keys.is_true() {
        picked.extend(run);
    } else if let (Tile::Scalar(crate::interpreter::ColumnValue::UInts(column)), Some(range)) =
        (domain, keys.as_uint_range())
    {
        let group = &column[run.clone()];
        if let Some(span) = dense_interval(group, &range) {
            picked.extend(run.start + span.start..run.start + span.end);
        } else {
            picked.extend(run.filter(|&index| range.contains(&column[index])));
        }
    } else {
        picked.extend(run.filter(|&index| keys.contains(&domain.index_at(index))));
    }
}

/// Try the offset the interval would occupy in a dense run. Verifying every candidate
/// makes this exact even for reordered or sparse runs: the keys are unique within this
/// group, and this many distinct keys in the interval exhaust it.
fn dense_interval(
    group: &[u64],
    range: &std::ops::RangeInclusive<u64>,
) -> Option<std::ops::Range<usize>> {
    let len = usize::try_from(range.end().checked_sub(*range.start())?.checked_add(1)?).ok()?;
    let start = usize::try_from(range.start().checked_sub(*group.first()?)?).ok()?;
    let end = start.checked_add(len)?;
    group
        .get(start..end)?
        .iter()
        .all(|key| range.contains(key))
        .then_some(start..end)
}

/// Cut what `tile` and the levels beneath it state to the paths of `level` that `keys` admits
/// ([`Tile::restrict_to_paths`]). `tile` is `depth` levels in. `whole` holds, per level above
/// `level`, the keys every path beneath which `keys` admits ([`whole_above`]). `beneath` carries
/// completion inherited from partially selected ancestors down to `depth`.
fn cut_statements(
    tile: &mut Tile,
    depth: usize,
    level: usize,
    keys: &Predicate,
    whole: &[Predicate],
    beneath: Predicate,
) {
    match tile {
        Tile::DataFunction {
            codomain,
            domain_predicate,
            ..
        } => {
            let (stated, below) = match depth.cmp(&level) {
                std::cmp::Ordering::Less => {
                    let complete = domain_predicate.union(&beneath);
                    (
                        complete.intersect(&whole[depth]),
                        complete.minus(&whole[depth]).descend(1),
                    )
                }
                std::cmp::Ordering::Equal => (
                    within_paths(domain_predicate, keys, level, depth)
                        .union(&beneath.intersect(keys)),
                    Predicate::False,
                ),
                std::cmp::Ordering::Greater => (
                    within_paths(domain_predicate, keys, level, depth),
                    Predicate::False,
                ),
            };
            *domain_predicate = stated;
            cut_statements(codomain, depth + 1, level, keys, whole, below);
        }
        // A record of tiles stands over the same rows, so a collection in one of its fields is a
        // level at the same depth as the record.
        Tile::Record { fields, .. } => {
            for field in fields.values_mut() {
                cut_statements(field, depth, level, keys, whole, beneath.clone());
            }
        }
        Tile::Union(arms) => {
            for (_, arm) in arms.iter_mut() {
                cut_statements(&mut arm.tile, depth, level, keys, whole, beneath.clone());
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::tile_operators::TileProducer;
    use crate::interpreter::tile_operators::test_helpers::{
        ProjectionSpy, int_entries, ints_by_position, keys_between,
    };
    use crate::interpreter::{BaseType, ColumnValue, Extent, Value};
    use bit_set::BitSet;
    use intervalsets::{Interval, IntervalSet};

    fn positions(first: u64, last: u64) -> Predicate {
        Predicate::intervals(IntervalSet::from(Interval::closed(
            Value::UInt(first),
            Value::UInt(last),
        )))
    }

    fn ints_tiling(rows: u64) -> Tiling {
        Tiling::data_function(
            Extent::uint_range(rows),
            Tiling::cells(Extent::Base(BaseType::Int)),
        )
    }

    #[test]
    fn inherited_store_fields_announce_whole_rows_but_not_partial_versions() {
        let store = Tiling::Store {
            domain: Extent::uint_range(16),
            codomain: Box::new(Tiling::Record(Default::default())),
        };
        let records = Tiling::data_function(
            Extent::uint_range(16),
            Tiling::Record(
                [
                    ("state".into(), store),
                    ("name".into(), Tiling::cells(Extent::Base(BaseType::Int))),
                ]
                .into(),
            ),
        );
        let field = Projection::within(
            CurryLevel::OUTERMOST,
            key(7),
            Projection::of_field("state", Projection::Everything),
        );
        let whole = field.guard(&records);
        let partial = TileGuard::Function(FunctionGuard::Codomain(Box::new(TileGuard::Record(
            [
                ("name".into(), TileGuard::Scalar(Predicate::False)),
                (
                    "state".into(),
                    TileGuard::Function(FunctionGuard::Domain(Predicate::qualified(
                        key(7),
                        key(1),
                    ))),
                ),
            ]
            .into(),
        ))));
        assert!(partial.check_from(&records));
        assert_eq!(
            Projection::keys_named_whole(&partial, &records),
            Projection::Nothing
        );
        let announced = Projection::keys_named_whole(&whole, &records);
        assert_eq!(announced.guard(&records), whole);
    }

    #[test]
    fn a_guard_names_everything_nothing_or_the_outermost_keys() {
        let tiling = ints_tiling(4);
        assert_eq!(
            Projection::of(&tiling.universal_guard()),
            Ok(Projection::Everything)
        );
        assert_eq!(
            Projection::of(&tiling.empty_guard()),
            Ok(Projection::Nothing)
        );
        assert_eq!(
            Projection::of(&keys_between(1, 2)),
            Ok(Projection::admitting(positions(1, 2)))
        );
        // `Domain(True)` is the universal guard however it is spelled.
        assert_eq!(
            Projection::of(&TileGuard::Function(FunctionGuard::Domain(Predicate::True))),
            Ok(Projection::Everything)
        );
    }

    /// A domain guard inside a codomain guard names keys of the level it steps to, under the
    /// paths its predicate qualifies them by, and names no more enclosing levels than it steps
    /// into.
    #[test]
    fn a_guard_inside_a_codomain_names_keys_of_its_level() {
        let one = Predicate::point(Value::UInt(0));
        let qualified = Predicate::qualified(one.clone(), one.clone());
        let named_path = TileGuard::Function(FunctionGuard::Domain(qualified.clone()));
        let error = Projection::of(&named_path).expect_err("the outermost keys have no path");
        assert!(error.contains("enclosing paths"), "{error}");
        assert_eq!(
            Projection::of(&codomain(domain(one.clone()))),
            Ok(Projection::Keys {
                level: CurryLevel::new(1),
                keys: one.clone()
            }),
            "the key 0 beneath every outermost key"
        );
        assert_eq!(
            Projection::of(&codomain(domain(qualified.clone()))),
            Ok(Projection::Keys {
                level: CurryLevel::new(1),
                keys: qualified.clone()
            })
        );
        let two_up = Predicate::qualified(qualified, one);
        assert!(Projection::of(&codomain(domain(two_up))).is_err());
        let scalar = codomain(TileGuard::Scalar(under(key(0), Predicate::True)));
        assert_eq!(
            Projection::of(&scalar),
            Ok(Projection::admitting(key(0))),
            "a scalar beneath a key is that key's whole value"
        );
    }

    /// `Above` admits the outermost keys and the levels above its own, and refuses its own level
    /// and every level beneath it.
    #[test]
    fn a_declaration_above_a_level_refuses_that_level_and_beneath() {
        let [outermost, one, two] = [0, 1, 2].map(CurryLevel::new);
        assert!(!Restates::Outermost.refuses(outermost));
        assert!(Restates::Outermost.refuses(one));
        assert!(!Restates::Above(outermost).refuses(outermost));
        assert!(Restates::Above(outermost).refuses(one));
        assert!(!Restates::Above(two).refuses(outermost));
        assert!(!Restates::Above(two).refuses(one));
        assert!(Restates::Above(two).refuses(two));
        assert!(Restates::Above(one).refuses(two));
        assert!(!Restates::Every.refuses(two));
    }

    /// A producer that reads a projection with `TileGuard::projection` restates the outermost
    /// keys only, and reports keys beneath them.
    #[test]
    #[should_panic(expected = "Producer: a projection guard names keys at level 1")]
    fn a_producer_reports_keys_beneath_the_outermost_collection() {
        codomain(domain(positions(0, 0))).projection("Producer");
    }

    fn domain(keys: Predicate) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(keys))
    }

    fn codomain(inner: TileGuard) -> TileGuard {
        TileGuard::Function(FunctionGuard::Codomain(Box::new(inner)))
    }

    /// The paths `(𝑘, 𝑗)` of the outer keys `outer`, `𝑗` in `inner`.
    fn under(outer: Predicate, inner: Predicate) -> Predicate {
        Predicate::qualified(outer, inner)
    }

    fn key(k: u64) -> Predicate {
        Predicate::point(Value::UInt(k))
    }

    fn level_one(keys: Predicate) -> Projection {
        Projection::Keys {
            level: CurryLevel::new(1),
            keys,
        }
    }

    /// Whether `projection` names the path `path`.
    fn names(projection: &Projection, path: &[u64]) -> bool {
        let path: Vec<Value> = path.iter().map(|k| Value::UInt(*k)).collect();
        match projection {
            part @ (Projection::Within { .. } | Projection::Or(_)) => {
                Projection::refuse_part_of_values("names", part)
            }
            Projection::Everything => true,
            Projection::Nothing => false,
            Projection::Keys { level, keys } => {
                let deeper = path.len() - 1 - level.index();
                keys.descend(deeper).contains_path(&path)
            }
            Projection::Fields { .. } | Projection::Arms(_) => {
                unreachable!("a path of keys is no record's field")
            }
        }
    }

    fn field_of_keys(name: &str, k: u64) -> Projection {
        Projection::of_field(name, Projection::admitting(key(k)))
    }

    #[test]
    fn a_tagged_collection_delta_lands_only_its_completed_keys() {
        let groups = FieldKey::Name("groups".into());
        let other = FieldKey::Index(0);
        let ints = Tiling::data_function(
            Extent::Base(BaseType::UInt),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let ty = Tiling::Union(TagMap::from_arms(vec![
            (groups.clone(), ints.clone()),
            (other.clone(), ints.clone()),
        ]));
        let region = |tag: &FieldKey, k| {
            TileGuard::Union(match &ty {
                Tiling::Union(arms) => arms.map(|name, t| {
                    if name == tag {
                        Projection::admitting(key(k)).guard(t)
                    } else {
                        t.empty_guard()
                    }
                }),
                _ => unreachable!(),
            })
        };
        let first = region(&groups, 0);
        let next = region(&groups, 1);
        let other_tag = region(&other, 0);
        let projection = |g: &TileGuard| Projection::of(g).unwrap();
        let delivered = projection(&first);
        assert_eq!(
            crate::interpreter::dispatcher::pushed_guard(&delivered, &ty),
            Some(first.clone())
        );
        assert_eq!(
            delivered.intersect(&projection(&other_tag)),
            Projection::Nothing
        );
        assert_eq!(
            delivered.union(&projection(&next)).minus(&delivered),
            projection(&next)
        );
        let mut tile = Tile::Union(TagMap::from_arms(vec![
            (
                groups.clone(),
                crate::interpreter::UnionArm {
                    rows: vec![0],
                    tile: ints_by_position(&[11, 22], true),
                },
            ),
            (
                other,
                crate::interpreter::UnionArm {
                    rows: vec![],
                    tile: ints.empty_at_no_rows(),
                },
            ),
        ]));
        let mut excluded = tile.clone();
        excluded.restrict_to(&projection(&other_tag), &ty);
        assert_eq!(excluded.rows(), 0);

        let record = Tiling::Record([("variant".into(), ty.clone())].into());
        let rows = Tiling::data_function(Extent::uint_range(16), record);
        let mut customers = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![7])),
            Box::new(Tile::record([("variant".into(), tile.clone())].into())),
            Predicate::False,
            BitSet::new(),
        );
        let selection = Projection::within(
            CurryLevel::OUTERMOST,
            key(7),
            Projection::of_field("variant", projection(&next)),
        );
        assert_eq!(Projection::of(&selection.guard(&rows)).unwrap(), selection);
        customers.restrict_to(&selection, &rows);
        let Tile::DataFunction { codomain, .. } = customers else {
            unreachable!()
        };
        let Tile::Record { fields, .. } = *codomain else {
            unreachable!()
        };
        let Tile::Union(selected) = &fields["variant"] else {
            unreachable!()
        };
        assert_eq!(int_entries(&selected.get(&groups).unwrap().tile), [(1, 22)]);

        tile.restrict_to(&projection(&next), &ty);
        let Tile::Union(arms) = tile else {
            unreachable!()
        };
        assert_eq!(int_entries(&arms.get(&groups).unwrap().tile), [(1, 22)]);
    }

    /// The union, intersection and difference of projections of a record of values go field by
    /// field, every field a projection does not list standing as its `rest`.
    #[test]
    fn projections_of_fields_combine_field_by_field() {
        let a = field_of_keys("a", 1);
        let b = field_of_keys("b", 2);
        let both = a.union(&b);
        assert_eq!(both.field("a"), Projection::admitting(key(1)));
        assert_eq!(both.field("b"), Projection::admitting(key(2)));
        assert_eq!(both.field("c"), Projection::Nothing);
        assert_eq!(both.intersect(&a), a);
        assert_eq!(both.minus(&a), b);
        assert_eq!(a.intersect(&b), Projection::Nothing);
        let rest = Projection::Everything.minus(&a);
        assert_eq!(
            rest.field("a"),
            Projection::Everything.minus(&Projection::admitting(key(1)))
        );
        assert_eq!(rest.field("b"), Projection::Everything);
        assert_eq!(rest.union(&a), Projection::Everything);
    }

    /// The algebra knows no field list, so a projection naming every field whole, or none of any,
    /// is normalized against the record's fields.
    #[test]
    fn a_projection_naming_every_field_is_normalized_against_the_fields() {
        let names = [SmolStr::new("a"), SmolStr::new("b")];
        let every = Projection::of_field("a", Projection::Everything)
            .union(&Projection::of_field("b", Projection::Everything));
        assert_ne!(every, Projection::Everything);
        assert_eq!(every.clone().over_fields(&names), Projection::Everything);
        let none = Projection::Everything.minus(&every);
        assert_eq!(none.over_fields(&names), Projection::Nothing);
        let one = field_of_keys("a", 1);
        assert_eq!(one.clone().over_fields(&names), one);
    }

    /// A projection of fields spells a record guard naming each field of the tiling, and that
    /// guard names it back.
    #[test]
    fn a_projection_of_fields_round_trips_through_its_record_guard() {
        let ints = Tiling::data_function(
            Extent::uint_range(8),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let tiling = Tiling::Record(
            [(SmolStr::new("a"), ints.clone()), (SmolStr::new("b"), ints)]
                .into_iter()
                .collect(),
        );
        let projection = field_of_keys("a", 1);
        let guard = projection.guard(&tiling);
        let TileGuard::Record(fields) = &guard else {
            panic!("a record's guard names its fields: {guard:?}")
        };
        assert!(fields["b"].is_empty(), "{guard:?}");
        assert_eq!(Projection::of(&guard), Ok(projection));
    }

    #[test]
    fn inherited_variant_keys_keep_their_tag_and_enclosing_row() {
        let collection = |values| Tiling::data_function(Extent::uint_range(16), values);
        let scalar = Tiling::cells(Extent::Base(BaseType::Int));
        let tagged = Tiling::Union(TagMap::from_positional(vec![
            collection(scalar.clone()),
            scalar,
        ]));
        let arm = Projection::of_arms(TagMap::from_positional(vec![
            Projection::admitting(key(3)),
            Projection::Nothing,
        ]));
        for (tiling, want) in [
            (tagged.clone(), arm.clone()),
            (
                collection(tagged),
                Projection::within(CurryLevel::OUTERMOST, key(7), arm),
            ),
        ] {
            let guard = want.guard(&tiling);
            assert!(guard.check_from(&tiling));
            assert_eq!(Projection::keys_named_whole(&guard, &tiling), want);
        }
    }

    #[test]
    fn nested_history_keys_round_trip_through_the_customer_record_guard() {
        let collection = |values| Tiling::data_function(Extent::uint_range(16), values);
        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let customers = collection(Tiling::Record(
            [
                ("id".into(), int.clone()),
                ("history".into(), collection(collection(int))),
            ]
            .into(),
        ));
        let history = |customer, day, item| {
            Projection::within(
                CurryLevel::OUTERMOST,
                key(customer),
                Projection::of_field(
                    "history",
                    Projection::of_path(&[Value::UInt(day), Value::UInt(item)]),
                ),
            )
        };
        let first = history(7, 3, 2);
        for selection in [first.clone(), first.union(&history(8, 3, 4))] {
            let guard = selection.guard(&customers);
            assert!(guard.check_from(&customers));
            let decoded = Projection::of(&guard).unwrap();
            assert_eq!(decoded, selection);
            assert_eq!(decoded.guard(&customers), guard);
            // Releasing an ordinary cell alongside the history items does not complete
            // that field or its customer row across a reload.
            let id = Projection::within(
                CurryLevel::OUTERMOST,
                key(4),
                Projection::of_field("id", Projection::Everything),
            );
            let mixed = guard.union(&id.guard(&customers));
            assert_eq!(Projection::keys_named_whole(&mixed, &customers), selection);
            assert_eq!(
                Projection::keys_named_whole(&id.guard(&customers), &customers),
                Projection::Nothing
            );
        }
    }

    #[test]
    fn omitting_a_nested_record_keeps_the_release_at_the_selected_scalar() {
        let scalar = Tiling::cells(Extent::Base(BaseType::Int));
        let tiling = Tiling::data_function(
            Extent::uint_range(16),
            Tiling::Record(
                [
                    ("id".into(), scalar.clone()),
                    (
                        "profile".into(),
                        Tiling::Record([("rank".into(), scalar)].into()),
                    ),
                ]
                .into(),
            ),
        );
        let column = |n| Tile::Scalar(ColumnValue::ints(vec![n]));
        let row = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![7])),
            Box::new(Tile::record(
                [
                    ("id".into(), column(7)),
                    (
                        "profile".into(),
                        Tile::record([("rank".into(), column(1))].into()),
                    ),
                ]
                .into(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let projection = Projection::within(
            CurryLevel::OUTERMOST,
            key(7),
            Projection::of_field("id", Projection::Everything),
        );
        let mut id = row.clone();
        id.restrict_to(&projection, &tiling);
        assert_eq!(id.to_guard(), projection.guard(&tiling));
        let mut rest = row.clone();
        rest.remove_guarded(id.to_guard());
        id.merge(rest);
        assert_eq!(id, row);
    }

    #[test]
    fn projecting_an_owned_record_moves_the_kept_column_and_a_borrowed_record_stays_readable() {
        let values = vec![3, 5, 8];
        let allocation = values.as_ptr();
        let tile = Tile::record(
            [
                ("keep".into(), Tile::from_uints(values)),
                ("skip".into(), Tile::from_uints(vec![1, 2, 4])),
            ]
            .into(),
        );
        let uint = Tiling::cells(Extent::Base(BaseType::UInt));
        let ty = Tiling::Record([("keep".into(), uint.clone()), ("skip".into(), uint)].into());
        let projection = Projection::of_field("keep", Projection::Everything);
        let borrowed = projection.apply(&tile, &ty);
        let Tile::Record { fields, .. } = &tile else {
            unreachable!()
        };
        assert_eq!(fields["skip"], Tile::from_uints(vec![1, 2, 4]));
        let owned = projection.apply(tile, &ty);
        assert_eq!(owned, borrowed);
        let Tile::Record { fields, .. } = owned else {
            unreachable!()
        };
        let Tile::Scalar(ColumnValue::UInts(values)) = &fields["keep"] else {
            unreachable!()
        };
        assert_eq!(values.as_ptr(), allocation);
        assert_eq!(values, &[3, 5, 8]);
        assert!(fields["skip"].is_empty());
    }

    #[test]
    fn borrowed_record_selection_renumbers_only_the_requested_union_arms() {
        use crate::interpreter::UnionArm;
        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let arm = |rows, values| UnionArm {
            rows,
            tile: Tile::Scalar(ColumnValue::ints(values)),
        };
        let tags = Tile::Union(TagMap::from_positional(vec![
            arm(vec![1, 3], vec![11, 33]),
            arm(vec![0, 4], vec![0, 44]),
            arm(vec![2], vec![22]),
        ]));
        let input = Tile::record(
            [
                ("tag".into(), tags),
                ("extra".into(), Tile::from_uints(vec![1, 2, 3, 4, 5])),
            ]
            .into(),
        );
        let ty = Tiling::Record(
            [
                (
                    "tag".into(),
                    Tiling::Union(TagMap::from_positional(vec![int.clone(); 3])),
                ),
                ("extra".into(), Tiling::cells(Extent::Base(BaseType::UInt))),
            ]
            .into(),
        );
        let projection = Projection::of_field(
            "tag",
            Projection::of_arms(TagMap::from_positional(vec![
                Projection::Everything,
                Projection::Nothing,
                Projection::Everything,
            ])),
        );
        let answer = projection.apply(&input, &ty);
        let mut reference = input.clone();
        reference.restrict_to(&projection, &ty);
        assert_eq!(answer, reference);
        let Tile::Record { fields, .. } = answer else {
            unreachable!()
        };
        let Tile::Union(arms) = &fields["tag"] else {
            unreachable!()
        };
        assert_eq!(arms.get(&FieldKey::Index(0)).unwrap().rows(), &[0, 2]);
        assert_eq!(arms.get(&FieldKey::Index(2)).unwrap().rows(), &[1]);
        assert!(fields["extra"].is_empty());
    }

    #[test]
    fn a_borrowed_key_read_withholds_released_rows_and_packed_record_fields() {
        let int = Tiling::cells(Extent::Base(BaseType::UInt));
        let ty = Tiling::data_function(
            Extent::uint_range(16),
            Tiling::Record([("id".into(), int.clone()), ("qty".into(), int)].into()),
        );
        let input = Tile::data_function(
            Tile::from_uints(vec![6, 8, 7, 9]),
            Box::new(Tile::record(
                [
                    ("id".into(), Tile::from_uints(vec![6, 8, 7, 9])),
                    ("qty".into(), Tile::from_uints(vec![60, 80, 70, 90])),
                ]
                .into(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let field = |key_pred, name| {
            Projection::within(
                CurryLevel::OUTERMOST,
                key_pred,
                Projection::of_field(name, Projection::Everything),
            )
        };
        let release = Projection::admitting(key(8))
            .union(&field(key(7), "qty"))
            .guard(&ty);
        for asked in [
            Projection::admitting(positions(7, 9)),
            field(positions(7, 9), "qty"),
            field(key(7), "id").union(&field(key(9), "qty")),
            field(key(13), "id"),
        ] {
            let mut reference = input.clone();
            reference.restrict_to(&asked, &ty);
            assert_eq!(asked.apply(&input, &ty), reference);
            let actual = input.restricted_after_release(&asked, &ty, release.clone());
            let mut reference = input.clone();
            reference.remove_guarded(release.clone());
            reference.restrict_to(&asked, &ty);
            assert_eq!(actual, reference);
        }
        let mut live =
            input.restricted_after_release(&Projection::admitting(positions(7, 9)), &ty, release);
        live.compact();
        let Tile::DataFunction {
            domain, codomain, ..
        } = live
        else {
            unreachable!()
        };
        assert_eq!(*domain, Tile::from_uints(vec![7, 9]));
        let Tile::Record { fields, absent } = *codomain else {
            unreachable!()
        };
        assert_eq!(fields["id"], Tile::from_uints(vec![7, 9]));
        assert_eq!(fields["qty"], Tile::from_uints(vec![90]));
        assert!(absent["qty"].contains(0));
    }

    #[test]
    fn a_partial_record_read_preserves_only_its_requested_tagged_fields() {
        use crate::interpreter::UnionArm;
        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let variant = Tiling::Union(TagMap::from_positional(vec![int.clone(), int.clone()]));
        let tiling = Tiling::data_function(
            Extent::uint_range(16),
            Tiling::Record([("id".into(), int), ("variant".into(), variant)].into()),
        );
        let column = |values| Tile::Scalar(ColumnValue::ints(values));
        let arms = TagMap::from_positional(vec![
            UnionArm {
                rows: vec![0],
                tile: column(vec![11]),
            },
            UnionArm {
                rows: vec![1],
                tile: column(vec![22]),
            },
        ]);
        let mut tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![7, 8])),
            Box::new(Tile::record(
                [
                    ("id".into(), column(vec![7, 8])),
                    ("variant".into(), Tile::Union(arms)),
                ]
                .into(),
            )),
            Predicate::False,
            BitSet::new(),
        );
        let field = |row, name| {
            Projection::within(
                CurryLevel::OUTERMOST,
                key(row),
                Projection::of_field(name, Projection::Everything),
            )
        };
        let projection = field(7, "id").union(&field(8, "variant"));
        use crate::interpreter::tile_operators::test_helpers::ScriptedProducer;
        let (mut producer, _) = ScriptedProducer::new(tile.clone(), tiling.clone());
        let answer = producer.read_in_pipeline(projection.guard(&tiling));
        let mut remainder = tile.clone();
        tile.restrict_to(&projection, &tiling);
        assert_eq!(answer, tile);
        assert!(tile.check_from(&tiling) && crate::interpreter::validate_tile(&tile));
        assert_eq!(tile.to_guard(), projection.guard(&tiling));
        remainder.remove_guarded(tile.to_guard());
        assert!(remainder.check_from(&tiling) && crate::interpreter::validate_tile(&remainder));
        assert_eq!(
            remainder.to_guard(),
            field(8, "id").union(&field(7, "variant")).guard(&tiling)
        );
        let Tile::DataFunction { codomain, .. } = &tile else {
            unreachable!()
        };
        let Tile::Record { fields, absent } = &**codomain else {
            unreachable!()
        };
        assert_eq!(fields["id"], column(vec![7]));
        assert!(absent["variant"].contains(0));
        let Tile::Union(arms) = &fields["variant"] else {
            unreachable!()
        };
        assert_eq!(arms.values().next().unwrap().rows, Vec::<usize>::new());
        let second = arms.values().nth(1).unwrap();
        assert_eq!(second.rows, [0]);
        assert_eq!(second.tile, column(vec![22]));
    }

    #[test]
    fn a_closed_empty_collection_field_keeps_its_parent_and_states_only_the_requested_path() {
        let collection = |values| Tiling::data_function(Extent::uint_range(16), values);
        let scalar = Tiling::cells(Extent::Base(BaseType::Int));
        let history = collection(collection(scalar.clone()));
        let tiling = collection(Tiling::Record(
            [("id".into(), scalar), ("history".into(), history.clone())].into(),
        ));
        let mut tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![7])),
            Box::new(Tile::record(
                [
                    ("id".into(), Tile::Scalar(ColumnValue::ints(vec![7]))),
                    ("history".into(), history.empty_tile()),
                ]
                .into(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let asked = Projection::within(
            CurryLevel::OUTERMOST,
            key(7),
            Projection::of_field(
                "history",
                Projection::of_path(&[Value::UInt(3), Value::UInt(2)]),
            ),
        );
        tile.restrict_to(&asked, &tiling);
        assert_eq!(tile.paths_at(CurryLevel::OUTERMOST), [vec![Value::UInt(7)]]);
        assert_eq!(tile.to_guard(), asked.guard(&tiling));
        assert!(tile.within_over(&asked, &tiling).is_ok());
    }

    #[test]
    fn a_partial_pull_in_a_record_field_claims_just_that_fields_row() {
        let int = Tiling::cells(Extent::Base(BaseType::Int));
        let rows = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::Record([("a".into(), int.clone()), ("b".into(), int.clone())].into()),
        );
        let root = Tiling::Record([("items".into(), rows), ("total".into(), int)].into());
        let items = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::record(
                [
                    ("a".into(), Tile::Scalar(ColumnValue::ints(vec![10, 11]))),
                    ("b".into(), Tile::Scalar(ColumnValue::ints(vec![20, 21]))),
                ]
                .into(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let tile = Tile::record(
            [
                ("items".into(), items),
                ("total".into(), Tile::Scalar(ColumnValue::ints(vec![30]))),
            ]
            .into(),
        );
        let (producer, pulled, _) = ProjectionSpy::new(tile, root.clone());
        let part = Projection::of_field(
            "items",
            Projection::within(
                CurryLevel::OUTERMOST,
                key(1),
                Projection::of_field("a", Projection::Everything),
            ),
        );
        let requested = part.guard(&root);
        let row = Projection::of_field("items", Projection::admitting(key(1))).guard(&root);
        let answer = producer.get(requested.clone());
        assert_eq!(*pulled.read().unwrap(), [row]);
        assert_eq!(answer.to_guard(), requested);
    }

    /// A record of two collection fields `a` and `b`, and the field `c` of plain values.
    fn record_of_fields() -> Tiling {
        let ints = Tiling::data_function(
            Extent::uint_range(8),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        Tiling::Record(
            [
                (SmolStr::new("a"), ints.clone()),
                (SmolStr::new("b"), ints),
                (
                    SmolStr::new("c"),
                    Tiling::cells(Extent::Base(BaseType::Int)),
                ),
            ]
            .into_iter()
            .collect(),
        )
    }

    /// A union of projections of a record's fields built by `any_of` is the one projection the
    /// binary union builds, never an `Or`, and every operation of the algebra takes it: an
    /// intersection with everything, a difference of nothing, field selection and a guard round
    /// trip.
    #[test]
    fn any_of_unions_projections_of_fields_field_by_field() {
        let whole_a = Projection::of_field("a", Projection::Everything);
        let whole_b = Projection::of_field("b", Projection::Everything);
        let cases = [
            (whole_a.clone(), whole_b.clone()),
            (field_of_keys("a", 1), field_of_keys("b", 2)),
            (field_of_keys("a", 1), field_of_keys("a", 3)),
            (whole_a.clone(), field_of_keys("a", 3)),
        ];
        let tiling = record_of_fields();
        for (a, b) in cases {
            let any = Projection::any_of([a.clone(), b.clone()]);
            assert_eq!(any, a.union(&b), "{a:?} and {b:?}");
            assert!(matches!(any, Projection::Fields { .. }), "{any:?}");
            assert_eq!(any.intersect(&Projection::Everything), any);
            assert_eq!(Projection::Everything.intersect(&any), any);
            assert_eq!(any.minus(&Projection::Nothing), any);
            for name in ["a", "b", "c"] {
                assert_eq!(
                    any.field(name),
                    a.field(name).union(&b.field(name)),
                    "field {name} of {any:?}"
                );
            }
            assert_eq!(Projection::of(&any.guard(&tiling)), Ok(any.clone()));
        }
        assert_eq!(
            Projection::any_of([whole_a.clone(), whole_b.clone()]).field("a"),
            Projection::Everything
        );
    }

    /// Projections of a record's fields within the values of the same keys merge into one arm
    /// within the union of those values: what `any_of` and the binary union build agree, and the
    /// algebra takes it.
    #[test]
    fn any_of_unions_fields_within_the_values_of_the_same_keys() {
        let within = |name: &str| {
            Projection::within(
                CurryLevel::OUTERMOST,
                key(1),
                Projection::of_field(name, Projection::Everything),
            )
        };
        let any = Projection::any_of([within("a"), within("b")]);
        let both = Projection::of_field("a", Projection::Everything)
            .union(&Projection::of_field("b", Projection::Everything));
        assert_eq!(
            any,
            Projection::within(CurryLevel::OUTERMOST, key(1), both.clone())
        );
        assert_eq!(any, within("a").union(&within("b")));
        assert_eq!(any.intersect(&Projection::Everything), any);
        assert_eq!(any.minus(&Projection::Nothing), any);
        assert_eq!(any.minus(&within("a")), within("b"));
        let rows = Tiling::data_function(Extent::uint_range(4), record_of_fields());
        assert_eq!(Projection::of(&any.guard(&rows)), Ok(any.clone()));
    }

    /// A union of a record's fields with keys names no region of one tile.
    #[test]
    #[should_panic(expected = "a union names fields or tags beside another shape")]
    fn any_of_a_record_s_fields_and_keys_panics() {
        Projection::any_of([field_of_keys("a", 1), Projection::admitting(key(2))]);
    }

    /// Every key beneath an outermost key is that key, so the level above spells it.
    #[test]
    fn every_key_beneath_keys_is_those_keys() {
        assert_eq!(
            Projection::keys_at(CurryLevel::new(1), under(key(2), Predicate::True)),
            Projection::admitting(key(2))
        );
        assert_eq!(
            Projection::keys_at(CurryLevel::new(2), Predicate::True),
            Projection::Everything
        );
        let mixed = under(key(2), Predicate::True).union(&under(key(0), positions(2, 9)));
        assert_eq!(
            Projection::keys_at(CurryLevel::new(1), mixed.clone()).level(),
            Some(CurryLevel::new(1)),
            "a region partly beneath key 0 stays at level 1"
        );
        // Its guard spells key 2 at the outermost level and key 0's paths beneath it, and reads
        // back as the same projection.
        let tiling = nested_tiling();
        let spelled = level_one(mixed.clone()).guard(&tiling);
        assert_eq!(
            spelled,
            TileGuard::flatten_or(vec![
                domain(key(2)),
                codomain(domain(under(key(0), positions(2, 9)))),
            ])
        );
        assert_eq!(Projection::of(&spelled), Ok(level_one(mixed)));
    }

    /// Two projections meet at the deeper level, where a key of the level above is every path
    /// beneath it.
    #[test]
    fn projections_at_two_levels_meet_at_the_deeper() {
        let keys_0_and_1 = Projection::admitting(positions(0, 1));
        let row_0_to_1 = level_one(under(key(0), positions(0, 1)));
        let left = keys_0_and_1.minus(&row_0_to_1);
        for (path, named) in [
            ([0, 0], false),
            ([0, 1], false),
            ([0, 2], true),
            ([1, 0], true),
            ([2, 0], false),
        ] {
            assert_eq!(names(&left, &path), named, "{path:?} in {left:?}");
        }
        assert_eq!(keys_0_and_1.intersect(&row_0_to_1), row_0_to_1);
        assert_eq!(left.union(&row_0_to_1), keys_0_and_1);
        assert_eq!(row_0_to_1.minus(&keys_0_and_1), Projection::Nothing);
    }

    /// `0 ↦ {0 ↦ 10, 1 ↦ 11, 2 ↦ 12}`, `1 ↦ {0 ↦ 20}`, `2 ↦ {0 ↦ 30}`: every key and every group
    /// stated complete.
    fn three_rows() -> Tile {
        Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2])),
            Box::new(Tile::grouped(
                vec![0, 3, 4],
                Tile::Scalar(ColumnValue::UInts(vec![0, 1, 2, 0, 0])),
                Box::new(Tile::Scalar(ColumnValue::ints(vec![10, 11, 12, 20, 30]))),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        )
    }

    fn nested_tiling() -> Tiling {
        Tiling::data_function(
            Extent::uint_range(3),
            Tiling::data_function(
                Extent::uint_range(3),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        )
    }

    /// The `(path, value)` cells of a two-level tile.
    fn cells(tile: &Tile) -> Vec<(Vec<Value>, i64)> {
        let mut live = tile.clone();
        live.compact();
        let paths = live.paths_at(CurryLevel::new(1));
        let Tile::Scalar(ColumnValue::Ints(values)) = live.values_at(CurryLevel::new(2)) else {
            panic!("ints beneath two levels: {live:?}")
        };
        paths
            .into_iter()
            .zip(values.as_small().unwrap().iter().copied())
            .collect()
    }

    #[test]
    fn a_path_read_matches_filtering_in_delivery_order_including_empty_and_deleted_groups() {
        let input = Tile::data_function(
            Tile::from_uints(vec![9, 7, 5]),
            Box::new(Tile::grouped(
                vec![0, 3, 6],
                Tile::from_uints(vec![2, 4, 3, 4, 8, 2]),
                Box::new(Tile::from_uints(vec![92, 94, 93, 74, 78, 72])),
                Predicate::True,
                [3].into_iter().collect(),
            )),
            Predicate::False,
            [1].into_iter().collect(),
        );
        let level = CurryLevel::new(1);
        for keys in [
            positions(2, 4),
            under(key(7), positions(2, 4)).union(&under(key(5), key(8))),
            key(u64::MAX),
            Predicate::True,
        ] {
            let through = through_at(&keys, level, CurryLevel::OUTERMOST);
            let mut expected = input.clone();
            expected.state_derived();
            expected.retain_paths(level, &|path| match path.len() {
                1 => through.contains_path(path),
                _ => keys.contains_path(path),
            });
            cut_statements(
                &mut expected,
                0,
                1,
                &keys,
                &whole_above(level, &keys),
                Predicate::False,
            );
            assert_eq!(input.restricted_to_paths(level, &keys), expected);
            let mut owned = input.clone();
            owned.restrict_to_paths(level, &keys);
            assert_eq!(owned, expected);
        }
    }

    #[test]
    fn an_integer_range_never_assumes_unchecked_keys_are_sorted() {
        for column in [vec![0, 1, 3, 2, 4], vec![0, 1, 4, 2, 3], vec![3, 8, 2]] {
            let input = Tile::data_function(
                Tile::from_uints(column.clone()),
                Box::new(Tile::from_uints(column.clone())),
                Predicate::True,
                BitSet::new(),
            );
            let answer = input.restricted_to_paths(CurryLevel::OUTERMOST, &positions(2, 3));
            let expected: Vec<_> = column.into_iter().filter(|x| (2..=3).contains(x)).collect();
            let Tile::DataFunction {
                domain, codomain, ..
            } = answer
            else {
                unreachable!()
            };
            assert_eq!(*domain, Tile::from_uints(expected));
            assert_eq!(domain, codomain);
        }
    }

    /// A cut at level 1 keeps the admitted paths and the keys they run through. What a level
    /// above stated of a key partly cut is stated of its paths kept, at level 1.
    #[test]
    fn restricting_at_a_level_keeps_the_paths_admitted() {
        let paths = under(key(0), positions(1, 2)).union(&under(key(1), Predicate::True));
        let projection = level_one(paths.clone());
        let mut tile = three_rows();
        tile.restrict_to(&projection, &nested_tiling());
        let path = |k: u64, j: u64| vec![Value::UInt(k), Value::UInt(j)];
        assert_eq!(
            cells(&tile),
            [(path(0, 1), 11), (path(0, 2), 12), (path(1, 0), 20)]
        );
        assert_eq!(tile.within(&projection), Ok(()));
        let Tile::DataFunction {
            domain_predicate,
            codomain,
            ..
        } = &tile
        else {
            panic!("a collection")
        };
        assert_eq!(
            *domain_predicate,
            key(1),
            "key 1 alone is stated whole, every path beneath it being admitted"
        );
        let Tile::DataFunction {
            domain_predicate: rows_stated,
            ..
        } = &**codomain
        else {
            panic!("a nested collection")
        };
        for (k, j, stated) in [(0, 0, false), (0, 1, true), (0, 2, true), (2, 0, false)] {
            assert_eq!(
                rows_stated.contains_path(&path(k, j)),
                stated,
                "({k}, {j}) in {rows_stated:?}"
            );
        }
        assert!(
            three_rows()
                .within(&projection)
                .unwrap_err()
                .contains("[u2]"),
            "key 2 is on no admitted path"
        );
        let mut rows_0_and_1 = three_rows();
        rows_0_and_1.restrict_to_keys(&positions(0, 1));
        assert!(
            rows_0_and_1
                .within(&projection)
                .unwrap_err()
                .contains("[u0, u0]"),
            "the path (0, 0) is not admitted"
        );
    }

    /// A tile cut to a projection at level 1 and the same tile cut to the rest merge back into
    /// the tile.
    #[test]
    fn a_cut_and_its_complement_merge_back_into_the_tile() {
        let projection =
            level_one(under(key(0), positions(1, 2)).union(&under(key(1), Predicate::True)));
        let tiling = nested_tiling();
        let mut inside = three_rows();
        inside.restrict_to(&projection, &tiling);
        let mut outside = three_rows();
        outside.restrict_to(&Projection::Everything.minus(&projection), &tiling);
        outside.merge(inside);
        let mut merged = cells(&outside);
        merged.sort_by(|a, b| a.0.partial_cmp(&b.0).expect("positions are ordered"));
        assert_eq!(
            merged,
            cells(&three_rows()),
            "a merge appends the keys it adds"
        );
        for (k, j) in [(0, 0), (0, 2), (1, 0), (2, 0)] {
            let path = [Value::UInt(k), Value::UInt(j)];
            assert!(
                outside
                    .completion_at(CurryLevel::new(1))
                    .contains_path(&path),
                "({k}, {j}) is stated complete again"
            );
        }
    }

    /// An operator that keeps the keys above its level pulls its input, for a projection of
    /// paths at or beneath that level, at the rows above it the paths run through, and at the
    /// projection itself otherwise.
    #[test]
    fn a_projection_beneath_an_operator_s_level_is_pulled_at_the_rows_above_it() {
        let paths =
            level_one(under(key(0), positions(1, 2)).union(&under(key(1), Predicate::True)));
        let rows = paths.above(CurryLevel::new(1));
        let both = Projection::admitting(positions(0, 1));
        assert_eq!(
            (rows.minus(&both), both.minus(&rows)),
            (Projection::Nothing, Projection::Nothing),
            "rows 0 and 1, which the paths run through: {rows:?}"
        );
        assert_eq!(paths.above(CurryLevel::new(2)), paths);
        assert_eq!(paths.above(CurryLevel::OUTERMOST), Projection::Everything);
        let keys = Projection::admitting(key(0));
        assert_eq!(keys.above(CurryLevel::new(1)), keys);
        assert_eq!(keys.above(CurryLevel::OUTERMOST), Projection::Everything);
    }

    /// A producer that refuses the level a projection names is pulled at the nearest level above
    /// that it restates: the paths `(0, 1, 0)` and `(1, 0, 0)` climb to the groups `(0, 1)` and
    /// `(1, 0)` past a producer that restates above level 2, and to the rows 0 and 1 past one
    /// that restates above level 1 or the outermost keys only.
    #[test]
    fn a_refused_projection_climbs_to_the_nearest_level_restated() {
        let [one, two] = [1, 2].map(CurryLevel::new);
        let paths = Projection::keys_at(
            two,
            under(under(key(0), key(1)), key(0)).union(&under(under(key(1), key(0)), key(0))),
        );
        let groups = level_one(under(key(0), key(1)).union(&under(key(1), key(0))));
        let rows = Projection::admitting(key(0).union(&key(1)));
        assert_eq!(paths.restated_by(&Restates::Every), paths);
        assert_eq!(paths.restated_by(&Restates::Above(two)), groups);
        assert_eq!(paths.restated_by(&Restates::Above(one)), rows);
        assert_eq!(paths.restated_by(&Restates::Outermost), rows);
        assert_eq!(groups.restated_by(&Restates::Above(two)), groups);
        // The level each declaration answers for level 2 is the level of the projection it
        // pulls (`Restates::nearest`).
        for (restates, level) in [
            (Restates::Every, two),
            (Restates::Above(two), one),
            (Restates::Above(one), CurryLevel::OUTERMOST),
            (Restates::Outermost, CurryLevel::OUTERMOST),
        ] {
            assert_eq!(restates.nearest(two), level, "{restates}");
            assert_eq!(
                paths.restated_by(&restates).level(),
                Some(level),
                "{restates}"
            );
        }
        // Every declaration restates the outermost keys, and a declaration above the outermost
        // level is the outermost keys only.
        for restates in [
            Restates::Every,
            Restates::Above(two),
            Restates::Above(CurryLevel::OUTERMOST),
            Restates::Outermost,
        ] {
            assert_eq!(
                restates.nearest(CurryLevel::OUTERMOST),
                CurryLevel::OUTERMOST,
                "{restates}"
            );
        }
        assert_eq!(
            Restates::Above(CurryLevel::OUTERMOST).nearest(two),
            CurryLevel::OUTERMOST
        );
        // A key named under every row leaves no keys above to climb to.
        assert_eq!(
            level_one(key(0)).restated_by(&Restates::Outermost),
            Projection::Everything
        );
        for whole in [Projection::Everything, Projection::Nothing] {
            assert_eq!(whole.restated_by(&Restates::Outermost), whole);
        }
    }

    #[test]
    fn closing_a_row_keeps_whole_groups_in_a_partial_member_read() {
        let tiling = Tiling::data_function(Extent::uint_range(2), nested_tiling());
        let mut tile = tiling.empty_tile();
        let group = under(key(0), key(1));
        let member = under(under(key(0), key(2)), key(0));
        let keys = group.descend(1).union(&member);
        let groups = CurryLevel::new(1);
        let members = CurryLevel::new(2);
        let Tile::DataFunction {
            domain_predicate, ..
        } = tile.values_at_mut(groups)
        else {
            unreachable!()
        };
        *domain_predicate = group.clone();
        let before = tile.restricted_to_paths(members, &keys);
        let mut closed = tiling.empty_tile();
        let Tile::DataFunction {
            domain_predicate, ..
        } = &mut closed
        else {
            unreachable!()
        };
        *domain_predicate = key(0);
        tile.merge(closed);
        let after = tile.restricted_to_paths(members, &keys);
        assert_eq!(before.completion_at(groups), group);
        assert_eq!(
            after.completion_at(groups),
            group,
            "closing the parent preserves the complete group and leaves the partial group open"
        );
        assert_eq!(
            after.completion_at(members),
            keys,
            "the read states exactly the requested members"
        );
    }

    /// A key every path beneath which a projection at level 2 admits keeps the outermost
    /// statement of it, though the region reaches it through an `Or` of enclosing paths only some
    /// of which are whole.
    #[test]
    fn a_key_whole_through_an_or_enclosing_keeps_its_statement() {
        // 0 ↦ {0 ↦ {0 ↦ 100}, 1 ↦ {0 ↦ 110}}, 1 ↦ {0 ↦ {0 ↦ 200}}, every level stated complete.
        let tile = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(Tile::grouped(
                vec![0, 2],
                Tile::Scalar(ColumnValue::UInts(vec![0, 1, 0])),
                Box::new(Tile::grouped(
                    vec![0, 1, 2],
                    Tile::Scalar(ColumnValue::UInts(vec![0, 0, 0])),
                    Box::new(Tile::Scalar(ColumnValue::ints(vec![100, 110, 200]))),
                    Predicate::True,
                    BitSet::new(),
                )),
                Predicate::True,
                BitSet::new(),
            )),
            Predicate::True,
            BitSet::new(),
        );
        let tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::data_function(
                Extent::uint_range(2),
                Tiling::data_function(
                    Extent::uint_range(1),
                    Tiling::cells(Extent::Base(BaseType::Int)),
                ),
            ),
        );
        let one_path = Projection::Keys {
            level: CurryLevel::new(2),
            keys: under(under(key(0), key(1)), key(0)),
        };
        let rest = Projection::Everything.minus(&one_path);
        let mut cut = tile;
        cut.restrict_to(&rest, &tiling);
        let Tile::DataFunction {
            domain_predicate, ..
        } = &cut
        else {
            panic!("a collection")
        };
        assert!(
            domain_predicate.contains(&Value::UInt(1)),
            "key 1 is whole in {rest:?}, and level 0 states {domain_predicate:?}"
        );
        assert_eq!(cut.within(&rest), Ok(()));
    }

    /// An unqualified region beneath the outermost keys names its keys under every key above,
    /// so a cut keeps every outermost key and the rows it admits.
    #[test]
    fn an_unqualified_region_beneath_the_outermost_keys_keeps_every_key_above() {
        let projection = level_one(key(0));
        let mut tile = three_rows();
        tile.restrict_to(&projection, &nested_tiling());
        let path = |k: u64, j: u64| vec![Value::UInt(k), Value::UInt(j)];
        assert_eq!(
            cells(&tile),
            [(path(0, 0), 10), (path(1, 0), 20), (path(2, 0), 30)]
        );
        assert_eq!(tile.within(&projection), Ok(()));
    }

    /// Every key beneath an outermost key reads as that key, so a producer restating the
    /// outermost keys reads it.
    #[test]
    fn every_key_beneath_a_key_is_a_projection_of_the_outermost_keys() {
        assert_eq!(
            codomain(domain(under(key(2), Predicate::True))).projection("Producer"),
            Projection::admitting(key(2))
        );
    }

    /// A region beneath the outermost keys keeps its path, with the outermost key under the tag;
    /// keys under every outer key stand under every key of the arm.
    #[test]
    fn a_region_beneath_the_outermost_keys_is_tagged_at_its_outermost_key() {
        let tag = FieldKey::Index(0);
        let under_tag = |keys: Predicate| {
            Predicate::tagged(TagMap::from_arms(vec![(tag.clone(), keys)]), false)
        };
        assert_eq!(
            level_one(under(key(0), key(1))).tagged(&tag),
            level_one(under(under_tag(key(0)), key(1)))
        );
        assert_eq!(
            level_one(key(1)).tagged(&tag),
            level_one(under(under_tag(Predicate::True), key(1)))
        );
    }

    /// Closing drops an arm only where its level's extent is a finite range of positions none of
    /// which the arm names, and keeps the others as they are.
    #[test]
    fn closing_drops_only_the_arms_naming_no_key_of_their_level() {
        let ints = || Tiling::cells(Extent::Base(BaseType::Int));
        let finite = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::data_function(
                Extent::uint_range(2),
                Tiling::data_function(Extent::uint_range(1), ints()),
            ),
        );
        let open = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::data_function(
                Extent::uint_range(2),
                Tiling::data_function(Extent::Base(BaseType::UInt), ints()),
            ),
        );
        let past_the_end =
            CurryLevel::new(2).wrap_guard(domain(under(under(key(0), key(1)), positions(1, 5))));
        let inside = codomain(domain(under(key(1), key(0))));
        let both = TileGuard::flatten_or(vec![past_the_end.clone(), inside.clone()]);
        assert_eq!(both.clone().closed_over(&finite), inside);
        assert_eq!(both.clone().closed_over(&open), both);
        assert!(past_the_end.closed_over(&finite).is_empty());
    }

    /// Beneath the outermost collection, an arm over a level whose keys are a union's tags is
    /// dropped where it names no key under any of the union's tags, and kept where it names one.
    #[test]
    fn closing_drops_an_arm_naming_no_tag_of_its_level() {
        use crate::ccl::{FieldKey, TagMap};
        let ints = || Extent::Base(BaseType::Int);
        let tags = |under: [Predicate; 2]| {
            TagMap::from_arms(vec![
                (FieldKey::Index(0), under[0].clone()),
                (FieldKey::Index(1), under[1].clone()),
            ])
        };
        let union = Extent::Union(TagMap::from_arms(vec![
            (FieldKey::Index(0), ints()),
            (FieldKey::Index(1), ints()),
        ]));
        let tiling = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::data_function(union, Tiling::cells(ints())),
        );
        let no_tag = codomain(domain(Predicate::tagged(
            tags([Predicate::False, Predicate::False]),
            true,
        )));
        assert!(no_tag.clone().closed_over(&tiling).is_empty(), "{no_tag:?}");
        let one_tag = codomain(domain(Predicate::tagged(
            tags([Predicate::True, Predicate::False]),
            false,
        )));
        assert_eq!(one_tag.clone().closed_over(&tiling), one_tag);
    }

    /// A difference of a collection's keys and a scalar's names no region, though each reads as
    /// a projection where it is universal or empty.
    #[test]
    #[should_panic(expected = "the guard algebra has no difference")]
    fn a_difference_of_keys_and_a_scalar_panics() {
        crate::interpreter::tile_operators::guard_minus(
            &TileGuard::Scalar(Predicate::True),
            &domain(key(1)),
        );
    }

    /// The design's example: a breaker holding the keys 0 and 1 and released up to the path
    /// `(0, 1)` holds key 1 and row 0's paths past 1, and row 0 has none past 1 where its
    /// positions are `0..2`.
    #[test]
    fn a_difference_of_nested_guards_closes_over_the_row_s_extent() {
        use crate::interpreter::tile_operators::guard_minus;
        let held = domain(positions(0, 1));
        let released = codomain(domain(under(key(0), positions(0, 1))));
        let left = guard_minus(&held, &released);
        let region = Projection::of(&left).expect("a difference of keys is keys");
        for (path, named) in [
            ([0, 1], false),
            ([0, 2], true),
            ([1, 0], true),
            ([2, 0], false),
        ] {
            assert_eq!(names(&region, &path), named, "{path:?} in {left:?}");
        }
        let two_positions = Tiling::data_function(
            Extent::uint_range(2),
            Tiling::data_function(
                Extent::uint_range(2),
                Tiling::cells(Extent::Base(BaseType::Int)),
            ),
        );
        assert_eq!(left.clone().closed_over(&two_positions), domain(key(1)));
        assert_eq!(
            left.clone().closed_over(&nested_tiling()),
            left,
            "row 0 of positions 0..3 has the path (0, 2) left"
        );
        assert!(
            guard_minus(&codomain(domain(under(key(0), key(1)))), &released).is_empty(),
            "a released position is held no more"
        );
    }

    #[test]
    fn projections_intersect_and_normalize() {
        let (low, high) = (
            Projection::admitting(positions(0, 5)),
            Projection::admitting(positions(3, 9)),
        );
        assert_eq!(
            low.intersect(&high),
            Projection::admitting(positions(3, 5)),
            "both name keys 3 to 5"
        );
        assert_eq!(
            low.intersect(&Projection::admitting(positions(7, 9))),
            Projection::Nothing,
            "disjoint regions name nothing"
        );
        assert_eq!(low.intersect(&Projection::Everything), low);
        assert_eq!(Projection::Nothing.intersect(&high), Projection::Nothing);
        assert_eq!(
            Projection::admitting(Predicate::True),
            Projection::Everything
        );
        assert_eq!(
            low.minus(&Projection::admitting(positions(3, 9))),
            Projection::admitting(positions(0, 2).union(&Predicate::False)),
            "keys 0 to 5 less 3 to 9 leave 0 to 2"
        );
        assert_eq!(low.minus(&Projection::Everything), Projection::Nothing);
        assert_eq!(low.minus(&Projection::Nothing), low);
    }

    #[test]
    fn a_union_names_the_region_a_memo_has_read_or_must_read_again() {
        let (low, high) = (
            Projection::admitting(positions(0, 2)),
            Projection::admitting(positions(5, 7)),
        );
        assert_eq!(
            low.union(&high),
            Projection::admitting(positions(0, 2).union(&positions(5, 7)))
        );
        assert_eq!(low.union(&Projection::Nothing), low);
        assert_eq!(
            Projection::Nothing.union(&Projection::Nothing),
            Projection::Nothing
        );
        assert_eq!(low.union(&Projection::Everything), Projection::Everything);
    }

    #[test]
    fn restricting_keeps_the_admitted_keys_and_cuts_the_completeness() {
        let mut complete = ints_by_position(&[10, 20, 30, 40], true);
        complete.restrict_to_keys(&positions(1, 2));
        assert_eq!(int_entries(&complete), [(1, 20), (2, 30)]);
        let Tile::DataFunction {
            domain_predicate, ..
        } = &complete
        else {
            panic!("a collection")
        };
        assert_eq!(
            *domain_predicate,
            positions(1, 2),
            "only the admitted region is stated complete"
        );

        // A tile that has delivered positions 0 to 3 and nothing more says nothing of 4 and
        // above, in or out of the projection.
        let mut partial = ints_by_position(&[10, 20, 30, 40], false);
        partial.restrict_to_keys(&positions(2, 9));
        assert_eq!(int_entries(&partial), [(2, 30), (3, 40)]);
        let Tile::DataFunction {
            domain_predicate, ..
        } = &partial
        else {
            panic!("a collection")
        };
        assert_eq!(*domain_predicate, positions(2, 3));
    }

    /// A group stays whole under its key: the projection cuts the outermost keys, and what a
    /// key holds is the key's. What the tile states of the groups is cut with the keys, so the
    /// groups of the keys dropped are not stated complete.
    #[test]
    fn restricting_a_nested_collection_keeps_each_kept_group_whole() {
        // Keys 1, 2 and 3 hold {0 ↦ 10, 2 ↦ 11}, {1 ↦ 20} and nothing.
        let nested = |keys: Vec<i64>,
                      starts: Vec<usize>,
                      members: Vec<u64>,
                      values: Vec<i64>,
                      groups_stated: Predicate,
                      outer: Predicate| {
            Tile::data_function(
                Tile::Scalar(ColumnValue::ints(keys)),
                Box::new(Tile::grouped(
                    starts,
                    Tile::Scalar(ColumnValue::UInts(members)),
                    Box::new(Tile::Scalar(ColumnValue::ints(values))),
                    groups_stated,
                    BitSet::new(),
                )),
                outer,
                BitSet::new(),
            )
        };
        let mut tile = nested(
            vec![1, 2, 3],
            vec![0, 2, 3],
            vec![0, 2, 1],
            vec![10, 11, 20],
            Predicate::True,
            Predicate::True,
        );
        let kept = Predicate::point(Value::int(1)).union(&Predicate::point(Value::int(3)));
        tile.restrict_to_keys(&kept);
        assert_eq!(
            tile,
            nested(
                vec![1, 3],
                vec![0, 2],
                vec![0, 2],
                vec![10, 11],
                Predicate::qualified(kept.clone(), Predicate::True),
                kept,
            ),
            "keys 1 and 3 with their groups, key 2 and its group gone, and the groups stated \
             complete only under the keys kept"
        );
    }

    #[test]
    fn nothing_empties_the_tile_at_its_producer_s_tiling() {
        let tiling = ints_tiling(4);
        let mut tile = ints_by_position(&[10, 20], true);
        tile.restrict_to(&Projection::Nothing, &tiling);
        assert_eq!(tile, tiling.empty_tile());
    }

    /// A pull at keys drops the rows released before it from the record a debug build keeps of
    /// what each region last stated: a stream pulled and released one morsel at a time leaves
    /// the record holding the morsel last answered.
    #[test]
    #[cfg(debug_assertions)]
    fn a_pull_at_keys_drops_released_rows_from_the_completeness_record() {
        const ROWS: u64 = 16;
        const MORSEL: u64 = 4;
        let values: Vec<i64> = (0..ROWS as i64).collect();
        let (spy, _, _) = ProjectionSpy::new(ints_by_position(&values, true), ints_tiling(ROWS));
        for first in (0..ROWS).step_by(MORSEL as usize) {
            let morsel = keys_between(first, first + MORSEL - 1);
            assert_eq!(int_entries(&spy.get(morsel.clone())).len(), MORSEL as usize);
            spy.release(morsel);
            let history = spy
                .base
                .last_output
                .read()
                .unwrap_or_else(PoisonError::into_inner);
            assert_eq!(history.len(), 1);
            let Tile::DataFunction { domain, .. } = &history[0].tile else {
                panic!("expected a collection")
            };
            assert_eq!(
                domain.len(),
                MORSEL as usize,
                "the record holds the rows of the morsel just answered"
            );
        }
    }

    /// The double a test pulls an operator over answers the projection it is asked for, and
    /// logs the guards it received.
    #[test]
    fn the_projection_spy_answers_the_region_it_is_pulled_at_and_logs_it() {
        let tiling = ints_tiling(4);
        let (mut spy, pulled, released) =
            ProjectionSpy::new(ints_by_position(&[10, 20, 30, 40], true), tiling.clone());
        let middle = spy.read_in_pipeline(keys_between(1, 2));
        assert_eq!(int_entries(&middle), [(1, 20), (2, 30)]);
        spy.release(keys_between(1, 2));
        let rest = spy.read_in_pipeline(tiling.universal_guard());
        assert_eq!(int_entries(&rest), [(0, 10), (3, 40)]);
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            [keys_between(1, 2), tiling.universal_guard()]
        );
        assert_eq!(
            *released.read().unwrap_or_else(PoisonError::into_inner),
            [keys_between(1, 2)]
        );
        // A pull that names nothing states nothing complete, which is withdrawal unless
        // the consumer released what it took.
        spy.release(tiling.universal_guard());
        assert_eq!(
            spy.read_in_pipeline(tiling.empty_guard()),
            tiling.empty_tile()
        );
    }

    #[test]
    fn a_tile_is_within_the_keys_it_holds_and_not_beyond() {
        let tile = ints_by_position(&[10, 20, 30, 40], false);
        let admitting = |first, last| Projection::admitting(positions(first, last));
        assert_eq!(tile.within(&admitting(0, 3)), Ok(()));
        assert_eq!(tile.within(&Projection::Everything), Ok(()));
        assert!(tile.within(&admitting(1, 2)).unwrap_err().contains("omits"));
        assert!(tile.within(&Projection::Nothing).is_err());
        assert_eq!(
            ints_tiling(4).empty_tile().within(&Projection::Nothing),
            Ok(())
        );
        // Released rows are no part of the answer, so their cells lie within any projection. What
        // the tile still states complete of them lies within a projection that names them only.
        let mut released = ints_by_position(&[10, 20], false);
        released.remove_guarded(keys_between(0, 1));
        assert_eq!(released.within(&admitting(0, 1)), Ok(()));
        assert!(released.within(&Projection::Nothing).is_err());
        assert!(released.within(&admitting(5, 6)).is_err());
        let scalar = Tile::Scalar(ColumnValue::ints(vec![1]));
        assert!(scalar.within(&admitting(0, 3)).is_err());
    }

    /// A tile whose cells lie within the projection still answers outside it where it states keys
    /// beyond the projection complete: a key stated complete with no row is stated absent, which
    /// the pull did not ask about.
    #[test]
    fn a_tile_states_completeness_only_within_the_projection() {
        let admitting = |first, last| Projection::admitting(positions(first, last));
        let mut one = ints_by_position(&[10, 20, 30], true);
        assert!(
            one.within(&admitting(1, 1)).unwrap_err().contains("omits"),
            "its cells lie outside too"
        );
        one.restrict_to(&admitting(1, 1), &ints_tiling(3));
        assert_eq!(one.within(&admitting(1, 1)), Ok(()));
        // Only the completeness lies outside: no cells, and every key stated complete.
        let mut closed = ints_tiling(3).empty_tile();
        let Tile::DataFunction {
            domain_predicate, ..
        } = &mut closed
        else {
            panic!("a collection's empty tile is a collection")
        };
        *domain_predicate = Predicate::True;
        let outside = closed.within(&admitting(1, 1)).unwrap_err();
        assert!(outside.contains("complete"), "{outside}");
        assert!(closed.within(&Projection::Nothing).is_err());
        assert_eq!(closed.within(&Projection::Everything), Ok(()));
    }

    /// A pull beneath the outermost keys of a producer that restates none is answered by pulling
    /// the outermost keys its paths run through and cutting the answer to the keys asked for
    /// (`TileProducer::get`).
    #[test]
    fn get_widens_a_pull_beneath_the_outermost_keys_of_a_producer_that_restates_none() {
        use crate::interpreter::tile_operators::test_helpers::ProjectionSpy;
        let (mut producer, pulled, _) = ProjectionSpy::new(three_rows(), nested_tiling());
        producer.restates = Restates::Outermost;
        let asked = codomain(domain(under(key(0), key(1))));
        let projection = Projection::of(&asked).expect("a projection of inner keys");
        let mut expected = three_rows();
        expected.restrict_to(&projection, &nested_tiling());
        assert_eq!(producer.get(asked), expected);
        assert_eq!(
            *pulled.read().unwrap_or_else(PoisonError::into_inner),
            vec![domain(key(0))],
            "the producer is pulled at the outermost key the asked path runs through"
        );
    }

    /// A producer that ignores the guard is caught by the `get` wrapper in a debug build, where
    /// a pull for a morsel returns the whole tile.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "answered a pull at")]
    fn get_rejects_an_answer_beyond_the_projection() {
        use crate::interpreter::tile_operators::test_helpers::TestTileProducer;
        let mut ignoring =
            TestTileProducer::new(ints_by_position(&[10, 20, 30, 40], true), ints_tiling(4));
        ignoring.read_in_pipeline(keys_between(1, 2));
    }
}
