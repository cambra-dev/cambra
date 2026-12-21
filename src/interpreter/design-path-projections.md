# Projections that name a path

A projection names the part of a producer's tile a pull asks for, and a push names the region a
pipeline breaker decided (`src/interpreter/design-operators.md`, "Projection guards"). This note
specifies projections that name keys at any collection level, each under the path of keys above it,
and the guard differences they need. A producer declares the levels whose keys it restates
(`TileProducer::restates`, a `Restates`), the outermost keys only by default, and one that declares
more reads its projection with `TileGuard::projection_for`. The `get` wrapper answers a pull at a
level a producer does not restate by pulling the nearest level above that it restates and cutting
the answer. A push beneath the outermost keys lands in its reader as a projection at its level
(`Dispatcher::land_in`).

## Where a region crosses an operator

A region crosses an operator through reads, notifications and releases.

| Path | What crosses | Needs a path |
| --- | --- | --- |
| Pull (`TileProducer::get`) | the region asked for | yes |
| Notification (`Consumer::notify`) and morsel | the region a breaker decided | yes |
| Release (`TileProducer::release`) | the region read no more | yes |

`Consumer::notify` marks cached reads dirty and forwards the region through the dispatcher routes.
A breaker names the region it decided. Pushing `k` for a decided position at `(k, j)` would hand the
reader the row `k` at its first position. A pull at a morsel's
region answers that region and no more (`Tile::within`). The breaker releases its input at what the
answer states, and in a debug build a finish checks that the release covers every morsel the
pipeline acknowledged (`finish_with`).

## Representation

A projection at level 𝑛 names keys of level 𝑛, each under the path of keys above it. Level 0 is
the outermost collection, and one variant spells every level. A record of values has no keys, so a
projection of one names a part per field, and a projection within values names keys with part of the
value under each:

```rust
pub enum Projection {
    Everything,
    Nothing,
    /// Keys of level `level`, beneath the paths `keys` qualifies them by.
    Keys { level: CurryLevel, keys: Predicate },
    /// A record of values: `fields` for the fields listed, `rest` for every other field.
    Fields { fields: BTreeMap<SmolStr, Projection>, rest: Box<Projection> },
    /// Keys of `level` that `keys` admits, and the part `values` names of the value under each.
    Within { level: CurryLevel, keys: Predicate, values: Box<Projection> },
    /// A union no one projection names: keys of one level with different parts of their values.
    Or(Vec<Projection>),
}
```

`Projection::any_of` normalizes a union: it merges arms of keys at one level, arms within the same
values or within the values of the same keys, and projections of a record field by field. An `Or`
therefore holds arms of keys and arms within values, and never a projection of a record.
Operations on projections of a record go field by field (`Projection::field_by_field`); operations
on arms within values go arm by arm (`Projection::intersect_parts`, `Projection::minus_parts`).

At level 0, `keys` names no enclosing path. Beneath it, `keys` is a predicate over whole paths,
spelled with `Predicate::Qualified`, which already names keys under enclosing paths
(`Predicate::exactly`, `contains_path`, `descend`). Its guard is the domain guard of `keys` wrapped
in a codomain guard per level above it (`CurryLevel::wrap_guard`). `Projection::of` reads that
guard back, and so does it read an `Or` of such guards at several levels.

Two projections at different levels meet at the deeper one: the keys `k` at level 0 are the paths
`(k, *)` at level 1, `Predicate::qualified(k, True)`. `intersect`, `minus` and `union` lift the
shallower side and combine the qualified predicates componentwise, which `Predicate` already does
for `Qualified` (`Componentwise::Qualified`). A result that admits whole keys of a level above
normalizes back to that level, so level 0 stays the spelling of an outermost region. The lift is
exact because a codomain guard naming every key beneath a key names that key: a release of it drops
the key.

`Tile::restrict_to` cuts at level 𝑛: it keeps the rows of level 𝑛 whose path the predicate admits,
and a key above where an admitted path passes through it. A statement beneath level 𝑛 is
qualified by the paths kept (`within_paths`). A statement above level 𝑛 keeps the keys whose every
path the predicate admits, which the arms of the projection's guard name above level 𝑛, and states
the rest of what it said at level 𝑛, cut to the predicate. `Tile::within` checks the same paths,
and checks that every statement lies within what the cut leaves stated.

## Differences of nested guards

`guard_minus` (`tile_operators/mod.rs`) takes the difference of two guards of a collection's keys
at any levels as their projections differ. A breaker holding the keys `k` and released up to the
path `(k, j)` holds a guard with arms at two levels, `TileGuard::Or` of the keys not released and
the paths of row `k` past `j`:

```
held      = Domain(k ∈ {0, 1})
released  = Codomain(Domain(Qualified { enclosing: k = 0, here: j ≤ 1 }))
held − released = Or [ Domain(k = 1), Codomain(Domain(Qualified { enclosing: k = 0, here: j > 1 })) ]
```

For positions `0..2`, the arm `(0, j > 1)` contains no value. `TileGuard::closed_over` drops that
arm and leaves `Domain(k = 1)`. The suffix also states that row 0 has ended. For a key projection
or a union of projections, `pushed_guard` in `dispatcher.rs` preserves this statement at the
reader's entry with `TileGuard::closed_keeping_row_ends`.

A release can also carry an arm of cells beneath keys. A selector releases every field but its own
at every path (`guard_at_field`, `fan.rs`), and a `FanOut` releases the meet of its readers'
releases, which keeps an arm of the fields one reader skipped beneath the keys another released
whole. `guard_minus` takes the arms of keys out as projections. Where every other arm is a codomain
guard naming nothing of what the arms of keys leave, the difference is that region, and
`guard_minus` panics on any other arm:

```
held      = Domain(True)
released  = Or [ Domain(k = 0), Codomain(Record { _0: ∅, _1: Domain(Qualified { enclosing: k = 0, here: True }) }) ]
held − released = Domain(k ≠ 0)
```

Where both guards read as projections, an arm of cells beneath keys selects part of the values at
those keys (`Projection::Within`). The projections' difference uses the shape the two guards name
(`tiling::skeleton`). If the release has no projection, `minus_disjoint_arms` panics where a
remaining arm names part of what is left.

`spelled_part` selects the completion a projection can name. A breaker projects both
statements before taking their difference. A push can name whole keys or individual fields. A
release can race either push. For example, a selector can release the other fields before a whole
row arrives. The notification still names the row and the selector reads its own field there.

A breaker's held region can also carry an arm of cells beneath rows still open. Taking keys of
the outermost level out of it keeps the cells beneath every other key: each enclosing path the arm
names loses the released keys, and an arm named under every path is qualified by the rest
(`minus_outermost_keys`). The difference is spelled for cells one level beneath the keys, named
under one qualification and with no `Or`; any other arm reads no single outermost key, and
`cells_outside_keys` panics on it. So does a release of keys beneath the outermost level:

```
held      = Or [ Domain(k > 1), Codomain(Record { _0: Qualified { enclosing: k ∈ {0, 1}, here: True }, … }) ]
released  = Domain(k = 0)
held − released = Or [ Domain(k > 1), Codomain(Record { _0: Qualified { enclosing: k = 1, here: True }, … }) ]
```

Whether a release covers a guard needs no difference (`guard_covers`): with an arm of cells, only
its keys released whole cover, so a key whose every cell is released one arm at a time counts as
not covered, and a read of it answers nothing.

At startup, `Deltas::push_final` publishes the part of the opening snapshot a projection can name.
During execution, `Deltas::change` subtracts the previous guard from the new one. When only part of
either guard has a projection, `Deltas::changed_output` projects both before taking the difference.
A field that becomes addressable later therefore reaches the reader then.

## Operator rows

The [projection table](design-operators.md#projection-guards) specifies each operator's supported
levels and input projections. `TileProducer::restates` declares those levels; `input_level` describes
how a supported output level maps to each input.

## The planner

A nested driver's input paths identify the enclosing rows. Its store publishes each decided
position and each completed row at its own level. A reader maps that change into its input
coordinates. An operator that cannot restate the level a pull names reads the nearest level it
can restate (`Projection::restated_by`) and cuts its answer to the requested paths
(`TileProducer::get`).

A live source's arrivals are notified as the region they restate at the entry of the pipeline that
stands for the range, at any level (`Leaf::poll`). A feed of a collection read from a live
source is keyed by the sink's one row, so its arrivals reach the pipeline above the source widened,
as every key of its input.
