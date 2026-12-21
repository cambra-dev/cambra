# CCL Operator Specifications

This reference describes the runtime's tile representation, producer protocol and operator
conversion. The [operational semantics](../../docs/operational-semantics/semantics.md#1-tilings)
defines the progress algebra.

A `TileOperator` describes a computation. Subscribing connects a consumer to a producer that
holds execution state. `FanOut` coordinates shared inputs through separate slot producers.

## Tilings and Tiles

An `Extent` describes possible values. A `Tiling` describes how partial results of those values
are represented. A `Tile` contains a partial result with that shape. An extent alone does not
distinguish a collection from a store or an aggregate from its final result.

### Extent

[`Extent`](types/extent.rs) describes value and domain shapes used by runtime operators.

| Variant | Representation |
| --- | --- |
| `Base(BaseType)` | A primitive type: `Int`, `String`, `Bool` or `Unit`. |
| `UInt` | The runtime's own counter: commit clock ticks and source stream indices, held as `Value::UInt`. No CHL value has this type. |
| `Function { domain, codomain }` | A mapping between extents. |
| `Record(fields)` | Field names mapped to their extents. |
| `Union(variants)` | Tagged alternatives and their extents. |
| `UIntRange(IntervalSet<u64>)` | A set of list indices as keys. `uint_range(n)` creates the half-open range from zero to `n`; `uint_range_interval(start, end)` creates a half-open interval; `all_indices()` is the unbounded `0..`. |
| `DataSourceDomain(…)` | A streaming source domain whose elements and completion are provided by the source implementation. |
| `Restricted { base, restriction }` | A base extent with a placeholder restriction handle. The tile path does not implement iteration of this variant. |

An `IterateExtentProducer` subtracts released indices from its remaining `UIntRange`.
Source-domain availability and release are delegated to the source implementation.
Runtime filtering uses `Filter` operators, not a populated `Restriction` handle;
`iterate_extent` panics on `Extent::Restricted`.

### List indices as keys and as values

A list index is a `Value::Int`, as a key of the list and as a value a program computes with.
`Extent::UIntRange` is the extent of a list's keys, the set of indices the list holds. The keys of
such a domain range over every `Int`, and an `Int` outside the set is a key the list does not hold,
a negative one included. `Extent::UInt` and `Value::UInt` are the runtime's own counters, such as
a source's positions and the commit clock, and no list index is one.

Op-conversion converts a range type by where the type stands (`Role` in `operator_conversion.rs`).
A function type's domain is a key, and a range in it converts to `UIntRange`, through records and
unions. Every other range converts to `Int`. Both extents hold a list index as the same `Int`, so
no operator converts one. An operator whose values are its input's keys gives them the extent of
the keys read as values (`Extent::as_values`): `IterateExtent`, its Cartesian iteration included,
and `MapDomain`. A computable function's arguments keep their own extent cut to the declared fields
(`Extent::declared_by`), because a transaction driver's record holds its item position as a key
beside value fields. A list stands where a collection keyed by `Int` is declared: `Extent::includes`
and op-conversion's `extent_shapes_agree` both accept `UIntRange` keys for `Int` ones.

A region of a list's keys states every key the list holds where it admits every index of the list's
set (`Predicate::covers_positions`), and it need not admit the negative keys. A release that names
the keys of a list below a key names only its indices (`Predicate::of_extent`), as `ExtractFinal`'s
release and an induction store's completed rows do. A checked lookup at a negative index answers
`none` at once (`Value::is_key_of`). Every other read of a list index as a position panics on a
negative one (`Value::as_position`), because inference applies a list only at a value it proved
inside its range.

A reply tap is keyed by its writer's item positions (`TransactionReplies`), so a list source's tap
is keyed by list indices.

A list index held as a `Value::UInt` fails loudly: a tile whose column does not match its tiling's
extent fails the tiling conformance that `get` asserts in every build.

### Cartesian iteration

`IterateExtentProducer` owns the retained keys and decided regions of a live record extent.
It remains a leaf producer. Its source consumer ingests each dimension on an actual source
notification, before forwarding progress downstream. Keys already retained or released are
excluded before merging new information. Reads and planning probes observe this retained state
without ingesting arrivals. The output is the identity over record keys.

The dispatcher polls every physical source in a live range's extent once per pass. The extent's
decided region is the conjunction of record fields or the tagged regions of a union. Each range
announces its new region through its consumer; the receiving pipeline subtracts its input release.
The iterator introduces no breaker or pipeline. When a product changes, an induction driver
can emit the next delivered key once the source has decided all earlier keys in lexicographic
order. A live trailing dimension can extend the current row. Closing that dimension allows
the driver to move to later rows.

The retained tiles include each field's decided predicate, including keys that hold no value.
Each output projection is cut from the product of the retained keys, with the accumulated output
release removed. Releasing one pair retains either input key that a future partner can still need.
A field's keys are reclaimed where the released region covers every other field without
restriction. A universal output release releases every dimension.

Each dimension registers separately with every source it reads, so releasing one dimension cannot
reclaim values another dimension still needs. These registrations keep source values
available to downstream lookups. Source values under a compound field are retained until that
field is released whole.

### Tiling

[`Tiling`](tiling/tiling_kind.rs) specifies the tiles a `TileOperator` produces.

The operator owns its output shape. A producer it builds, the operator graph and an entry
that queues this operator's output use the same immutable tiling. A forwarding reader of a
pipeline breaker uses its producer's tiling. Thus a nested record of collections is stored
once for the operator, even when several readers retain its description.

An operator under construction can refine its shape before publication. An existing handle
keeps the shape it was given. Rebuilding an operator on reload gives it a new shape allocation,
even for an equal shape. Keeping an operator keeps its shape. Holding the shape keeps neither
the operator nor any subscription alive. Each producer owns its release state and consumers
as before. A restricted extent still refers to its own restriction.

| Variant | Tile shape |
| --- | --- |
| `Scalar(Extent)` | A column of values, empty where no scalar has arrived. |
| `Record(fields)` | One sub-tiling per field. |
| `Union(arms)` | One sub-tiling per tag, for a variant whose payload holds a collection; see [A variant's payload stays a tile](#a-variants-payload-stays-a-tile). |
| `DataFunction { domain, codomain }` | One collection level: keys in the domain extent and values with the codomain tiling. Collections and records can nest. |
| `Aggregation { kind, accumulator }` | An aggregate kind and its accumulator tiling. A reducing fold has a scalar accumulator; `Sole` retains the element's tiling. |
| `Store { domain, codomain }` | A step function over a sequencing domain with a per-key state record; see [The store is a changelog, not a function](#the-store-is-a-changelog-not-a-function). |

`extent()` returns the value extent. It removes the aggregation wrapper and maps both
`DataFunction` and `Store` to `Extent::Function`; that conversion is not an invertible
encoding of every tiling.

`empty_tile()` constructs an empty tile over one enclosing row. A collection starts with an
empty key run and a `False` completion predicate; its codomain stands over zero rows.
`empty_at_no_rows()` constructs the zero-row state used to initialize accumulators.
Records recursively preserve the enclosing row count.

### Tile

[`Tile`](tiling/tile.rs) stores partial values in columns. The enclosing row count is one at
the root and the parent collection's key count inside a codomain.

| Variant | Stored state |
| --- | --- |
| `Scalar(ColumnValue)` | Scalar cells in row order. An empty root column denotes an unknown scalar; a known root scalar has one cell. |
| `Record { fields, absent }` | A tile per field over the same rows. `absent` records released field cells while sibling fields keep their rows live. |
| `Union(arms)` | Per tag, the rows carrying it and a tile of their payloads over those rows. |
| `DataFunction { row_starts, domain, codomain, domain_predicate, deleted }` | Collection keys grouped by enclosing row, their value tiles, completion information and logical deletions. |
| `Aggregation { kind, accumulator, terminal }` | The aggregate's accumulator tile and per-row completion flags. |
| `Store { … }` | Per-key changelogs, initial values and progress state, with step-function reads rather than collection lookup. The [commit operator](#the-commit-operator-interpretercommit_operatorrs) defines that contract. |

For count-augmented aggregate tilings, the runtime's completion flag represents `count == N`
without storing the final input count. The formal account is
[Unsplittable Tilings](../../docs/operational-semantics/semantics.md#unsplittable-tilings).

A collection's `row_starts` contains one nondecreasing offset per enclosing row into the
concatenated `domain` column. The next offset, or the column length for the last row, ends
the run. Equal adjacent offsets represent an empty group. The codomain has one row per key,
and a nested collection introduces another set of grouped runs. Records may occur between levels.

`domain_predicate` states which key paths are complete, including all values below them.
For a collection, `is_terminal()` uses the same coverage rule as `rows_complete`. A statement
can cover some keys while held complete values cover the rest. On a Boolean domain, holding
complete values at both keys suffices. For a store, `is_terminal()` reads the completion flag,
and for an aggregate it reads the single-row completion flag. A scalar is terminal when its column is
nonempty; a record requires every field to be terminal. Terminality does not prevent release
of data already consumed.

`merge` combines newly delivered information. A repeated collection key merges its groups
when its values can grow. Under scalar values a repeated key stays as two entries, which
`validate_tile` reports in debug builds, and a top-level scalar column appends the second cell.
[The release contract](#the-release-contract) keeps a delivery from repeating.
`remove_guarded` releases the region named by a guard.
`to_guard` identifies releasable data; see [The release contract](#the-release-contract).

`append_level` replaces the innermost collection's values with a newly constructed collection
level. Each appended group must be whole, so its parent key becomes complete. Completion at
higher levels is unchanged. `append_open_level_beneath` is the operation for groups that may
still grow, and the new level states the completion predicate its caller passes. Both require the
new level to be built with no logical deletions and a `False` completion predicate; existing levels
retain their own deletion sets. `Tiling::append_level` performs the corresponding transformation on
the static shape.

Each collection level has its own `deleted` bitset, indexed by positions in that level's
domain column. Removing an outer key removes its subtree; removing an inner key affects only
that level. `compact` physically removes marked keys. `retain_keys` can instead leave an
enclosing key with an empty group, which is distinct from deleting that key.

Logical deletion does not itself release input data. Guards built by `to_guard` include
logically deleted keys when those keys are releasable. `MapResult`, `MapResultToConst`, `Zip`,
`SelectField` and `CheckedLookup` compact their input before emitting and release nothing for the
removed keys themselves (`compact_answer`). `Memo`, `Aggregate`, `MapAggregate` and a sink's breaker
release the input's `to_guard` before compacting (`sinks::live_rows`).

`deleted_keys_guard` names nested deletions by their complete key paths, preserving an equal key
under another parent. It returns `None` when no rows are deleted. It panics on a tile that has
deletions and stands over several enclosing rows: the paths above that tile are unavailable. It
also panics on deletions inside an aggregate accumulator, for which aggregate guards have no
representation. These are limits of the guard constructor, not a ban on nested deletions.

### A deleted row is stated complete or withheld

Every row a producer answers deleted is stated complete by the answer, or lies in the producer's
withheld region (`TileProducer::withheld_guard`). Two operations originate a deleted row in an
answer, one for each case. `Tile::reject_keys` marks a row a filter rejected, and states it complete
at its level. `Tile::remove_guarded` marks a row a release named, which the producer withholds.
Every other operator that answers a deleted row carries it from an input together with the row's
statement or withheld region: `Uncurry` deletes a pair whose outer key its input deleted, and a
tile built over a `deleted` bitset copies one an input answered. A consumer that drops deleted rows
therefore releases none of them itself: the consumer's release of a stated row names it, and a
withheld row is already released ([The release contract](#the-release-contract)).
`compact_answer` asserts the rule, in every build, on each answer it compacts.

### TileGuard

A `TileGuard` names a region for demand or release. Its formal interpretation is a
[guard](../../docs/operational-semantics/semantics.md#2-guards): a downward-closed, ⊕-closed
subset of a tiling.

| Variant | Region |
| --- | --- |
| `Scalar(Predicate)` | Whole scalar cells under the paths admitted by the predicate. |
| `Aggregation(Predicate)` | Whole aggregate results under the paths admitted by the predicate. |
| `Record(fields)` | One region per field. |
| `Union(arms)` | One region per tag, within the rows carrying it. |
| `Function(FunctionGuard)` | Keys or values within a function tiling, as specified below. |
| `Or(arms)` | A union of regions that no single guard variant represents, such as a mixture of outer-key and inner-key regions. |

A keyless leaf predicate is `True` for every enclosing path, `False` for none, or
`Qualified { enclosing, here: True }` for the selected paths. It selects whole cells, not
portions of a scalar value.

`intersect` and `union` combine regions. Record guards combine field by field.
`is_universal` and `is_empty` test the extremes; there are no separate universal/empty
guard variants. An empty guard annihilates intersection.

Union normalization and mixed-shape intersection are specified under
[Guard normalization](#guard-normalization).

`check_from` validates a guard against a tiling. A record guard must have exactly the tiling's
field names. Codomain recursion retains the enclosing extents so qualified predicates can be
checked at the level they name.

The runtime has no counterpart to the formal
[split operation](../../docs/operational-semantics/semantics.md#the-split-operation).

### FunctionGuard

A `FunctionGuard` distinguishes a collection's keys from the values beneath them.

| Variant | Region |
| --- | --- |
| `Domain(Predicate)` | Selected keys and the complete subtrees under them. |
| `Codomain(TileGuard)` | Selected regions within the values under those keys. |

`Domain` addresses the current collection level. Each enclosing `Codomain` steps down one
level; a chain of 𝑛 collections addresses its innermost keys under 𝑛−1 wrappers.
A predicate that names a nested key must carry its enclosing path when the same key can be
live under another parent. An unqualified key would name it under every parent, including
parents not yet delivered.

A record between collection levels contributes no level of its own. Its fields share the
record's enclosing rows, and `Codomain(Record(...))` gives each field its own region.
A whole-key release requires every field's region beneath that key to be whole.
A scalar field can be released separately while a sibling collection keeps the key open;
[The release contract](#the-release-contract) owns the resulting absent-cell rule.

`Scalar(Qualified { enclosing: 𝑅, here: True })` names a scalar field's cells under rows 𝑅.
This preserves field-specific regions when readers release different fields of one record.
When every field is whole under 𝑅, `flatten_or` lifts the record guard to `Domain(𝑅)`.

A record ends a direct collection chain but can still contain collections in its fields.
`Tile::holds_a_level`'s doc states which question guard construction, `merge` and the chain walks
each ask there.

### Guard normalization

`TileGuard::flatten_or` normalizes a nonempty list of union arms. It distributes `Codomain`
wrappers over nested `Or` guards, then calls `lift` on each resulting chain. A region covering
all values beneath a key can be represented by that key's domain guard:
`Codomain(Domain(Qualified(𝐸, True)))` lifts to `Domain(𝐸)`. Partial regions remain at their
original depth. Keyless leaves lift through their enclosing-row predicates. A record lifts
only the rows covered in full by every field; its remaining field regions stay in a record arm.

A single guard with neither an outer `Or` nor an outer `Codomain` already has this form
(`TileGuard::normalized`). A domain above the computed value passes unchanged through shared
levels, with empty and universal regions restated as the input's empty and universal guards.

An indexed record guard with one key has one path through its interval index. After aligning
the field dictionaries, two paths with one interval per field are disjoint if any pair of
intervals is disjoint. One contains the other if it contains it in every field. The same tests
apply to prefixes above identical suffixes. In these cases a meet, join or difference whose
result is empty or an operand can return it directly. Other pairs use the interval sweep.

One arm left after lifting is returned as it is. Each pass below leaves one arm unchanged: it has
no other arm to merge with, and `without_covered_arms` prunes a domain arm only by a shallower one.
Normalization returns a universal arm if one is present. Otherwise it removes empty arms,
retaining the first if every arm is empty. Arms with the same nesting and leaf shape combine
through `union_in_place`; record fields combine independently. `without_covered_arms` then
prunes deeper domain arms where `Predicate::without_covered` can subtract keys already covered
by shallower domain arms. If that helper cannot express a subtraction, the arm is retained. An arm
ending in a record or a keyless leaf loses the paths the shallower domain arms cover, field by field
and leaf by leaf (`without_covered_beneath`), and is dropped once it names nothing.
One remaining arm is returned directly; several become `Or`. An empty input list panics.
This is the implemented normalization procedure, not a guarantee of structural equality for
every pair of semantically equivalent guards.

`TileGuard::subsumes` answers whether one guard names every region another names, exactly. Leaves
compare as their predicates do (`Predicate::subsumes`), a record field by field, and a `Codomain`
guard one level in. A domain arm names its keys whole, so the paths beneath them are taken out of
what the other guard names deeper before the arms at that depth are compared; an `Or` is the union
of its arms, so a region two arms cover together is covered.

`TileGuard::union` and `intersect` require compatible guard shapes. Record operands must have
identical field sets; mismatches panic. A record guard selects independent field regions,
unlike `Predicate::Record`, which tests a conjunction over a record value's components.
Consequently, record-guard union combines fields directly rather than constructing a predicate
union of products.

Function intersection handles a mixed `Domain`/`Codomain` pair by qualifying the inner region
with the domain predicate at the current collection depth. It does not discard either
constraint. Function union combines equal shapes and handles empty/universal operands;
a remaining mixed pair returns `None`, causing `TileGuard::union` to retain separate arms.
Intersection distributes across `Or` and normalizes the results.

`covers_path` tests a full path of collection keys. A domain guard covers every deeper path
through its selected keys. A record path is covered only if all fields cover it. `whole_keys`
extracts the normalized outer-domain region for producers reclaiming key-indexed state; it
does not include separately released cells in still-live rows. Those cells remain subject to
[The release contract](#the-release-contract).

`through_standing_levels` translates a guard across unchanged outer collection levels and
delegates the region below them to the operator's callback. Empty and universal guards use
the input tiling's corresponding guard without calling the callback. `through_shared_levels`
uses this traversal when the values differ. Normalization lifts whole-value regions to domain
guards on their enclosing shared keys, so whole values pass through as key releases. The callback
receives only partial value regions and releases no input values for them. This translation is an
operator retention rule, not an approximation to the output region.

`domain_prefix_over` constructs an inclusive nested-key prefix from one arm per path component.
Nonfinal components select keys strictly before their bound; the final component includes its
bound. Inner arms are qualified by the preceding path. The path must be nonempty. Domain
extents are required for union-key bounds; `domain_prefix` supplies none and therefore cannot
construct those prefixes.

### Predicate

A `Predicate` selects values within an extent, or paths through nested collection levels.
Tiles use predicates to state domain completeness; guards use them to select regions.

| Variant | Meaning |
|---------|---------|
| `True` | All values. Universal predicate; identity under `intersect`. |
| `False` | No values. Empty predicate; annihilator under `intersect`. |
| `Intervals(IntervalSet<Value>)` | A scalar key's admitted values, clamped to the type's range. `Predicate::at_or_below(v)` builds the prefix `≤ v`, the upper-bound streaming signal, and `Predicate::below(v)` the strict one. Never built over records. |
| `Record` | Explicit field constraints form a factorized record. Materialized record keys use an interval index. |
| `Or(arms)` | Union of the arms' regions. `flatten_or` removes nested `Or` nodes, joins two `Intervals` arms into one, joins compatible componentwise arms, and removes contained arms. When an operation keeps normalized arms, only new, clipped, or merged arms need checking. |
| `Qualified { enclosing, here }` | Keys admitted by `here` under paths admitted by `enclosing`. See [Qualified predicates](#qualified-predicates). |
| `Union { tags, rest }` | Predicate for each named tag of an `Extent::Union`; Boolean `rest` applies to every unnamed tag. |

`intersect`, `union`, `minus`, and `subsumes` operate on predicates over the same domain.
Incompatible predicate shapes are rejected, not converted to an approximate region.
`subsumes(other)` means that every value admitted by `other` is admitted by the receiver.

A `UInt` key lies between 0 and 2⁶⁴ − 1. A guard with no upper bound admits keys through
that maximum. A finite run retains its explicit endpoint so the dispatcher can cut it into
morsels. A tail strictly beyond the maximum holds no keys.

`as_bool` recognizes empty regions and some representations of the whole domain. A record is
empty if any field is empty, and universal if every field is universal. An `Or` is empty if
every arm is empty, and recognized as universal if one arm is universal. Arms that jointly
cover the domain need not produce `Some(true)`; use `subsumes` for exact containment.

A tagged predicate tests a union value's payload against its tag's predicate, or against `rest`
when the tag is unnamed. A point names one tag. A column names only the tags present in it,
which may be fewer than its extent permits. The default therefore remains part of the predicate:
complementing a finite list of named tags also complements `rest`.

`Predicate::tagged` removes entries equal to `rest` and collapses an empty tag map to `True` or
`False`. A retained `Union` returns `None` from `as_bool`. A constructor that knows every tag of
the domain uses `over_every_tag`, which also recognizes universality over that tag set.
Set operations combine the predicates for every tag named by either operand and combine their
defaults separately.

A tagged `UnionProducer` splits releases by tag and forwards each payload predicate to that tag's
input. It splits a pull the same way: a guard of its keys by tag reaches each arm as what it names
under that arm's tag, an arm it names nothing of is not pulled, and a key guard of any other shape
panics. A guard that names every arm of a union domain whole reads as the universal guard once
closed over the tiling (`TileGuard::closed_over`), since a union predicate does not know the
domain's tags. `TileProducer::release` closes the accumulated guard, so the releases of each arm add
up to the universal guard, and a tagged union closes a pull's guard before splitting it. A flat
union instead forwards the whole predicate over the domain shared by its arms, even when that domain
is itself union-keyed. Prefix construction over union keys is specified under [Componentwise
predicates and prefixes](#componentwise-predicates-and-prefixes).

### Keys that follow the level beneath

A collection level states one of three things about its keys through the level beneath
(`keys_follow_beneath`, a `KeysFollow`):

| State | Meaning |
| --- | --- |
| `Follows` | A key arrives at the level only with a key beneath it, so the level gains no key once the level beneath is complete under every path |
| `DoesNot` | The level can gain a key that no key beneath it brings |
| `Unstated` | The tile states neither; every collection constructor builds this |

A level that follows is complete at every key once the level beneath states every key under every
path complete (`Tile::level_statement`). A level in either other state states only its
`domain_predicate`. `completion_at`, `to_guard`, `complete_keys` and `is_terminal` read a level's
statement through that rule.

A cut first writes each level's statement through the rule into its `domain_predicate`
(`Tile::state_derived`), then narrows the statements to the region kept and keeps the flag: the cut
level beneath no longer states every path, so the flag adds nothing to the cut answer.

A merge unites the two sides' flags (`merged_follow`), since a merge of rows can join collections of
different producers. A side that does not follow keeps the merged level from following, and two
unstated sides leave it unstated. Beside a side that follows, an unstated side holding keys holds
keys its producer stated nothing about, so the merged level does not follow; an unstated side
holding no key adds none and leaves the other side's flag. The rule does not depend on the order of
the sides.

A merge unites what the sides state, as it unites their `domain_predicate`s. Where the merged level
does not follow, a side that follows writes its statement through the rule into the merged
predicate first (`Tile::stated_through_flag`), so the result does not depend on whether a side
states a key through the flag or in its predicate. `MapAggregate` unites its answers' flags and
statements by the same rules (`Stated::union`).

An operator that changes a level without the level beneath writes the level's statement through
the rule into its `domain_predicate` and sets the flag to `DoesNot`, so the level beneath does not
widen the level back. `MapResult` and
`MapResultToConst` replace the values beneath the level, and `MapDomain` replaces a level's values
with its keys; each calls `Tile::unfollow_values_at` before replacing them, which reads the
statement from them.

`Tile::withhold` and `MapResultToConst` reopen paths through `Tile::unstate_down`. Each ancestor
passes its completion to the next level before reopening, so siblings keep their statements.
The last level reopens the selected keys and all their descendants. A map opens live rows before
placing the new values, so it preserves the completion those values supply.

A level's keys follow a collection beneath it, so `validate_tile` rejects `Follows` on a level whose
values are no collection, a record of fields included.

`Converse` sets `Follows` at the outermost level it inverts ([Converse](#converse)). An answer of a
pull beneath the groups' keys states only the input keys it read, so no single answer completes the
groups' level. A reader that unites its answers does: a `Memo` merges them into its cache,
`MapAggregate` unites them in its `Stated`, and a loop's drive reads its source whole. `Zip` reads
each arm's level through the rule, states their meet, and sets `DoesNot` on the level enclosing the
pair, whose values are a record of the arms'.

### Qualified predicates

`Qualified { enclosing, here }` admits a path when `enclosing` admits its prefix and `here`
admits its last key. `enclosing` can itself be qualified. `Predicate::exactly(path)` constructs
a singleton path with one component per level.

An unqualified predicate admits the same key under every enclosing path. That is insufficient
for completeness local to one parent: completing an inner key in one row must not complete
the same key in all other rows. `Or` can contain qualified arms and forwards the full path to
each arm.

`contains_path` tests a path. `contains` takes one key and panics if it encounters a
qualified predicate; the missing prefix cannot be replaced by a conservative `false` without
changing the region being tested. `is_applicable_over` checks a predicate against a sequence of
level extents; `is_applicable_to` checks one extent. The corresponding guard operations are
`TileGuard::covers_path` and `check_from_under`, which retains the extents crossed by codomain
steps.

`Predicate::qualified` returns `False` if either component is empty and returns `here` if
`enclosing` is universal. `split_qualification` returns the two components of a `Qualified`
node, or `(True, self)` for another shape. The operations distribute over `Or` before applying
the [componentwise algebra](#componentwise-predicates-and-prefixes).

### Restating a moved group

A level's `domain_predicate` is relative to its tile's root. Moving a group changes the paths
that its predicates describe. Operators apply the following transformations to retain the
same completeness or release region:

| Move | Restatement |
|------|-------------|
| Take row 𝑟's group out (`Tile::group_at`) | `within(𝑟)`, or `True` where the level above calls 𝑟 complete |
| Place a group under row 𝑟 (`Tile::regroup_beneath`) | `beneath(𝑟)` |
| Attach a column of groups to the rows 𝑅 it stands under | `qualified_by(𝑅)`; `Tile::qualify_codomain_by_keys` for a column under one row's keys |
| Insert a level before a path component | `with_level_inserted` |
| Merge two levels into one keyed by pairs | `with_levels_paired`, and `with_levels_unpaired` for a release handed back |

`Tile::map_level_predicates` traverses the collection chain and record fields.
`TileGuard::map_level_predicates` traverses the levels named by a guard. Omitting the
transformation can attribute completeness to a different row and violate
[The completeness contract](#the-completeness-contract).

### Componentwise predicates and prefixes

A componentwise predicate is a product of regions: a key is admitted when every component is
admitted. `Componentwise` in `tiling/predicate.rs` implements this algebra for record fields
by borrowing their maps, and for the `(enclosing, here)` components of a qualified predicate.
Only the difference staircase sorts record fields by name.

| Operation | Rule |
| --- | --- |
| Intersection | Intersect corresponding components. |
| Pairwise join | Combine into one product when at most one component differs; otherwise retain separate `Or` arms. |
| Difference `A ∖ B` | Union the steps indexed by `i`: use `A[j] ∩ B[j]` before `i`, `A[i] ∖ B[i]` at `i`, and `A[j]` after `i`. |
| Containment of nonempty `B` | Every component of `A` contains the corresponding component of `B`. |

Subtracting every component independently into one product is incorrect: it would discard
`(1, 0)` when subtracting `{1} × {1}`. The difference steps retain it.
`flatten_or` repeatedly joins compatible pairs, which coalesces adjacent rows with the same
remaining components. An incremental union rechecks new, clipped, or merged arms against the
other survivors. Unchanged arms were already normalized against each other. It does not find every possible product representation: three or more
arms can jointly cover one product even when no pair combines.

A record index tests its fields in a fixed order. Each edge covers an interval
between two ordered cuts and selects the suffix for the remaining fields. Boolean, signed and
unsigned integer, and string fields have native cuts. Materialized nested records, tagged
values, and unit use dense slots sorted by their recursive field or tag coordinates. Only
reachable slots survive a set operation, so permuting rows or combining the same batches in
different orders gives the same index. Equal suffixes can share storage. The index survives construction and set operations even when
its fields are independent. A consumer requesting a field split checks independence on demand.

Intersection and subtraction can restrict an index to existing slots. Union can reuse the index
when the other region fits its coordinates. Algebra that needs additional values outside those
coordinates falls back to structural products. Consumers that traverse alternatives also expand
the index into disjoint products. Collection and function values have no ordered coordinate here.

A **prefix** of a lexicographic order is a staircase of componentwise predicates: `≤ (𝑎, 𝑏)` is
`{_0 < 𝑎} ∪ {_0 = 𝑎, _1 ≤ 𝑏}`. `domain_prefix` builds one across levels, one qualified arm per
level, and `Predicate::at_or_below` builds one across a record key's fields. An interval is
never built over record values, so a record prefix uses the field order. A level keyed
by a nested loop's `(outer, inner)` pairs is released as a prefix, and a cartesian product's keys
are stated per field, because its factors grow independently; the two meet under the same rules
as any two componentwise predicates.

A union key is ordered by tag, then payload. Its prefix includes every earlier tag, the
payload prefix at the bound's tag, and no later tag. `at_or_below_in` and `below_in` require
the domain extent to enumerate those earlier tags; `at_or_below` and `below` panic on a union
value. Record fields recurse with their own extents. `domain_prefix_over` supplies each level's
extent, allowing a loop over concatenated collections to release its consumed prefix.

`subsumes` handles collective coverage by testing whether `other ∖ self` is empty when no
individual `Or` arm suffices. `Predicate::intervals` clamps scalar intervals to the value
type's range and normalizes their bounds, returning `False` for the empty set and `True` for
the whole type. For example, a `UInt` interval has lower bound zero; treating `(-∞, 3]` and
`[0, 3]` as distinct regions would give incorrect containment answers.

### Curry levels

A collection tiling is a curried data function `K₀ ⤇ K₁ ⤇ … ⤇ V`, held as one
`Tile::DataFunction` per level. `CurryLevel(n)` addresses the tile `n` levels in: `CurryLevel(0)`
is `K₀`, `CurryLevel(n)` is `Kₙ` grouped by the `n` levels above it, and
`CurryLevel(levels)` is the values every level stands over.

An operator stores its level at construction and uses it for `values_at`, `group_at`,
`per_group`, and `wrap_guard`. Destructuring the root tile instead reads level zero, regardless
of the operator's level. `CurryLevel::enclosing` identifies the level whose keys provide the
rows grouping the selected level. These are not necessarily the root rows: the distinction
first affects an innermost operation in a collection with three levels.

Completeness applies to all descendants of a complete path. `Tile::completion_at` combines
the statements along that path, not just the selected level's `domain_predicate`.
`MapAggregate` needs this combined statement to decide when a group is final. Checking only
the outermost statement can leave a completed inner row unresolved while its enclosing
induction store remains open. The temporal obligations are specified by
[The completeness contract](#the-completeness-contract).

Level-addressed operators use two constructions:

| Change | Construction | Examples |
| --- | --- | --- |
| Replace values without changing enclosing keys | `with_values_at` for the output tiling; `values_at_mut` for the tile. No regrouping is required. | `Zip`, `VariantWrap`, `ExtractFinal`, `MapDomain` |
| Rebuild a collection's keys and groups | Extract with `group_at`; rebuild with `regroup_beneath` or `per_group`. | `UnionOperator`, `Uncurry`, `Converse`, `Product`, `StoreDenseRead` |

`regroup_beneath` requires an empty tile of the rebuilt output level for the case with no
enclosing rows. `per_group` derives it from the output tiling. The outermost level is one
implicit group. Nested levels have one group per enclosing key and require the predicate
transformations in [Restating a moved group](#restating-a-moved-group).

Separate inputs need not contain the same rows or use the same row indices. Multi-input
operators match rows by full path with `Tile::rows_by_path`; a union includes the rows from
all of its arms. A row-reading operator must also use the selected level's enclosing rows,
even if its output construction only replaces values.

### CCL types vs. tilings

A CCL compute function type describes its input and result, not their runtime batching.
For example, a function of type `Int ⇒ Int` can be applied once to a scalar or at each key of
a collection. Operator conversion selects the implementation using the input tiling and the
level at which the function is applied.

The `MapResult` family uses `change_tiling_result` to preserve enclosing collection levels
while changing the result tiling. `zip_arms_at` constructs `MakeRecord` when all compiled arms
are scalar, and `Zip` otherwise, pairing at the supplied level. The operator must preserve any
collection levels inside the arms' values rather than treating them as additional iteration
levels. [A product value is a record of tiles](#a-product-value-is-a-record-of-tiles) specifies
the separate case of a record-valued expression.

A zip converts its input once for the arms that read it. One non-leaf arm reads the input itself,
and two or more read slots of a memoized `FanOut`, so a single reader pays for neither the fan nor
the `Memo`. A leaf arm (a store read) is a source over its own domain and reads none. Without the
`Memo`, the lone arm sees the input's deleted rows and releases the input only when its own consumer
does, so an arm chain that does not hand back what it consumes holds the producer upstream. A
`Transact` writer body reads the driver's slot directly. The writer releases validated attempt
rows, and the body forwards that release to its driver slot.

### A product value is a record of tiles

`build_product` in `operator_conversion.rs` selects product construction by the node's extent.
A record extent produces `MakeRecord` and `Tiling::Record`. Each field retains the tiling of
its compiled term, including any collection levels. `SelectField` projects one of those tiles.

The extent used to check this shape is a bound. A dependent collection inside a
field has the component bounds of its keys, just as in zip fusion. Only the
operand supplies the actual pairs. No operator here iterates their Cartesian
product or infers the presence of a pair from either component alone.

A function extent `𝐷 ⤇ {…}` instead describes a collection of records. Its components are
paired at the level determined by the function type through `zip_arms_named_at`. For example,
the pair `(acc, i)` used by a pointwise binary operation is assembled beneath the levels over
which its components were applied. Using that construction for a record of collections would
change its shape into a collection of records.

A product that ends an element-wise chain does not reach `build_product`. Conversion fuses the
chain into one map, whose values are one column of records, `Tiling::Scalar` of a record extent
([Element-wise chains](../ccl/design/optimization.md#element-wise-chains)).

Fields can complete and release independently. A scalar field can be released while a sibling
collection continues to grow; see [The release contract](#the-release-contract). A field is also
read and notified on its own: a region of a field reaches the record's readers as that part of the
record (`Projection::Fields`), and a selector of another field drops it. Collections
retain the incremental representation described below rather than becoming successive scalar
cells on each delivery.

`RecordField` is distinct from `SelectField`: it projects a materialized record value in a
function's codomain, one row at a time. It requires column values and cannot project a field
that remains an incrementally growing collection tile.

### A collection inside a value stays a tile

An incrementally growing collection is a `Tile::DataFunction`, including when it occurs inside
a record value. Its keys remain addressable by guards and its codomain remains a tile.
Materializing each partial delivery into a `Tile::Scalar` cell would append separate map values
instead of extending one collection.

`Tiling::from_extent` constructs this representation. `Tile::holds_a_level` and
`Tiling::holds_a_level` detect collection levels, including levels inside record fields.
`Extent::holds_a_collection` instead tests the value type and also recognizes a collection
already materialized as a map. `open_collections` opens materialized maps recursively;
`materialize_collections` performs the reverse conversion where a complete value is required.

A keyed edit has a collection level in its answer whenever any argument has one. For example,
inserting a record with a list field into a map held as a column opens the map at its declared
extent before writing the record. The result holds the map and the list as separate levels.

A constant collection opens at its declared extent, just as a stored collection does. In
`𝑀 : String ⤇ (Int ⤇ Int)`, each string key holds a group of integer keys. The empty map has
zero such groups. Both levels are present, so `uncurry` still yields a collection keyed by
`String × Int`.

`Product` preserves collection-valued elements when pairing them with keys: a plain element
and key fit in one column, but an element containing a collection requires a `Tiling::Record`
whose `_0` field retains its levels. `Uncurry` combines two key levels into one pair-keyed level
without materializing their values.

Store writes require materialized values; see
[Where a collection is materialized](#where-a-collection-is-materialized).

### Joining branch results

The result's type supplies the common codomain. Equal layouts stay in place. Collections whose
domains differ are read under the bound the result type gives them, with each value retaining its
keys. The join recurses into record fields and variant payloads. Other differing layouts must
fit in one column. Each arm is restated in the joined layout before its rows are merged.

A disjoint union tags each arm's keys with its declared tag and dispatches releases by that tag.
`new` assigns positional tags; `new_tagged` accepts the feed-site tags a channel declares.
Completion beneath each key uses the same tag. Release is per arm: an incoming
`Predicate::Union` guard splits into per-variant predicates, so one arm can be released in full
while its siblings still produce.

The flat form retains the keys of the selected arm and merges them under the result's declared
domain bound. It keeps no record of which arm delivered a key, so its arms are disjoint by how they
were built: first-match gates, one per conditional for a realized product, distinct tags of one
scrutinee, or a tag the scrutinee's closed type does not carry. A debug build checks the legs'
shapes at operator conversion (`ccl_utils::disjoint_join_gap`). Simplification keeps a `zip` half
that narrows its keys, by `filter_values` or `variant_project`, although the arm reads nothing of
it (`simplify::is_product_beta_window`).

A flat union knows a key is absent once every arm excludes it. The union intersects the arms’
completion statements over full paths, including paths beneath rows that no arm holds. For
example, two arms can exclude key `3` under row `0` while both still await key `4` there. The
statement for `3` holds even if neither arm has delivered row `0`. Only the arm that holds a
key can add to its value, so that arm alone can complete the key.

### A variant's payload stays a tile

A variant whose payload holds a collection is a `Tile::Union`, the sum counterpart of a record of
tiles. It stands over its rows as a record does, and its arms partition them: each arm holds the
rows carrying its tag, ascending, and its payloads as one tile over those rows. A collection payload
is that arm tile's level, so it grows as it arrives. A variant with no collection in any payload
stays a `ColumnValue::Union` column. `Tiling::from_extent` chooses between the two by
`Extent::holds_a_collection`. A union column emits each row once its payload is complete,
including its aggregates and record fields. At level zero the whole payload must be terminal;
under enclosing keys, complete rows emit independently. A later pull carrying only a completion
statement preserves the statement and emits no payload or tag.

`VariantWrap` places its payload, at the level the payload's type names, as the wrapped tag's arm
over every row. Every other arm is present and empty, so the union is total over its tags.
`VariantProject` reads the arm's rows as the projected keys and hands out the arm's tile as their
values, so nothing is copied in either direction. `VariantIs` reads the arms' rows alone.

The operations follow the record's:

- **Merge.** Under a collection the other side's rows follow these, each in the arm of its own
  tag. A whole value is one row, whose two arrivals carry one tag, so that arm's tiles merge whole.
  A row both sides deliver in a keyed merge carries one tag on both sides.
- **Release.** A `TileGuard::Union` names one region per tag, and each arm releases its own
  within its rows. With no level above, an arm named whole is cleared, since a row cannot keep its
  tag without its payload. A row's tag is fixed, so `to_guard` has each arm also name, as whole,
  the rows the other tags carry. A row is released by its key where every arm names it whole,
  which its own arm decides (`lift_union` in `tiling/guard.rs`). A union guard names every tag of
  its tiling. A wrapped payload whose type is a width-subtype of its arm's, such as a reference to
  one cell in an arm holding references to two, lacks tags the arm names. `VariantWrap` widens the
  payload's guard with an empty arm for each such tag (`TileGuard::widened_to`) and narrows a
  release to the payload's tags (`TileGuard::narrowed_to`).
- **Materialization.** `materialize_collections` turns a `Tile::Union` into a union column whose
  arms hold map cells, and `open_collections` opens one back. A store holds each write as one
  value, so a writer's decision is read once it is whole: positions whose decision payload is still
  growing wait for a later pull, and the rest materialize (`whole_decisions` in
  `commit_operator.rs`). A seed is read the same way, once every arm holding its row is whole
  (`is_whole_value`).
- **Branches.** The arm `VariantWrap` wraps keeps its payload's own tiling, a collection over its
  own keys, and the other arms state the bound the declared type gives. A `UnionOperator` merging
  two such branches joins their tilings at that bound inside the union. Width subtypes can
  omit tags: each tag joins only the inputs carrying it. Restatement supplies an empty arm
  for an omitted tag and converts scalar variant columns to arm tiles when another tag holds
  a collection.

A path does not say which tag its row carries, so `TileGuard::covers_path` covers a path under a
union only where every arm covers it.

---

## The producer protocol

A subscription connects one producer to one consumer. `TileOperator::subscribe` constructs
that producer with an intent guard, a consumer notification handle and a `SubscribeContext`.
`FanOut` shares an input through separate slot producers; each slot still has one consumer.

| Call | Contract |
| --- | --- |
| `subscribe(intent, consumer, cx)` | Establish the subscription for the requested region of the output tiling. |
| `Consumer::notify(region, landing)` | Mark cached reads dirty and deliver the region through dispatcher routes. |
| `get(projection)` | Request the current tile for a projection. Tile values cross the edge only through this call. |
| `release(obsolete)` | Permanently relinquish a region; see [The release contract](#the-release-contract). |

A `get` of `MapResultWithSource` may forward its accumulated release to the source it looks values
up in ([Materialized source values](#materialized-source-values)). A source is not an input
producer, so no input receives a release from a `get`.

`get` and `release` are provided `TileProducer` methods around required producer-specific
`get_impl` and `release_impl` methods. The provided `get` reads through `checked_get`. A pull of
part of some rows' values reads those rows whole from `get_impl` (`TileGuard::enclosing_rows`) and
cuts the answer to the projection. A pull of keys at a level the producer does not restate reads
the nearest level it does, and is cut the same way. The wrapper then removes released record
fields, checks the returned tile, records a probe observation and returns the result. `Memo`
answers a part of its rows from its cache, and `Zip` reads only the arm of a field whose pair it
has matched; both override `get` and still read through `checked_get`. `BreakerReader` overrides
`get` to forward to the breaker it reads, whose own `get` applies the checks.

| Check | Build configuration |
| --- | --- |
| Returned tile matches the producer's tiling (`check_from`) | All builds |
| Returned tile contains no data inside `obsolete_guard` | Debug assertions |
| Tile structure passes `validate_tile` | Debug assertions |
| Previously complete paths obey the completeness contract | Debug assertions |

The `release` wrapper checks that the guard matches the tiling in every build, normalizes it,
unions it into `obsolete_guard`, and closes the result over the tiling (`TileGuard::closed_over`).
If the accumulated representation changes, it calls `release_impl` with the normalized argument,
not with the entire accumulated guard. When the closure makes the accumulated guard universal, it
calls `release_impl` with the universal guard instead, which overlaps the pieces released before
it: a `release_impl` reclaims everything only on a universal guard.

The dispatcher polls physical sources and announces newly decided regions through the subscribed
consumer graph. `SourceRegistry` retains source handles for inspection and route retirement.
Source arrivals update cached reads through `Consumer::notify`; placed entries queue pipeline work.
[The notification contract](#the-notification-contract) specifies forwarding and reentrancy.

Projection cuts traverse each arm tile at the union's collection depth. Completeness inside an arm
is restricted to the retained outer paths.

### Projection guards

A projection guard names the part of a producer's tile that a `get` asks for. The producer
returns that part and nothing outside it, and states completeness only for that part.

A projection (`Projection`) is everything, nothing, the keys of one collection level that a
predicate 𝑝 admits (`Projection::Keys`), or a region of a structured value. Records name each
field's region (`Projection::Fields`). A tagged value names a region of each constructor's payload
(`Projection::Arms`), so a group key inside one constructor can be delivered independently.
At the outermost collection level the key projection's guard is `Domain(𝑝)`. At level 𝑛 beneath it, 𝑝
admits whole paths ([Qualified predicates](#qualified-predicates)), and its guard wraps the domain
guard in 𝑛 codomain guards (`CurryLevel::wrap_guard`). Two projections meet at the deeper of their
levels, where a key above is every path beneath it, and a region of every path beneath some keys is
spelled at the level of those keys (`Projection::keys_at`). A record of values has no keys, so a
region of it names each field's part: the projections of the fields it lists, and one projection,
`rest`, for every field it does not list. Its guard is a record guard naming every field of the
tiling. Two projections of fields meet field by field, `rest` with `rest`, so the algebra needs no
field list; a projection naming every field whole is `Everything` only once normalized against the
record's fields (`Projection::over_fields`). Any other guard is a release's shape. Each producer
declares the levels whose keys it restates (`TileProducer::restates`). `Restates::Outermost`, the
default, names the outermost keys only. `Restates::Above(𝑛)` names the outermost keys and the levels
above 𝑛, for a producer that keeps its input's keys above its level 𝑛 and computes the values
beneath them. `Restates::Every` names every level. A producer that declares more than the outermost
keys reads its projection with `TileGuard::projection_for`, and any other with
`TileGuard::projection`. Either panics with the guard on a shape that is no projection or that names
keys at a level the producer does not restate, as [Guard operations are
exact](#guard-operations-are-exact) requires of a restatement with no spelling. A pull at such a
level therefore never reaches `get_impl`. The `get` wrapper pulls the keys above it at the nearest
level the producer restates (`Projection::restated_by`) and cuts the answer to the projection, since
a `get` may pull more than it is asked for. `Tile::restrict_to_paths` cuts a tile at a level beneath
the outermost (`src/interpreter/design-path-projections.md`, "Representation").

Each producer also declares, for each input, the deepest level a pull at the keys of level 𝑛 pulls
that input at, or a whole read (`TileProducer::input_level`). The declaration is monotone in 𝑛. A
debug build checks every pull against it in the `get` wrapper (`check_input_level`): no input is
pulled beneath its declared level, and an input declared read whole is pulled whole. A pull may stop
above the declaration, as `Uncurry` does for pairs named by their first component alone. The check
runs on the widened pull, so an input that does not restate the declared level passes it.

- **The answer.** `Tile::restrict_to_keys` keeps the outermost keys 𝑝 admits, each with the value
  under it, and intersects the tile's `domain_predicate` with 𝑝. A group is whole under its key. A
  producer asked for part of its keys says nothing about the rest.
- **The input.** An operator whose outermost keys are its input's forwards 𝑝 to the input, so the
  input produces only that part. Its answer is built from the input's, so it does not cut, and it
  equals the whole answer cut to 𝑝. An operator that builds its answer from anything else cuts:
  accumulators held across pulls (`MapAggregate`), arms already released (`UnionOperator`), or a
  cache read at a wider region (`Memo`, and the `FanOutSlot` of a cyclic fan-out). An operator whose
  output keys are not its input's keys, such as a `Converse` pulled at its values, pulls the input
  in full and cuts its own output. An operator that cannot restate 𝑝 for an input pulls the input in
  full and still cuts its output: pulling more is sound for a `get`, where a release that names more
  is not.
- **Completeness between pulls.** The completeness contract compares a producer's answers inside the
  region pulled, and a pull of one projection states completeness over its keys only, so a pull of
  another region withdraws nothing it said of the first. The debug check keeps the last statement of
  each region, and a pull at keys drops from it the rows released since.
- **Check.** A debug build's `TileProducer::get` compares each answer with the projection it was
  asked for (`Tile::within`) and panics on a key the projection omits, on any cell where the
  projection names nothing, and on a pull for keys that a non-collection answers. It panics too on
  completeness stated outside what `Tile::restrict_to` leaves stated, at any level: a key stated
  complete with no row is stated absent, and an answer states absence only of keys the pull names. A
  producer that answers whole fails the check at its first pull for keys.

Each operator answers a projection as its row of this table states.

| Operator | Projection |
| --- | --- |
| `IterateExtent` | A finite range is cut to the admitted interval before it is rendered. Live record extents form the requested product from retained dimension keys. Other extents render whole and are cut after. |
| `Constant` | A collection constant answers the admitted keys at any level (`Restates::Every`), since it holds its whole tile. A scalar constant answers the whole value or nothing. |
| `MapResult` | A keyed input is pulled at the projection; a scalar input is read whole. A collection function is read at the outermost keys named by the actual arguments, including arguments beneath nested input levels. Where the input's values are its keys and the arguments stand at the first level, the projection reaches the function directly and those keys are released with the input's. Other lookups retain function keys because later input rows may reference them again. A scalar function is read whole. Beneath the outermost keys the input projection must be above the level the function applies at (`Restates::Above`). |
| `MaterializeValue` | Pulls the enclosing rows whole, materializes complete values, and cuts its answer to the projection. Restates the levels above the materialized value. |
| `MapResultToConst` | A collection input is pulled at the projection where the constant applies one level in or deeper. At the outermost level the constant replaces the whole input, so the input is read whole. The constant is read whole, since every row reads all of it. A projection beneath the outermost keys is answered above the constant's level (`Restates::Above`), and one at or beneath it panics. |
| `MapResultWithSource` | The input is pulled at the projection through its value level (`Restates::Above`). Levels opened inside a source value have no corresponding input level. A morsel reads only its own source keys. |
| `RecordWrap` | The input is pulled at the projection, which beneath the outermost keys is one above the wrapped level (`Restates::Above`). |
| `SelectField` | A stream of records is pulled at the projection, which beneath the outermost keys is one above the record's level (`Restates::Above`). A product of collections is pulled at the projection as the part of the selected field it names (`Projection::of_field`), and the selected field is cut. Releasing enclosing keys releases those records only; partial cell releases retain collection-valued sibling fields for later rows, while unused keyless fields can be released whole. A bare product releases unused fields whole. A breaker's final guard names each key under which a cell is still held ([Differences of nested guards](design-path-projections.md#differences-of-nested-guards)). |
| `Zip` | Every arm is pulled at the projection, since the arms share the pair's keys. The pair is complete only where every arm is. A projection beneath the outermost keys is answered above the record's level (`Restates::Above`). |
| `MakeRecord` | A record of values has no keys: the projection names each field's part, and each operand is pulled at its field's part. A field it names nothing of is not pulled. A guard naming keys panics. |
| `VariantWrap` | A payload stream is pulled at the projection. A payload that is itself a collection becomes one union column and is read whole. A projection beneath the outermost keys is answered above the wrapped level (`Restates::Above`). |
| `VariantProject` | A union stream is pulled at the projection. A bare union has no keys of its own, so it is read whole and its positions are cut. |
| `VariantIs` | A union stream is pulled at the projection, since every key in is a key out. A bare union has no keys of its own, so it is read whole and its positions are cut. |
| `Filter` | A predicate or input that is a collection is pulled at the projection, since they share the keys of the level the mask names. A side that is not a collection is read whole. With a collection predicate it takes a projection at any level down to the masked one (`Restates::Above`). The predicate holds no level beneath that one. With a function predicate, which masks the outermost keys, it takes a projection at any level (`Restates::Every`). A predicate over the input's own values has no second stream: the input is pulled at the projection, and the filter takes a projection at any level down to the masked one (`Restates::Above`). |
| `Restrict` | The predicate is pulled at the projection, since the restricted domain is the predicate's keys that pass. |
| `MapDomain` | The input is pulled at the projection, since every level's keys stand. |
| `Uncurry` | Above the pairs the input is pulled at the projection. At and beneath them a pair is its outer key with its inner key on the next input level, so the input is pulled one level deeper, at the paths the pairs spell; pairs named by their first component alone are pulled at the outer keys. |
| `Product` | Both sides are pulled at the projection, since they are aligned row for row. The outer side has no paired level, so a projection at or beneath it pulls both sides at the rows its paths run through (`Projection::above`), and the pairs are cut. |
| `Converse` | Every level is restated (`Restates::Every`). A projection of the input's keys one level beneath the inverted one under every value pulls the input at those keys ([Converse](#converse)). Otherwise, beneath standing levels the input is pulled at the standing keys the projection names (`Projection::above`), and inverting the outermost collection reads the whole input; the groups are cut to the projection, and the rows of a group the projection does not name stay unreleased at the input. |
| `FanOutSlot` | Pulls the shared input at its own projection and cuts its answer to it. A producer states completeness only for the region it returns, so slots at different regions each pull the one input at their own and a pull of one region retracts nothing it said of another (the debug check compares the last output inside the region pulled). A cyclic fan-out reads its input whole, because a sibling that re-enters mid-pull is answered from the cache of the last completed pull, which has to cover whatever region that sibling asks for. A projection beneath the outermost keys is read and cut as one of the outermost keys is. |
| `Memo` | Reads its input at the projection and caches what it read; a pull over a region it has read answers from the cache cut to the projection, and a region it has not read reaches the input however quiet the input has been. The regions it has read and must read again are projections at any level, so a projection beneath the outermost keys is read and cached as one of the outermost keys is. |
| `UnionOperator` | A flat union sends the projection to every arm; a tagged union routes it by tag, preserving enclosing paths for projections beneath the outermost keys. Each arm is read at the projection, and the combined answer is cut to the requested projection. An arm named by no key is not read. A fully released arm contributes an empty tile stating its outermost keys complete. |
| `CheckedLookup` | Pulls the input at the query positions named by the projection (`Restates::Above`). A shared collection is read whole. The projection within an option's payload cuts the answer after lookup. |
| `ExtractFinal` | Admits `Everything` and `Nothing`. The last position of a stream is not known before the stream ends, so the source is read whole, and the one value or collection it yields is released whole. A key projection panics, a collection-valued final position included. |
| `PermuteRecordDomain` | Reads its input whole and cuts the answer to the projection over the permuted keys: a region of record keys is componentwise, and the input's fields are renamed, so the projection is not forwarded. |
| `FlattenTupleDomain` | Reads its input whole and cuts the answer to the projection over the flat keys, as `PermuteRecordDomain` does: the nested keys are restated flat, so the projection is not forwarded. |
| `Lookup` | Reads the projected `(key, collection)` rows and looks up each key in its row's collection. The answer keeps the input's keys above those rows (`Restates::Above`). |
| `Aggregate` | Admits `Everything` and `Nothing`: the accumulator has no keys, and the input is read whole whatever the consumer asks. A key projection panics. |
| `ExtractAggregate` | Admits `Everything` and `Nothing`: one extracted value has no keys. A key projection panics. |
| `MapAggregate` | Pulls the input at the projection, at any level (`Restates::Every`), and cuts the answer to it: the answer is built from every accumulator held, including those of keys pulled earlier, and from what every pull's answer stated, and each group beneath a key is whole. |
| `MapExtractAggregate` | Pulls the input at the projection, at any level of the input (`Restates::Above`). The answer keeps the input's keys, and only unfinished groups drop. The terminal mask applies at the input's innermost level. Extraction can expose collection levels inside the accumulator; their completion statements are qualified by the finished groups' paths, preserving the input's enclosing statements. |

### Producer attribution and probes

Each `subscribe` returns one producer attributed to the operator that constructs it.
`ProducerBase::new` records the operator's `node_id` and the subscribe context's `ProbeSlot`.
Input producers are constructed by their own operators' subscriptions.

A breaking operator subscribes one concrete producer in a shared breaker cell and returns a
forwarding reader. The planner obtains the same cell through a weak handle in `ProducerBase`.
`get` and `release` reach that producer through the reader; dispatcher consumes reach it directly.
The reader owns no cached tiles or probe. Its input visitor exposes the concrete producer once,
so planning and graph inspection retain the breaker's input contracts. A kept subscription keeps
its cell across reload; rebuilding the subscription allocates a fresh one.

Probe keys are `(node_id, producer_id)`. `alloc_id` counts by producer display name, so two
producer types built for one operator could collide; `ProbeTable` checks conflicting names
with a debug assertion. Observations are rendered with a row limit after `get_impl` and the
wrapper checks, without changing the tile returned to the consumer. No probe-table borrow is
held across `get_impl`, whose upstream pulls may use the same table.

An empty probe slot records nothing. Connection lifetime is specified by
[Probing follows the live route](../inspector_model/design.md#probing-follows-the-live-route).
Dropping a producer detaches its probe. The rendered frame is specified by
[The live model is a separate path](../inspector_model/design.md#the-live-model-is-a-separate-path).

## The release contract

`Restrict` and `MapDomain` copy a position key into the output value. Callers release whole
positions at any shared collection level. Both operators forward these releases to their input.
A field selector forwards a finished position unchanged for any record input.
A release of a field inside the copied value fails before any part of the release reaches the input.

`MapExtractAggregate` forwards releases of whole groups. A consumer can also release a
scalar field of an extracted record. The shared read wrapper omits that field on subsequent
reads. An attempt to release an item inside an extracted collection fails at the extractor.

After `release(𝑅)`, the consumer must not request data in 𝑅 again and the producer must not
return it. Subsequent pulls remain valid outside the accumulated obsolete region. After a
universal release, every subsequent result must be empty.

Release permits reclamation and prevents duplicate delivery. Under scalar values a repeated
collection key stays as two entries, which `validate_tile` reports in debug builds. A top-level
scalar column has implicit positions and appends the second cell. The producer wrapper checks
for returned released data in debug builds, but the contract applies in every build.
An operator must also forward the releases permitted by its input
usage. `FanOut` forwards the intersection of its slots' releases; a slot that retains a
region prevents the shared input from reclaiming it.

A producer that drops the rows its input answered deleted keeps no record of them, so the same
release replayed onto a fresh instance reaches its inputs the same (`assert_release_replays`).
`compact_answer` drops the rows. The answer states each of them complete, or the input withholds it
([A deleted row is stated complete or withheld](#a-deleted-row-is-stated-complete-or-withheld)).
The output keeps the statement, the consumer's `Tile::to_guard` names the row, and the producer's
ordinary translation forwards that release. A `Zip` meets its arms' statements, so it also states
complete each row an arm rejected that the zip did not release to that arm: the pair never holds
that row, and the meet would leave it stated nowhere when another arm does not state it.

`CheckedLookup` is the exception. Its collection leg is read whole on every pull and has no keys in
common with the output, so no consumer's release names a collection row. The lookup releases the
collection only once the keys' release is universal. Until then, the operators upstream of the
first filter in the chain that rejects a collection row hold that row with the collection's live
rows. The bound is the size of that filter's input, for the lifetime of the key stream. For a
selective filter over a source that frees rows on release, that input is larger than the
collection. Releasing the rejected rows sooner would take a record of what was read, the state the
paragraph above removes, or a read of the collection during a release.

`release_impl` must honor or reject the incoming guard. A subscription that owns a release
allocates its local record on first use. A forwarding operator reports the input’s release
in output coordinates. Its ordinary read can use the tile that the input already filtered.
In debug builds a subscription checks its reported release against the cumulative output releases,
including the release inherited on subscription and permanently deleted output keys. It records
a request before forwarding and samples the reported guard before checking the authorization.
Active probes can also ask for the reported release. Operators that only
support whole-value release use `TileGuard::expect_universal_or_empty` to reject partial guards
at release time, even if no subsequent pull would exercise the `get` postcondition.

`VariantIs` forwards released keys to its input. For a bare union, releasing the Boolean
releases the entire union. In both cases the input owns the release record. A pull overlapping
forwarding can still see the data until the input records the release. A pull started after
the release returns omits it.

`Uncurry` forwards a released pair `(customer, order)` to the input as that order under that
customer. It reports the input's released region in pair coordinates. A read of the whole
customer therefore omits the released pair, and the same order key under another customer
remains available.

`Filter` reports its data input's release. A collection-valued predicate keeps the mask for
a row until the data releases the row whole. A predicate over the input's own values holds
nothing, so only the input is released. `RecordWrap` reports the same enclosing keys as
its input and wraps releases beneath those keys in its one field.

A key-preserving transform can forward an entire position even when it computes that
position’s value. A release inside the computed value belongs to the transform if the
input still needs the original key or accumulator. A store reader likewise retains a
partial value release and forwards reclamation only for complete store positions.

A projected union arm can forward a release in its payload’s coordinates when the
input has the same layout. For a keyed union the upstream guard must also be expressible
as a projection. Otherwise the projection remembers the partial release when rebuilding
its output. A flat union reports a key released once every input subscription has released it.

A scalar, finished accumulator, or closed store field can be released at its enclosing row
while sibling fields are still live. `Tile::to_guard` names each ready field, and
`Tile::Record::absent` records its absence
without removing the row. A producer may reconstruct the row from inputs released only by
whole key; the `get` wrapper removes those previously released field cells before returning
it. `Zip` also preserves a row with an absent field when that field's input has already
released its cell.

A flat `Zip` forwards a field release only at pairs it has emitted. A field released at unpaired
rows stays upstream until the pair can be assembled; the zip removes those fields from its own
output. Beneath a standing level a `Zip` tracks no emitted keys, so it holds every field release
until the whole pair is released. Whole-pair releases reach every arm. The row-presence and
emitted-key tracking drops a pair once it is released whole, including when accumulated field
releases together cover the pair, and drops a row an arm deletes where the zip gives the row back
to that arm.

A `Zip` input whose values hold a level releases a key only where the zip's output released it.
Such an input keeps its rows open itself, so one whose whole value a reader released, a field
`SelectField` does not read, still holds the keys later rows pair on. In canonical form that
whole value names the key, so `Zip` keeps the key back from the input and removes the released
value from its own output. This applies at every standing level: a guard normalized to an
ancestor's keys is descended to the paired keys before limiting it to the output's released
paths. Releasing an enclosing key releases every paired key below it.

### Guard operations are exact

Guard algebra is exact. `intersect`, `union`, `flatten_or`, and guard restatements must preserve
the specified region. An unrepresentable result requires a new representation; until it is
implemented, the operation must fail rather than return an approximation.

An understated result can prevent upstream reclamation; an overstated result can discard data
still needed by a reader. Subsequent unions, intersections and release-growth comparisons use
the returned representation, so neither error is confined to one call.

A consumer may choose to release less than it has consumed only if it can accept that data
again. That choice does not permit an implementation to approximate a requested guard operation.
For the caching case, see
[A `Memo` releases everything it takes](#a-memo-releases-everything-it-takes).

### A `Memo` releases everything it takes

`Memo` releases everything it merges, with `to_guard`
([The release contract](#the-release-contract)). It obtains that guard before compaction, then
releases the region upstream. An open collection group can grow after the memo releases its
completed fields. An unfinished accumulator or live store in a keyed record stays with its producer
until that field finishes. The memo then copies the finished snapshot once. Each store row retains
its own closure and seed. A debug check uses `holds_a_plain_value` to reject an input whose release
would leave ordinary values available for duplicate delivery.

`to_guard` includes complete keys by full path and scalar cells at their enclosing rows, including
cells whose enclosing key is still open. A nested tile whose held keys form a prefix is released as
one staircase (`domain_prefix`) and, at each level whose statement calls keys complete above the
last key held, an arm naming those keys. For such a tile the guard names exactly what the statement
makes releasable, and its size grows with the tile's depth, not with the keys it holds. A statement
that is itself a prefix reaching above the last key held ends the staircase at its greatest key
instead of adding an arm. A last key the statement calls whole, or whose group's statement calls
every key complete, ends the staircase at that key. A tile whose held keys form no prefix is
released key by key (`Tile::held_guard`). At a nested level that guard names each key held and each
key the level's statement calls complete under a row the tile holds, both by whole path, so a key
stated absent under an open row is released at that row. Every statement the tile carries, at every
level and in every field of a record, is also named as it is spelled under rows the tile does not
hold (`Tile::statements_guard`), and a debug build checks that `to_guard` subsumes them
(`TileGuard::subsumes`). Below the root the guard names them by construction, so the check binds the
root's statement against the held keys' guard. A part qualified by whole paths names its rows, so it
releases nothing under any other. A part unqualified at a level above states its keys complete under
every row there, those not yet delivered included, so it is named under every one: an inverse states
its input's keys so, since each stands beneath one value ([Converse](#converse)). Three tiles whose
held keys form a prefix still take that path: a last key whose group holds nothing, an earlier key
whose own group's statement calls every key complete, and a statement about the keys beneath an
enclosing key the tile does not hold. The guard names all three exactly, the third by path. A memo
answers every pull from its cache and reads its input only in `consume_impl` ([Memo](#memo)).

At a nested level, the statement supplies completed members and known absences. Held-key guard
construction excludes members already covered by that row's statement before qualifying the
remainder. The union names the same exact region while avoiding one qualified held-key predicate
per group where a shared statement already covers those members.

### What a producer holds

`TileProducer::state_info` reports values retained by that producer between pulls, excluding
its inputs' state. Counts include cached cells (`Tile::cell_count`), accumulators, store bases,
changelog entries, decided positions and driver-window rows. A stateless producer returns zero.
`inspect` attaches the count to the producer's node for retention measurements.

The unit is values, not bytes. Retention that grows with execution length despite bounded live
data indicates unreclaimed state; `a_long_nest_holds_the_same_store_state_at_any_length` tests
this property for nested stores.

## The completeness contract

A level's `domain_predicate` declares complete paths, including paths beneath rows that have
not arrived. A complete path cannot gain keys or change values. Its descendants are complete
at every depth; see [Curry levels](#curry-levels). A statement limited to particular enclosing
rows must name them with [qualified predicates](#qualified-predicates).

Release permits removal of completed data and withdrawal of the corresponding completeness
statement. It does not permit new content beneath that path. A consumer needing completeness
information after release must retain that information itself.

In debug builds, `TileProducer::get` compares consecutive outputs through
`completeness_violation`. It checks that:

1. Previously complete regions remain complete, except where released.
2. Previously present keys and values beneath complete paths remain unchanged, or are absent
   because they were released.
3. No new key or value appears beneath a previously complete path.

Each check reads a level's statement through
[Keys that follow the level beneath](#keys-that-follow-the-level-beneath).

A violation panics with the producer tree. The diagnostic ends a branch at a producer whose
lock is unavailable. Store checks cover both semantic reads at decided positions and the
component collections: bases, frontiers, changelogs and decided positions.
Frontiers must not move backward. Store release guards name sequencing positions.

For output assembled from multiple inputs, completeness requires all contributing inputs to
be complete. `Zip`, unions and pairing operators therefore intersect their statements.
A fully released union arm contributes an empty tile with `True` completeness and imposes
no further restriction.

A record row is complete once all its fields are, so a field read alone can be complete earlier.
A plain value, a scalar or a record of scalars, is complete once held, which is what the release
contract releases (`Tile::to_guard`). Where the field `SelectField` selects is plain, the selector
states complete each row it holds whose cells of that field have arrived
(`Tile::state_held_values_complete`). A row stays open while the field's scalar column, or a column
of a record field, has not arrived. The selector states only the rows it holds: that no further row
arrives is the input's statement of its keys, so over an outer live source the selected collection
stays open until that source's rows are complete.

A held path is complete where its value is complete (`Tile::rows_complete`). A scalar is complete
once held, an accumulator once terminal, and a store once its domain is closed. A record row is
complete once every field has arrived and is complete, including fields that completed in separate
deliveries. A collection value is complete once its level states every key beneath the path, apart
from held keys whose values are complete. Unless its keys follow the level beneath
([Keys that follow the level beneath](#keys-that-follow-the-level-beneath)), a statement at a deeper
level does not complete it: the collection can still gain a key whose group is empty. The release
guard does not decide completeness. It names a value whole once everything beneath it is
releasable ([Guard normalization](#guard-normalization)), and a releasable value can still grow.

A consumer asks `Tile::complete_paths_at` for the union of stated paths and held paths whose
values are complete. `complete_keys` gives the outermost predicate, and `complete_key_set`
answers the same question one key at a time. `completion_at` reads the explicit statements,
including statements inherited from enclosing levels.

When an operator places a collection-valued payload beneath keys, `replace_values_at` records
the paths the new payload completes. A merge records that evidence on the incoming delivery.
A row can also become complete through the combination of two deliveries. On ordinary tiles
the values carry that evidence until `remove_guarded` records it before release, including
inside record fields and variant arms.

Memo records completion of collection-valued rows during append, while it holds the cache
write lock. When an item closes a collection field, the other fields already held can finish
the record. A statement alone can do the same. A reader of the whole row can therefore use
`completion_at` immediately. Releasing cached values preserves those statements without
walking the cache again to discover them.

## The notification contract

`Consumer::notify(region, landing)` announces a region and marks cached reads of that region
dirty. `Arrivals` records delivered notifications before forwarding them. Planning probes and
route walks pass a region through the same `notify` into a landing that records where it arrives
(`Landing::probe`, `Landing::route`), without changing caches or executing reads.

A placed pipeline entry queues the announced work and ends propagation. An unplaced entry inside
another scheduled pipeline forwards the notification to that pipeline's caches. Operators restate
the region in their output's keys or widen it to `Everything` when no exact restatement is known.
Repeated notifications are delivered; the dispatcher deduplicates queued regions. No gate or
wakeup queue participates in execution. A notification that reenters a consumer is a cycle error.
Stores close cycles by publishing snapshots through their fan-out.

`notify` takes `&self`, and a delivery takes no lock on the consumer it notifies. A consumer that
records state, as `Arrivals` and a sink's placement do, holds its own lock only for that read or
write and releases it before it notifies another consumer. A landing therefore holds no lock while
it passes from one consumer to the next, and two threads can notify one consumer at once. Re-entry
is detected per thread: `notify_shared` marks a `SharedConsumer` as being notified on the current
thread, and a notification that reaches a marked consumer calls `Landing::reentered` instead of
notifying it.

Direct reads schedule no continuation. Dispatcher morsels advance execution.
`release` declares which values a reader no longer needs; it does not announce new input.

A store also announces the keys whose writers have all finished. Final-read routes declare the
keys they require. The dispatcher admits a receiver only once every required key is complete.

**Inputs with shared keys.** A change to either input of a filter wakes the reader at the
affected keys. The reader can find a mask before the corresponding value arrives. It takes
the rows the filter can answer and leaves undecided keys open for a later pull. A lookup or
map that reads one operand whole wakes every row when that operand changes.

Each arm of a `Zip` announces the rows a change touches. An item in one field can supply the
last missing input of a row, so the notification names the row even when only one item changed.
A reader can still request one field of a row it has already read.

**Reading a product.** `MakeRecord` announces each field's region as it arrives. When
`MapResult` reads the product whole, a change to any field can wake it. The map selects
readable arguments from the returned tile. For example, addition produces no result until
both operands are available. Repeated deliveries of one operand leave the other open.

A flat union forwards each arm's region to every reader. The region identifies keys whose
values or completion may have changed. The reader pulls the tile to determine what it can use
and release. A complete row in one arm suffices because the arms are disjoint. A missing key
remains open until every arm rules it out. A later delivery can wake the reader at the same key.

**Forwarding.** An operator keeps an input's keys, forwarding its region unchanged, only if its row
of the "Projection guards" table pulls that input at the projection and the input's keys are the
operator's own output keys: a region of changed input keys is then a region of possibly changed
output keys, and a changed completeness statement at a key is a change at that key. A tagged union
restates an arm's region as the same paths with the outermost key under the arm's tag
(`forwarding_consumer_tagging`), since its outermost keys are its arms' keys by tag. An operator
that re-keys otherwise, or reads an input whole, sends `Everything` for that input, since it cannot
say which of its own keys changed.
`MapResult`'s function operand is pulled at the projection where the input's values are its keys,
and still widens: its keys are the values looked up, not the result's keys. A producer with no keys
of its own notifies `Everything` whatever it is read through. Where a row depends on the input's
shape, the operator decides from its tiling when it subscribes, as its `get_impl` does when it
pulls.

| Operator | Input | Notification | Reason |
| --- | --- | --- | --- |
| `MapResult` | the input | keeps if applied one level in to a collection, else widens | A keyed input is pulled at the projection; applied at the outermost level or to a scalar, the function's keys are the result's. |
| `MaterializeValue` | the input | restates to enclosing rows | A changed part of a value requires another whole-row read. |
| `MapResult` | the function operand | widens, but keeps for a lookup at its rows' own keys | Its keys are the values looked up, not the result's keys. Where the input's values equal the keys of the level above the one the function applies at, a key of the operand names the rows whose last key it is. The input states that equality (`TileOperator::result_correlation`), and a field of record values states it field by field (`TileOperator::field_correlation`), as a `Product` pair's second field equals the key it pairs. |
| `MapResultToConst` | the input | keeps where the constant applies one level in or deeper to a collection, widens at the outermost level or for a scalar | At the outermost level the constant replaces the whole input, so the output's keys are the constant's. |
| `MapResultToConst` | the constant | widens | Every row reads all of it. |
| `MapResultWithSource` | the input | keeps | Pulled at the projection, so its keys are the output's. |
| `RecordWrap`, `MapDomain`, `Restrict` | the input, the predicate | keeps | Pulled at the projection; a restricted domain is the predicate's keys that pass. |
| `SelectField` | the input | keeps for a stream of records, and for a product of collections keeps the selected field's part of a region and drops a region naming none of it (`notifications::selecting_field`) | A region of another field says nothing of the selected one. |
| `VariantWrap` | the payload | keeps where the result is a collection (applied at level 1 or beyond), widens at level 0 | The values at the level become one union column, which has no keys of its own at level 0. |
| `VariantProject`, `VariantIs` | the input | keeps for a stream, widens for a bare union | A bare union has no keys of its own. |
| `Zip` | every arm | widens at level 0, names enclosing rows below it | Any arm can complete a row. |
| `Product` | both sides | names pairs | A delivery pairs with the keys the other side has delivered. |
| `MakeRecord` | every field | restates the field's region (`notifications::fielding`) | A record of values has no keys, so a region of it names it field by field. |
| `Filter` | the predicate, the input | keeps for a side that is a collection, else widens | A collection side shares the mask's keys; the other is read whole. A predicate over the input's own values is no input, so the input's notifications are the filter's. |
| `Uncurry` | the input | restates | A region at or beneath the paired level names the pairs it heads, a region of outer keys every pair whose first field they are. |
| `Converse` | the input | keeps the standing keys, and restates the inverted level's keys one level in, beneath every value (`notifications::one_level_in`) | Each input key stands beneath exactly one value. |
| `UnionOperator` | every arm | keeps for a flat union, restates under the arm's tag for a tagged one | Flat arms are disjoint slices of one collection; a tagged union keys an arm's rows by the arm's keys under its tag, and `Everything` of an arm is every key under that tag. A region beneath the outermost keys keeps its path, its outermost key under the tag. |
| `CheckedLookup` | a stream of keys, or the pairs | keeps | Each answer sits at its key's position. |
| `CheckedLookup` | one key | widens | One key has no keys to project. |
| `CheckedLookup` | the collection | widens | Every key is answered against all of it. |
| `Memo` | the input | keeps | Read at the projection, and its keys are the input's. |
| `FanOutSlot` | the shared input | keeps | The fan-out forwards every notification to every live slot. |
| `ExtractFinal` | the input | widens | Read whole; the keys are the last position. |
| `PermuteRecordDomain`, `FlattenTupleDomain` | the input | restates | The keys are the input's with their fields renamed or spliced, so a region of the input's keys is the same keys renamed or spliced. |
| `Aggregate`, `ExtractAggregate` | the input | widens | The accumulator has no keys. |
| `ReplyRead` | the reply output | keeps | The store publishes exact item positions separately for each tap. |
| `MapAggregate`, `MapExtractAggregate` | the input | keeps | The groups keep the input's outermost keys. |
| Stores, recurrences and the commit operators (`commit_operator.rs`) | every input | widens | A recurrence re-keys its inputs by its own positions. |

A `Memo` reads its input only in `consume_impl`, at the guard its pipeline consumes, and every
pull answers from its cached tile. Its input's notifications reach its pipeline's entry, which
queues the consume. Notifications perform no reads and no sink effects.

A store publishes fired replies with the accepted decision. Readers subscribe to the tap
by item. A skipped reply contributes completion without a value.
The tap closes when the writer finishes, even if the last item fires nothing.

A sink's entry queues work in its dispatcher pipeline. `SinkConsumer::complete` reconciles
terminal output and signals completion after every pipeline finishes.

## Pipeline breakers

A pipeline breaker is the end of a pipeline: it consumes the pipeline's morsels into state of
its own. `Breaker` (`src/interpreter/tile_operators/mod.rs`) is what the dispatcher drives:
`consume_impl`, `input_tiling`, `input_released`, `inputs`, `as_producer` and `finish`. A breaker
consumes one input per pipeline it is the breaker of: `inputs` answers how many, one but for a
transaction store, which consumes one per writer. `consume_impl`, `input_tiling` and
`input_released` name the input (`InputId`). A breaker that other pipelines read is also a producer,
which answers pulls from that state: `BreakingProducer`, a subtrait of `TileProducer` and `Breaker`,
adds `complete`, `morsels`, `pushes_while_consuming` and `entry_placement`,
the placement of the entry at an input, which a planner sets to that input's pipeline. Its
`as_producer` answers itself, and the driver's push after each consume and `Breaker`'s default
`finish` push through that producer. A sink's breaker is no producer, so its `as_producer` answers
`None`: no pipeline reads it, and it holds, offers and pushes nothing.

A breaker represents its state as bytes for recovery. `Checkpointed::checkpoint` encodes the state
and `Checkpointed::restore` installs it in the corresponding breaker of a fresh graph.

| Call | What it does |
|---|---|
| `consume_impl(input, guard)` | Pulls the input `input` at `guard`, a guard of the tiling the input answers, merges the answer into the breaker's state, and releases the input at the guard the answer states once it has taken delivery of the answer. The caller handles no tile. |
| `as_producer()` | The breaker as a `BreakingProducer`, or `None` for a breaker that is no producer. |
| `finish(input, pushes)` | Finishes once the pipeline has consumed every morsel and nothing more can be queued for it, the breaker's last call. The default pushes, through `as_producer`, what the breaker holds and no push named before, in morsels of its outermost keys, through its consumer to the pipelines that read it; a breaker that is no producer pushes nothing. An empty guard pushes nothing. It wakes no one. |
| `morsels(guard, rows)` | Partitions a pushed guard, targeting `rows` held keys where the shape supports cutting. Other shapes remain whole. |
| `pushes_while_consuming()` | Whether newly complete output may be published after each consume rather than waiting for the pipeline to finish. The default answers `true`. |
| `get_impl(guard)` | A placed breaker answers from the state `consume_impl` built and pulls nothing. An inline breaker may read its input within the containing pipeline. A debug build's `get` wrapper panics on a pull that starts while a breaker answering from its state is the innermost pull in progress (`TileProducer::answers_from_state`). |

An operator that consumes its input into state of its own is a breaker. One that answers pulls from
that state is a producer. A sink subscription implements `Breaker` directly. Its
`SinkConsumer` delivers each named output to its sink. A finite `main` merges tiles into a
single ordered answer. A live `main` sends tiles as they arrive and sends a final completion
only when none of those deliveries was terminal. The planner assigns each breaker it drives a pipeline. Its reads
answer held state, including an empty answer before its first consume. Operators kept inside
another pipeline read their inputs within that pipeline's execution.

After a consume and at finish, the dispatcher reserves the part of the completion guard that
earlier pushes have yet to name. A release removes rows from the state and preserves the
statement of the tile. The dispatcher subtracts releases from the new region before delivery
([Reading each row once](design-dispatcher.md#reading-each-row-once)). `guard_minus`
(`tile_operators/mod.rs`) spells it for guards of a collection's outermost keys, of a scalar and of
an aggregation, none of them qualified by an enclosing path, and for a record of such guards field
by field. Two guards of a collection's keys at any levels differ as their projections do: a release
up to the path `(𝑘, 𝑗)` leaves the paths past 𝑗 in row 𝑘. Even when 𝑗 is the last position,
`for_delivery` preserves this suffix to signal the end of the row. A difference with no exact
spelling panics.

### Memo

A memo answers every pull from its cache. `consume_impl` reads its input at the morsel's guard,
inserts each new keyed value once, and releases the region the answer states complete. An open
parent can gain new children. Debug builds check that each completed key receives a payload only
once, even across deliveries. A close can extend the completion statement without adding a value. A
consume entirely within an already released region reads nothing. After releasing its input,
each worker contributes the region it added to the cache. A peer can finish first, so either
contribution may arrive first. There is no notification gate or deferred wakeup queue.

### Aggregate

A consuming `Aggregate` folds the rows its input answers at the guard into the accumulator, which is
final when the input has been released whole and holds the one value until the consumer releases the
output. A consume at part of the input folds that part once: the input releases what it answered and
does not answer it again. Its guards are `Aggregation` guards, which are all or nothing. `complete`
names the accumulator only once it is final, when the input has been released whole, so no guard
names a partial aggregation. `finish` panics where the output is unreleased and the input has not
been released whole, because no later consume completes the accumulator.

### ExtractAggregate

A consuming `ExtractAggregate` pulls its input, an aggregation, at the guard and extracts the value
once the aggregation is terminal. A terminal aggregation states all of itself releasable and is
released; a partial one states nothing releasable, so it is left in place for the next consume and
the extraction holds nothing. The value is final once the input has been released whole, and stays
until the consumer releases the output.

### MapAggregate

A consuming `MapAggregate` folds each group the input answers at the guard into the group's
accumulator and keeps what the answers state about completeness, united across consumes. A group is
final per key once the input states it complete, at a level on its path or at the folded level
under its key. An answer of a pull beneath the groups' keys states only the elements it reads, so
the folded level's statements are united too, and a group is final once they cover every element
under its key (`Stated::settled`).

The folded level's united statement is held compacted (`Stated::compacted`). Every element of a
complete group is stated complete by one arm qualified by the complete groups, and no arm qualified
by groups names a complete group. A group is complete only where an answer states a path on it
complete or the answers state every element under it complete. The descendants of a complete path
are complete at every depth ([The completeness contract](#the-completeness-contract)), so the
compacted statement names exactly the answers' statements united with every element of a complete
group. The added arm settles no other group: a held group reads only the arms whose groups contain
it, and `Predicate::rows_whole_beneath` adds an arm's keys only to groups that the arm's groups
contain. Its size follows the open groups and the statement of the complete ones, so the work of a
consume does not grow with the groups that earlier answers stated.

A debug build also holds the statement uncompacted and checks every consume against it
(`Stated::check_against`). The uncompacted statement, closed over the complete groups as a consume
closes the compacted one, names the same complete groups, level statements, follow evidence, final
region and elements.

The input releases a complete group whole and an open one only beneath its key, so a group that
arrives later in a region already consumed is still the input's to answer. Present enclosing keys
whose children are empty are retained alongside the accumulators: no accumulator path names such a
key, but a later fold still needs its empty group and completeness. Each worker takes a snapshot of
all final groups and enclosing rows under the fold lock. It offers that snapshot after releasing its
input. A later fold can publish both workers' results while the first worker still holds its input.
An input that closes a group can publish its result even when it adds no element. The pipeline's
finish covers the remaining output once the input closes. Releasing output drops the accumulators it
covers and forwards the release to the input.

### Converse

`Converse` is no breaker: it consumes no input into state it answers from. Inverting a level puts
the input's keys at that level one level in, beneath the values that become the keys there, and each
input key stands beneath exactly one value. So a region of the input's keys names exactly the output
paths it changed, with the value step admitting anything: `Converse` passes its input a consumer
that restates the region there (`notifications::one_level_in`), and a pull at such a region pulls the
input at the same keys (`Predicate::without_open_level`) and inverts only those rows. A region of
the standing keys above the inverted level passes through as it is. It keeps the input rows it read
and has not released, which a release of a group names by their values. At the outermost level its
answers' groups follow the input keys beneath them
([Keys that follow the level beneath](#keys-that-follow-the-level-beneath)): a group is the rows
whose value is its key, so once a reader holds every input key complete, a value no row carried
has no group.

#### A release of a converse group

A release of a `Converse` names its output region exactly. Upstream it is forwarded in two parts:
the input rows the region covers among those it holds, at once, and each later row of a released
group on the next release after a read first holds it. An input guard names
rows by key, and a group is the rows whose value is the group's key, so no input guard names a group
before its rows are read. The two parts together release exactly the region named, as
[Guard operations are exact](#guard-operations-are-exact) requires.

### ExtractFinal

A consuming `ExtractFinal` merges the source rows it answers at the guard and keeps the row at the
greatest key, where the values are a column of scalars; any other shape of value keeps every merged
row. Merged rows are in arrival order, so the last row is not the final one and the key says which
is. Keys of one collection are totally ordered, and a
collection whose keys do not compare panics. The value is extracted once the source has been
released whole. A source that held nothing falls back to the default, which `consume_impl` reads
when the source drains and reads again at each later `consume_impl` until it has converged; until
then nothing is held. The dispatcher issues no `consume_impl` after the finish, so `finish` panics
when the output is unreleased and no value has been extracted rather than push nothing. A source
declared total that held nothing panics. The value is final from then, and
stays until the consumer releases the output, which is all or nothing.

### A store as a breaker

A transaction store (`CommitProducer`, `commit_operator.rs`) is the breaker of one pipeline per
writer (`Breaker::inputs`): a writer's cycle, the store, the writer and its drive, is the pipeline
of the writer's input. Operators inside that pipeline read their inputs during its execution. An induction store consumes body decisions in its own pipeline. The driver
takes a seed directly for its first carry and subscribes to store progress for subsequent carries.
The store owns the accumulator state and remembers the frontier in each row.
[Induction pipelines](design-dispatcher.md#induction-pipelines) describes admission in source order.

A cyclic `FanOut` holds its store in a cell of its own (`Inner::Store`,
`tile_operators/fanout.rs`) and hands the store a `Cycle` when it subscribes it
(`TileProducer::enter_cycle`). The call that steps the store holds the store's cell, so the
recurrence's pull of the store finds the cell borrowed and is answered from the snapshot the store
published after its previous step. The fan-out forwards the intersection of its live slots' release
guards to the store. A release that finds the store borrowed joins its pending release guard. A
mutable store borrow applies that guard after its operation returns, before ending the borrow,
including a direct dispatcher operation or a borrow mapped to concrete induction state. Read
borrows defer settlement until the last read borrow ends. Settlement drains releases queued by
release callbacks before returning.

An induction store reads the body and its seeds whenever either changes. It applies the
body's whole decisions in order, then publishes its snapshot. A decision waiting for its
row's seed stays in the body until a seed delivery wakes the store.

A transaction driver retains a source item while its body computes a decision at the sampled
store tick. The writer submits that decision for validation. A deny validates its read set and
commits an empty write set.

An induction store retains the prefix through each position it has stepped. In a nested store
that prefix counts as complete within its enclosing row, even when the body no longer states it.
The store publishes these prefixes and the enclosing rows the body has completed
(`Tile::induction_completion`). On resume the store inherits the release through its predecessor's
last position. A transaction store
holds the commit ticks it has decided, through its watermark (`store_frontier`), and everything once
it is terminal, and it pushes the ticks each consume decides (`pushes_while_consuming` answers
`true`). Store publications reach each subscribed reader through its fan-out.
A transaction driver reads each cell at its snapshot with `store_value_at`. A reply tap publishes
the transaction's reply at the original source position. An induction loop's `StoreDenseRead`
answers every decided position its reader has not released. A flat store keeps the
positions its reader releases in its tile. A nested store's offer cuts the rows its
readers released ([Induction pipelines](design-dispatcher.md#induction-pipelines)). A consuming store answers a pull from its
snapshot. Its first consume opens it, and a pull before that answers the unopened store, which
states nothing final. The store advances when its pipeline consumes a morsel. A transaction
store's writers decide only against a tile it published.

An induction store releases its body whole once every decision is stepped and the body is terminal
or its consumed prefix covers the finite input extent. A transaction drive releases its source
whole once it is done. A nested induction drive releases each row of its source it calls complete.
A nested store
releases its body a position at a time, and whole each row the body calls complete once its every
decision is stepped, at every level above its positions: the release through the decided path names
the row's positions only, not its paths past the last of them. An
induction store and driver subscribe to the same seed through separate slots. Either pipeline can
read its seed when its input changes. Seed changes wake the transaction store through their entries. A drive with no
rows above it states complete every position below its next one that its source calls complete along
with every position before, so a position it reads past, one the source filtered out or holds
nothing at, is stated as one it emitted. This progress is a region over the source extent,
including record-keyed product positions. An induction store with no rows
above it releases its body through what the body states complete and holds no decision at, and a
transaction drive releases its source through what it has read past, so either releases such a
position without waiting for a later one to be decided. The dispatcher's finish checks that a
store's input released every morsel the pipeline consumed.

The planner registers a store's pipeline before following the edges to its inputs. Each reader
of its cyclic fan-out reads that pipeline. Seed and proposal deliveries wake a transaction store
through its entries. A transaction key can close without advancing the clock. The store then
wakes the key's final readers.
The planner refuses nested transaction stores whose frontier is per enclosing row.

The source positions of different transaction writers need no common ordering.

#### Ready transaction decisions

A transaction writer can start once every declared cell in its static read or write set has
an initial value. A blind replacement waits for the target cell. Reply taps have no initializer.
A record or tuple cell becomes available in one step, when every component is ready. This also
gives reload a whole value to carry. Empty collections are complete values.

Writers that share a clock start independently. If one writer reads `a, b` and another reads
`b, c`, the first can commit while `c` is pending. When `c` arrives, the second reads the latest
committed `b`. Installing a seed consumes no tick. A snapshot reads the last write to a cell
at or before its tick, or the cell's initial value if no such write exists.

The store publishes position zero of a writer's decision stream when the writer can start.
A source item can wake the driver first. The driver checks the same cells and retains the item
until they are ready, even if its source closes. The store finishes once every writer has
finished and every cell has its seed.

A consuming transaction store attempts ready decisions without comparing different writers' source
positions. A proposal delivery wakes the store, which validates new proposals in each writer's
step order. An idle writer holds no other writer back. Commit ticks, allocated only for successful
proposals, define the serialization. Arbitration guarantees no particular winner among independent
transactions ([8.5 Ordering and concurrency](../../docs/chl-spec.md#85-ordering-and-concurrency)).

The drive, body and writer share one key per attempt. It holds the step, the source position
and the snapshot tick the drive sampled. The position identifies the item to retry. The tick
keeps the proposal tied to its original snapshot even if a sibling commits while the body runs.
The body reads the captured values. Each writer input identifies a fixed read footprint from
`WriterSite::read_keys`. Waiting for a cell at startup adds no read to this footprint.

The proposal carries replacements and edits in `writes`. When the writer has an entry read plan,
`entry_accesses` records the value or absence of each entry read and each candidate of a fired
write. A fired write can have no edits. An idle write carries no candidate and contributes no edits.
An observation the block makes under a branch is a tap: the writer keeps it where it is
`` `fired `` and skips it where it is `` `idle `` (`EntryAccesses::from_value`). See
[mutability.md](../ccl/design/mutability.md#map-entry-commits), "Map entry commits".

A writer input delivers a map as a shared root, rather than as a level of its bindings, when the
decision reads the map's snapshot only by lookups. `WriterSite::point_reads` lists those maps, and
the operator shares exactly them. A projected root is listed when its read plan lists every entry
the decision observes, unless the block writes it whole or reads back one whose entries are
collections. For scalar entries, `Insert` and `Remove` build the edited value on a copy of the
shared root. A subsequent lookup reads the edited root at one key. The proposal still carries
the edits, and validation still reads the original snapshot. A root written whole has the whole value
beside the built one, and a `Union` of a level with a value fails. A shared root costs one lookup
per observed entry; a level costs work proportional to the map's size per attempt.

At a decided position with no item, the drive completes every step and snapshot tick. The body
passes that completion to the writer, which withholds any attempt still waiting for a decision.
The store uses `finished_items` to find positions where no further proposal can arrive. A terminal
source settles absent positions even while the drive retains items waiting for a seed.

The drive caches source rows between notifications and releases decided gaps and acknowledged
items by key. Acknowledging a product key releases that key alone. A later delivery may contain a
smaller key. An induction drive retains its prefix ordering instead.

Every decision is a proposal whose read set the engine validates, including a deny or grant
that writes nothing. A successful validation takes one commit tick. The store releases every
validated proposal step. The writer forwards that release to the corresponding attempt row.

The store publishes the latest outcome per writer, identified by proposal step, source item
and snapshot. A driver reads the outcome for its pending attempt. A commit lets the driver
release the source item. A rejection lets it emit another attempt at the current frontier. An
outcome can wake a driver independently of the commit watermark. A writer waiting for a body
input wakes when that input delivers a row.
See [Transaction pipelines](design-dispatcher.md#transaction-pipelines).

The store reclaims its changelog where every fan-out slot has released it
(`CommitProducer::release_impl`). The driver reads through a current-value recurrence slot.
A publication pairs the map root with its tick. A later write copies a shared page before
changing it. When a writer reads a map only by entry, the driver can carry the root in the
attempt row if the writer leaves the map unchanged or sends ordered edits to the store.
A checked lookup reads the entry from that row even after a later publication. Other reads
materialize the bindings for the body.
In either case the store can reclaim the published changes while the body runs.

The store retains write ticks for validation. A pull protects the previous validation floor
until the driver reports its pending attempt's tick or reports that no attempt remains.
The oldest pending tick bounds how far the store can advance the floor. An entry check
against a snapshot older than the floor reports a conflict. A whole read conflicts
with any later write to its key, even a write of the same value. An entry read conflicts with
any later write to that entry or replacement of the whole map, including a replacement that
leaves an absent entry absent. Two writers at the same snapshot can therefore commit edits to
disjoint entries unless one also reads an entry the other changes.

A drive's source release is exactly the set of items whose decisions committed, plus the positions
it decided absent, until the drive is exhausted and releases its source whole. A resuming
transaction drive releases that exact region its predecessor's slot holds, holes included, on its
new subscription before reading new items ([Running a compiled
program](design-dispatcher.md#running-a-compiled-program)). An induction drive resumes one past its
predecessor's position instead ([Where a rebuilt reader picks
up](../ccl/design/program-evolution.md#where-a-rebuilt-reader-picks-up)).

Dispatcher planning, execution, pause and reload are specified in
[Pipeline dispatch](design-dispatcher.md).

## Tile Operators

Each `TileOperator` is a static (compile-time) node in the dataflow graph. It knows its output
[`Tiling`] and can instantiate a live `TileProducer` via `subscribe`. Operators are constructed
during compilation; producers are created on demand at runtime.

### Operator identity and the graph the inspector reads

Production operators carry an `OperatorBase` with a construction-time `NodeId` and output tiling.
Operator and expression ids use the same counter; provenance attribution is specified in
[Operator conversion](../ccl/design/provenance.md#operator-conversion).

`OperatorGraph` supplies the inspector's `post-conversion` pane. `BoundarySession::into_graph`
walks from program outputs through `TileOperator::visit_inputs`, emitting each identified operator
once in depth-first postorder. A visited-id set terminates shared paths and cycles. Operators
without ids, including test doubles, are neither emitted nor traversed. Conversion records sink
identities with `record_sink`; the walk adds each recorded sink and its output edge.

`compile_program` walks newly constructed operators before subscribing them. Subscription runs on
the thread that compiles or reloads the program, and a dispatched run constructs no producer.
A store subscribes to its seeds by reference and clones the shared writer or loop-body input
from its `CycleSlot`. The graph walk can still visit those inputs after subscription, including
when reload reuses the store. The implementation is in `operator_graph.rs`.

`visit_inputs` is required on every operator. The graph walk and the default `TileOperator::inspect`
implementation both read it; an omitted input can remove an edge or subtree from both. Its callback
borrows each target only for the call, permitting inputs held behind a lock, including fan inputs
and `CycleSlot` contents. `inspect_annotation` supplies non-input metadata such as a constant's
value or variant tag.

Edges are stored on consumers and point to their inputs, opposite the direction of dataflow and
notifications. They describe held operator inputs, not necessarily distinct runtime subscriptions:
a fan slot can retain an edge after a sibling has subscribed the shared input. In dataflow terms,
an inputless operator has in-degree zero and a sink has out-degree zero.

| Edge property | Meaning |
|---|---|
| `Value` | Input owned by one consumer in the operator graph. These edges form a forest. |
| `Share` | A fan slot's reference to its fan input. Several slots may name the same input. |
| `Value { deferred: true }` | Input wired through a `CycleSlot` after its consumer was constructed. The consumer retains the wired operator in the slot. |
| Role | Named field, vector position, or store key. These remain distinct even when their display labels match. |

`OperatorGraph::walk_starts` derives the ownership roots: recorded nodes targeted by no `Value`
edge. Sinks and shared fan inputs qualify. In debug and test builds, `assert_graph_invariants`
checks that every edge targets a recorded node, each node has at most one incoming `Value` edge,
and every node is reachable from these roots through `Value` edges. Exclusive ownership and
root reachability exclude value-edge cycles. The checks do not detect operators absent from the
recorded graph.

The default `TileOperator::inspect` recursively follows only `Value` edges. It omits shared inputs
and needs no cycle guard under the forest invariant. `FanOutSlot` overrides this method: its primary
slot descends into the shared input, and other slots render as reference leaves.
Deferred edges identify late wiring; removing them breaks cycles in the complete graph for layout.
This is separate from the value-edge forest:
`Share` denotes shared ownership whether or not that edge participates in a cycle.

`CycleSlot` holds an operator during construction, not runtime values. Its clones share one cell.
The caller fills it once, the graph walk borrows it through `peek`, and each subscription clones
the wired `Arc` through `get`. A required input must be wired before subscription. Each setter
closure is `FnOnce`. Filling the cell twice through different setters panics in every build.

A data source is not a graph node. `IterateExtent` enumerates its domain and registers its source
handle with `SourceRegistry`; `MapResultWithSource` reads values at supplied keys. A source lookup descends from an
iteration of that source, since inference admits no literal source-domain key. The invariant is
pinned by `a_source_read_descends_from_an_iteration_of_that_source` in
`tests/it/inspector_wire.rs`. Neither operator adds an edge to the source itself.
`source_nodes` derives source-to-iteration ids from the current graph's iteration-domain tilings.

[A node on the wire](../inspector_model/design.md#a-node-on-the-wire) owns serialization. Operator
nodes include a label, tiling, and input edges; boundary nodes have no tiling. Walk roots are
derived from the edges on both sides of the wire rather than serialized separately.

### Materialized source values

`MapResultWithSource` opens each complete `ColumnValue` returned by a source into
`Tiling::from_extent(output_extent)`. Record fields and collection-valued fields use the same
`column_value_to_tile` and `open_collections` adapters as other materialized values. Newly opened
collection completion predicates are qualified by the input rows fetched in that pull. An empty
pull therefore closes no collection beneath a request that has not arrived.

A release can cover individual output fields or collection cells. `through_shared_levels`
projects the accumulated obsolete guard back to the source key tiling. Where the source key stands
at the outermost level, the source receives a key release only when the complete value at that key
is released. Beneath enclosing rows it also receives keys that no path holds unreleased and that
no path can still reach, as below. Partial output releases remain recorded by the producer and do
not discard fields another consumer still needs.

Where the source key stands beneath enclosing rows, one source row serves the key under every row.
The producer frees the keys no path can still arrive through, less the source keys that the paths
it holds unreleased read. If the rows above the key are stated complete, no path through any key
can arrive, since completeness closes downward. Otherwise no path can arrive through a key that the
key level calls complete beneath every row, which is the unqualified arms of its statement. A
correlation that reads a field of a record key reads the held keys through that field, so a source
key stays held while any unreleased record holds it. `HeldBeneathKeys::releasable` reads both
conditions and the held paths from the accumulated release and the input's answers, and
enumerates no candidate keys.

Beneath rows stated complete, the release names every source key except the held ones, including
keys the source has not delivered yet. Within a run, the source releases a key only where every
producer reading it has (`ProducerReleases::agreed`), so the key stays for any other producer that
still reads it. A producer that registers after a handover starts where the predecessor's iterations
of the source stopped (`SubscribeContext::note_source_producer`), not at this release. A
`MapResultWithSource` producer registers with the source when it is subscribed and retires its
record when it is dropped (`SourceReaderRetirement`), so a torn-down version's record does not hold
the agreement ([a record dies with its producer](../ccl/design/program-evolution.md#retention-is-the-agreement-and-a-record-dies-with-its-producer)).

A pull applies the accumulated release again when its answer settles more keys, its first answer
included. A release that arrived before any pull therefore frees its source rows at the first pull.
After each pull and each release, a running producer has released the keys that a fresh producer
would release given the same accumulated release and the same answers.

### Operator catalog

| Operator | Input Tiling(s) | Output Tiling | Description |
|---|---|---|---|
| `Constant` | None | `Scalar` from `Constant::new`, `Tiling::from_extent` from `Constant::from_bindings`, any tiling from `Constant::collection` | Produces a fixed tile. Which of the two a bindings table is cannot be read off the value: in function position it is one value the consumer applies (a list literal's table), and as a collection it is what a map iterates. Every operator below derives its tiling from its input's, so the choice decides whether a map transforms the table or each of its outputs — and the call site states it. |
| `IterateExtent` | None | `DataFunction(extent → Scalar(extent))` | Enumerates all values in an `Extent`, producing an identity-mapping function (domain = codomain = extent). A live record extent retains each field ([Cartesian iteration](#cartesian-iteration)). Other extents enumerate directly and register a wake-up against each source they reach (`Extent::for_each_source`). |
| `MapResultWithSource` | `DataFunction(DataSourceDomain → Scalar(DataSourceDomain))` | `DataFunction(DataSourceDomain → Tiling::from_extent(output))` | Looks up each key of a data-source domain via `DataSourceDomainExtentImpl::get` to produce a function from keys to their output values.  Built with paths (`MapResultWithSource::projecting`, from `Source(name, paths)`: an empty list reads the whole value), it returns the leaf at the one path, or the tuple of the leaves in the order named, and its output extent is that of the leaf or tuple. |
| `Zip` | `N` inputs of `DataFunction(shared_extent → *)` tilings |  `DataFunction(shared_domain → Record(_0, … _N))` | Merges N function operators that share a domain into one function whose codomain is a Record Tiling of all their codomains. Prefer the free `zip_arms_at` factory at op-conversion call sites: it dispatches to `Zip` (function-tiled arms) or `MakeRecord` (scalar arms) based on the compiled arms' tilings, since the same CCL-level `zip` maps to either tile shape depending on upstream `input`. A row stands where every arm holds it, and a level beneath the pair is complete only beneath the rows the pair holds or calls complete: an arm may call its own collection under a row complete before another arm reaches that row ([qualified predicates](#qualified-predicates)). |
| `MakeRecord` | `N` inputs at any tilings | `Record(name: input's own tiling, …)` | Builds a product value ([A product value is a record of tiles](#a-product-value-is-a-record-of-tiles)). Pulls each operand at its field's part of the projection, and forwards each field's release to that field's operand. |
| `MapResult` | Arguments at a specified level and a function | The argument levels above the application, with the function's values at that level | Applies one shared function to each argument. A collection-valued result contributes its own levels. See [Applying a collection at a key](#applying-a-collection-at-a-key). |
| `MaterializeValue` | Values at a specified level | The enclosing levels with cells at that level | Withholds values until complete. See [Materialization of a value used as a key](#materialization-of-a-value-used-as-a-key). |
| `MapResultToConst` | `DataFunction(extent → *)` | `DataFunction(extent → C)`, `C` the constant's tiling | Replaces each value of a function input at the level op-conversion states with the same constant (or zips it in, per its mode), preserving the levels above it. A value at that level may itself be a collection, which the constant replaces or pairs with whole. A scalar constant must be present (terminal) before it can be broadcast: a still-absent one (e.g. a scalar read from a sibling induction loop that has not yet converged) yields an empty, non-terminal output rather than fabricating a value for the unknown positions. A collection constant streams: each row holds what has arrived of it and is left open until it is complete, and the constant is released once everything is. |
| `Readings` | `DataFunction(extent → *)`, or none | `DataFunction(extent → Int)`, or `Int` | Replaces each value of a function input at the level op-conversion states with the reading at that value's position, the key path above it; with no input, the reading at the one position with no keys. Every `Readings` of one call path reads one `ReadingSource`, boundary state like a data source's arrival state, which holds the value taken the first time any of them asks for a position and returns it to each after, so copies of one call agree and a position's value never changes (`docs/chl-spec.md`, "Inputs from outside the program"). The source drops a position once every reader has released it, a reader whose producer is gone counting as having released everything, and a row the input marks deleted takes no reading. In a transaction body each attempt key identifies its source item. Retries reuse the reading until the input rules out every step and snapshot for that item. The input's values are not read. The clock reading is the uncorrected system wall clock in signed nanoseconds since the Unix epoch; a reading outside the range of `Int` fails. The random reading may equal a prior reading and has no cryptographic security guarantee. |
| `RecordWrap` | `DataFunction(… → T)` | `DataFunction(… → Record(name: T))` | The values of the input at one level as a one-field record, keeping the input's keys: `Zip` with one arm. `zip_arms_named_at` builds it for a record literal with one field over a collection; a lone scalar field is a `MakeRecord`. Forwards a release to the input, naming the field's part at its level. |
| `SelectField` | `Record{name: T, …}` | `T` | Hands back one field's tile, the eliminator for `MakeRecord`. Pulls the product at its field's part, and forwards releases of enclosing positions unchanged. Within a bare record it releases the selected region and the unused fields (`guard_at_field`). |
| `Converse` | `𝐷 ⤇ 𝐾` | `𝐾 ⤇ (𝐷 ⤇ 𝐷)` | Groups the input keys by their whole value, including every field of a tuple or record. |
| `Uncurry` | `A ⤇ B ⤇ C` | `{_0: A, _1: B} ⤇ C` | Flattens a collection of collections into one keyed by pairs: the two key extents pack into a record key and the values stand as they were. |
| `MapDomain` | `DataFunction(A → *)` | `DataFunction(A → Scalar(A))` | Replaces the codomain of a function with a copy of the domain values (identity codomain), producing an identity mapping from domain to itself. |
| `Filter` | Predicate: a function `A → bool`, a collection over the input's levels down to some depth with `bool` beneath, or a `ScalarProgram` over the input's own values <br>Data: a collection holding at least the predicate's levels | Same as input | Keeps the entries the predicate maps to `true`, with their values. A function predicate is applied to the outermost keys; the filter marks each key it rejects deleted and states it complete (`Tile::reject_keys`), since a rejected key holds no element. A collection predicate's innermost values are the mask over the keys at the level op-conversion states ([The level a node is converted at](#the-level-a-node-is-converted-at)), which is the predicate's innermost level, and `Tile::retain_keys` re-cuts that level's groups and leaves the levels above standing. Its mask is positional: an input holding nothing at that level passes through, and any other difference in count is refused. A deeper predicate filters the inner collections one outer key at a time: the survivors differ per key, which a correlated filter and a per-group filter (`sum([s.amount for s in g if s.qty > 2])`) produce. `filter_values` compiles to it, and under `map` it filters each element collection. An element-wise predicate over a column is a predicate over the input's values: the filter evaluates it on the column beneath the masked level, so the input is read once, with no `Memo` or `FanOut`. A rejected key stays inside the region the output states complete, so a consumer's release of that region releases it from the input, and from the predicate when the predicate is a collection. An entry the predicate has not answered is withheld and stated incomplete (`Tile::withhold`). <br>TODO the function form can probably be replaced by Restrict |
| `Restrict` | Predicate: any tiling of type `A → bool` <br>Data: `DataFunction(A → *)` | Same as input | Filters a function tile by a boolean predicate: keeps only domain elements whose predicate evaluates to `true`. It marks each key it rejects deleted and states it complete (`Tile::reject_keys`). |
| `Aggregate` | Collection with values supported by the aggregate kind | `Aggregation` | Folds the collection's values into one accumulator; see [Aggregation and extraction](#aggregation-and-extraction). |
| `ExtractAggregate` | `Aggregation` | `Scalar` | Extracts a terminal result. Partial-result extraction is unsupported. |
| `MapAggregate` | Collection chain of at least two levels | Enclosing levels ending in `Aggregation` | Folds the innermost collection, preserving the levels above it. |
| `MapExtractAggregate` | Collection chain ending in `Aggregation` | Enclosing levels ending in the accumulator tiling | Extracts terminal results and removes innermost keys whose aggregates are not terminal. |
| `FanOut` | `*` | Same as input | Allows multiple operators to consume the output of the same operator. Each consumer subscribes via a `FanOut::slot()` handle; the fan-out forwards `get` requests and tracks the intersection of release guards across slots. Constructed via either `FanOut::new` (no cyclic-mode overhead — the common case) or `FanOut::new_cyclic` (for fan-outs whose slots feed back into their own input, e.g. a commit/induction store whose writer reads the store back before proposing, or a mutation-loop body whose other slot is wired to the cyclic prev-accumulator stream). Cyclic mode adds a per-pull tile-cache and a subscribe-in-progress flag so re-entrant subscribes / pulls skip redundant inner work and serve from the cached snapshot instead of re-entering the inner producer. |
| `Memo` | `*` | Same as input | Caches input tiles and releases the regions consumed. Every pull answers its cache. See [Memo](#memo). |
| `ExtractFinal` | Collection source and optional default | Source codomain | Extracts the last live position's value after source completion; see [Final-value extraction](#final-value-extraction). |
| `UnionOperator` | Collections of alternative values | A collection over their disjoint union, or a common domain in the flat form | Restates each arm in the declared result tiling. Collection values retain their levels, including inside records and variants. See [Joining branch results](#joining-branch-results). |
| `VariantWrap` | Payload: `Scalar(Pₜ)` or `DataFunction(D → Scalar(Pₜ))`, or a collection | `Scalar(Union(P₀,…,Pₙ))` or `DataFunction(D → Scalar(Union))`, or `Union(arms)` where a payload holds a collection | **Sum introduction — dual of `VariantProject`.** Wraps the payload under tag `tag`, so that arm holds the payload and every other arm is empty. Arms are keyed by [`FieldKey`], not by position: a tag's *position* is not stable under width subtyping (``{`b} <: {`a | `b}`` renumbers `b`), and an arm set is part of a union column's layout, so a position-keyed arm would need a renumbering coercion at every subsumption. A bare `Scalar` payload (a scalar `VariantCtor`) yields `Scalar(Union)`; a collection of payloads is wrapped element-wise **preserving the domain** `D`, so the constructor composes as the RHS of a `≫`. Because the domain is preserved, a domain release forwards to the payload verbatim. A payload that holds a collection is the wrapped arm's tile, a level that grows as the payload arrives ([A variant's payload stays a tile](#a-variants-payload-stays-a-tile)). |
| `VariantIs` | Scrutinee: a union, bare or under any number of collection levels | The scrutinee's shape with `Bool` in place of the union | **Total tag test.** Answers whether each union value carries `tag`, at every position, so the scrutinee's levels, keys and deletions pass through. A bare scrutinee gets a scalar answer. A release restates the region over the union: an answer's cell is the whole union value at its row. |
| `VariantProject` | Scrutinee: `Scalar(Union(P₀,…,Pₙ))` or `DataFunction(D → Scalar(Union))`, or `Union(arms)` in place of `Scalar(Union)` | `Pᵢ` itself for a bare scrutinee, one variant value, or `DataFunction(D → Scalar(Pᵢ))` for a collection of scrutinees over `D` | **Sum elimination — the read-dual of `VariantWrap`.** Projects the arm named `tag` out of a collection of variants, *restricting to the sub-domain of rows carrying that tag* and yielding that arm's payload column, keyed by the scrutinee's keys. A bare scrutinee's projection is its payload, with no position: a collection payload is handed out as the collection. A bare scrutinee known to carry another tag projects a collection payload to the empty collection, complete, and a scalar payload to no value. A tag the scrutinee does not carry yields an **empty** projection rather than an error — that is what makes a width-subtype scrutinee, and so a `match` arm the scrutinee can never reach, inert instead of ill-formed. An arm held as a tile is handed out as the projected keys' values ([A variant's payload stays a tile](#a-variants-payload-stays-a-tile)). **Restrict and project are one op**: a [`UnionArm`] stores its rows alongside its payloads, so reading the arm *is* the tag restriction — there is no separate boolean `Restrict` step and no tag-discriminating `Predicate` (a domain-`Restrict` could not express it: the tag lives in the scrutinee's codomain, not its domain). Emitted by `lambda_elim` for a scrutinee-`Case`; consumed as a bare `Builtin::VariantProject(tag)` composed onto the fed scrutinee. |

### Collection equality

A comparison of data functions is a binary operation over two partial values. The
`MapResult` kernel reads each row's pair of operands (`collection_equality::compare_rows`).
A materialized function value supplies all its bindings. A collection tile supplies its known
bindings and the position region its predicate states complete, qualified by the enclosing
row.

A missing key proves inequality only if the other operand has decided that key. A matched key
proves inequality when its two values differ, including a mismatch within a nested collection.
A match at every held key proves equality once both domains and all values there are decided.
An unanswered row is withheld from the output and its completion statement. A decided row
holds one Boolean and states it complete. Releasing the output row releases that row's operands
through the existing `MapResult` release rule.

Materialized binding tables compare and hash independently of arrival order. The runtime uses
an internal canonical position comparison to index a collection-valued key. This comparison
does not grant the language's `Orderable` trait.

### Materialization of a value used as a key

`MaterializeValue` converts a collection-valued row to its cell layout once the row's whole
value is known. It retains the levels above the value. An unfinished row is withheld, not
represented by a binding table over a prefix of its keys. A complete empty collection is a
value rather than an unanswered row.

`Converse` reads materialized keys at the codomain of its input. A split checked lookup reads
its key value at the level where the lookup occurs. Materialization keeps a notification or a
pull at the enclosing rows, and a release of a whole output row releases the same input row.
A release of part of a value does not release its input row.

### Aggregation and extraction

`Aggregate` folds a collection into one aggregation. `MapAggregate` folds the innermost collection
of a chain with at least two levels, leaving its enclosing levels intact. Both choose their
accumulator tiling through `AggregateKind::output_tiling`; construction fails if the kind does not
support the input values. The implementation is in `tile_operators/aggregate.rs`.

Each pull reads the input universally, compacts the returned tile, and accumulates its live values.
The producer releases the received tile's guard, captured before compaction so that it also covers
deleted rows. `Aggregate` marks its result terminal when the input's accumulated obsolete guard is
universal. An extremum without an identity emits an empty tile until its first element arrives;
completion without an element panics through `AggregateKind::no_extreme_of_nothing`. Otherwise it
re-emits the running accumulator until a universal output release, after which it returns empty
tiles and releases the input universally. Empty releases have no effect; partial releases of its
keyless aggregation are rejected.

`MapAggregate` stores one accumulator per complete parent path, not per final key alone: equal keys
under different parents identify different groups. A group's terminal flag is set when
`Tile::completion_at` covers its path. Completion at any enclosing level can complete the group;
the whole outer collection need not be complete. Output levels retain their respective input
completion predicates. Paths are sorted lexicographically to rebuild contiguous child runs, and
incomparable keys at the same level cause a panic. An extremum group without an identity is omitted
until it receives an element; completion of such an empty group panics. A key above the groups'
level with nothing beneath it holds an empty collection of groups, so no accumulator's path reaches
it; the output keeps it by path as a key with nothing beneath.

A release removes every accumulator whose complete path it covers. Unreleased ancestor keys remain
in the output even when they no longer contain an accumulator. Input release is restated through
the unchanged enclosing levels with `through_shared_levels`, since an output accumulator replaces
an input collection. A universal release clears the accumulators and retained ancestor keys and
releases the input universally.

`ExtractAggregate` emits `AggregateKind::extract` only when its input has a terminal flag and that
flag is true. An empty aggregation tile is not a completed fold of an empty collection.
Construction with `only_terminal: false` is unsupported and panics. A universal output release
releases its input universally; an empty release has no effect.

`MapExtractAggregate` accepts a collection chain of any positive depth ending in an aggregation.
It replaces that aggregation with the extracted value and retains only the innermost keys whose
terminal flags are true. The enclosing levels remain intact. Releases pass through those shared
levels; a partial release of an extracted value does not release its input aggregation.

### Final-value extraction

`ExtractFinal` returns the last live position's value once its source collection is terminal. The
output tiling is the source codomain, which may itself be a collection. The current terminal
selection uses the last nondeleted row, not the greatest live key. Collection tiles do not require
key order, so this is an implementation gap for unsorted inputs, not a source precondition.
Induction histories use `StoreFinalRead` instead. The implementation is in
`tile_operators/extract_final.rs`.

Before source completion, extraction returns an empty tile. If a nonterminal delivery contains
live `UInt` keys with maximum 𝑚 greater than zero, it releases the source prefix through 𝑚 − 1 and
retains the maximum position. This key-value comparison agrees with the terminal row selection
only when the remaining rows are in key order. On a terminal delivery, it releases the source
universally. A live position supplies the result; if none remains, extraction pulls the default.
The default's extent must be included in the source codomain. `without_default` requires a source
that cannot finish empty, such as an exhaustive tag partition. Extraction panics if that requirement
is violated.

A collection-valued result is the selected position's group taken out on its own
(`Tile::group_at`): its whole sub-tile, with every level's predicates restated over the group's own
paths ([Restating a moved group](#restating-a-moved-group)). A collection default is returned once
terminal. Non-collection values are normalized through
`scalar_tile_to_column_value` and rebuilt at the declared output extent, preserving variant arms
absent from the selected value. Record layouts may differ between the source and default. A default
without a complete value yields an empty result.

Subscription attaches the consumer to the source. The default is subscribed eagerly with a no-op
consumer. This is a notification defect: if the source finishes empty before the default is ready,
the default's completion does not wake downstream readers. A `Memo` downstream can keep returning
its incomplete cached result without retrying extraction. Defaults are not required to be complete
at source completion. The default is pulled only for an empty terminal source and released
universally once it supplies the fallback. A cached result is re-emitted until a universal output
release. That release suppresses further emissions and releases both inputs universally.

### Pointwise functions

Pointwise functions are applied through `MapResult(input, Constant(FunctionDef))`, not standalone
operators. The variants are `BinOp(op)` over a `{_0, _1}` record column, `UnaryOp(op)` over one
column, `Primitive(p)` applying a std primitive, `RecordField(f)` projecting a field, and
`Scalar(program)` evaluating a fused chain. A primitive of one parameter reads its argument's
column, and one of several reads the record column `{_0, _1, …}` of its arguments' tuple, one
field per parameter ([ir.md, "Primitives"](../ccl/design/ir.md#primitives)).

`apply_primitive_views` (`primitive_op.rs`) applies a primitive to one view per parameter. It
matches the primitive and the columns' types once, then maps the primitive's `primitive::row`
function over the views and appends the results to a typed column. The unfused `Primitive(p)` calls
it once on whole columns, and a program's `Prim` calls it once per block. A primitive answering a
base type writes that column. One answering an `Option` writes a union column with the arms `none`
and `some` (`primitive_result_column`), numbering its rows from the column's length as appending
to a union numbers them. Conversion checks that column against the extent of the declared result
type (`apply_primitive`).

#### Scalar programs

`ScalarProgram` in `scalar_expr/mod.rs` is a straight-line instruction sequence. Instruction 𝑖
defines slot 𝑖, and operands refer only to earlier slots. The last instruction produces the result.

| Instruction | Value |
|---|---|
| `Input { path }` | Input column, or a field path into it, of type `Unit`, `Int`, `UInt`, `String`, or `Bool`, or of a union |
| `Const(value)` | One value of type `Unit`, `Int`, `UInt`, `String`, or `Bool`, repeated over the input rows |
| `Bin(op, a, b)` | Binary operation on slots `a` and `b` |
| `Un(op, a)` | Unary operation on slot `a` |
| `Prim(p, args)` | The std primitive `p` on the slots `args`, one per parameter in order |
| `Record(fields)` | Record column with a slot per field, sorted by field name |
| `Wrap { tag, payload }` | Union column whose one arm, `tag`, holds every row, with its payloads in slot `payload` |
| `Case { case, captures, constructs, shape }` | A conditional applied to the slots `captures` ([Conditional programs](#conditional-programs)) |

`Record`, `Wrap`, a `Prim` answering an `Option`, and a `Case` that constructs are the
constructors. Operations consume columns of `Int`, `UInt`, `String` and `Bool`, never a constructor
or a `Unit` or union column (`ScalarProgram::operands_have_views`). A constructor is the last
instruction or a field, payload or capture of a later constructor or `Case`, so constructors build
only the result (`ScalarProgram::constructors_build_only_the_result`). A variant constant is
recognized as the `Wrap` of its payload.

`==` and `!=` are expanded during recognition (`Parser::comparison`). Two records compare the fields
selected by `binop::compared_fields`, joining the results with `and` for `==` or `or` for `!=`. Two
variants of one tag compare their payloads, so the program builds no union for them. A record inside
a payload compares the fields its extent names, as one at the top level does. The unfused comparison
also reads both operands at the function's declared domain, so a surplus field on both
payloads cannot affect equality. Two `unit` values are equal at every row, and two variants of different
tags differ at every row, so their comparison is decided while parsing. A decided field drops out of
the join when its answer is the join's identity (`true` under `and`, `false` under `or`), and
decides the whole comparison otherwise. A comparison decided as a whole computes no column, so it
has no program. Operands may be input records, constants, or products and variants constructed in
the chain. A union read from the input is compared by no program.

Equal instructions share one slot: `Parser::emit` returns the slot of an equal instruction emitted
before, other than a constructor, so a path read twice, a constant written twice, and an operation
written twice on the same slots are each computed once. A constructor is always a new slot, since a
later constructor or `Case` reads it where it is built. The result is the
last instruction, so a prefix whose computed value shares an earlier slot is not taken there. Failed
recognition, output probes, and comparisons decided while parsing discard their temporary
instructions; field-name sorting makes record instruction order deterministic. `ScalarProgram`
equality compares these instruction sequences, not semantic equivalence.

`fuse_prefix` accepts input projections, but a projection of a computed product ends recognition.
Its eligible forms, operation-count threshold, and operator-conversion boundaries are specified in
[Element-wise chains](../ccl/design/optimization.md#element-wise-chains).

`ScalarProgram::eval` processes at most 1024 rows (`BLOCK_ROWS`) per block. Inputs and constants of
`Int`, `UInt`, `String` and `Bool` are borrowed [column views](#column-views), with no scratch
column. Each intermediate operation writes
a scratch column that is cleared and reused for the next block. The last instruction appends
directly to the output: an operation or a `Prim` runs its kernel, and another constructor appends
each field's or its payload's block, recursively for nested constructors. A `Wrap` numbers the
block's rows by their input positions (`UnionArm::extend_rows`), and a `Prim` answering an `Option`
numbers them from the output's length, which is the same position.
A `Unit` or union input has no view, so a constructor
copies its block (`ColumnValue::slice`), and a `Unit` constant adds rows to a `Units` column.
Output capacity for all input rows is reserved before evaluation, except in a union column, whose
arms grow block by block. Intermediate columns hold at most one block each rather than one column
per full input. An empty input still runs one zero-length block and produces a correctly typed empty
output.

#### Conditional programs

A fused conditional is a `Case` instruction applying a `CaseFn` (`interpreter/scalar_expr/case.rs`)
to its captures, the values its arms read. A `CaseFn`'s arms are tried in order. Each arm takes,
among the rows no earlier arm took, the rows its gate selects, and its body, a `ScalarProgram`,
computes their values. A conditional inside an arm is a `Case` instruction of that arm's body, so
conditionals nest by recursion.

| Gate | Rows |
|---|---|
| `Holds { program }` | Those where the `Bool` program holds |
| `Rest` | Every row left: the final `else` |
| `Tag { scrutinee, tag }` | Those whose value in the union capture `scrutinee` carries `tag` |

A `Case` hands its `CaseFn` each capture's block as a `Captured`: a view of a column the program
already holds, the input's own column with the block's offset, or a column built for the block, for
a `Case` that constructs or a `Prim` answering an `Option`.
`CaseFn::eval_into` keeps the rows no arm has taken as a `Rows`: the whole
block, which lists no position, or ascending positions. A `Holds` gate whose program holds at every
row of that set moves the whole set to its arm, and one that holds at no row leaves the set as it
is. A `Holds` gate that holds at some rows and not others lists positions and splits the set row by
row. A `Tag` gate lists the positions of the set it reads. So a block that no gate splits lists no
position unless a `Tag` gate reads it. An arm that takes no row is skipped and merges nothing. When
one arm that reads no payload takes every row, its body's result is the `CaseFn`'s, with no merge.

A gate's or body's program reads a capture that has a view through a selection view at the arm's
positions (`Captures::selected`, `View::Selected`), and reads the view itself at the whole block, so
the capture is not copied. A capture without a view, and a capture whose view is already a
selection, is gathered to the arm's rows into the arm's input. That input is a record which also
holds `~rows`, a `Units` column of the arm's row count, so a program that reads no capture still
has rows. A body computes only its arm's rows, so a partial operation such as `//` never runs on a
row its gate rejected. A `Tag` gate finds its union arm's first row in the block by binary search
and walks the arm's rows from there beside the positions left, noting each taken row's index in
the tag's payload column. The body reads a payload of `Int`, `UInt`, `String` or `Bool` at those
indices through a selection view (`Captures::payload`); any other payload is gathered into the
arm's input field `~payload`. A tag the column does not carry takes no row, so its arm is skipped.

A `CaseFn` keeps its buffers across the blocks of the program holding it (`CaseBuffers`): the rows
left, each arm's rows, input and result, its gate's and body's scratch columns (`eval::Buffers`),
and the merged column a last-instruction `Case` copies into the output. A block reuses these. It
still builds a capture without a view, a `Tag` gate's payloads without a view, a union result, and
three short lists of borrows: the captures, the arms' results to merge and their views.

The results of the arms that ran merge in row order (`merge_into`). A base type writes each arm's
values at its positions in the output (`ColumnView::scatter_into`). A record merges field by field,
and a union arm by arm: each row keeps the tag its arm gave it. A `Case` of `Int`, `UInt`, `String`
or `Bool` is an operation: it writes a scratch column that later operations read like any other, or
the output when it is the last instruction. A `Case` of a record, a union or `Unit` constructs. A
`Case` holds the empty column of its result's type, `shape`, so finding a program's empty columns
evaluates no arm. An arm's body may answer with a value it reads, such as `else x`, so its last
instruction may be an input or a constant.

`[x // 2 if x > 0 else 0 - x for x in source1()]` compiles to the program below. `Display` prints
it on one line; it is broken here after each `; `. The captures are listed in the parentheses, and
each arm shows its gate's and its body's program.

```
s0 = _;
s1 = case(c0: s0) {
  [s0 = _.c0; s1 = 0; s2 = >(s0, s1); => s2] -> [s0 = _.c0; s1 = 2; s2 = //(s0, s1); => s2];
  else -> [s0 = 0; s1 = _.c0; s2 = -(s0, s1); => s2];
};
=> s1
```

For a block whose `x` is `[3, -1, 4, 0]`, the first arm takes positions `[0, 2]` and divides
`[3, 4]`. The second takes `[1, 3]` and negates `[-1, 0]`, and the merge gives `[1, 1, 2, 0]`.

#### Column views

`View<T>` (`src/view.rs`) borrows a slice, one value repeated over a specified length, or the
values of a slice at a list of positions (`Selected`). `View::select` makes a selection of a slice,
and of a repeated value a shorter repeat, without copying. It builds no selection of a selection,
which would need a new list of positions, so such a view is copied instead. Each kernel reads a
selection through its positions.
`ColumnView` (`types/column_view.rs`) wraps views of `Int` (in either of its column forms, [`Int`
columns](#int-columns)), `UInt`, `String`, or `Bool`. Record, union, and `Units` columns have no
view. Taking a view or subrange does not copy the operand into another column.
`Tile::extend_from_view` copies a view into a column of the same element type and panics on a type
mismatch.

The binary kernels in `src/scalar_ops.rs` append results to caller-owned buffers and require equal
operand lengths. `apply_binop_views` truncates operands to their common prefix before dispatch;
`apply_unaryop_views` appends one result per operand row. The corresponding `*_column` entry points
accept `ColumnValue`s; `apply_binop_column` also handles record comparisons. With two constant
operands, a binary kernel computes the result once and repeats it. At zero length it does not
evaluate the operation, so an empty division by a constant zero does not fault.

#### `Int` columns

The run-time `Int` holds a machine integer inline or shares a heap integer outside the machine
range. `IntColumn` owns either a dense `i64` buffer or a buffer of `Int`s. `IntView` borrows
a slice, a repeated value or selected rows of either representation. Column equality compares the
values across representations.

An empty integer column starts in machine storage. Appending a value outside `i64` promotes the
buffer. In-place row removal retains the allocation. A fresh selection chooses storage for the
selected values, and clearing the column returns it to machine storage.

Arithmetic over machine views appends results with one overflow flag per invocation
(`scalar_ops::flagged`). On overflow the kernel truncates the tentative results and
`IntColumn::calculate` runs the exact kernel into the promoted column. An exact kernel borrows its
operands. Mixed-representation results keep machine storage where all new values fit. Powers with
base −1, 0 or 1 fit at every nonnegative exponent.

Grouped aggregates borrow each group's range of the shared column. A sum of machine integers
accumulates that range in `i128` and adds the batch total to the group's accumulator. An integer
primitive reads the exact argument and checks or clamps it against the bounds of its own operation.

### Sum compilation

**Value-selecting `Case` in a writer decision body** (a conditional induction write `if 𝑝: acc += a else: acc += b`, or a `with begin():` per-key routing merge — a gate that varies with the element at a site with **no visible iteration source**). `lambda_elim` compiles it to the same **union of domain-restricts** as every other value-`Case`, over the *fed* element stream: `⧺ᵢ (filter_values(π̂ᵢ) ≫ eᵢ)`, first-match `π̂ᵢ`. `filter_values` (`Builtin::FilterValues` → the `Filter` tile operator, input stream + predicate) is a **value-preserving** filter — unlike `Restrict` (which returns the domain identity `{D|p}⤇{D|p}` for a source a map re-indexes), it keeps each surviving element's value `V`, so `eᵢ` maps the kept elements directly and a **partial op** (`//`) in `eᵢ` runs only where its guard holds — never eagerly at a rejected position (the retired `Select` computed both arms and faulted on the off-path one). The arms filter the *same* fed stream disjointly (first-match), so their union is a **flat merge** (`UnionOperator::new_flat`): it stays on one domain extent (not a tagged `Extent::Union`) and reassembles the full column sorted by domain key, co-iterating with the decision record's sibling fields. The key is the arm's domain *value*, not a position: reassembly needs only a total order (to restore the fed order) and equality (to catch two arms claiming one key), and both hold for any single collection's keys, since its domain is one `Extent`. A `UInt` position is the common case; a fed stream whose own index set is a coproduct — a conditional-element comprehension, whose `Copair` domain is `Variant({Index(i): {D | π̂ᵢ}})` — carries `Union { tag, inner }` keys, which `Value`'s order compares lexicographically by tag then payload. Keys that are *not* mutually comparable mean the arms were fed different domains, which is a copairing rather than a disjoint join, and `flat_merge` says so. The legs of a realized conditional are the one flat merge whose arms are over different domains: each leg is its arm over the arm's own domain, the first-match gates leave at most one holding rows, and the merged keys range over the bound the sum's type declares (`UnionOperator::new_flat_over`). A sourceless value-`Case` (a top-level ternary) still takes the `UIntRange(1)`-driver C-form + `final_or_default` (a tagged union dispatch); the writer-body case differs only in filtering the fed stream rather than a synthetic driver.

**Scrutinee-`Case` over a variant** (`λ 𝑥 → match 𝑥 { 𝑐ᵢ(𝑤ᵢ) → 𝑒ᵢ }` — sum elimination, the read-dual of `VariantCtor`). `lambda_elim` compiles it to the same **union of restricts** as the value-`Case`, keyed on **tag** rather than a boolean first-match gate: `⧺ᵢ (𝑥 ≫ variant_project(𝑐ᵢ) ≫ (λ 𝑤ᵢ → 𝑒ᵢ))` — a `≫`-chain, because every element of it is a morphism out of the eliminated binder: the scrutinee is `𝑥 ⇒ scrut_ty`, `variant_project(𝑐ᵢ)` is `scrut_ty ⇒ Pᵢ`, and the eliminated arm body is `Pᵢ ⇒ V`. `variant_project(𝑐ᵢ)` (`Builtin::VariantProject(tag)` → the `VariantProject` tile op) fuses the tag-restrict and the payload projection into one step (an arm stores its own rows — see the operator table). The tags **partition** the scrutinee's domain, so the arms' sub-domains are disjoint and the union is a **flat merge** (`UnionOperator::new_flat`), re-totaling to the full domain — exhaustive by typing (inference's width-subtyping demands one arm per scrutinee tag), so no `final_or_default` scalar collapse is needed (this is the fan-out shape, not the C-form). A const arm (`idle → 0`, ignoring its payload) keeps its `variant_project` through simplification: `try_const_reduce` refuses to collapse past either element that *narrows the domain at runtime with no refinement left to re-materialise* (`simplify`'s `narrows_domain_irrecoverably` — `variant_project` and `filter_values`), since dropping one would apply the constant at every position and make the arms overlap. It also keeps a `const` whose type is dependent, `(𝑘: 𝐾) ⇒ 𝐶[𝑘]`, as a step of its own: collapsed into what precedes it, nothing would bind `𝑘`. **Outer-binder arms.** When an arm body reads the *outer* binder as well as its payload (`𝑒ᵢ(𝑥, 𝑤ᵢ)` — e.g. `λ __c → match __c.write { fired(w) → (time: __c.time, value: w) }`, reading both the record's sibling field and the fired payload), the arm zips the whole element alongside the projected payload: `⧺ᵢ (⟨id, 𝑥.f ≫ variant_project(𝑐ᵢ)⟩ ≫ (λ (𝑥, 𝑤ᵢ) → 𝑒ᵢ))`. Both components of the pair are morphisms out of the *outer* binder, which is why `id` sits beside the projection chain rather than inside it — `𝑥.f ≫ ⟨id, variant_project(𝑐ᵢ)⟩` would pair the *scrutinee* with the payload, not the element the arm body reads its sibling fields off. For this, `VariantProject` keeps the scrutinee's **real domain keys** (a union *stream* `DataFunction { D ⇒ Scalar(Union) }` carries them explicitly, unlike a bare `Scalar(Union)` whose implicit `0..N` positions become the keys), so the outer `id` arm and the tag-restricted payload co-iterate by key under the `zip`/`Zip`, which inner-joins on shared keys — the outer arm need not be pre-restricted (the join drops the positions not carrying `𝑐ᵢ`). lambda_elim detects the outer-binder dependence structurally (the arm body has `𝑥` free beyond the payload binder) and merges the two into one pair binder (`𝑥 ↦ pair.0`, `𝑤ᵢ ↦ pair.1`); the payload-only path is unchanged. A scalar one-off `match` on a concrete value (rather than a per-element `λ x → match x`) would need the C-form scalar collapse; not built until a term needs it.

**`VariantCtor` inside a lambda body** (sum *introduction*, the dual of the scrutinee-`Case`). A `VariantCtor` in a lambda (``λ 𝑝 → `𝑐ᵢ(𝑒ᵢ(𝑝))``) must elaborate to a composable morphism `param_ty ⇒ Union` so it can be the RHS of a `≫` — e.g. a conditional write's arm ``filter_values(π̂ᵢ) ≫ 𝑒ᵢ ≫ variant_wrap(`fired)`` in the value-`Case` fan-out `⧺ᵢ (filter_values(π̂ᵢ) ≫ 𝑒ᵢ)`. `lambda_elim` compiles it to `𝑒ᵢ ≫ variant_wrap(𝑐ᵢ)` (`Builtin::VariantWrap(tag)` → the `VariantWrap` tile, fed the payload stream, wrapping it element-wise). The full arm set resolves from the node's `Type::Variant` codomain, mirroring `variant_project`. A `VariantCtor` whose payload is *constant* in the binder never reaches this arm — the `const` rule lifts the whole scalar variant with ``const(`𝑐ᵢ(…))``, which `MapResultToConst` broadcasts over the stream (`ColumnValue::repeat` handles a singleton `Union`). A genuinely scalar `VariantCtor` outside any lambda keeps its own node and its `expect_no_input` op-conversion arm (`Scalar(Union)`).

---

## The commit operator (`interpreter/commit_operator.rs`)

The commit operator backs a
[`Transact`](../ccl/design/ir.md#transact--the-domain-parameterized-recurrence-carrier) store whose
domain is a realm's commit domain, `Type::Txn(R)`. Each store's writers propose transactions against
its keys. The operator validates proposals and serializes commits on a monotonic
`UInt` clock. Op-conversion's `build_commit_store` assembles the engine and its tile adapters.

When a realm exposes commit positions, its logical stores share the commit operator.
Each writer keeps its read and write sets. A proposal conflicts only with changes to the
keys or entries it read. A successful decision takes one tick before any reply is published.
A failed validation takes none. The same prefix therefore settles gaps on every open
history. A cell closes when every writer of that cell has finished, even while other
writers can take further ticks.

An input can read an earlier output of the same clock. It sees a published snapshot
through the fan's recurrence slot. A seed can arrive after other groups have committed.
Only writers needing that seed wait for it. The store installs the seed once and that
installation occupies no commit position. The clock never waits for all writers to
advance in step.

- **`CommitEngine`** serializes transactions. It stores one changelog per key.
  `attempt_static(keys, effect, entries)` checks the writer's static keys and any observed map
  entries under [Ready transaction decisions](#ready-transaction-decisions). Success allocates a
  tick. On `Stale` the writer retries at the advanced watermark. `read_as_of(t, key)` folds the
  key's changelog.
- **`CommitOperator` / `CommitProducer`** — the store's tile adapter. It owns the engine and
  publishes its history as one `Tile::Store` output. Each writer's pipeline submits proposals; ready
  proposals are validated and serialized without comparing different writers' source keys ([Ready
  transaction decisions](#ready-transaction-decisions)). The store releases every validated
  proposal and publishes the latest outcome for each writer. The proposal carries its item's
  source position. Writer inputs are
  wired after construction through a cyclic `FanOut`, so each driver reads the published store
  snapshot. A writer's source may read another writer's item-keyed tap (`WriterSite::fed_back`):
  `build_commit_store` reads the item collection through a weak recurrence
  slot. The tap's key closes when that writer finishes, independent of the reading writer.
- **`TransactDriver` / `TransactDriverProducer`** — one per `with begin():` site: it owns the
  transaction source, folds `(frontier, snapshot)` for the site's read keys out of the cyclic store,
  and produces the decision body's `(snap…, item)` input. Each attempt has a key
  `(step, item position, snapshot tick)`. The step increases even when a retry repeats an item
  or a source delivers positions out of order. Each step has exactly one key. The driver writes
  the three fields of `AttemptKey` directly into the domain columns. The writer finds the largest
  step and reads the item position and snapshot tick from that row. A release through
  a step covers all item positions and snapshot ticks at that step and every earlier one. The driver
  releases each finished source key when the store reports that its attempt committed. The
  driver reads the outcome for its writer, proposal step, item and snapshot. A stale decision leaves the
  item in flight, and the driver emits it again at the current frontier. Only one item is
  pending at a time. An item delivered below the pending one waits until it finishes. The
  driver decodes the source after a source notification and releases positions the source
  has decided absent. It also releases the store below the decided frontier so the store
  can reclaim its changelog.
- **`TransactWriter` / `TransactWriterProducer`** appends a proposal for each complete body
  decision. The decision key supplies the item position and the original snapshot tick.
  The body supplies the writes and any reply values. When the decision also reads an
  induction accumulator, that value arrives co-iterated in the writer *source* or broadcast as a
  constant — see
  [mutability.md](../ccl/design/mutability.md#reading-an-induction-accumulator-in-a-commit-decision),
  "Reading an induction accumulator in a commit decision".

  The body alone wakes the writer. For each planned map entry the body carries the key
  and a checked lookup in the attempt's original snapshot. A missing entry is an observation.
  When a map write fires, the writer validates all its candidate keys, even those on branches
  that did not fire. Only executed assignments enter a direct edit. Validation releases the attempt
  through the body. The driver advances the source item on a committed outcome.

- **`StoreFinalRead` / `StoreFinalReadProducer`** — the **settled read** of a store key: the key's carried value at the position its own writers finish, or the store's seed if nothing wrote it, in the tiling of `V` (`Tiling::from_extent`), so a collection-valued key arrives as a level, as every store read hands it out. Two terms reduce to it, differing in what mints them rather than in what they sample: a surface `await_final` on a `Txn` key, and `final_read`, an induction accumulator's trailing read. It samples through `store_current` at the store's closure, so it is neither a reduction nor a projection of the history, and needs no seed operand. Empty (and so non-terminal) until the store reports the key settled — `closed_keys.contains(key) || terminal`, so it settles once every writer that can write the key has drained rather than waiting on a store-mate's. It reads the store whole and cuts the settled value and its completeness to the requested output keys. Without enclosing rows, a partial output release hides those keys while retaining the store slot. A universal release retires it and releases the store slot; other readers hold their own guards through the fan, which the fan intersects, so the store still reclaims a version only once all of them have released it.
- **`TransactionReplies` / `ReplyRead`** (`commit_operator/replies.rs`)
  `CommitProducer` publishes each reply collection by source item. Commit ticks belong to the
  clock output. A tap reader keeps the publisher reachable without reading or releasing ticks.
  Feedback identifies the enclosing store by its fan-out ID, avoiding an ownership cycle.
  External and feedback reads share one ordinary fan-out per tap.
- Each writer has one completion predicate across its taps. A committed proposal decides its
  exact item even if no tap fires. A stale proposal decides nothing. For a filtered position,
  the driver states every step and snapshot tick at that position complete. The writer forwards
  the body's statement on the proposal stream. It withholds the key of a visible attempt whose
  decision is still pending. The store marks a position complete when the statement covers every
  step and tick there. A trailing gap can therefore reach a reader before source closure, even
  when no proposal follows it. Writer closure decides all remaining positions.
- Only fired values occupy rows. The intersection of all readers' release guards reclaims
  whole rows without narrowing completion. Named slots remain protected through handover.
  When the last reader leaves outside a handover, the fan-out drops the subscription and
  its retained values. A later reader sees future replies and the existing completion
  statement. A live feedback reader still counts.

A single-writer induction store is the degenerate no-conflict case of this same contract, which is why one `Transact` serves both engines.

### The store is a changelog, not a function

`CommitOperator`'s output is a [`Tile::Store`], not a `DataFunction`: each key carries only the ticks
that wrote it, and a tick absent from a key's changelog is **decided-absent** — its value holds from
the latest earlier change. Consumers must therefore **fold** the store (`store_current` /
`store_value_at`), never index it. That is what makes a mutable variable readable while its store is
still live: the current value is defined at the decided frontier, with no need for the history to
end. Terminality is a flag separate from the frontier watermark, so a terminal store with trailing
carries is not undercounted.

### The transaction clock

The transaction store keeps one queue of committed write sets. Its first slot starts at tick
zero with no writes. Each successful validation appends one slot, including a validation
that writes nothing. Rejection leaves the queue unchanged. The retained ticks start at
`first_tick` and number as many as the slots. An empty queue has decided through the tick
immediately before `first_tick`.

Readers release a prefix up to the first tick any reader still needs. The store folds that
prefix into the base and advances `first_tick` by the number of removed slots.
When the entire queue is released and every written cell is a map, the base shares the
published immutable roots. Otherwise the store applies the released edits in commit order.
Entry write ticks and whole replacement ticks remain available until no pending attempt
needs them. A replacement covers absent entries too.

Induction positions can have gaps. Each induction row records its positions and frontier
separately.

### Committed cell histories

The compiler checks that two commit positions compared for equality or order share a
realm. The scalar comparison kernel compares their unsigned position columns.

An entry transition history uses the same slot and progress rules as the committed edits
of a map. It compares displaced and new bindings at each edited key. A batch with no
unequal bindings is absent, although its position is decided. A released batch is omitted
on subsequent pulls. An unrequested projection has no slot and creates no events.

A history reader takes one store slot. It folds the cell's changes in ascending position
order from the store's base. Each position that writes the cell contributes one value after
all its edits. For a product cell the positions are the union of the fields' writes. Each
field contributes its latest value through that position. A rejected attempt has no
position, and a position that writes another cell alone has no entry in this history.

The reader reports the decided prefix through the store frontier, including gaps, and the
whole domain once the cell closes. The store wakes the reader on either advance. A pull
intersects that prefix with the requested region. A release of complete positions reaches
the store slot. The reader retains partial releases within a value and subtracts them on
each pull. A history with no reader takes no slot.

### One changelog per key

A `Tile::Store` holds a record with one field per store key — a mutable variable or a reply tap —
and each field is that key's changelog, `Txn ⇀ V`. A tick whose write set names several keys is one
tick in each of their changelogs, so a write set spanning different keys at different ticks is which
changelogs hold a tick rather than an encoding of its own.

The key space comes from the tiling, which names every key statically, so a key nothing has written
is present with an empty changelog. Two consequences follow. A key carries its own value extent,
where one shared codomain could only name the union of what the keys hold. And two renders of one
store carry the same fields. Fragments of one base can append their changes field by field.
Merging fragments from different base ticks could apply a released edit twice.

A key's changelog holds one cell per write. A record or collection edit travels as a boxed
`Value::Store` in a `ColumnValue::Variants` column.
The history stores only the fields or entries that changed. A change can update a nested
value. Removing a binding differs from replacing it with an empty collection.
Replacements and edits use the key's existing changelog and commit positions. A snapshot folds
the edits over the latest replacement or the base. The last edit of the requested entry and the
last replacement of its map each invalidate a snapshot older than their commit tick.

A reader of committed map edits or transitions selects the requested part of the eligible
prefix, excluding exactly the positions it has released. Each interval takes two binary searches
in the map's sorted tick column. Missing ticks, equal assignments and closed keys still contribute
to progress. A delayed reader stops before the first pending write, including when a later
position would otherwise be absent.

The existing commit row carries the previous bindings of the edited keys while a map has such
a reader. A replacement holds the previous paged root. The reader applies nested edits against
those bindings and compares a replacement with its own predecessor. It never needs to replay a
sibling's retained prefix. When the dispatcher plans the live slots it discards the images of
maps without observers. For a newly observed map it reconstructs missing predecessors once
from the retained base and writes. Prefix release drops images with their writes. Readers of
the same map share them.

A publication shares immutable changelog and decided columns across pulls. Rendering a new
publication still costs the retained writes and decisions. Pulling selected map rows costs two
searches per interval plus the selected edits, including both maps for a whole replacement.

Each proposal carries its attempt’s write set in one `Value::Store`.
A reader that requests an ordinary value expands only the requested row.
Each key maps to a replacement or a nested change. A fired reply is a replacement.
The store takes the writes from the proposal tile and separates replies before validation.
It stages replies on success. The optional `entry_accesses` field carries observations alone.

### The decision record

A writer body returns one **decision record** per transaction, `{writes: {𝑘: …}, __to_<defer>*}` (`ccl_utils::writer_decision`): one entry per variable the writer may write, keyed by the variable, and one per reply tap. Each whole write and reply is `` {`fired{𝑉} | `idle} `` — the value on the positions its own control-flow path admits, `` `idle `` on the rest (see [mutability.md](../ccl/design/mutability.md#general-in-transaction-conditionals-and-conditional-writes), "General in-transaction conditionals (and conditional writes)"). The proposal carries the entries that fire, so a deny proposes an empty write set and a routed reply fires only on its own route; an `` `idle `` write carries no value, so nothing reads a write the transaction did not make. `body_decision_at` decodes each tag by name, so the two ends agree without a canonical arm position. Carrying the gate as the value's tag is what lets a value be domain-restricted: a value beside a separate `Bool` gate would have to answer wherever the record exists.

For a projected variable the executable decision can instead carry a tuple of assignments
in source order. Each assignment has its own fired or idle tag. The writer combines the
fired paths in source order. The proposal carries their changes. An entirely idle tuple
contributes no write.

An assignment a loop in the block makes is one element of that tuple holding a collection of
assignments, one per position the loop assigned at, a collection per position for a loop nested
in it ([mutability.md](../ccl/design/mutability.md#a-loop-in-a-transaction), "A loop in a
transaction"). `Change::from_write` composes the collection's assignments in position order where
the element stands, so a loop's edits follow the spine's edits before it and precede those after
it.

### Transaction progress

Publication releases history through the published tick for current-value readers.
Each driver keeps its pending attempt’s validation tick until the store answers it.
The driver retains a source item until its proposal commits. Its body and writer run when their
inputs publish. The store validates each new proposal, releases it, and publishes the latest
validation outcome for its writer. An outcome notification reaches the driver independently of
the commit watermark
([Ready transaction decisions](#ready-transaction-decisions)).

### Every fed-out mutable variable read is an as-of sample

### Every read of a root cell is a transaction's

A `with begin():` block that reads or writes a `Txn` mutable variable is a site of its store, a block that only reads included, so every read of one is a snapshot read at the tick the `CommitEngine` places that transaction at, and a reply the block feeds is a tap keyed by the item it answers ([mutability.md](../ccl/design/mutability.md#every-transaction-takes-a-tick), "Every transaction takes a tick"). A bare read *outside* a block never reaches here: lowering rejects it (`lower_expr`'s read gate). The **terminal** read, `await_final(x)` (see `src/ccl/design/mutability.md`, "`await_final`"), is a `StoreFinalRead`, which samples the key once its own writers have drained.

The components of a [product cell](../ccl/design/mutability.md#product-cell-keys) are separate
commit keys. `CommitOperator::with_completion_keys` gives those keys the cell's common completion
condition. The proposal's write set and snapshot still contain only the keys the transaction
writes and reads.

For [map entry commits](../ccl/design/mutability.md#map-entry-commits), the writer selects the
observations and edits from the attempt's map and the decision's evaluated entry keys. A map
with a whole read and a planned entry write retains whole-map validation. A read of selected
entries alone can commit across edits to other entries. A loop's replacement or removal of an entry
is not observed: the store applies it to the entry as it stands at the commit tick, so a proposal
whose observed list for the map is empty commits across any other proposal's edits to it.

### Bounding a long-lived store

Two release paths keep a store that never ends from growing without bound. The writer's proposal stream is an **offset window**: validated prefixes are compacted away. The store retains one validation outcome per writer. The engine's `gc_released_prefix` reclaims released committed versions below the frontier while keeping the carry source a live position still reads — this is the load-bearing GC, because the per-consumer `FanOut` view folds the changelog whole, which makes `Tile::Store`'s `remove_guarded` a no-op (a released tick is not a deletable position).

---

## Operator Conversion (`interpreter/operator_conversion.rs`)

Op-conversion is the final stage of the front-end: it takes a fully simplified,
join-planned, iterate-marked CCL AST and emits a static `TileOperator` graph.  Each
AST node maps to one or more tile operators; the resulting graph is then driven by
the consumer attached at `compile_program`.

The pass is structured as a single recursive walk (`convert_impl`) that threads two
things through the recursion: a **scope** of let-bindings (each carrying a
[`FanOut`] handle plus a [`BindingKind`] tag), and an **input** — the upstream
[`TileOperator`] whose output the current sub-expression should consume.  Every
arm decides how to pass `input` (or `None`) down to its children, and that
dispatch is the heart of the pass.

### Input-policy dispatch

Op-conversion's arms split into two groups by how they handle their parent's
`input`:

- **Input-threading arms** accept `input=Some(upstream)` and either pass it
  unchanged into their argument (`Map`, `Restrict`) or fan it out to multiple
  children via [`FanOut`] (`Zip`, `Let`).  Their argument is *not* an iteration
  site; it inherits the surrounding iteration.

- **Input-internalising arms** assert `input.is_none()` and compile their
  argument with `input=None`.  The argument is an iteration source compiled in
  isolation, with its own iteration extent at the bottom of its chain.  Examples:
  `Iterate` (the canonical chain-head extent producer), `MapDomain`, `Uncurry`,
  `FlattenDomain`, `PermuteDomain`, `Copair` / `DisjointJoin`, `Sum` / `Max` / `Min`,
  `FinalOrDefault`, and the catch-all `Apply` arm (where the function position
  is a `Proj` / `Var` / curried `Apply`).

`Converse` straddles the split: it accepts either `input=None` (produce an
iteration source itself by compiling its argument with `input=None`) or
`input=Some` (wrap the standalone converse in a `MapResult` over the upstream).

Composed into a chain, `Converse` and `MapDomain` take a third path: they act on the input at the
level they are converted at ([The level a node is converted at](#the-level-a-node-is-converted-at)),
inverting or re-valuing the collection each row of the input holds there and leaving the levels
above it standing (`Converse::new_at`, `MapDomain::new_at`). A group-by whose key or source varies
with an enclosing row reaches conversion this way.

This dispatch is mirrored exactly by the iteration-marking pass in
[`crate::ccl::planning::insert_iterate_markers`] — its
`is_internalising_builtin_function` and `is_iteration_bearing` helpers both
consult [`Builtin::iterates_arg`], the single per-builtin policy method for the
input-internalising group. It derives that group's aggregate half from
[`Builtin::as_aggregate`], so a newly added `AggregateKind` joins by construction rather
than by a second list agreeing.  The pass walks the AST inserting
`Apply(true ▷ const, Iterate)` as the source at every iteration site and
*applying* zero or more `restrict(p)` filter steps to it (one per refinement
layer) — `iterate ▷ (p ▷ restrict) ▷ …`, application rather than composition.
Op-conversion never has to invent an iteration source on its own.

### The level a node is converted at

Every node is converted at a `CurryLevel`: how many levels of its input are the iteration it is
lifted over, rather than part of the element it takes. The AST around the node sets it
(`OpConversionContext::level`). A tiling cannot tell a level the node iterates from a level inside
the element it takes, so the operators listed below this table take their level from here. Over
grouped rows, `(sum(g), max(g))` and `(g, [s.qty for s in g])` both pair at the groups' keys,
while their arms carry one level and two.

| Node | Converts its children at |
|---|---|
| a root: a conversion with no input | a stream of its own: level 1 when its type is a collection, 0 when a scalar |
| `map(𝑓)` | 𝑓 one level in |
| an application `𝑓(𝑎)` | 𝑎 as a root; 𝑓 at 𝑎's level, since it runs over 𝑎's iteration |
| `curry_over(𝐹, 𝑔)` | 𝑔 one level in, over the iteration `strength_over` appends; 𝐹 at the node's level |
| a top-level `Transact` | its body at level 1, over the store's own domain |
| a nested `Transact` | its source and its seeds at the `Transact`'s level, a seed being one value per enclosing position; its body one level in |
| every other node, composition included | the level it is converted at |

The operators that act at one level ([Curry levels](#curry-levels)) take it from here. `Zip`
pairs at it, and so does a product morphism with no input, at the domains its type is curried
over. `MapResult` and `MapResultToConst` apply at it. `Filter` masks the keys one level above it, the keys a `filter_values`' elements
stand at; under `map`, one level in, those are the keys of each element collection. A composed
`Converse` inverts the collections at it and a composed `MapDomain` re-values them. A composed
`VariantWrap` wraps at it, and an applied one at the outermost level, its whole payload being one
variant value. A fed copairing merges one level above it, and a nested `Transact` leaves standing
the levels above its own row, one fewer than it.

Three operators read their level off a tiling. `VariantProject` projects at the level
holding its scrutinee's union column, which is always the deepest: an arm holds its payload as one
materialized cell, so no level sits beneath a union. That level can be deeper than the AST's,
because a feed tap inside a nest reaches the projection as a collection per enclosing position.
`MapAggregate` folds the innermost collection its input holds. `StoreFinalRead` answers one value
per row of the levels its store's tiling stands beneath, every one of which is an enclosing
position.

### Iteration sources

After planning, the only ways op-conversion learns about an iteration are via
`Apply(_, Iterate)` (chain head) and `Apply(_, Restrict)` (mid-chain filter):

- **`Apply(predicate, Iterate)`** — requires `input=None`; the chain-head
  iteration source.  Construct `IterateExtent::new(extent_of(predicate.domain))`;
  when `predicate` is the trivially-true `Apply(Lit::Bool(true), Const)`
  (recognised via `is_trivially_true_predicate`), return that iteration source
  directly.  Otherwise compile `predicate` with the iteration as its input and
  wrap in `Restrict`, yielding an identity over the filtered domain.

- **`Apply(predicate, Restrict)`** — requires `input=Some(upstream)`; mid-chain
  filter.  Compile `predicate` with `upstream` as its input and wrap in a
  `Restrict` tile.  Planning emits this for every downstream filter step — the
  outer layers of a nested-refinement iteration site, and the residual
  predicates of `JoinPlan::Loop` and `JoinPlan::Hash`.

The invariant is: **every other op-conversion arm rejects `input=None` for
function-typed expressions** (the arms that compile arguments with `input=None`
do so only after planning has placed an `Iterate` at the chain head).  Any
non-`Iterate` arm reaching op-conversion with `input=None` fails an assertion —
a planner bug, not a user error.  Similarly, `Restrict` reaching op-conversion
with `input=None` is a planner bug.

#### Constant-in-element predicates

The scalar value-`Case` C-form
(`(unit | π̂ ≫ const 𝑒) ⧺ …`) and the data-collection gate fan-out
(`zs = xs if c else ys`) restrict a domain by a predicate that is *constant in
the element* — the gate is the arm's first-match path condition, not a function
of the position. A restriction by `const(𝑝)` filters the domain identity by the scalar
`𝑝`. A true gate passes the requested keys through. A false gate proves every requested
key absent without pulling the input, even if the input is live. This lets a conditional
collection close when the selected arm closes. While the gate is pending, keys already
ruled out by the input stay absent and the other keys stay open. Each pull reads the gate
whole. Releases reach the domain at their stated keys and reach the gate when the whole
result is released.

### Let-bindings and `BindingKind`

`Let { binding, bound_expr, body }` fans the parent's input out to both children
(or passes `None` to both if there is no upstream input), then compiles
`bound_expr` and `body` independently against their respective fan-out slots.
The bound operator is wrapped in `Memo::new(...)` and pushed into the scope
under `binding.name` along with a [`BindingKind`]:

- **`BindingKind::Aligned`** — the bound expression was compiled with
  `Some(input)`, so its tile-domain matches the surrounding iteration.  At a
  `Var` reference inside that iteration, op-conversion returns the `FanOut`
  slot directly: the value already varies in lockstep.

- **`BindingKind::Free`** — the bound expression was compiled with `None`, so it
  is a stand-alone function value.  A reference under an iteration wraps it in
  `MapResult(input, bound_op)` to look up the function per iteration position.

This bit determines whether a `Var` use is a passthrough or a per-position
lookup.  It is recorded once at the let-bind site rather than re-derived at each
use, because the tile-level information needed to disambiguate is already gone
by Var-lookup time.

Which iteration a binding is aligned to is `LetBinding::depth`. A reference made in a deeper
iteration reads a tile keyed by one it is not running over, so it is spread over the keys beneath
each of the binding's rows first (`lift_into_iteration`). `LetBinding::level` records the curry
level an `Aligned` binding's values stand at. A reference converted deeper than that level plus the
iterations opened since stands under a comprehension's map, or a `strength_over` or `curry_over` its
loop body runs beneath, none of which opens an iteration. It is spread the same way, paired one
level at a time with the keys its input holds beneath each of the binding's rows
(`lift_into_level`). Only the input's keys are read: the map's input at a row is that row paired
with each element (`strength_over`), so the binding's value at the row is the value the reference
wants. Read through instead, the binding is one level short of the `zip` that pairs it with the
map's values.

A reference made after a step that drops keys reads an `Aligned` binding at the keys its input
holds, as `zip(input, 𝑣) ≫ .1`, which `Zip` intersects. The steps are a value-`Case` arm's
`filter_values`, a `variant_project`, a `restrict`, and a chain, `zip` or `let` holding one
(`simplify::narrows_keys`). `LetBinding::narrowed` counts the steps standing above the binding,
and a reference converted under more of them pairs. Read through instead, an arm of a disjoint
join returns the binding at every key, and the join claims a key twice.

### Fan-out and sharing

Four arms share an input across multiple downstream consumers:

- **`Apply(_, Zip)` with `Tuple` / `Record` arguments** fans the input out to
  each tuple / record element; the elements get `Some(fan_out_slot)` and
  combine via [`zip_arms_at`] (function-tiled arms) or [`MakeRecord`] (scalar arms).
  The 2-arm Zip-with-const fast path skips the fan-out and emits a single
  `MapResultToConst` instead. A **store-read arm** (`__hist.k`, or a nested store's
  `__hist ≫ .k`, one history per enclosing position) is a *leaf*
  source over its own domain, so it is converted with **no** input (rather than
  the fanned slot, which it would reject); `zip_arms_at` co-aligns it with the
  input-driven arms by domain position. This is the cross-domain co-iteration a
  commit writer's source uses — `zip((reqs, __cnt.acc))` pairs the request stream
  with a request-indexed induction accumulator read so a commit decision can read
  the accumulator at its request position (`with begin(): balance += cnt`).

- **`Let { bound_expr, body }`** fans the parent input into both the bound
  expression and the body (described above).

- **A nested `Transact`** shares its enclosing drive, its per-row source, its pairs and
  each seed between several readers, and each of those fans sits on a `Memo`: a
  `FanOut` passes every slot's pull to its input, which without the cache is
  recomputed once per reader per lap. None of these fans' releases is read as a
  drive's progress, which is what keeps a `Memo` off an iteration source.

- **Induction writer bodies** (the realization of a recognized `Transact` over a
  concrete iteration extent) fan-out the cyclic prev-accumulator stream and the
  body output (via `FanOut::new_cyclic`); see
  [*Induction stores as a changelog*](#induction-stores-as-a-changelog-inductionstore-and-storedenseread)
  below for the full structure.

### Aggregates, sinks, and the program root

The pipeline always bottoms out at one of three consumer shapes:

1. A scalar produced by `Apply(<chain>, Sum)` / `Max` / `Min` (compiles to
   `Aggregate` + `ExtractAggregate`) or `Apply(Tuple([stream, default]), FinalOrDefault)`
   (compiles to `ExtractFinal`), or `final_read` of an accumulator's history (compiles to
   `StoreFinalRead`).
2. A test program's trailing value — `convert_to_operators` builds its operator.
   The test can pull the subscribed `main` producer or collect its values through the dispatcher.
3. A trailing `Record` of sink-bound names — `convert_outputs_to_operators`
   compiles one operator per entry, sharing the scope (and therefore the
   `FanOut` / `Memo` of let-bound upstream) across every entry.  Each entry
   is subscribed by its corresponding `SinkConsumer`.

For a sink that consumes whole rows, `SinkConsumer` queues the outer keys touched by each
notification. The sink breaker reads those keys and releases the complete ones after delivery.
Fields of unfinished rows remain available to the next read of their key.

In all three cases planning has ensured every iteration site has an explicit
`iterate(p)` marker, so op-conversion is a context-free walk: each arm decides
what to emit based only on its own AST shape and the input flowing in.

### A correlated inner comprehension

An inner comprehension whose body reads the **outer** binder runs once per outer row, over its
own copy of the inner domain. `lambda_elim` writes that as `curry(𝑔)` composed onto the outer
stream, where `𝑔` takes the pair of the outer value and the inner element. The pair is what
carries the correlation: an inner comprehension whose body and filter both read nothing outer
never forms one, leaving a `const` that is computed once and broadcast.

Compiling it is the pairing. The inner source does not mention the outer binder, so every row
iterates the same collection 𝐾, and planning writes the site as `const(𝐾) ▷ strength_over ≫ map(𝑔)`
(`src/ccl/planning/correlated.rs`). `const` puts 𝐾 beside each row (`MapResultToConst`), and
`strength_over` gives each row a group holding 𝐾's values, one level deeper than the outer
collection. `𝑔` then compiles over the pairs like any other morphism over a stream, its result
inheriting the grouping. While 𝐾 is still arriving, each row holds what has arrived and is left
open: no row is complete until 𝐾 is, since every row can gain its next element. Every row reads the
whole of 𝐾, so `MapResultToConst` releases it only when everything is.

`𝐹 ▷ strength_over` compiles to `Product::per_row_values_at`, which pairs each row with the values
of its own collection and keeps that collection's keys as the paired level; `Product::per_row_at`
pairs a row with the keys instead. The input is fanned to the row side and to `𝐹`, and the product
takes the two directly, so no pair is built between them. A collection whose values are collections
pairs with whole. `simplify` emits the same `strength_over` for a generator over a sum whose element
function reads the enclosing scope, where each row's collection is its own
(`src/ccl/design/optimization.md`, "A generator over a sum composes with its source"). A per-row
collection that arrives as a value rather than being selected by the binder has the same output
shape ([Where a collection is materialized](#where-a-collection-is-materialized)).

Nothing downstream of the pairing is required. `MapAggregate` consumes the grouping where the
comprehension is aggregated, and a comprehension that yields a collection per row leaves the
two-level tile as the answer.

**Nesting is unbounded, because the two operators are inverse at one level each.** `Product`
takes a collection at any depth and appends a level; `MapAggregate` collapses the
innermost level and leaves whichever shape that implies, one level fewer than it
received. So a comprehension nested 𝑛 deep pairs 𝑛−1 times on the way in and
folds 𝑛 times on the way out, and no operator sees a shape it did not already handle at
depth two.

**Where the inner domain comes from is what the term has to say**, and planning names it
(`src/ccl/planning/correlated.rs`): 𝐾 is the inner source re-viewed at its keys,
`map_domain(𝑠)`, where the body applies one, and `iterate` over the type's domain where it does
not. A site whose type is dependent, a correlated filter narrowing the inner domain by the outer
value, stays one node, [`Builtin::CurryOver`], which op-conversion compiles to the same
operators.

`curry_over` takes the keys as a family `𝐹` of the row, `const(𝐾)` where every row reads one
collection, and op-conversion pairs each row with `𝐹`'s collection for it, `𝐹 ▷ strength_over`.
**A site over a dependent tuple has keys per row**, so its `𝐹` is a family of distinct collections
(`src/ccl/design/type-inference.md`, "Iterating a dependent tuple"). A group-by under a loop whose
key reads the loop's binder has `𝐹 = 𝑀 ≫ converse ≫ map_domain`, the keys of the collection
`𝑀` builds per row, and `converse` and `map_domain` act at that level, one row's collection at a
time. A tuple or record key stands at that same level. Its columns supply one key per row,
and two rows belong to the same group exactly when all the fields agree.

A nested `Converse` passes a guard naming standing keys to its input as those keys. A guard
naming part of one row's inversion names input rows through their values, so the `Converse` records
each input row it read with the output path `[𝑠…, value, key]` it stands at and its input path
`[𝑠…, key]`, and releases the input rows whose output path the guard covers. A row read after its
group was released is retained until the next release reclaims it.

[`CheckedLookup`] gains a second reading from this, as a consumer now meeting a per-row
stream: it answers a group of keys per row, keeping the grouping — one answer per key, where
its key sits. A key the collection has not decided is left out of its group, and every level
states the keys' completeness less the paths of the keys left out and of the rows above them.
The rest of the group goes out as it is answered and is released by path, so the keys left out
arrive beneath the same row once decided. A one-level stream is the same rule at depth zero.

### A correlated filter rides the pair

A **filter** on the inner source rides the pair it filters, as a refinement `lambda_elim`
writes on the product. Planning emits it as `filter_values` — a term, which is what applies
it, since this site is a morphism under `curry` rather than one the iterate-then-restrict
chain reaches. A keyed collection's membership refinement is a different kind of refinement
and stays on the binder whose lookup reads it.

[`Filter`] reads the resulting mask by path. The predicate is compiled over the same pairs, so
its flat codomain is one boolean per entry, which is the mask `Tile::retain_keys` takes and
re-offsets the shortened groups from. Each side is pulled from its own branch of the pairs, and
the two need not have reached the same entries. Where they hold the same paths, the mask is
positional. Otherwise each input entry takes the answer at its own path. An entry the predicate
has not answered yet is undecided: it is left out of the pull, and its path and the rows above
it are left out of every level's completeness, so it arrives beneath the same row once
answered. An answer for an entry the input has not reached stays in the predicate until the
filter's output releases that entry. An input with nothing in it is already filtered.

A filter that reads the outer binder forms the pair even when the body reads nothing outer.
The binder is then free only in the filter's cast, and `lambda_elim` rewrites that cast to the
lambda it denotes, whose binder carries the filter as a refinement. The nested-lambda rule
lifts it onto the pair as it does any other filter
([type-inference.md, "Dependent application and
reconstruction"](../ccl/design/type-inference.md#dependent-application-and-reconstruction)).

### Applying a collection at a key

Two operators apply a collection at keys. `MapResult` applies one shared function to every
argument, and [`Lookup`] reads each row's key in that row's own collection.

`MapResult` reads one shared function for its arguments. Construction asserts that the
function's domain extent includes the arguments' extent, both read as values
([List indices as keys and as values](#list-indices-as-keys-and-as-values)). An argument applied
at a `0..𝑛` domain is the erasure of `{Int | 𝑝}` or a range refined by `𝑝`, and inference admits
it only where `𝑝` entails the bound (`map.rs`, `MapResult::new_at`). The function is read with
its deleted keys removed, which are the keys a gated leg's `Restrict` rejected. An entry is settled
where the function's `complete_keys` contains its key, so a held scalar, or a held value whose parts
are all complete, is settled whether or not the function states it. At one scalar key a settled
absent entry yields a complete empty group. Under a collection of arguments, a settled absent
entry omits its row. A pending entry is withheld: its row is dropped from the output, and answered
on a later pull. Arguments beneath more than one level are looked up the same way. Each key's
group stands in its place beneath the arguments' levels, an unanswered key is withheld
(`Tile::withhold`, so no level calls a prefix of its path complete), a key the function settled
without holding is dropped, and each group is complete beneath a complete path. The argument input
follows the output's release at the shared levels. The function is read again on each pull and
released only on a universal release.

`apply` over `(key, collection)` rows converts to [`Lookup`], which reads each row's key in that
row's own collection. A collection is a data function, and `apply`'s type keeps the key inside
its domain, so the answer is the value at the key, not an option. A read of a dependent loop's
element has this shape: the element's value is its position read in the collection the loop's
source builds from the enclosing positions, `⟨𝑥.1, 𝑥.0 ▷ 𝐷⟩ ≫ apply`. Applying a compute
function stays unsupported, since a compute function has no compiled form as a value.

The rows stand at the level the node is converted at, and each row's collection is a level
beneath it, one run of keys per row. A row is answered as soon as its key arrives in its run.
A pending key is withheld through `Tile::withhold`, which removes its path from every enclosing
level's completeness. A key proven absent is omitted without withholding completion. A tag
projection can produce this absence in an unselected match arm after refinements are erased.
The answer keeps the input's keys at every level above the rows, so a release passes through
to the input, each row's collection going with its row.

The value read takes the pair's place under its row, whatever it tiles as: a column, a record of
columns, or a collection a level beneath the key, such as an entry's group. `gather_applied`
gathers the read entries' values, a collection value through `regroup_rows`. A value's own levels
move from beneath `(row, key)` to beneath `row`, so their predicates are restated per row with
`qualified_by` (`restate_value_reads`;
[Restating a moved group](#restating-a-moved-group)). A value whose entry its collection calls
complete, directly or through a complete row, is complete at every level. At the outermost level
the input is one `(key, collection)` record with no keys to project, so it is read whole and the
answer is cut to the requested projection.

A release naming part of a row's value names the same part beneath every key of that row's
collection, a level inserted at the key's position (`with_level_inserted`). The region is exact:
the row's own key holds the value the answer read, and the lookup never reads the others. The
row's key and the collection's keys are released with the row.

### Checked lookup

`CheckedLookup` reads query keys against a shared collection or against the collection in
each paired row. A present entry supplies a `some` arm containing the selected codomain tile.
A missing entry supplies `none` where the collection states the queried position complete.

A query key is read as one complete value. A paired row materializes a tiled key within that
row's path, leaving the collection field available as tiles. An incomplete key withholds the
answer at its query position.

The paired rows' records sit at the innermost value level of their tiling. The levels above it
are the iterations enclosing the lookup, such as a transaction's writer or a loop body around a
comprehension, and a query's path runs through all of them.

The answer holds the query's paths. A selected payload's completion is restated from the
entry's path to the query's path through `restate_value_reads`. An undecided query is withheld.
A query with a growing payload holds its tag and leaves the enclosing path open. A boxed
collection supplies its selected payload in the layout of the payload's extent.

A release at a query's position passes to the input carrying the query. A release inside its
payload is cut from subsequent answers. The shared collection remains available until all
query positions have been released, since multiple queries can select the same entry.

### Where a collection is materialized

Materialization requires complete values. A terminal aggregate extracts its accumulator with
`AggregateKind::extract` before its result becomes a cell. A variant withholds a partial payload,
including an aggregate, until that payload is complete.

A collection reaches an operator in one of two shapes. A **streamed** one carries its keys in
a domain column, one row per key, and is what every consumer that iterates a collection reads.
A **materialized** one is a single map value, a binding list carrying its own keys, which is
what a column holds: a column has one value per row, and a level is not a value.

A producer that knows its values hold a collection hands out the level instead of the cell,
rather than leaving an adapter to open it downstream. Three do:

- A **list literal** builds the table it denotes, recursing on the element extent: a
  collection element contributes its own keys as the level below, and a record element
  holding a collection contributes one sub-tile per field (`list_levels`).
- A **store read** opens each position's stored value the same way, at every depth, so a
  collection-valued key reads as a collection per position rather than a map per position
  (`read_tiling` / `read_tile`, through `open_collections`).
- A **record field** of either keeps the tiling its own term produced, so a projection out
  of it is a tile operation (`SelectField`) rather than a column one.

`CheckedLookup` answers each row against that row's own collection in either shape: the bindings of
a materialized value, or the row's run of a collection level beneath the rows. A key the run lacks
is decided absent once `[position, key]` is complete, and a row's run is complete wherever the level
says so or the rows above it are complete, since completeness closes downward. A level holding one
run for several rows is one collection they share, and a key it lacks is absent once the level
states that position complete. `Sole` and `Drain` take the materialized shape, since nothing reads
the keys: they fold a collection whole, so the element they yield is the collection itself.

A **writer body's parameter record** opens its read slots the same way, so a collection-valued
read reaches the body as a level it can iterate (`commit_operator.rs`'s `body_input_tiling`). Its
**item** slot has nothing to open: the drive holds each row as a one-row slice of the source tile
and runs the slices together, so that slot's tiling is the source's own (`source_item_tiling`,
`column_of_rows`). Deriving it from the item's extent instead reads a record of columns as one
column of records, which is a store read's rule and not a source's.

A projected assignment such as `accounts[i].tax := n` sends the index, field and value to the
store. The store applies that change at the commit position. When a later statement reads the
updated map, the body computes it from the same operands. The writer still forwards each
assignment that fired, even if it leaves the value unchanged.
Only the whole-value form of this update needs
the materialized snapshot. For example, an increment that reads `m[k]` and sends a single
edit for `k` reads the entry directly from the root.

**A per-row collection is complete as soon as its row arrives.** A map value carries its own
keys, so nothing waits on a domain closing to know the group is whole. A producer opening one
says so by naming the rows it delivers in its `domain_predicate`. `MapAggregate` marks each
accumulator terminal where the predicate names its key, rather than reading the predicate as
one bool for the whole domain; without that, an aggregate over a live store holds every row
open forever.

**Its keys repeat across rows.** Two commits of one map carry the same keys, which a nested
tile permits: `validate_tile` asks for uniqueness within a group and no more. A codomain
guard names keys and not the group they sit in, so releasing one would release it in every
other row. `Tile::to_guard` therefore names keys only for the groups its predicate leaves
open, and releases the whole ones by their own outermost key.

---

## Induction stores as a changelog: `InductionStore` and `StoreDenseRead`

An induction store is the recurrence a `mut` loop compiles to: a [`Tile::Store`] changelog
driven by iteration position rather than by concurrent proposals, and so the no-conflict dual of
the commit store, sharing its engine. Op-conversion (`build_induction_store_single`) routes every
induction store here — plain, conditional or feed-carrying, over a finite (list) or an async
(`DataSource`) extent. An induction store has exactly one writer: the writer walk merges a
conditional write into one carry-complete writer (`writes = Case[𝑔 → 𝑤; true → 𝑣]`), so
one realization serves them all.

Nothing here distinguishes a finite source from a streaming one. The tiling protocol treats a
finite source as a stream that happens to terminate, and the memory bound a never-terminating
loop needs comes from [reclaiming the changelog](#reclaiming-the-changelog), which runs the same
way over both.

### The store

`InductionStore` holds one `CommitEngine` per open store. An engine records four things: the
**seed**, the value every key stands at before any change; a **changelog** per key, holding the
positions that wrote it; the **domain**, the positions it has decided; and the **frontier**, the
watermark every position at or below has been decided through. A position a key's changelog omits
is a **carry** for that key: decided, and holding its latest earlier value. The frontier bounds the
domain without being one of its positions, because a reclaim trims the domain and a store resuming
its predecessor's run is decided through positions it never ran. The rendered `Tile::Store` holds
the seed, the domain and the frontier per row, so projecting one row of a nested induction store is
the ordinary row retain. The seed is the base of the step function rather than a point of its
domain, because a changelog is keyed by the positions writes land at and no position stands below
the first. A fold that finds no change at or below the position it asks about resolves to the
seed.

A store opens on the pull its seed arrives, not at subscribe. A seed is ordinary dataflow: `b :=
a` after a loop over `a` settles once that loop reaches its final position, which takes as many
pulls as it has positions. The store reads its seed streams at the head of every `get`, and
`Engines::store_at` opens the engine once every key's seed carries a value, a store waiting on
the slowest of them (`a_store_waits_for_every_accumulators_seed`). Until then the store renders
an undecided frontier and the driver holds its first position back.

The store consumes the body's decision records (`decision_at_index` decodes each write's tag) in
ascending position order from its decided watermark and `step`s the engine. A position appends a
change of the writes that fire; one that fires none, a failed guard, is a carry. The store closes
its frontier when the decision stream goes terminal.

That last rule is an obligation on the body chain. The driver owns the source and closes its
body-input tile, so the store learns the loop is over only if every operator between the two
forwards `domain_predicate`. An operator that renders a decision column under a hardcoded
non-terminal predicate leaves the loop running forever with the right values in it: a hang, not
a wrong answer. The store asserts the converse — a terminal decision stream it has not fully
consumed — but cannot assert this one, because a body that never goes terminal is
indistinguishable from one that is not done yet.

Positions are the source's keys, each a `Position` ordered within its domain, so a `mut` loop
over a map runs with the map's keys as its positions. They are ascending but not contiguous. A
restricted source (`for l in [x for x in xs if p(x)]`) carries its extent's keys, the filtered ones
marked deleted. The decode reads only the surviving positions and the recurrence runs over exactly
those, so the watermark bounds the next position from below rather than naming it. The store
decides no filtered position, and every read of the store runs over the positions it decided, so
no read emits one. Iterating the extent densely and gating the write would need the store to
recover a filter the source's refined extent already carries. A product
source is keyed by a record and a concatenation by a union, so a loop over a product runs its pairs
in lexicographic order and one over a concatenation runs each part in turn.

### The driver

`InductionDriver` owns the iteration source and produces the body's `(prev…, item)` input. It
holds no part of the recurrence and reads the store on two axes:

- The **frontier** is a position cursor. `step` advances the watermark whether or not the
  position wrote anything, so a frontier equal to `emitted_through` says every emitted position
  is decided and the next may go.
- The **previous accumulator** is the key's value at the frontier (`store_value_now`): the value
  after the predecessor iteration's position, which is what the recurrence means.

What the driver keeps is `emitted_through`, the item cursor, because a restricted source's
positions are sparser than its extent's and the frontier does not name the next one. The next
position is the smallest delivered path above it, and it goes only once the source calls every
path before it complete. The paths before a position are those through keys each level's domain
holds (`held_path_prefix`): a list holds no negative index, so no path through one can arrive. A
source need not deliver in the drive's order: a product or a concatenation with a streamed part
delivers a later position before an earlier one. The drive never looks back, so a path arriving
below the cursor would be dropped. It waits on the paths before the next position and on nothing
after it. An emitted row is otherwise a function of the store tile and the source tile. The driver decodes the source into `(path, item)` pairs
(`decode_source_paths`), since an async source's domain arrives unordered and compacts as its
consumed prefix is released.

The driver reads the source when the source has notified since the last read, and answers every
other pull from the last decode (`DecodedSource`: the undelivered items in drive order, and every
path the source held, deleted rows included). A tile only grows between a source's notifications
and the driver's own releases, so the last read still describes it. An emitted position leaves
the decode, and a release forgets every path through it. A pull that emits one position costs
that position, and a loop over `n` rows costs `n` rather than `n²`. The source notifies through a
flag the driver sets ahead of the forwarding consumer, because the forwarding consumer drops a
notification that re-enters it behind a closed gate. The nested drive's enclosing-parameter and
reseed streams are still decoded on every pull (`decode_pairs_pathed`), as are the row-level
completeness reads over the undelivered paths, so a nested loop keeps the quadratic term.

The driver releases the source prefix it has consumed: every position it has emitted, and every
filtered row it has read past. A filtered row stays in the source tile, marked deleted, and no
decision or ack ever names it, so the driver releases it once the source calls it complete along
with every path before it. Releasing a prefix the source has not called
complete would name a position still to arrive, and a drive placed across a reload resumes past
whatever its predecessor released. A transaction driver releases exact decided-absent regions without requiring a prefix.

A flat induction driver also releases keys the source proves absent beyond its consumed prefix.
It records that absence independently of the next item to execute. Such keys require no decision
and do not permit a delivered item to run out of order. Completion of a whole child domain closes
its enclosing row, including when the source states completion only at the child level.

A **nested drive** is the same driver at a deeper path, carrying two additions in `NestedDrive`.
It **reseeds** at each enclosing position: a boundary is a position whose enclosing components
differ from the last one emitted, and there the previous accumulator comes from the accumulator's
reseed stream rather than from the store. It **passes the enclosing parameter through**, because
parameter elimination gave the body `((ᴘ, Pos), slots)`, and rewriting that would leave each
inner level's own type stale. At depth zero both vanish: the only boundary is the first position,
where the store already holds its seed.

A nested drive states which rows at each level are complete, and a row is complete once the
source will put no more positions under it and the store has folded every position it did. The
first half is the source's statement, which the drive accumulates across pulls: the source may
stop stating a row once the drive has released it, and the store can fold the row's last
position after that release. The second half is that no position under the row is left to
decide: no position the source has delivered and the drive has not emitted, and no emitted
position past the store's frontier. Positions run in order, so everything at or below the
frontier is decided. The drive counts the positions it has emitted as well as those the source
still holds, because an emitted position is released back to the source before the store decides
it. A row with no position under it is folded when it arrives, so a source that holds no
positions leaves every row folded.

### One induction store at every depth

`Engines` is a tree with one node per collection level above the stores and an engine at each
leaf. A loop inside one loop has one level, a loop inside two has two, and a loop on its own has
none and is reached at the empty path. The depth lives in the tree, so the code walking it has no
depth-specific case:

- `render_engines` walks the tree, and `store_tile` assembles a run of engines into one
  `Tile::Store` whose per-key changelogs group CSR-wise by store.
- `decided_paths` reads a body's decisions as paths, one component per level, in drive order, and
  `open_at` opens the store a path names.
- `domain_prefix` spells what a drive has consumed as one arm per level.

At depth zero each of these is its one-component case.

### One position per pull

The cyclic `FanOut` serves a snapshot taken before the traversal began, so a position decided
during a pull is not visible until the next. The store's producer is on the stack for the whole
traversal, so no arrangement of driver, body and store refreshes the memo mid-pull. The driver
wakes its consumer when a pull emits a row or states a level complete further, and the store
wakes its readers whenever its output changes
([The notification contract](#the-notification-contract)). Neither wakes itself while waiting,
so a stuck nest is quiescent rather than busy.

Each pull renders the retained changelog, so the cost of a pull follows retention, which
[reclamation](#reclaiming-the-changelog) bounds. Having the store publish its freshly rendered
tile into its own fan's memo, so the driver sees the position it just decided, would allow a
multi-position driver, but it inverts `get`'s direction, and is not done.

### Reads

**`StoreDenseRead`** folds one key's changelog at every position the store decided, producing
`Fun(D, V)`. The positions are the store's own domain, not an enumeration of the loop extent, so
a restricted source's read spans the positions the recurrence ran at. They are ascending by
construction, which a co-iterated read needs to align by domain value through `zip_arms_at`. The
fold is one ascending pass (`fold_changelog_key_ascending`) and reads the changelog rather than
the frontier, so a carry position takes the latest earlier write and a leading carry takes the
seed. A **carry** read (`carry_forward: true`, an accumulator) resolves at every position; a
**tap** read (`carry_forward: false`) appears only at the positions whose own change wrote the
key (`store_delta_at`).

Under rows the read produces the same shape per enclosing position: one history per row, each folded
against that row's own store, so a position that writes nothing resolves to the value its row
began with rather than the previous row's last write. A row's positions at or below its frontier
are decided, so the read states them complete beneath that row rather than waiting for the row
to close. A step in a row also states every row before it complete, at each level above,
including the rows before the first key a list holds: the drive is sequential, so it has run them
all.

The trailing read of an accumulator, `final_read(history)`, is a `StoreFinalRead`: the key's
value once the store has settled, sampled from the store rather than reduced from a stream, and
the seed where the loop ran no position. `mut_elim` mints it as a sample, as `transact_phase`
mints `await_final`'s, because a reduction is the wrong term for it: a store resuming mid-fold
has not decided its predecessor's positions, so a reduction over its history would find nothing
and answer with the declared init instead of the value carried in.

An inner loop's trailing read is the same term over one store per enclosing position:
`StoreFinalRead::per_row_at` answers each row its store's value once the induction store calls the
row complete. Every enclosing position has a store, a row whose inner loop runs no position
included, because a nested `Transact`'s seed is a morphism of the enclosing position and so arrives
for every row: the store opens a row at its first decision, or once the drive calls it complete
where it has none, and the row's value is then its seed.

A co-iterated read (`for r in …: cnt += 1; with begin(): store := store + cnt`) consumes the
dense read directly.

A `Tile::Store` carries terminality on its `terminal` flag and keeps each row's watermark `w` in
`frontier` when it closes, so `store_frontier` reads `w` directly and a trailing run of carries is
counted.

### Reply feeds

A feed inside the loop (`out << e`) rides the writer decision as a `__to_<defer>` field, as a commit
writer's reply tap does. Op-conversion appends each tap as a write-only changelog key after the
accumulator keys, and the store applies each tap's tag: a `` `fired `` tap joins the position's
change, an `` `idle `` one is omitted. A `__to_<defer>` read is a tap `StoreDenseRead`, so the
feed's stream spans exactly the fired positions. A conditional feed (`if p: out << e`) has the same
shape: the letrec phase makes its guard the tap's `` `fired `` condition, so a position that only
feeds still appends a change carrying the tap. Because the driver runs in position order, the tap
stream is position-ordered even over an async source, whose domain arrives in arbitrary order.

### Compound accumulators

A mutable variable holds one `Value`, so a tuple or record accumulator is stored materialized, as a
`Scalar(Record)` codomain, while a tuple or record literal compiles to a struct-of-arrays `Record`
tiling. The two meet at the mutable variable's boundaries, where `scalar_tile_to_column_value`
materializes and `column_value_to_tile` opens a value into a declared tiling. Three sites do this:
the seed decode (`seed_value`, reading a tile's row as the one value a store holds), the
conditional-write decision merge (`flat_merge`), and the trailing read. A compound accumulator
therefore folds, reads its own writes, carries and writes conditionally as a scalar one does. The
commit store shares all three, so a `Cell({Int, Int})` or `Cell({x: Int})` threads
through the same seed decode and decision merge.

### Reclaiming the changelog

The compiler subscribes a store's final reads through a current-value slot: a flat store's through
`FanOut::current_slot`, and a nested store's per-row reads through `FanOut::current_slot_read_by`.
Each publication of the store widens these slots' release (`Cycle::publish`). A flat store's slot
releases through the current frontier. A nested store's slot releases, under each running row, the
positions strictly below that row's frontier. A release that named every position of a row would
release the row whole, and the store would reclaim a row the per-row read has not yet answered. A
complete row names nothing further, and holds what its last publications left until its consumer
releases it whole (`commit_operator::current_values_release`). The release meet
still includes every historical reader, and the store preserves the carry values needed to read its
current state. A final read therefore retains its eventual value without pinning every preceding
change while its source stays open. The slot's answer leaves out the history it released this way,
which its reader never released, so the slot's `TileProducer::withheld_guard` names it, and the
release and completeness checks in `TileProducer::get` exempt it.

An induction store reclaims its changelog as it runs, at any depth. Each reader releases what its
consumer has taken; the drive releases through the frontier; the `FanOut` in front of the store
meets the branches; and `InductionStoreProducer::release_impl` hands the meet to
`CommitEngine::gc_released_prefix`, one store at a time. The meet cannot advance past a branch that
has released nothing, so a reader holding its branch until it retires holds every version of every
key for the length of the run. `StoreFinalRead` releases a flat store only when it retires, and a
row of a nested store only when its consumer releases the row. `ExtractFinal` over a stream releases
below the highest position it has seen.

A flat loop's induction stores hold at most 2 values at 10, 45 and 90 positions
(`a_flat_loop_holds_the_same_store_state_at_any_length`). Over `for y in [1, 2]: total += x * y`
nested in 5, 10 or 20 enclosing positions, the stores never hold more than 10 values at once,
counting bases, changelog entries and decided positions as `TileProducer::state_info` does
(`a_long_nest_holds_the_same_store_state_at_any_length`); without the reclaim they hold two more per
enclosing position. Over `for y in [1, …, 𝑛]` nested in 5 enclosing positions, the stores and the
fan-outs over them hold the same number of values at 𝑛 of 5, 10 and 20
(`a_long_inner_loop_holds_the_same_store_state_at_any_length`); without the per-row slot's release
the fan-outs hold four more per inner position. While the rows run, every publication leaves a
nested store holding the same number of values at any row length
(`a_per_row_current_slot_bounds_a_running_store_at_every_publication`). Retention is O(keys) plus the slowest reader's lag,
independent of how many positions have run and of how many rows.

A commit store reclaims the same way. The `TransactDriver` releases through the last change strictly
below the frontier; a `TransactWriter` with read keys releases strictly below the oldest tick it
read, and one without releases through the frontier; each publication of the store widens the
release of the final read's current slot through the frontier (`Cycle::publish`).
`release_store_below` states the strictly-below bounds once, and `release_store_through` the
inclusive bound of a writer without read keys.

**A reader forwards the region it was released, unchanged.** It computes no bound of its own,
because the rules below make which versions a later fold can reach the store's question, and the
store is the side that holds the answer. A release naming a row of a read names the same row of
the induction store, since the two tilings agree on every level above the store, so one forward
serves either depth. `StoreFinalRead` under rows holds one value where the induction store holds a
store, so it passes on a row's release only once that row's value is released whole
(`through_shared_levels`).

**A transaction store advances its base.** Each initialized cell starts at its seed. Once all
readers release ticks through 3, a cell written at ticks 1 and 5 takes its value at 1 as its
base and keeps the write at 5. A read at tick 4 returns the base. The cell retains tick 1 for
validation even if no later write remains. The store tile names the greatest write tick folded
into any base. A cell can become initialized at the same tick, and a cell already present keeps
its value at that base tick.

**An induction store keeps the carry source a live position reads.** For each key the entry from the
released prefix is the prefix folded to one replacement (`CommitEngine::gc_released_prefix`), and
it is kept only where some position can still fold back to it:

- where the key has no change above the boundary, since every later position reads this entry,
  including positions the store has not run yet; or
- where the key's next change above the boundary is a replacement and the earliest live position
  lies below it; or
- where the key's next change above the boundary is an entry edit, which folds over whatever
  stands beneath it, so the prefix is always kept.

Otherwise every live position reads a change of its own and the entry goes. The kept entry is
a replacement holding the folded value, not a copy of the prefix's latest write: for a scalar the
two are the same value, and for a collection the fold of the prefix's replacements and edits is
what the later positions read. Keeping each key's latest write overall instead is wrong: a key
written at positions 1 and 5 and released through 3 still answers position 4 from the write at 1,
and without it position 4 folds back to the seed, a value the recurrence never held there. The
drive, and the current slot a flat `StoreFinalRead` reads through, both release through the
frontier, and the read then folds at it, which the first case keeps safe.

The replacement is stored at the position of the prefix's last change, so a reclaim rewrites the
cell at a position that already has one: an edit there becomes a replacement. That is the one place
a producer changes a value at a known position, an exception to the rule in
`src/interpreter/CLAUDE.md`, and it is sound because the fold at every position still live is
unchanged. It is also why `completion_view` checks a store's changelogs by their positions and by
the folded value at each, and not by their cells: two renders of one store, before and after a
reclaim, agree on those and may differ in the cells.

**A reclaim trims the domain and leaves the frontier.** A release says a position will not be read
at again, not that the store never ran it, and where each row has got to is its own entry of the
store's frontier. A frontier recovered from the domain instead — the highest decided position —
reads a finished row whose positions were all reclaimed as one that never started, and the drive
above it never learns it can move on.

**A row the meet names whole leaves the engine tree and the render together.** The drive's
release names every row before the one it is running whole (`domain_prefix`), and
`StoreFinalRead` under a nest forwards its consumer's release of a row, which names that row of
the store.
Where every branch names a row, so does the meet, and `Engines::remove_covered` drops that row in
the same release that reclaims the rest. The next render therefore cannot rebuild what was
released, which `TileProducer::get` asserts against. The row's watermark goes with it, and a
store whose next row has not opened then shows no frontier at all, so the driver compares its
cursor against the furthest frontier it has read (`decided_through`). The store decides in drive
order and never undoes a decision, so that frontier still holds. A loop over the groups beneath
a loop over a group's elements reaches this: the next inner row's seed waits on the loop around
it, which reads the finished row's final value and releases it first.

The driver's own release runs outward, to the iteration source. It reclaims the consumed prefix as
`emitted_through` advances and releases the source in full once the source is complete and every
delivered position has been emitted, which ends the driver.

**A nested induction store's inputs release as the drive passes them.** The enclosing parameter
(`pairs`) is keyed by the body's `(enclosing, position)` pairs, and the driver reads it only at
positions past its cursor, so it releases it through `emitted_through`. The region is
`domain_prefix` over the path with its last two components composed back into the pair, which
`Predicate::at_or_below` spells as a staircase over the pair's fields. Each accumulator's seed is
keyed by the enclosing positions and read once per row: the driver reads it as the reseed at a
row's first position, and the store reads it to open the row. The driver therefore releases the
rows through its cursor's, and the store the rows through the path it has decided
(`release_seeds_through`). Seed and reseed are one stream behind a `FanOut`, so either consumer
holding its branch pins it. The pairs are built from the enclosing input by `Product` and
`Uncurry`, which re-deliver the whole run on every pull unless it is released. `Uncurry` forwards a
release of pairs as the inner keys they name under their outer keys, under whatever standing rows
qualify it, so the row being run is reclaimed as it goes rather than when it finishes.

## Open Challenges

### Streaming Joins
The current join design assumes a complete batch before emitting results. For true streaming joins
with incrementally advancing yield guards:
- How do we emit partial results as new batches arrive?
- Candidate approach: symmetric hash join (build on both sides, emit matches as data arrives)
- Windowed joins for time-ordered streams

### Multi-Level Nesting Optimization
Composing `parent_indices` through many nesting levels may be expensive. Trade-off: precompute
transitive indices (t1→t3 directly) vs. recompute on demand.

### Cycles
None of the above algorithms guarantee termination in the presence of cycles in the dataflow
graph. Detecting convergence (rather than truncating iteration) is an open problem.


## Immutable producer reads

Every producer implements `get_impl(&self, guard)` and exposes `get(&self, guard)`.
Operators read their existing inputs directly. Stateful breakers maintain their output during
consumption; reads observe that snapshot. A read does not step a loop, construct a transaction
attempt, fold aggregate contributions, or refresh a Cartesian source domain. Cartesian source
consumers ingest arrivals through the dispatcher's range-completion notifications.

The immutable `get` wrapper validates tiling, projections, releases and completeness, and records
probe observations. Validation history and read bookkeeping use interior mutability on each
canonical producer; there is no separate read context or mutable post-read traversal.

Converse correlations, zip presence and nested source-key correlations remain on their canonical
operators. A producer that compacts the rows its input answered deleted keeps no record of them
([The release contract](#the-release-contract)). Reads record newly discovered rows without
releasing inputs. Consumption and native release callbacks reclaim retained state. Repeated and
empty release deliveries also run native reclamation, because a later read can discover additional
rows belonging to a region already released. An ordinary fan-out forwards one empty callback after a
new input pull if the shared release stays unchanged. A cyclic fan-out stops an unchanged release at
the recurrence.

## Concurrent native consumption

Memo caches, aggregate accumulators, and map-aggregate group state use canonical `RwLock`s.
Their immutable `consume_impl` reads the existing input, integrates the received tile into
shared state, drops its output lock, and releases consumed input through native `release(&self)`.
Each claimant calls the shared breaker directly and lands its buffered publications before
acknowledging the morsel.

There is no producer-wide lock around `get` or `release`. Shared caches, accumulated obsolete
guards, correlations and read validation history synchronize their own state. Reads obtain owned
snapshots before computing; memo reclamation drops its cache lock before releasing inputs.
The producer wrapper therefore does not serialize computation on unrelated morsels.
Canonical breaker handles use shared access for both reads and releases; control breakers retain
a mutex around the state consumption and reclamation mutate. There are no worker retention pins,
deferred releases, per-worker producer graphs, read contexts, or worker-local aggregate maps.

Control producers implement their native methods directly. Their mutexes hold plain mutable
data, without another producer implementation or a second `ProducerBase`. Immutable
configuration stays on the producer. A transaction store holds the state of its writers.
Helpers borrow the already locked data rather than reacquiring its mutex. Completion pushes
happen after the data lock is dropped.
