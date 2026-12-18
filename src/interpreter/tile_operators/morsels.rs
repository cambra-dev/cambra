//! Position cuts for range sources and fan-out publications.
use super::{Extent, FunctionGuard, Predicate, Source, TileGuard, Tiling, Value, cut_runs};
use crate::interpreter::Projection;
use intervalsets::Bounding;

/// The single-threaded driver has a tiling in place of a leaf subscription. Ask a
/// finite range for its cuts and keep other inputs whole.
pub(crate) fn range_morsels(input: &Tiling, region: &TileGuard, rows: usize) -> Vec<TileGuard> {
    let (Some(domain @ Extent::UIntRange(_)), TileGuard::Function(FunctionGuard::Domain(keys))) =
        (input.domain_extent(), region)
    else {
        return vec![region.clone()];
    };
    domain
        .morsels(&Projection::admitting(keys.clone()), rows)
        .iter()
        .map(Projection::collection_guard)
        .collect()
}

/// Count held positions when choosing cuts. The pieces still cover the whole
/// announced region, including gaps and the tail beyond the final held key.
pub(super) fn cut_extent(domain: &Extent, keys: &Predicate, rows: usize) -> Vec<Predicate> {
    let Extent::UIntRange(positions) = domain else {
        return vec![keys.clone()];
    };
    let Some(range) = closed_runs(positions, |at| Some(u128::from(*at)), None) else {
        return vec![keys.clone()];
    };
    let runs = match keys {
        Predicate::True => range,
        Predicate::Intervals(held) => {
            // An unbounded end of a run of keys is the first or last `u64`.
            let Some(held) = closed_runs(held, index_position, Some((0, u128::from(u64::MAX))))
            else {
                return vec![keys.clone()];
            };
            intersect_runs(&range, &held)
        }
        _ => return vec![keys.clone()],
    };
    cut_runs(keys, domain, runs, rows as u128, index_key)
}

/// The positions both `a` and `b` hold, each a list of closed runs in ascending order.
fn intersect_runs(a: &[(u128, u128)], b: &[(u128, u128)]) -> Vec<(u128, u128)> {
    let (mut i, mut j, mut both) = (0, 0, Vec::new());
    while i < a.len() && j < b.len() {
        let (first, last) = (a[i].0.max(b[j].0), a[i].1.min(b[j].1));
        if first <= last {
            both.push((first, last));
        }
        if a[i].1 < b[j].1 {
            i += 1;
        } else {
            j += 1;
        }
    }
    both
}

/// Split finite outer intervals of `UInt`s or of list indices by position. A publisher that
/// cannot estimate how many positions hold data can bound the number of morsels created for a
/// sparse region.
///
/// `domain` is the domain of the guard's keys. A region of `Int`s is cut by position only where
/// the domain is a range (`Extent::UIntRange`), whose keys are dense.
pub(super) fn cut_positions(
    guard: &TileGuard,
    domain: Option<&Extent>,
    rows: usize,
    max_pieces: usize,
) -> Vec<TileGuard> {
    let TileGuard::Function(FunctionGuard::Domain(region @ Predicate::Intervals(held))) = guard
    else {
        return vec![guard.clone()];
    };
    // A position reader answers `None` for a key it does not read, which leaves the region whole.
    let (domain, (position, key)): (_, PositionReader) = match domain {
        Some(Extent::UIntRange(_)) => (Extent::all_indices(), (index_position, index_key)),
        _ => (Extent::UInt, (uint_position, uint_key)),
    };
    let Some(runs) = closed_runs(held, position, None) else {
        return vec![guard.clone()];
    };
    let positions: u128 = runs
        .iter()
        .map(|&(first, last)| (last + 1).saturating_sub(first))
        .sum();
    let stride = (rows as u128).max(positions.div_ceil(max_pieces as u128));
    cut_runs(region, &domain, runs, stride, key)
        .into_iter()
        .map(|keys| TileGuard::Function(FunctionGuard::Domain(keys)))
        .collect()
}

/// The runs of `runs` as closed `(first, last)` pairs of positions, in ascending order. `at` reads
/// an end's position, and an open end moves one position inward. An unbounded first end takes
/// `unbounded`'s first, and an unbounded last end its last. `None` where `at` reads no position,
/// where a run has an unbounded end and `unbounded` is `None`, or where an open last end sits at
/// position 0.
fn closed_runs<T: intervalsets::numeric::Domain>(
    runs: &intervalsets::IntervalSet<T>,
    at: impl Fn(&T) -> Option<u128>,
    unbounded: Option<(u128, u128)>,
) -> Option<Vec<(u128, u128)>> {
    runs.intervals()
        .iter()
        .map(|run| {
            let first = match run.left() {
                Some(bound) => at(bound.value())? + u128::from(!bound.is_closed()),
                None => unbounded?.0,
            };
            let last = match run.right() {
                Some(bound) => at(bound.value())?.checked_sub(u128::from(!bound.is_closed()))?,
                None => unbounded?.1,
            };
            Some((first, last))
        })
        .collect()
}

/// `value`'s position, where it is a `Value::UInt`.
/// Reads a key's position, and builds the key at a position.
type PositionReader = (fn(&Value) -> Option<u128>, fn(u128) -> Value);

fn uint_position(value: &Value) -> Option<u128> {
    match value {
        Value::UInt(at) => Some(u128::from(*at)),
        _ => None,
    }
}

fn uint_key(position: u128) -> Value {
    Value::UInt(u64::try_from(position).expect("a cut lies within its unsigned range"))
}

/// `value`'s position, where it is a list index.
fn index_position(value: &Value) -> Option<u128> {
    match value {
        Value::Int(at) => at.to_u64().map(u128::from),
        _ => None,
    }
}

fn index_key(position: u128) -> Value {
    Value::index(u64::try_from(position).expect("a cut lies within its unsigned range"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::{BaseType, tile_operators::partition_gap};
    use intervalsets::{Interval, IntervalSet};

    /// Each run's ends close inward where open, an unbounded end takes the given default or none,
    /// and a bound that is no position reads none.
    #[rstest::rstest]
    #[case::closed(Interval::closed(Value::UInt(2), Value::UInt(5)), None, Some((2, 5)))]
    #[case::open_first(Interval::open_closed(Value::UInt(2), Value::UInt(5)), None, Some((3, 5)))]
    #[case::open_last(Interval::closed_open(Value::UInt(2), Value::UInt(5)), None, Some((2, 4)))]
    #[case::unbounded_last(
        Interval::closed_unbound(Value::UInt(4)),
        Some((0, u128::from(u64::MAX))),
        Some((4, u128::from(u64::MAX)))
    )]
    #[case::unbounded_first(
        Interval::unbound_closed(Value::UInt(3)),
        Some((0, u128::from(u64::MAX))),
        Some((0, 3))
    )]
    #[case::unbounded_without_a_default(Interval::closed_unbound(Value::UInt(4)), None, None)]
    #[case::not_a_position(Interval::closed(Value::int(1), Value::int(2)), None, None)]
    fn closed_runs_reads_each_end(
        #[case] run: Interval<Value>,
        #[case] unbounded: Option<(u128, u128)>,
        #[case] expected: Option<(u128, u128)>,
    ) {
        let runs = IntervalSet::from(run);
        assert_eq!(
            closed_runs(&runs, uint_position, unbounded),
            expected.map(|run| vec![run])
        );
    }

    #[test]
    fn bounded_cuts_preserve_gaps_and_limit_morsels_across_the_full_uint_range() {
        use crate::interpreter::tile_operators::test_helpers::keys_between;
        let region = keys_between(2, 4).union(&keys_between(100, 103));
        let pieces = cut_positions(&region, Some(&Extent::UInt), 4, 64);
        assert_eq!(pieces.len(), 2);
        assert_eq!(partition_gap(&region, &pieces), None);
        assert_eq!(pieces[1], keys_between(101, 103));

        let region = keys_between(0, u64::MAX);
        let pieces = cut_positions(&region, Some(&Extent::UInt), 1, 64);
        assert_eq!(pieces.len(), 64);
        assert_eq!(partition_gap(&region, &pieces), None);
    }

    #[test]
    fn held_keys_and_range_runs_cut_the_same_sparse_region() {
        let domain = Extent::UIntRange(IntervalSet::new(vec![
            Interval::closed(2, 4),
            Interval::closed(8, 9),
        ]));
        for rows in [1, 2, 3, 5, usize::MAX] {
            let keys = [8, 4, 2, 9, 3, 8].map(Value::index);
            let held = crate::interpreter::tile_operators::cut_region_at_keys(
                &Predicate::True,
                keys,
                rows,
                &domain,
            );
            assert_eq!(held, cut_extent(&domain, &Predicate::True, rows));
        }
    }

    /// A region of several runs is cut every `rows` of the positions it and the range both hold.
    #[test]
    fn a_range_cut_counts_only_positions_in_the_region() {
        let input = Tiling::data_function(
            Extent::UIntRange(IntervalSet::from(Interval::closed(0, 9))),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let region = TileGuard::Function(FunctionGuard::Domain(Predicate::Intervals(
            IntervalSet::new(vec![
                Interval::closed(Value::index(2), Value::index(4)),
                Interval::closed(Value::index(8), Value::index(20)),
            ]),
        )));
        let morsels = range_morsels(&input, &region, 2);
        assert_eq!(partition_gap(&region, &morsels), None);
        let held: Vec<Vec<u64>> = morsels
            .iter()
            .map(|morsel| {
                let TileGuard::Function(FunctionGuard::Domain(keys)) = morsel else {
                    panic!("a morsel of keys")
                };
                (0..=9)
                    .filter(|key| keys.contains(&Value::index(*key)))
                    .collect()
            })
            .collect();
        assert_eq!(held, vec![vec![2, 3], vec![4, 8], vec![9]]);
    }

    /// A range covering every `u64` is cut without overflowing its count of positions.
    #[test]
    fn a_seed_over_every_u64_is_cut_at_the_multiples_of_rows() {
        let input = Tiling::data_function(
            Extent::UIntRange(IntervalSet::from(Interval::closed(0, u64::MAX))),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let morsels = range_morsels(&input, &input.universal_guard(), 1 << 63);
        assert_eq!(morsels.len(), 2);
        assert_eq!(partition_gap(&input.universal_guard(), &morsels), None);
        let TileGuard::Function(FunctionGuard::Domain(second)) = &morsels[1] else {
            panic!("a morsel of keys")
        };
        assert!(second.contains(&Value::index(1 << 63)));
        assert!(!second.contains(&Value::index((1 << 63) - 1)));
    }

    /// A range of several runs is cut every `rows` positions counted across the runs: positions
    /// `0..=3` and `6..=8` at `rows` 2 are cut before `2`, `6` and `8`.
    #[test]
    fn a_seed_over_several_runs_counts_positions_across_them() {
        let runs = IntervalSet::new(vec![Interval::closed(0, 3), Interval::closed(6, 8)]);
        let input = Tiling::data_function(
            Extent::UIntRange(runs),
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        let morsels = range_morsels(&input, &input.universal_guard(), 2);
        assert_eq!(partition_gap(&input.universal_guard(), &morsels), None);
        let held: Vec<Vec<u64>> = morsels
            .iter()
            .map(|morsel| {
                let TileGuard::Function(FunctionGuard::Domain(keys)) = morsel else {
                    panic!("a morsel of keys")
                };
                [0, 1, 2, 3, 6, 7, 8]
                    .into_iter()
                    .filter(|key| keys.contains(&Value::index(*key)))
                    .collect()
            })
            .collect();
        assert_eq!(held, vec![vec![0, 1], vec![2, 3], vec![6, 7], vec![8]]);
    }
}
