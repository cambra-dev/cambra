use super::{FunctionGuard, Predicate, TileGuard, Value};
use intervalsets::Bounding;

/// Keys physically present in a flat collection. Completion also describes absent
/// positions, so its width cannot tell us how many rows a release will remove.
#[derive(Debug, Default)]
pub(super) struct RowRanks {
    keys: Vec<u64>,
    ends: Vec<usize>,
}

fn number(key: &Value) -> Option<u64> {
    match key {
        Value::UInt(i) => Some(*i),
        Value::Int(i) => i.to_u64(),
        _ => None,
    }
}

impl RowRanks {
    /// A new group joins an existing index. Before the first release the
    /// collection itself owns all the keys and there is no index to update.
    pub(super) fn insert(&mut self, key: &Value) -> Option<()> {
        self.keys.push(number(key)?);
        Some(())
    }

    /// The caller supplies only rows appended since the previous release.
    /// A prefix takes two binary searches per sorted run.
    pub(super) fn defer(
        &mut self,
        rows: usize,
        released: &TileGuard,
        add: impl FnOnce(&mut Self, usize) -> Option<()>,
    ) -> bool {
        if rows < 256 {
            return false;
        }
        let TileGuard::Function(FunctionGuard::Domain(Predicate::Intervals(ranges))) = released
        else {
            return false;
        };
        let old = self.keys.len();
        if old != rows && add(self, old).is_none() {
            return false;
        }
        assert_eq!(
            self.keys.len(),
            rows,
            "the rank index contains one key per retained row"
        );
        let mut start = self.ends.last().copied().unwrap_or(0);
        if start < rows {
            // Ordered appends extend the last run. Merge disordered runs only
            // when the new run reaches half the size of its predecessor.
            self.keys[start..].sort_unstable();
            while let Some(&end) = self.ends.last() {
                let prior = self.ends.iter().rev().nth(1).copied().unwrap_or(0);
                if self.keys[end - 1] > self.keys[end] {
                    if end - prior > 2 * (rows - start) {
                        break;
                    }
                    self.keys[prior..].sort_unstable();
                }
                self.ends.pop();
                start = prior;
            }
            self.ends.push(rows);
        }
        let mut obsolete = 0;
        let mut start = 0;
        for &end in &self.ends {
            let keys = &self.keys[start..end];
            start = end;
            for range in ranges.intervals() {
                let below = match range.left() {
                    None => 0,
                    Some(b) => {
                        let Some(x) = number(b.value()) else {
                            return false;
                        };
                        keys.partition_point(|k| *k < x || (*k == x && !b.is_closed()))
                    }
                };
                let through = match range.right() {
                    None => keys.len(),
                    Some(b) => {
                        let Some(x) = number(b.value()) else {
                            return false;
                        };
                        keys.partition_point(|k| *k < x || (*k == x && b.is_closed()))
                    }
                };
                obsolete += through - below;
                if obsolete >= rows.div_ceil(4) {
                    return false;
                }
            }
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::tile_operators::test_helpers::indices_between;

    #[test]
    fn backwards_arrivals_and_sparse_releases_count_only_retained_keys() {
        let mut ranks = RowRanks::default();
        for n in 256..=1024_usize {
            let add = |r: &mut RowRanks, old: usize| {
                for i in old..n {
                    r.insert(&Value::index(3000 - 2 * i as u64))?;
                }
                Some(())
            };
            let last = 3000 - 2 * (n as u64 - 1);
            let hi = last + 2 * (n.div_ceil(4) as u64 - 1);
            let g = indices_between(0, hi - 1);
            assert!(ranks.defer(n, &g, add));
            assert!(ranks.defer(n, &g, |_, _| panic!("repeated release revisits the tile")));
            assert!(!ranks.defer(n, &indices_between(0, hi), |_, _| unreachable!()));
            assert!(ranks.ends.len() <= 12, "sorted runs grow geometrically");
        }
    }
}
