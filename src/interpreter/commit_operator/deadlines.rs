//! A timer wakes a history reader when a previously held position becomes eligible.
//! Both pulls and the coordinator read the published store tile. The timer stores no
//! changes, deadlines or separate record of progress.
use super::*;
use crate::interpreter::tile_operators::Source;
use std::sync::Arc;
use std::time::{Duration, Instant};

pub(super) struct Deadlines {
    pub(super) age: Duration,
    pub(super) key: Value,
    pub(super) publication: Box<dyn Fn() -> Option<Arc<Tile>> + Send + Sync>,
}

impl Deadlines {
    /// The commit timestamps form a nondecreasing sequence. Missing stamps precede the
    /// first timed subscription. A gap needs no timer, but a pending write bounds all
    /// subsequent delivery even after the last writer closes.
    pub(super) fn eligible(&self, store: &Tile, decided: &Predicate, now: Instant) -> Predicate {
        let Some((ticks, changes)) = changelog(store, &self.key) else {
            return decided.clone();
        };
        eligible_prefix(ticks, changes, decided, self.age, now)
    }
}

fn eligible_prefix(
    ticks: &Tile,
    changes: &Tile,
    decided: &Predicate,
    age: Duration,
    now: Instant,
) -> Predicate {
    let mut lo = 0;
    let mut hi = ticks.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if let Some(StoreRow::Edit(_, Some(at))) = changes.store_row(mid)
            && now.saturating_duration_since(*at) < age
        {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    if lo == ticks.len() {
        decided.clone()
    } else {
        decided.intersect(&Predicate::below_in(ticks.index_at(lo), &Extent::UInt))
    }
}

impl Source for Deadlines {
    fn available(&self) -> Projection {
        let Some(store) = (self.publication)() else {
            return Projection::Nothing;
        };
        let Tile::Store { closures, .. } = store.as_ref() else {
            return Projection::Nothing;
        };
        let end = closures.at(0);
        let decided = if end.terminal || end.closed_keys.contains(&self.key) {
            Predicate::True
        } else {
            store.to_guard().whole_keys()
        };
        Projection::admitting(self.eligible(&store, &decided, Instant::now()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_the_first_pending_tick_is_announced_at_its_deadline() {
        let now = Instant::now();
        let age = Duration::from_millis(1);
        let ticks = Tile::from_uints(vec![3, 7]);
        let changes =
            StoreRow::tile([now, now + age].map(|at| StoreRow::Edit(Change::Remove, Some(at))));
        let prefix = |when| eligible_prefix(&ticks, &changes, &Predicate::True, age, when);
        assert!(prefix(now).contains(&Value::UInt(2)));
        assert!(!prefix(now).contains(&Value::UInt(3)));
        assert!(prefix(now + age).contains(&Value::UInt(6)));
        assert!(!prefix(now + age).contains(&Value::UInt(7)));
        assert_eq!(prefix(now + age + age), Predicate::True);
    }
}
