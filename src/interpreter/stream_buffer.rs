//! Shared buffer for uint-indexed stream sources.
//!
//! [`UIntStreamBuffer`] captures the buffer and the sliding-window indexing
//! common to streaming `UInt → T` data sources (stdin, HTTP server,
//! etc.). Which producer has released what is
//! [`ProducerReleases`](crate::interpreter::producer_releases::ProducerReleases),
//! which every source keeps rather than only these.

use crate::interpreter::Tile;
use intervalsets::{
    Bounding, Interval, IntervalSet,
    ops::{Difference, Intersection},
};
use log::trace;
use smol_str::SmolStr;
use std::collections::BTreeMap;

use crate::interpreter::{
    ColumnValue, Value, producer_releases::ProducerReleases, row_index, tiling::Predicate,
};

/// The most messages a channel-fed source takes in one poll
/// ([`check_for_new_data`](crate::interpreter::DataSourceDomainExtentImpl::check_for_new_data)).
/// Without a bound, a sender that keeps the channel full keeps the poll draining it. The other
/// sources then get no poll, the rows the poll took get no execution, and a pause or reload waits
/// for a drained boundary that does not come. What a poll leaves waits in the channel for the next
/// one.
pub(crate) const POLL_BUDGET: usize = 256;

/// Buffer and predicate bookkeeping for a uint-indexed stream.
///
/// Maintains a sliding window of values indexed by monotonically
/// increasing `u64` keys, which are CCL `UInt` values and outlive the live window.
/// Ordinary streams drain a dense prefix. Durable streams keep published
/// rows by original key so releasing a later row never moves an earlier one.
pub(crate) struct UIntStreamBuffer<T = SmolStr> {
    admission: Option<Admission<T>>,
    /// Dense storage for ordinary streams. During durable polls this only stages new rows.
    /// For ordinary streams, `buffer[j]` corresponds to logical index `start_idx + j`.
    pub(crate) buffer: Vec<T>,

    /// First retained index, or the next position if nothing is held.
    pub(crate) start_idx: u64,

    /// One past the highest logical index that has been pushed.
    pub(crate) ready_size: u64,

    /// `true` once the producing thread has signalled end-of-stream.
    pub(crate) eof_reached: bool,

    /// `true` once a universal release has been received.
    closed: bool,

    /// What each producer has released, and where one registering from now on
    /// starts.
    pub(crate) releases: ProducerReleases,
}

impl<T> UIntStreamBuffer<T> {
    pub(crate) fn new() -> Self {
        Self {
            admission: None,
            buffer: Vec::new(),
            start_idx: 0,
            ready_size: 0,
            eof_reached: false,
            closed: false,
            releases: ProducerReleases::default(),
        }
    }

    /// Append `value` to the buffer and increment `ready_size`.
    pub(crate) fn push(&mut self, value: T) {
        if self.closed {
            // A closed buffer's universal release covers this index too, so
            // holding the value would re-accumulate what `close` just freed.
            self.start_idx += 1;
        } else {
            self.buffer.push(value);
        }
        self.ready_size += 1;
    }

    pub(crate) fn get_opt(&self, i: u64) -> Option<&T> {
        if self.closed || self.start_idx > i || i >= self.ready_size {
            None
        } else {
            if let Some(a) = &self.admission {
                return a.rows.get(&i);
            }
            Some(&self.buffer[row_index(i - self.start_idx)])
        }
    }

    pub(crate) fn get(&self, i: u64) -> &T {
        self.get_opt(i)
            .unwrap_or_else(|| panic!("Invalid UIntStreamBuffer::get({i})"))
    }

    /// Release all entries up to and including `i`, draining the buffer front.
    pub(crate) fn release_index(&mut self, i: u64) {
        if i < self.start_idx {
            return;
        }
        if i >= self.ready_size {
            panic!(
                "Invalid UIntStreamBuffer::release_index({i}), ready_size={}",
                self.ready_size
            );
        }
        self.buffer.drain(0..row_index(i - self.start_idx + 1));
        self.start_idx = i + 1;
    }

    /// Record that no producer will read any index again, and free what is held.
    pub(crate) fn close(&mut self) {
        if self.closed {
            return;
        }
        self.closed = true;
        if let Some(admission) = &mut self.admission {
            let mut keys: Vec<_> = std::mem::take(&mut admission.rows).into_keys().collect();
            if let Some((_, rows)) = &mut admission.pending {
                keys.extend(self.ready_size..admission.writer.window.next);
                rows.clear();
            }
            admission.writer.release(keys);
        }
        self.buffer.clear();
        self.start_idx = self.ready_size;
    }

    pub(crate) fn get_yield_predicate(&self) -> Predicate {
        let predicate = if self.eof_reached {
            Predicate::True
        } else if self.ready_size == 0 {
            Predicate::False
        } else {
            Predicate::at_or_below(Value::UInt(self.ready_size - 1))
        };
        trace!("UIntStreamBuffer yielding {predicate:?}");
        predicate
    }

    pub(crate) fn retained_sample(&self, limit: usize) -> (usize, Vec<u64>) {
        if let Some(a) = &self.admission {
            let mut keys: Vec<_> = a.rows.keys().rev().take(limit).copied().collect();
            keys.reverse();
            (a.rows.len(), keys)
        } else {
            (
                self.buffer.len(),
                super::value_probe::window_tail(self.start_idx..self.ready_size, limit).collect(),
            )
        }
    }

    /// The buffered indices, `[start_idx, ready_size)`.
    fn live_window(&self) -> IntervalSet<Value> {
        if self.start_idx >= self.ready_size {
            IntervalSet::empty()
        } else {
            IntervalSet::from(Interval::closed(
                Value::UInt(self.start_idx),
                Value::UInt(self.ready_size - 1),
            ))
        }
    }

    /// The indices `guard` admits, and the only place the buffer reads a guard's
    /// shape.
    ///
    /// Three predicate shapes inhabit a `UInt` extent, and each denotes an index
    /// set directly. A guard of any other shape was built for a different
    /// extent: the buffer can neither subtract it in [`get_elements`] nor free a
    /// prefix for it, so it fails here rather than being recorded as obsolete
    /// and then admitting every index for the life of the program.
    ///
    /// [`get_elements`]: Self::get_elements
    fn index_set(guard: &Predicate) -> IntervalSet<Value> {
        match guard {
            Predicate::True => IntervalSet::from(Interval::unbounded()),
            Predicate::False => IntervalSet::empty(),
            Predicate::Intervals(s) if s.intervals().iter().all(Self::is_index_interval) => {
                s.clone()
            }
            _ => {
                panic!("UIntStreamBuffer guard is not a subset of its UInt index extent: {guard:?}")
            }
        }
    }

    /// `true` when each of `interval`'s bounds is an index or absent.
    fn is_index_interval(interval: &Interval<Value>) -> bool {
        [interval.lval(), interval.rval()]
            .into_iter()
            .all(|b| matches!(b, None | Some(Value::UInt(_))))
    }

    /// Return the non-obsolete indices in `[start_idx, ready_size)` for `producer`.
    pub(crate) fn get_elements(&self, producer: &str) -> Tile {
        let obsolete = self
            .releases
            .of(producer)
            .unwrap_or_else(|| panic!("Unknown producer: {producer}"));
        let live = self.live_window().difference(&Self::index_set(&obsolete));
        if let Some(a) = &self.admission {
            return Tile::Scalar(ColumnValue::UInts(a.keys_in(&live)));
        }
        let mut indices = Vec::new();
        for iv in live.intervals() {
            match (iv.lval(), iv.rval()) {
                (Some(Value::UInt(lo)), Some(Value::UInt(hi))) => indices.extend(*lo..=*hi),
                _ => unreachable!(
                    "subtracting from the live window leaves every interval closed on both sides"
                ),
            }
        }
        Tile::Scalar(ColumnValue::UInts(indices))
    }

    /// Record where producers registering from now on start: the intersection
    /// of the releases of `predecessor`'s producers on this source, or the
    /// agreement where `predecessor` has no producer on it. See
    /// [`ProducerReleases::carry_to_new_producers`](crate::interpreter::producer_releases::ProducerReleases::carry_to_new_producers).
    pub(crate) fn carry_release_to_new_producers(
        &mut self,
        predecessor: &std::collections::HashSet<String>,
    ) {
        self.releases.carry_to_new_producers(predecessor);
    }

    /// The first index a producer registering now will be offered.
    ///
    /// The buffer has already dropped everything every producer agreed on, so
    /// this is `start_idx` unless the carried release runs past it. An induction
    /// store built over this source starts here: the source will never offer the
    /// positions below it, and a drive based lower waits for an element that is
    /// not coming.
    pub(crate) fn first_index_for_a_new_producer(&self) -> u64 {
        match self.released_prefix(&Self::index_set(&self.releases.on_registration())) {
            Some(last) => last + 1,
            None => self.start_idx,
        }
    }

    /// Update per-producer obsolete predicates and release any buffer entries
    /// that all producers agree are no longer needed.
    pub(crate) fn release(&mut self, producer: &str, obsolete: Predicate) {
        self.releases.record(producer, &obsolete);
        self.trim_released();
    }

    fn trim_released(&mut self) {
        // A later input may refuse recovery. Keep replay side-effect free
        // until all sources have validated the restored guards.
        if self.admission.as_ref().is_some_and(|a| a.restoring) {
            return;
        }
        // Every registered producer is done with every index, so nothing will be
        // read again. A producer with no entry has not subscribed, and so holds
        // nothing back.
        let agreed = self.releases.agreed();
        if agreed.is_true() {
            self.close();
            return;
        }

        // The agreement is every index no producer will read again, so it is what
        // the buffer may drop. A guard built for another extent is rejected the
        // first time one is read as an index set — here, or in `get_elements`.
        let agreed = Self::index_set(&agreed);
        trace!("UIntStreamBuffer::release: {agreed:?}");
        if let Some(a) = &mut self.admission {
            let keys = a.keys_in(&agreed);
            for key in &keys {
                a.rows.remove(key);
            }
            a.writer.release(keys);
            self.start_idx = a
                .rows
                .first_key_value()
                .map_or(self.ready_size, |(&k, _)| k);
        } else if let Some(i) = self.released_prefix(&agreed) {
            self.release_index(i);
        }
    }

    /// The highest buffered index that `agreed` covers in an unbroken run from
    /// [`start_idx`](Self::start_idx), or `None` when the first buffered index is
    /// still wanted.
    ///
    /// On ordinary streams values are dropped from the front, so a release frees memory only over
    /// such a run. A covered region with a live index in front of it is still
    /// recorded per producer, and [`get_elements`](Self::get_elements) still
    /// withholds it; only the bytes are held until the front is released.
    fn released_prefix(&self, agreed: &IntervalSet<Value>) -> Option<u64> {
        // Intervals in a set over a discrete domain are sorted and non-adjacent,
        // so the run starting at `start_idx` is the whole of the first interval.
        let released = self.live_window().intersection(agreed);
        match released
            .intervals()
            .first()
            .map(|iv| (iv.lval(), iv.rval()))
        {
            Some((Some(Value::UInt(lo)), Some(Value::UInt(hi)))) if *lo == self.start_idx => {
                Some(*hi)
            }
            Some((Some(Value::UInt(_)), Some(Value::UInt(_)))) | None => None,
            Some(_) => unreachable!(
                "intersecting with the live window leaves every interval closed on both sides"
            ),
        }
    }
}

use crate::interpreter::durability::admission::{Restore, Writer};
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

impl<T> Admission<T> {
    fn keys_in(&self, positions: &IntervalSet<Value>) -> Vec<u64> {
        // A half-bounded guard can have an open endpoint even over UInt.
        // Preserve it when selecting keys, especially for positions below 0.
        use std::ops::Bound;
        let mut keys = Vec::new();
        for interval in positions.intervals() {
            let [lo, hi] = [interval.left(), interval.right()].map(|bound| match bound {
                None => Bound::Unbounded,
                Some(b) => {
                    let Value::UInt(i) = b.value() else {
                        unreachable!("source release endpoints are UInt")
                    };
                    if b.is_open() {
                        Bound::Excluded(*i)
                    } else {
                        Bound::Included(*i)
                    }
                }
            });
            if let (Some(left), Some(right)) = (interval.left(), interval.right())
                && (left.value() > right.value()
                    || (left.value() == right.value() && (left.is_open() || right.is_open())))
            {
                continue;
            }
            keys.extend(self.rows.range((lo, hi)).map(|(&key, _)| key));
        }
        keys
    }
}
struct Admission<T> {
    restoring: bool,
    rows: BTreeMap<u64, T>,
    writer: Writer,
    pending: Option<(Arc<AtomicBool>, Vec<T>)>,
    replay: bool,
}

impl<T: serde::de::DeserializeOwned + 'static> Restore for UIntStreamBuffer<T> {
    fn finish_restore(&mut self) {
        self.admission
            .as_mut()
            .expect("restore installed the source writer")
            .restoring = false;
        self.trim_released();
    }
    fn needs_pull(&mut self, reader: String) {
        self.releases.needs_pull(reader);
    }
    fn validate_retained(&self) -> Result<(), String> {
        let a = self
            .admission
            .as_ref()
            .expect("a restored input has an admission writer");
        // Require every key still needed by an immediately replayable reader. Stop
        // at the first missing key, even for an implausibly large cursor.
        if self.ready_size == 0 {
            return Ok(());
        }
        let admitted = IntervalSet::from(Interval::closed(
            Value::UInt(0),
            Value::UInt(self.ready_size - 1),
        ));
        let required = admitted.difference(&Self::index_set(&self.releases.agreed_before_pull()));
        let mut keys = a.rows.keys().copied().peekable();
        for interval in required.intervals() {
            let (Some(Value::UInt(lo)), Some(Value::UInt(hi))) = (interval.lval(), interval.rval())
            else {
                unreachable!("required source positions lie inside the admitted range")
            };
            for i in *lo..=*hi {
                while keys.next_if(|&k| k < i).is_some() {}
                if keys.next() != Some(i) {
                    return Err(format!(
                        "missing source row {i} without a durable release from every reader"
                    ));
                }
            }
        }
        Ok(())
    }
    fn decode(&self, values: BTreeMap<u64, Vec<u8>>) -> Result<Box<dyn std::any::Any>, String> {
        if self.ready_size != 0 || self.eof_reached || self.admission.is_some() {
            return Err("a durable input must start before its first poll".into());
        }
        let rows = values
            .into_iter()
            .map(|(i, bytes)| {
                crate::interpreter::tile_operators::checkpoint::try_decode::<T>(
                    "source item",
                    &bytes,
                )
                .map(|row| (i, row))
            })
            .collect::<Result<BTreeMap<u64, T>, _>>()?;
        Ok(Box::new(rows))
    }
    fn install(&mut self, values: Box<dyn std::any::Any>, writer: Writer) {
        let rows = *values
            .downcast::<BTreeMap<u64, T>>()
            .expect("a source installs its own decoded rows");
        self.start_idx = rows
            .first_key_value()
            .map_or(writer.window.next, |(&k, _)| k);
        self.ready_size = writer.window.next;
        self.eof_reached = writer.window.eof;
        self.admission = Some(Admission {
            restoring: true,
            writer,
            pending: None,
            replay: !rows.is_empty() || self.eof_reached,
            rows,
        });
    }
}
impl<T: serde::Serialize> UIntStreamBuffer<T> {
    /// Poll the current admission before taking another position off the channel.
    pub(crate) fn resume_admission(&mut self) -> Option<bool> {
        let admission = self.admission.as_mut()?;
        if admission.restoring {
            return Some(false);
        }
        if std::mem::take(&mut admission.replay) {
            return Some(true);
        }
        let (ready, _) = admission.pending.as_ref()?;
        if !ready.load(Ordering::Acquire) {
            return Some(false);
        }
        let (_, rows) = admission.pending.take().unwrap();
        let from = self.ready_size;
        self.ready_size = admission.writer.window.next;
        self.eof_reached = admission.writer.window.eof;
        if self.closed {
            self.start_idx = self.ready_size;
        } else {
            assert_eq!(
                self.ready_size - from,
                super::uint_of_row(rows.len()),
                "every position in an open admission has a payload before reclamation"
            );
            admission.rows.extend((from..self.ready_size).zip(rows));
            self.trim_released();
        }
        Some(true)
    }
    /// The caller holds the source write lock throughout a channel poll. Remove the
    /// unpublished suffix before any reader can see its rows or completion.
    pub(crate) fn finish_poll(&mut self, changed: bool) -> bool {
        let Some(admission) = self.admission.as_mut() else {
            return changed;
        };
        if !changed {
            return changed;
        }
        assert!(
            admission.pending.is_none(),
            "one source batch per outstanding admission"
        );
        let from = admission.writer.window.next;
        let next = self.ready_size;
        let rows = if self.closed {
            self.start_idx = from;
            Vec::new()
        } else {
            std::mem::take(&mut self.buffer)
        };
        self.ready_size = from;
        let eof = std::mem::take(&mut self.eof_reached);
        let receipt = admission.writer.admit(&rows, next, eof);
        admission.pending = Some((receipt, rows));
        false
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use super::*;

    fn buffer_with(n: usize) -> UIntStreamBuffer {
        let mut buf = UIntStreamBuffer::<SmolStr>::new();
        for i in 0..n {
            buf.push(SmolStr::new(format!("e{i}")));
        }
        buf
    }

    /// The indices `lo..=hi`, the shape a producer's accumulated released set
    /// takes once it has consumed a contiguous run.
    fn covering(lo: u64, hi: u64) -> Predicate {
        Predicate::Intervals(IntervalSet::from(Interval::closed(
            Value::UInt(lo),
            Value::UInt(hi),
        )))
    }

    /// A single producer releasing a prefix frees it, whichever of the index
    /// extent's predicate shapes carries the release.
    #[test]
    fn releasing_a_prefix_frees_it() {
        for release in [covering(0, 4), Predicate::at_or_below(Value::UInt(4))] {
            let mut buf = buffer_with(8);
            buf.release("p", release);
            assert_eq!(
                buf.start_idx, 5,
                "indices 0..=4 are obsolete for every producer"
            );
            assert_eq!(buf.buffer.len(), 3, "only 5, 6 and 7 are still wanted");
        }
    }

    /// Memory is bounded across a long run, not just on the first release.
    #[test]
    fn a_long_run_does_not_accumulate() {
        let mut buf = UIntStreamBuffer::<SmolStr>::new();
        for i in 0..200 {
            buf.push(SmolStr::new(format!("e{i}")));
            buf.release("p", covering(0, i));
        }
        assert_eq!(buf.start_idx, 200);
        assert!(buf.buffer.is_empty(), "held {} values", buf.buffer.len());
    }

    /// A prefix is freed only once every producer is done with it: the release
    /// is the intersection across producers, not the latest one to arrive.
    ///
    /// Both producers register before any release, which is what subscribing
    /// does (`IterateExtent::subscribe` releases `Predicate::False` to register
    /// with each source in its extent). A producer with no entry is not in the
    /// intersection and so does not hold anything back.
    #[test]
    fn a_prefix_is_freed_only_when_every_producer_has_released_it() {
        let mut buf = buffer_with(8);
        buf.release("fast", Predicate::False);
        buf.release("slow", Predicate::False);

        buf.release("fast", covering(0, 5));
        assert_eq!(buf.start_idx, 0, "`slow` has released nothing");

        buf.release("slow", covering(0, 2));
        assert_eq!(buf.start_idx, 3, "`slow` still wants 3 onward");

        buf.release("slow", covering(0, 5));
        assert_eq!(buf.start_idx, 6);
    }

    /// A release that does not reach the first live index frees nothing, even
    /// though it covers later ones, and `get_elements` still withholds the
    /// indices it covers.
    #[test]
    fn a_gap_at_the_front_holds_the_buffer() {
        let mut buf = buffer_with(8);
        buf.release("p", covering(3, 6));
        assert_eq!(buf.start_idx, 0, "index 0 is still wanted");
        assert_eq!(buf.buffer.len(), 8);
        assert_eq!(buf.get_elements("p"), Tile::from_uints(vec![0, 1, 2, 7]));
    }

    /// Two releases that meet form one run: adjacent intervals over a discrete
    /// domain merge, so the prefix is the first interval of the accumulated set
    /// and no per-index probe is needed to find its end.
    #[test]
    fn releases_that_meet_free_the_whole_run() {
        let mut buf = buffer_with(8);
        buf.release("p", covering(3, 5));
        assert_eq!(buf.start_idx, 0);
        buf.release("p", covering(0, 2));
        assert_eq!(buf.start_idx, 6, "0..=2 and 3..=5 are one run");
    }

    /// A release reaching past the buffered indices frees what is buffered.
    #[test]
    fn a_release_past_the_end_frees_what_is_held() {
        let mut buf = buffer_with(3);
        buf.release("p", covering(0, 99));
        assert_eq!(buf.start_idx, 3);
        assert!(buf.buffer.is_empty());
    }

    /// A producer whose release names every index, indices not yet buffered
    /// included, does not close the buffer while another producer holds indices
    /// back. A value pushed afterwards stays for that producer.
    #[test]
    fn a_universal_release_waits_for_the_other_producers() {
        let mut buf = buffer_with(4);
        buf.release("iter", Predicate::False);
        buf.release("map", Predicate::True);
        assert_eq!(buf.start_idx, 0, "`iter` has released nothing");
        assert_eq!(buf.buffer.len(), 4);

        buf.push(SmolStr::new("e4"));
        assert!(buf.get_opt(4).is_some(), "index 4 stays for `iter`");
    }

    /// A universal release frees the buffer rather than only marking the source
    /// closed, and a value pushed afterwards is not retained either.
    #[test]
    fn closing_frees_the_buffer() {
        let mut buf = buffer_with(8);
        buf.release("p", Predicate::True);
        assert!(buf.buffer.is_empty());
        assert_eq!(buf.start_idx, 8);

        buf.push(SmolStr::new("e8"));
        assert!(buf.buffer.is_empty(), "the release covers index 8 too");
        assert_eq!(buf.ready_size, 9);
        assert_eq!(buf.get_opt(8), None);
    }

    /// A guard built for another extent fails at the buffer's boundary. Accepted
    /// silently it would be recorded as obsolete, admit no index, and hold every
    /// value for the life of the program.
    #[test]
    #[should_panic(expected = "not a subset of its UInt index extent")]
    fn a_guard_from_another_extent_is_rejected() {
        let mut buf = buffer_with(8);
        buf.release(
            "p",
            Predicate::record(HashMap::from([(
                "k".into(),
                Predicate::at_or_below(Value::UInt(4)),
            )])),
        );
    }

    /// A bound of the wrong sort is the same failure as the wrong shape.
    #[test]
    #[should_panic(expected = "not a subset of its UInt index extent")]
    fn a_guard_over_the_wrong_value_sort_is_rejected() {
        let mut buf = buffer_with(8);
        buf.release("p", Predicate::at_or_below(Value::Int(4)));
    }

    /// A producer registering before any release has been carried reads the
    /// whole buffer, including values that arrived before it registered.
    ///
    /// This is a program's own producers, which all register during compilation:
    /// anything that arrived while the program was being compiled is still
    /// theirs to read.
    #[test]
    fn a_producer_registering_at_the_start_reads_everything() {
        let mut buf = buffer_with(3);
        buf.release("p", Predicate::False);
        assert_eq!(buf.get_elements("p"), Tile::from_uints(vec![0, 1, 2]));
    }

    /// Once the release state is carried, a producer registering from then on
    /// reads only what arrives next.
    ///
    /// This is what stops a replacement version reprocessing the stream. The
    /// operators it rebuilds register as new producers, and a source hands a
    /// newly-registered one everything it still retains, so without the carry
    /// the replacement re-emits an output for every input its predecessor
    /// already answered.
    #[test]
    fn a_producer_registering_after_the_carry_reads_only_what_follows() {
        let mut buf = buffer_with(3);
        buf.release("p", Predicate::False);
        buf.release("p", covering(0, 2));

        buf.releases.carry_to_new_producers(&Default::default());
        buf.release("late", Predicate::False);
        assert_eq!(
            buf.get_elements("late"),
            Tile::from_uints(Vec::new()),
            "`p` handled every buffered index, so none is the new producer's"
        );

        buf.push(SmolStr::new("e3"));
        assert_eq!(
            buf.get_elements("late"),
            Tile::from_uints(vec![3]),
            "and what arrives next is"
        );
    }

    /// Carrying the release state does not retroactively change a producer that
    /// had already registered.
    #[test]
    fn carrying_the_release_state_leaves_registered_producers_alone() {
        let mut buf = buffer_with(3);
        buf.release("early", Predicate::False);
        buf.releases.carry_to_new_producers(&Default::default());
        assert_eq!(
            buf.get_elements("early"),
            Tile::from_uints(vec![0, 1, 2]),
            "it applies at registration, not to whoever is already reading"
        );
    }

    /// A producer that registers late still holds the buffer: the prefix is only
    /// freed once it has released it too.
    #[test]
    fn a_late_producer_still_counts_toward_the_release_intersection() {
        let mut buf = buffer_with(3);
        buf.release("early", Predicate::False);
        buf.release("early", covering(0, 2));
        buf.releases.carry_to_new_producers(&Default::default());
        buf.release("late", Predicate::False);

        assert_eq!(
            buf.start_idx, 3,
            "both producers have released 0..=2, so the prefix frees"
        );
    }

    /// A producer that is gone stops constraining the agreement.
    ///
    /// The regression this pins: a record was keyed by producer name and never
    /// removed, so a producer a reload dropped held the agreement at wherever it
    /// stopped — the buffer could free nothing above that, and every later
    /// producer was handed a starting point below what its predecessor had
    /// already handled.
    #[test]
    fn a_retired_producer_stops_holding_the_agreement() {
        let mut buf = buffer_with(3);
        buf.release("p1", Predicate::False);
        buf.release("p1", covering(0, 2));
        buf.releases.carry_to_new_producers(&Default::default());

        // The reload drops `p1`'s operator, so its producer hands the record back.
        buf.releases.retire("p1");
        buf.release("p2", Predicate::False);
        buf.push(SmolStr::new("e3"));
        buf.push(SmolStr::new("e4"));
        buf.release("p2", covering(3, 4));
        assert_eq!(
            buf.start_idx, 5,
            "`p2` is the only producer left, so its release frees the prefix",
        );

        buf.releases.carry_to_new_producers(&Default::default());
        buf.releases.retire("p2");
        buf.release("p3", Predicate::False);
        assert_eq!(
            buf.get_elements("p3"),
            Tile::from_uints(Vec::new()),
            "and the next version starts after what `p2` handled, not before it",
        );
    }

    /// What a late producer skips is what every producer has *released*, not
    /// everything that has arrived."""
    ///
    /// The regression this pins: taking the end of the buffer instead meant an
    /// index that had arrived but that nobody had finished was skipped by the
    /// producer taking over, so it was never handled by anyone. For an HTTP
    /// source that is a request accepted and then silently never answered.
    #[test]
    fn a_late_producer_inherits_the_release_state_not_the_buffer_end() {
        let mut buf = buffer_with(3);
        buf.release("p", Predicate::False);
        // `p` finished index 0; 1 and 2 have arrived and nobody has handled them.
        buf.release("p", covering(0, 0));

        buf.releases.carry_to_new_producers(&Default::default());
        buf.release("late", Predicate::False);
        assert_eq!(
            buf.get_elements("late"),
            Tile::from_uints(vec![1, 2]),
            "the unfinished indices are still the new producer's to read"
        );
    }

    /// A release that is not a prefix lets a new producer skip only the released
    /// indices, not the gap below them.
    #[test]
    fn a_non_prefix_release_starts_a_new_producer_at_the_gap() {
        let mut buf = buffer_with(5);
        buf.release("p", Predicate::False);
        buf.release("p", covering(2, 4));

        buf.releases.carry_to_new_producers(&Default::default());
        buf.release("late", Predicate::False);
        assert_eq!(
            buf.get_elements("late"),
            Tile::from_uints(vec![0, 1]),
            "and the new producer reads exactly what is unreleased"
        );
    }
}
