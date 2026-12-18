//! Per-producer release bookkeeping for a data source.

use std::collections::{HashMap, HashSet};
use std::sync::PoisonError;

use crate::interpreter::tiling::Predicate;

/// What each producer reading a data source has released, and what a producer
/// registering from now on starts having released.
///
/// A source retains a value until every producer reading it is finished with it,
/// so the intersection of these — the agreement — is what it may drop. Every
/// source keeps this, and keeps it the same way; naming it once is what makes
/// carrying the agreement across a version handover a property of a source rather
/// than of whichever ones happen to store their releases alike.
#[derive(Debug)]
struct ReleaseRecords {
    /// What each producer has released, accumulated by union across its releases.
    per_producer: HashMap<String, Predicate>,
    // Nested source lookups translate some releases only on a pull.
    deferred: HashSet<String>,
    /// What a producer registering from now on is recorded as having already
    /// released.
    ///
    /// `False` until [`carry_to_new_producers`](Self::carry_to_new_producers)
    /// sets it, so a program's own producers — which all register before it
    /// starts consuming — read everything the source holds, including whatever
    /// arrived while the program was being compiled.
    on_registration: Predicate,
}

impl Default for ReleaseRecords {
    fn default() -> Self {
        Self {
            per_producer: HashMap::new(),
            deferred: HashSet::new(),
            on_registration: Predicate::False,
        }
    }
}

impl ReleaseRecords {
    /// Accumulate `obsolete` into `producer`'s record, registering it at
    /// [`on_registration`](Self::on_registration) if this is its first release.
    pub(crate) fn record(&mut self, producer: &str, obsolete: &Predicate) {
        let recorded = self
            .per_producer
            .entry(producer.to_string())
            .or_insert_with(|| self.on_registration.clone());
        *recorded = recorded.union(obsolete);
    }

    /// Forget `producer`'s record, because that producer is gone.
    ///
    /// A record left behind holds [`agreed`](Self::agreed) at wherever that
    /// producer stopped, forever.
    pub(crate) fn retire(&mut self, producer: &str) {
        self.per_producer.remove(producer);
        self.deferred.remove(producer);
    }

    /// What `producer` has released, or `None` for one that has never released.
    pub(crate) fn of(&self, producer: &str) -> Option<&Predicate> {
        self.per_producer.get(producer)
    }

    /// What every registered producer has released — what the source may drop,
    /// and what a producer registering from now on may skip.
    ///
    /// Nobody registered means nobody has released anything. The fold's identity
    /// is the universal predicate, which for an empty producer list would
    /// otherwise read as "everything".
    pub(crate) fn agreed(&self) -> Predicate {
        if self.per_producer.is_empty() {
            return Predicate::False;
        }
        self.per_producer
            .values()
            .fold(Predicate::True, |agreed, released| {
                agreed.intersect(released)
            })
    }

    /// Record where `predecessor`'s producers stopped as the starting point for
    /// producers registering from now on.
    ///
    /// Called when a branch's version is replaced, or a branch is created from
    /// its parent ([`LiveProgram`](crate::live_program::LiveProgram)), with the
    /// producers the version being replaced holds. The operators the replacement
    /// rebuilds register as new producers, and a source hands a newly-registered
    /// one everything it has retained, so without this the replacement
    /// recomputes the program's history instead of continuing it and re-emits
    /// an output for every input the replaced version answered.
    ///
    /// The starting point is the intersection of the predecessor's producers'
    /// releases, not the agreement over every producer. Another branch's
    /// producer can lag the predecessor's, and a replacement starting at that
    /// lag would be offered elements the state it carries already summarizes
    /// (`src/ccl/design/program-evolution.md`, "Routes across branches"). The
    /// intersection rather than the newest position, so an index one of the
    /// predecessor's producers has not finished with is not skipped.
    ///
    /// A predecessor with no producer registered here has stopped nowhere on
    /// this source, so the agreement stands in. It is what a new producer was
    /// offered before any branch existed, and it is the lowest start a
    /// registration can have without re-reading what every producer released.
    pub(crate) fn carry_to_new_producers(&mut self, predecessor: &HashSet<String>) {
        let mut theirs = self
            .per_producer
            .iter()
            .filter(|(name, _)| predecessor.contains(*name))
            .map(|(_, released)| released)
            .peekable();
        self.on_registration = if theirs.peek().is_none() {
            self.agreed()
        } else {
            theirs.fold(Predicate::True, |agreed, released| {
                agreed.intersect(released)
            })
        };
    }

    /// What a producer registering now is recorded as having already released.
    pub(crate) fn on_registration(&self) -> &Predicate {
        &self.on_registration
    }
}

/// A source reader's registration, retired without acquiring the source's data lock.
/// Its callback must only touch independent release bookkeeping.
pub struct SourceReaderRetirement(Option<Box<dyn FnOnce() + Send + Sync>>);

impl SourceReaderRetirement {
    pub fn new(retire: impl FnOnce() + Send + Sync + 'static) -> Self {
        Self(Some(Box::new(retire)))
    }
}

impl Drop for SourceReaderRetirement {
    fn drop(&mut self) {
        if let Some(retire) = self.0.take() {
            retire();
        }
    }
}

#[derive(Clone, Debug, Default)]
pub(crate) struct ProducerReleases(std::sync::Arc<std::sync::RwLock<ReleaseRecords>>);

impl ProducerReleases {
    pub(crate) fn record(&mut self, producer: &str, obsolete: &Predicate) {
        self.0
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .record(producer, obsolete);
    }
    pub(crate) fn retire(&mut self, producer: &str) {
        self.0
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .retire(producer);
    }
    pub(crate) fn retirement(&self, producer: &str) -> SourceReaderRetirement {
        debug_assert!(
            self.of(producer).is_some(),
            "a retirement is captured only for a producer that has registered: {producer}"
        );
        let mut releases = self.clone();
        let producer = producer.to_owned();
        SourceReaderRetirement::new(move || releases.retire(&producer))
    }
    pub(crate) fn of(&self, producer: &str) -> Option<Predicate> {
        self.0
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .of(producer)
            .cloned()
    }
    pub(crate) fn needs_pull(&self, reader: String) {
        let mut records = self.0.write().unwrap_or_else(PoisonError::into_inner);
        assert!(
            records.per_producer.contains_key(&reader),
            "a deferred lookup has a registered source reader"
        );
        records.deferred.insert(reader);
    }

    /// Check only immediately replayable evidence at startup. Every actual
    /// deletion still uses the agreement of all registered readers.
    pub(crate) fn agreed_before_pull(&self) -> Predicate {
        let records = self.0.read().unwrap_or_else(PoisonError::into_inner);
        if records.deferred.is_empty() {
            return records.agreed();
        }
        records
            .per_producer
            .iter()
            .filter(|(name, _)| !records.deferred.contains(*name))
            .fold(Predicate::True, |result, (_, guard)| {
                result.intersect(guard)
            })
    }
    pub(crate) fn agreed(&self) -> Predicate {
        self.0
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .agreed()
    }
    pub(crate) fn carry_to_new_producers(&mut self, predecessor: &HashSet<String>) {
        self.0
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .carry_to_new_producers(predecessor);
    }
    pub(crate) fn on_registration(&self) -> Predicate {
        self.0
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .on_registration()
            .clone()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::Value;

    /// Nobody registered has released nothing, not everything — the fold's
    /// identity is the universal predicate, so an empty list has to be answered
    /// before the fold rather than by it.
    #[test]
    fn an_unread_source_has_released_nothing() {
        assert_eq!(ProducerReleases::default().agreed(), Predicate::False);
    }

    /// A producer's releases accumulate, and the agreement is the part every
    /// producer is finished with — so one producer lagging holds the whole
    /// agreement at where it has got to.
    #[test]
    fn the_agreement_is_where_the_slowest_producer_has_reached() {
        let mut releases = ProducerReleases::default();
        releases.record("a", &Predicate::at_or_below(Value::UInt(1)));
        releases.record("a", &Predicate::at_or_below(Value::UInt(4)));
        releases.record("b", &Predicate::at_or_below(Value::UInt(2)));
        assert_eq!(releases.agreed(), Predicate::at_or_below(Value::UInt(2)));
    }

    /// A producer registering before the carry reads everything the source holds;
    /// one registering after starts at the agreement, which is what makes a
    /// rebuilt operator continue the stream rather than reprocess it.
    #[test]
    fn a_producer_registering_after_the_carry_starts_at_the_agreement() {
        let mut releases = ProducerReleases::default();
        releases.record("a", &Predicate::at_or_below(Value::UInt(2)));
        assert_eq!(releases.on_registration(), Predicate::False);

        releases.carry_to_new_producers(&HashSet::from(["a".to_string()]));
        assert_eq!(
            releases.on_registration(),
            Predicate::at_or_below(Value::UInt(2))
        );

        // The newcomer counts as having released the agreement even before it
        // releases anything itself, so it neither re-reads what is gone nor holds
        // the agreement back to nothing.
        releases.record("b", &Predicate::False);
        assert_eq!(releases.agreed(), Predicate::at_or_below(Value::UInt(2)));
    }

    /// With a second branch's producer lagging, a producer registering for the
    /// predecessor starts where the predecessor's own producers stopped, not at
    /// the agreement the lagging one holds down. The agreement still governs
    /// what the source may drop.
    #[test]
    fn a_new_producer_starts_where_its_predecessor_stopped_not_where_another_lags() {
        let mut releases = ProducerReleases::default();
        releases.record("mine", &Predicate::at_or_below(Value::UInt(5)));
        releases.record("lagging", &Predicate::at_or_below(Value::UInt(1)));

        releases.carry_to_new_producers(&HashSet::from(["mine".to_string()]));
        assert_eq!(
            releases.on_registration(),
            Predicate::at_or_below(Value::UInt(5))
        );
        releases.record("replacement", &Predicate::False);
        assert_eq!(releases.agreed(), Predicate::at_or_below(Value::UInt(1)));
    }

    /// A predecessor that registered nothing with the source starts its new
    /// producers at the agreement.
    #[test]
    fn a_predecessor_that_never_read_the_source_starts_at_the_agreement() {
        let mut releases = ProducerReleases::default();
        releases.record("other", &Predicate::at_or_below(Value::UInt(3)));
        releases.carry_to_new_producers(&HashSet::new());
        assert_eq!(
            releases.on_registration(),
            Predicate::at_or_below(Value::UInt(3))
        );
    }
}
