//! One exact release frontier per subscription. The checkpoint may arrive first.
use crate::interpreter::{TileGuard, Tiling};
use std::sync::{PoisonError, RwLock};
pub(crate) struct ReleaseGate {
    // shared-state-ok: the gate records release and checkpoint coverage, never rows.
    state: RwLock<GateState>,
    // shared-state-ok: schedule the subscription's owner without retaining its graph.
    pub(crate) notify: std::sync::OnceLock<Box<dyn Fn() + Send + Sync>>,
}
struct GateState {
    issued: TileGuard,
    covered: Option<TileGuard>,
    forwarded: TileGuard,
    revisit: bool,
}
impl GateState {
    fn eligible(&self) -> TileGuard {
        let Some(g) = &self.covered else {
            return self.issued.clone();
        };
        if g.subsumes(&self.issued) {
            self.issued.clone()
        } else if self.issued.subsumes(g) {
            g.clone()
        } else {
            self.issued.intersect(g)
        }
    }
}
impl ReleaseGate {
    pub(crate) fn new(released: TileGuard) -> Self {
        Self {
            notify: Default::default(),
            state: RwLock::new(GateState {
                issued: released.clone(),
                covered: None,
                forwarded: released,
                revisit: false,
            }),
        }
    }
    fn read(&self) -> std::sync::RwLockReadGuard<'_, GateState> {
        self.state.read().unwrap_or_else(PoisonError::into_inner)
    }
    fn write(&self) -> std::sync::RwLockWriteGuard<'_, GateState> {
        self.state.write().unwrap_or_else(PoisonError::into_inner)
    }
    pub(crate) fn subscribe(&self) {
        let mut s = self.write();
        assert!(
            s.covered.is_none(),
            "one consumer owns each release subscription"
        );
        s.covered = Some(s.forwarded.clone());
    }
    pub(crate) fn issue(&self, g: &TileGuard, t: &Tiling) {
        let mut s = self.write();
        // A late pull can teach Converse a new mapping under an old release.
        s.revisit = true;
        s.issued = s.issued.union(g).closed_over(t);
    }
    pub(crate) fn request_checkpoint(&self) {
        if let Some(notify) = self.notify.get() {
            notify()
        }
    }
    pub(crate) fn issued(&self) -> TileGuard {
        self.read().issued.clone()
    }
    #[cfg(test)]
    pub(crate) fn forwarded(&self) -> TileGuard {
        self.read().forwarded.clone()
    }
    pub(crate) fn cover(&self, g: &TileGuard) {
        let mut s = self.write();
        assert!(
            s.covered.as_ref().is_some_and(|old| g.subsumes(old)),
            "each committed subscription covers its previous durable release"
        );
        s.covered = Some(g.clone());
    }
    pub(super) fn pending(&self) -> bool {
        let s = self.read();
        s.revisit || s.issued != s.forwarded
    }
    pub(crate) fn ready(&self) -> bool {
        let s = self.read();
        if s.issued == s.forwarded {
            s.revisit
        } else {
            s.eligible() != s.forwarded
        }
    }
    pub(crate) fn advance(&self) -> Option<TileGuard> {
        let mut s = self.write();
        let next = s.eligible();
        assert!(
            next.subsumes(&s.forwarded),
            "durable release never retreats"
        );
        if next == s.forwarded && !(s.revisit && next == s.issued) {
            return None;
        }
        s.revisit = next != s.issued;
        s.forwarded = next.clone();
        Some(next)
    }
}
#[cfg(test)]
mod tests {
    use super::{ReleaseGate, Tiling};
    use crate::interpreter::{FunctionGuard, Predicate, TileGuard, Value};

    fn through(last: u64) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::at_or_below(Value::UInt(
            last,
        ))))
    }

    #[test]
    fn coverage_and_release_can_arrive_in_either_order() {
        let t = Tiling::data_function(
            crate::interpreter::Extent::Base(crate::interpreter::BaseType::UInt),
            Tiling::Scalar(crate::interpreter::Extent::Base(
                crate::interpreter::BaseType::Int,
            )),
        );
        let g = ReleaseGate::new(t.empty_guard());
        g.subscribe();
        g.cover(&through(1));
        assert_eq!(g.advance(), None);
        g.issue(&t.universal_guard(), &t);
        assert_eq!(g.advance(), Some(through(1)));
        g.cover(&t.universal_guard());
        assert_eq!(g.advance(), Some(t.universal_guard()));
        assert!(!g.ready());
        g.issue(&t.empty_guard(), &t);
        assert!(
            g.ready(),
            "a repeated release revisits newly learned mappings"
        );
        assert_eq!(g.advance(), Some(t.universal_guard()));
        assert!(!g.ready(), "one revisit drains all repeated releases");
    }
}
