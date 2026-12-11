//! Read a witness range from the kind graph. Compaction and specialization keys
//! fold the same evidence with different operations.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::Solver;
use crate::ccl::subst::Subst;
use crate::ccl::ty::{FunKind, FunKindVar, FunKindVarId, TypeKind};

/// Fold a kind variable's range at `position`, read under `subst`. A source owning the
/// position answers first. Otherwise lower contributions join; if none answer, upper
/// demands meet. A variable demand contributes nothing: traversing its lower edges
/// would read sibling collections that flow into the same consumer.
pub(super) fn fold<T>(
    solver: &mut Solver,
    kind: &Rc<FunKindVar>,
    position: usize,
    subst: &Subst,
    mut leaf: impl FnMut(&mut Solver, &TypeKind, &Subst) -> T,
    mut merge: impl FnMut(&mut Solver, bool, T, T) -> T,
) -> Option<T> {
    let mut walk = Walk {
        seen: HashMap::new(),
        active: HashSet::new(),
        leaf: &mut leaf,
        merge: &mut merge,
    };
    walk.variable(solver, kind, position, subst)
}

struct Walk<'a, L, M> {
    seen: HashMap<FunKindVarId, Vec<Subst>>,
    /// Break cycles along a path, including cycles whose frames change on each traversal.
    active: HashSet<FunKindVarId>,
    leaf: &'a mut L,
    merge: &'a mut M,
}

impl<T, L, M> Walk<'_, L, M>
where
    L: FnMut(&mut Solver, &TypeKind, &Subst) -> T,
    M: FnMut(&mut Solver, bool, T, T) -> T,
{
    fn variable(
        &mut self,
        solver: &mut Solver,
        kind: &Rc<FunKindVar>,
        position: usize,
        subst: &Subst,
    ) -> Option<T> {
        if self.active.contains(&kind.uid) {
            return None;
        }
        let subst = &*subst.for_bound_walk(solver, &kind.telescope);
        let frames = self.seen.entry(kind.uid).or_default();
        if frames.contains(subst) {
            return None;
        }
        frames.push(subst.clone());
        self.active.insert(kind.uid);
        let result = self
            .edges(solver, kind, position, subst, true)
            .or_else(|| self.edges(solver, kind, position, subst, false));
        self.active.remove(&kind.uid);
        result
    }

    fn edges(
        &mut self,
        solver: &mut Solver,
        owner: &FunKindVar,
        position: usize,
        subst: &Subst,
        joining: bool,
    ) -> Option<T> {
        let mut out = None;
        for bound in owner.range_bounds(solver, joining) {
            let edge = bound.frame();
            let next = match &bound.other {
                FunKind::Var(source) => {
                    let composed = Subst::then_in(solver, &edge, subst, &source.telescope);
                    self.variable(solver, source, position, &composed)
                }
                other => other.witnesses().get(position).map(|w| {
                    let kind = w.type_kind();
                    let composed = Subst::then_on_types(solver, &edge, subst, kind.children());
                    (self.leaf)(solver, &kind, &composed)
                }),
            };
            if let Some(next) = next {
                out = Some(match out {
                    Some(prev) => (self.merge)(solver, joining, prev, next),
                    None => next,
                });
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::Type;
    use crate::ccl::infer_var::Telescope;
    use crate::ccl::ty::Witness;

    fn sum(width: u64) -> FunKind {
        FunKind::Data(Some(Rc::new(vec![Witness::mint(TypeKind::Enumerated(
            vec![Type::UIntRange(width)],
        ))])))
    }

    #[test]
    fn witness_ranges_select_lower_evidence_before_upper_demands() {
        let solver = &mut Solver::new();
        let kind = FunKindVar::fresh(solver, 0, &Telescope::empty());
        kind.record(solver, sum(3), false);
        let read = |solver: &mut Solver| {
            fold(
                solver,
                &kind,
                0,
                &Subst::id(),
                |_, kind, _| kind.clone(),
                |_, _, _, _| panic!("expected one contributing range"),
            )
        };
        assert_eq!(
            read(solver),
            Some(TypeKind::Enumerated(vec![Type::UIntRange(3)]))
        );
        kind.record(solver, sum(2), true);
        assert_eq!(
            read(solver),
            Some(TypeKind::Enumerated(vec![Type::UIntRange(2)]))
        );
    }

    #[test]
    fn a_witness_range_is_read_at_each_distinct_lexical_view() {
        use crate::ccl::ty::HeldTerm;
        use crate::ccl::{BaseType, Expr, Name, Refinement};
        use std::collections::BTreeSet;

        let solver = &mut Solver::new();
        let original = Name::fresh("original");
        let left = Name::fresh("left");
        let right = Name::fresh("right");
        let source = FunKindVar::fresh(solver, 0, &Telescope::empty().extended(original.clone()));
        let target = FunKindVar::fresh(
            solver,
            0,
            &Telescope::empty().entered([left.clone(), right.clone()]),
        );
        let condition = Expr::var(original.clone()).with_ty(Type::Base(BaseType::Bool));
        let candidate = Type::refined(
            Type::UIntRange(4),
            Refinement::born(HeldTerm::new(condition)).into(),
        );
        let range = TypeKind::Enumerated(vec![candidate]);
        source.record(
            solver,
            FunKind::Data(Some(Rc::new(vec![Witness::mint(range)]))),
            true,
        );
        for name in [left.clone(), right.clone()] {
            target.record_under(
                solver,
                FunKind::Var(Rc::clone(&source)),
                true,
                Subst::rename(original.clone(), name),
            );
        }
        let domains = fold(
            solver,
            &target,
            0,
            &Subst::id(),
            |_, kind, frame| {
                frame.names_after(
                    kind.children()
                        .iter()
                        .flat_map(crate::ccl::subst::type_free_vars),
                )
            },
            |_, _, mut a, b| {
                a.extend(b);
                a
            },
        );
        assert_eq!(domains, Some(BTreeSet::from([left, right])));
    }
}
