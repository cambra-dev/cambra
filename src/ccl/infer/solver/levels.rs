//! Levels read from the solver state a type holds, without entering recorded bounds.

use std::{
    collections::{HashMap, HashSet},
    rc::Rc,
};

use super::{
    Solver,
    held::{Held, HeldKey, HeldVisitor, HoldsSolverState},
};
use crate::ccl::{
    Level, Type,
    capabilities::{Effect, Requirement},
    ty::{HeldTerm, TypeParam},
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Purpose {
    Bound,
    Copy,
}

pub(super) fn handle_level(solver: &Solver, held: &Held, purpose: Purpose) -> Level {
    held.level(solver).unwrap_or(if purpose == Purpose::Copy {
        Level::MAX
    } else {
        0
    })
}

fn rigid_parameter(ty: &Type) -> Option<&Rc<TypeParam>> {
    match ty {
        Type::Param(p) => Some(p),
        Type::FamilyApp(app) => Some(&app.param),
        _ => None,
    }
}

pub(super) fn node_level(ty: &Type, purpose: Purpose) -> Level {
    if let Type::ChanDom(_, level) = ty
        && purpose == Purpose::Copy
    {
        return level.0;
    }
    rigid_parameter(ty).and_then(|p| p.opened_at).unwrap_or(0)
}

pub(super) fn effect_level(effect: &Effect, purpose: Purpose) -> Level {
    // Even with a closed payload type, every use gives a raise its own provenance.
    if purpose == Purpose::Copy && matches!(effect, Effect::Raise(_)) {
        Level::MAX
    } else {
        0
    }
}

struct Levels<'a> {
    solver: &'a Solver,
    purpose: Purpose,
    level: Level,
    terms: HashSet<*const HeldTerm>,
    target: Level,
    escaping: Option<Rc<TypeParam>>,
}

impl HeldVisitor for Levels<'_> {
    fn held(&mut self, held: Held) {
        self.level = self
            .level
            .max(handle_level(self.solver, &held, self.purpose));
    }

    fn type_node(&mut self, ty: &Type) {
        self.level = self.level.max(node_level(ty, self.purpose));
        if self.escaping.is_none()
            && let Some(p) = rigid_parameter(ty)
            && p.opened_at.is_some_and(|level| level > self.target)
        {
            self.escaping = Some(Rc::clone(p));
        }
    }

    fn effect(&mut self, effect: &Effect) {
        self.level = self.level.max(effect_level(effect, self.purpose));
    }

    fn enter_ordering(&mut self, _: &Requirement) -> bool {
        false
    }

    fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
        // A term has its own definition frame. Its type slots annotate a value; they are
        // not positions of the surrounding bound. Copying must still read them to avoid
        // sharing a quantified annotation with the definition.
        self.purpose != Purpose::Bound && self.terms.insert(Rc::as_ptr(term))
    }
}

fn levels<'a>(
    solver: &'a Solver,
    value: &impl HoldsSolverState,
    purpose: Purpose,
    target: Level,
) -> Levels<'a> {
    let mut levels = Levels {
        solver,
        purpose,
        level: 0,
        terms: HashSet::new(),
        target,
        escaping: None,
    };
    value.walk_held(&mut levels);
    levels
}

/// The highest level of variables in the compared type, including known capability contents.
/// Held term annotations belong to the definition's frame, not the surrounding bound.
/// Channel names and run-global proofs cross levels unchanged.
pub(super) fn bound_level(solver: &Solver, ty: &Type) -> Level {
    levels(solver, ty, Purpose::Bound, Level::MAX).level
}

/// The level relevant to a freshening cutoff: includes channel introduction levels and
/// treats every run-global proof as quantified.
pub(super) fn copy_level(solver: &Solver, ty: &Type) -> Level {
    levels(solver, ty, Purpose::Copy, Level::MAX).level
}

/// The maximum level at every type position of one borrowed type tree. A source address remains
/// valid under the root borrow. New trees (for example an opened family body) start a new query.
/// A lowering invalidates the summary; minting and recording bounds do not change it.
pub(crate) struct LevelSummary<'a> {
    purpose: Purpose,
    root: &'a Type,
    root_level: Level,
    revision: u64,
    nodes: HashMap<*const Type, Level>,
    retained: Option<Rc<HashSet<HeldKey>>>,
}

/// The levels of held terms shared by several type roots in one solver revision.
#[derive(Default)]
pub(super) struct HeldLevels {
    context: Option<(super::state::SolverId, u64, Purpose)>,
    // Keep the source alive while its address keys an entry.
    terms: HashMap<*const HeldTerm, (Rc<HeldTerm>, Level)>,
    retained: Option<Rc<HashSet<HeldKey>>>,
}

impl HeldLevels {
    /// Handles already supplied by the caller are not a reason to transport a type.
    pub(super) fn retain(&mut self, handles: impl IntoIterator<Item = HeldKey>) {
        assert!(
            self.context.is_none(),
            "choose retained handles before transport"
        );
        self.retained = Some(Rc::new(handles.into_iter().collect()));
    }

    pub(super) fn retains(&self, handle: &Held) -> bool {
        self.retained
            .as_ref()
            .is_some_and(|retained| retained.contains(&handle.key()))
    }

    fn at(&mut self, solver: &Solver, purpose: Purpose) -> &mut Self {
        let context = Some((solver.id(), solver.level_revision(), purpose));
        if self.context != context {
            self.terms.clear();
            self.context = context;
        }
        self
    }
}

impl<'a> LevelSummary<'a> {
    fn read(solver: &Solver, ty: &Type, purpose: Purpose) -> Level {
        match purpose {
            Purpose::Bound => bound_level(solver, ty),
            Purpose::Copy => copy_level(solver, ty),
        }
    }

    pub(crate) fn new(solver: &Solver, root: &'a Type, purpose: Purpose) -> Self {
        Self::with_held_levels(solver, root, purpose, &mut HeldLevels::default())
    }

    pub(super) fn with_held_levels(
        solver: &Solver,
        root: &'a Type,
        purpose: Purpose,
        held: &mut HeldLevels,
    ) -> Self {
        let revision = solver.level_revision();
        // Leaf queries need no table. A family application and projection hold terms, and a
        // function or compound annotation has child positions.
        if matches!(
            root,
            Type::Infer(_)
                | Type::Param(_)
                | Type::ChanDom(..)
                | Type::WitnessRef(_)
                | Type::Base(_)
                | Type::UIntRange(_)
                | Type::Txn(_)
                | Type::DataSource(_)
                | Type::Undetermined(_)
                | Type::Hole
                | Type::SharedHole(_)
                | Type::BarrierHole(_)
        ) {
            return Self {
                purpose,
                root,
                root_level: Self::read(solver, root, purpose),
                revision,
                nodes: HashMap::new(),
                retained: None,
            };
        }
        let mut walker = SummaryWalk {
            solver,
            purpose,
            stack: Vec::new(),
            nodes: HashMap::new(),
            held: held.at(solver, purpose),
        };
        root.walk_held(&mut walker);
        debug_assert!(walker.stack.is_empty());
        let root_level = walker.nodes[&std::ptr::from_ref(root)];
        Self {
            purpose,
            root,
            root_level,
            revision,
            nodes: walker.nodes,
            retained: held.retained.clone(),
        }
    }

    pub(crate) fn level(&self, solver: &Solver, ty: &Type) -> Level {
        if self.revision == solver.level_revision() {
            if std::ptr::eq(self.root, ty) {
                return self.root_level;
            }
            if let Some(level) = self.nodes.get(&std::ptr::from_ref(ty)) {
                return *level;
            }
        }
        if self.retained.is_some() {
            let mut held = HeldLevels {
                retained: self.retained.clone(),
                ..HeldLevels::default()
            };
            LevelSummary::with_held_levels(solver, ty, self.purpose, &mut held).root_level
        } else {
            Self::read(solver, ty, self.purpose)
        }
    }
}

struct SummaryWalk<'a, 'h> {
    solver: &'a Solver,
    purpose: Purpose,
    stack: Vec<Level>,
    nodes: HashMap<*const Type, Level>,
    held: &'h mut HeldLevels,
}

impl SummaryWalk<'_, '_> {
    fn include(&mut self, level: Level) {
        if let Some(parent) = self.stack.last_mut() {
            *parent = (*parent).max(level);
        }
    }
    fn finish(&mut self) -> Level {
        let level = self.stack.pop().expect("a position was entered");
        self.include(level);
        level
    }
}

impl HeldVisitor for SummaryWalk<'_, '_> {
    fn held(&mut self, held: Held) {
        if !self.held.retains(&held) {
            self.include(handle_level(self.solver, &held, self.purpose));
        }
    }
    fn type_node(&mut self, ty: &Type) {
        self.stack.push(node_level(ty, self.purpose));
    }
    fn effect(&mut self, effect: &Effect) {
        self.include(effect_level(effect, self.purpose));
    }
    fn leave_type(&mut self, ty: &Type) {
        let level = self.finish();
        self.nodes.insert(std::ptr::from_ref(ty), level);
    }
    fn enter_ordering(&mut self, _: &Requirement) -> bool {
        false
    }
    fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
        if self.purpose == Purpose::Bound {
            return false;
        }
        if let Some((_, level)) = self.held.terms.get(&Rc::as_ptr(term)) {
            self.include(*level);
            return false;
        }
        self.stack.push(0);
        true
    }
    fn leave_term(&mut self, term: &Rc<HeldTerm>) {
        let level = self.finish();
        self.held
            .terms
            .insert(Rc::as_ptr(term), (Rc::clone(term), level));
    }
}

/// Whether a compared type can be recorded at a level, needs proxies, or names a rigid
/// parameter that must stay in its definition's scope.
pub(super) enum Placement {
    Fits,
    Extrude,
    Escapes(Rc<TypeParam>),
}

pub(super) fn placement(solver: &Solver, ty: &Type, target: Level) -> Placement {
    let result = levels(solver, ty, Purpose::Bound, target);
    if let Some(param) = result.escaping {
        Placement::Escapes(param)
    } else if result.level > target {
        Placement::Extrude
    } else {
        Placement::Fits
    }
}

/// Collect the variables reached by a monomorphic binding, without entering run-global proofs.
#[derive(Default)]
pub(super) struct LowerHandles {
    pub(super) pending: Vec<Held>,
    terms: HashSet<*const HeldTerm>,
}

impl HeldVisitor for LowerHandles {
    fn held(&mut self, held: Held) {
        if !matches!(held, Held::Ordering(_) | Held::Obligation(_)) {
            self.pending.push(held);
        }
    }

    fn enter_ordering(&mut self, _: &Requirement) -> bool {
        false
    }

    fn enter_term(&mut self, term: &Rc<HeldTerm>) -> bool {
        self.terms.insert(Rc::as_ptr(term))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::{BaseType, InferVar, Refinement, TypedExpr};

    #[test]
    fn level_summaries_reuse_a_held_term_at_every_position_and_read_lowering() {
        let solver = &mut Solver::new();
        let v = InferVar::fresh(solver, 3);
        let held = HeldTerm::new(TypedExpr::var("p").with_ty(Type::Infer(Rc::clone(&v))));
        let ty = Type::Tuple(vec![
            Type::refined_one(Type::Base(BaseType::Int), Refinement::sharing(&held)),
            Type::refined_one(Type::Base(BaseType::Bool), Refinement::sharing(&held)),
        ]);
        let mut levels = HeldLevels::default();
        let summary = LevelSummary::with_held_levels(solver, &ty, Purpose::Copy, &mut levels);
        assert_eq!(summary.level(solver, &ty), 3);
        ty.walk_children(|c| assert_eq!(summary.level(solver, c), 3));
        let bound = LevelSummary::new(solver, &ty, Purpose::Bound);
        assert_eq!(bound.level(solver, &ty), 0);
        v.lower_level(solver, 1);
        ty.walk_children(|c| assert_eq!(summary.level(solver, c), 1));
        let other = Type::refined_one(Type::Base(BaseType::Int), Refinement::sharing(&held));
        let summary = LevelSummary::with_held_levels(solver, &other, Purpose::Copy, &mut levels);
        assert_eq!(summary.level(solver, &other), 1);
        assert_eq!(summary.level(solver, &ty), 1);
    }
}
