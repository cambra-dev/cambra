//! Bound and copy levels read the same inventory of state held by a type.

use std::{collections::HashSet, rc::Rc};

use super::{
    Solver,
    held::{Held, HeldVisitor, HoldsSolverState},
};
use crate::ccl::{Level, Type, capabilities::Requirement, expr::TypedExpr, ty::TypeParam};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Purpose {
    Bound,
    Copy,
}

struct Levels<'s> {
    solver: &'s Solver,
    purpose: Purpose,
    level: Level,
    terms: HashSet<*const TypedExpr>,
    target: Level,
    escaping: Option<Rc<TypeParam>>,
}

impl HeldVisitor for Levels<'_> {
    fn held(&mut self, held: Held) {
        if let Some(level) = held.level(self.solver) {
            self.level = self.level.max(level);
        } else if self.purpose == Purpose::Copy {
            // A run's proof has no level, but each use copies it.
            self.level = Level::MAX;
        }
    }

    fn type_node(&mut self, ty: &Type) {
        let param = match ty {
            Type::Param(p) => Some(p),
            Type::FamilyApp(app) => Some(&app.param),
            _ => None,
        };
        if let Some(p) = param {
            // A bound reaches the solver with its parameters opened, which `level` asserts. A
            // copy also reads annotation slots, which can hold a parameter still declared.
            let level = match self.purpose {
                Purpose::Bound => p.level(),
                Purpose::Copy => p.opened_at.unwrap_or(0),
            };
            self.level = self.level.max(level);
            if self.escaping.is_none() && level > self.target {
                self.escaping = Some(Rc::clone(p));
            }
        }
        if let Type::ChanDom(_, level) = ty
            && self.purpose == Purpose::Copy
        {
            self.level = self.level.max(level.0);
        }
    }

    fn enter_ordering(&mut self, _: &Requirement) -> bool {
        false
    }

    fn enter_term(&mut self, term: &Rc<TypedExpr>) -> bool {
        // A term's type slots annotate a value, not a position in its containing
        // bound. Copying must still read them.
        self.purpose == Purpose::Copy && self.terms.insert(Rc::as_ptr(term))
    }
}

fn levels<'s>(solver: &'s Solver, ty: &Type, purpose: Purpose, target: Level) -> Levels<'s> {
    let mut levels = Levels {
        solver,
        purpose,
        level: 0,
        terms: HashSet::new(),
        target,
        escaping: None,
    };
    ty.walk_held(&mut levels);
    levels
}

/// The highest level of a bound's structural state, including known capability payloads.
pub(super) fn bound_level(solver: &Solver, ty: &Type) -> Level {
    levels(solver, ty, Purpose::Bound, Level::MAX).level
}

/// The level relevant to freshening, including held terms and channel introduction levels.
pub(super) fn copy_level(solver: &Solver, ty: &Type) -> Level {
    levels(solver, ty, Purpose::Copy, Level::MAX).level
}

/// A parameter that a bound would carry outside its definition.
pub(super) fn escaping_param(solver: &Solver, ty: &Type, target: Level) -> Option<Rc<TypeParam>> {
    levels(solver, ty, Purpose::Bound, target).escaping
}
