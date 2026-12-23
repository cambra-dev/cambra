//! Refinement erasure: the phase after [`crate::ccl::mut_elim::run`] that drops every
//! refinement except those inside a data function's domain.
//!
//! A data function's domain refinement is the extent planning and op-conversion iterate, so the
//! phase keeps it. No phase below reads any other refinement. Every check from this phase on runs
//! in [`crate::ccl::infer::CheckMode::RefinementBlind`], which compares refinements only between
//! the domains of two data functions. See `src/ccl/design/optimization.md`, "Refinement Erasure
//! (`ccl/erase_refinements.rs`)".

use crate::ccl::ccl_utils::PredMemo;
use crate::ccl::infer::solver::Closed;
use crate::ccl::{Expr, Type, TypedExprNode};

/// Run the phase over a post-`mut_elim` tree.
pub fn run(mut expr: Expr) -> Expr {
    Erasure {
        contexts: vec![Context::default()],
        path: Vec::new(),
    }
    .erase_refinements(&mut expr);
    expr
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Erase,
    Preserve,
}

/// One node in the prefix tree of enclosing Π input transformations. An
/// annotation can itself project an outer input, so the whole path matters.
#[derive(Default)]
struct Context {
    input: Option<Mode>,
    any_changed: bool,
    children: [Option<usize>; 3],
    terms: Option<PredMemo>,
}

struct Erasure {
    /// Index zero is the empty context. Every other context has one parent.
    contexts: Vec<Context>,
    path: Vec<usize>,
}

impl Erasure {
    fn current(&self) -> usize {
        self.path.last().copied().unwrap_or(0)
    }

    /// Intern the extended path once. A shared read can occur under many
    /// different paths. Each path gets its own memo on first use, so a lookup
    /// never scans the other paths or copies the stack.
    fn bind(&mut self, input: Option<Mode>) {
        let parent = self.current();
        let edge = match input {
            None => 0,
            Some(Mode::Erase) => 1,
            Some(Mode::Preserve) => 2,
        };
        let child = self.contexts[parent].children[edge].unwrap_or_else(|| {
            let id = self.contexts.len();
            self.contexts.push(Context {
                input,
                any_changed: input.is_some() || self.contexts[parent].any_changed,
                ..Context::default()
            });
            self.contexts[parent].children[edge] = Some(id);
            id
        });
        self.path.push(child);
    }

    /// Erase the refinements of every type slot in `expr` per [`Self::erase_in_type`].
    ///
    /// A lambda whose type is a data function binds its parameter at that function's domain, so the
    /// parameter keeps the domain's refinements. Lambda elimination rebuilds the lambda's type from
    /// the parameter's and asserts the two agree.
    fn erase_refinements(&mut self, expr: &mut Expr) {
        expr.walk_type_slots_mut(|ty| {
            self.erase_in_type(ty, Mode::Erase);
        });
        if let TypedExprNode::Lambda { params, .. } = &mut expr.node
            && let Type::Fun {
                fun_kind, domain, ..
            } = expr.ty.peel_refinements()
            && fun_kind.resolved().is_data()
        {
            crate::ccl::one_param_mut(params).ty = (**domain).clone();
        }
        expr.walk_children_mut(|child| self.erase_refinements(child));
    }

    /// Remove every [`Type::Refinement`] layer from `ty` at any depth, except inside a data
    /// function's domain. Return whether the type or a witness annotation changed.
    ///
    /// A domain keeps the refinements on its components as well as its own: a nested
    /// comprehension's domain is a product whose component carries the inner comprehension's
    /// guard, and join planning reads that component's refinement. A Σ's witness kinds stay as they
    /// stand, since each candidate is a data function's domain.
    fn erase_in_type(&mut self, ty: &mut Type, mode: Mode) -> bool {
        if mode == Mode::Preserve && !self.contexts[self.current()].any_changed {
            return false;
        }
        let mut changed = false;
        match ty {
            Type::Refinement(base, _) if mode == Mode::Erase => {
                *ty = std::mem::replace(base.as_mut(), Type::Hole);
                self.erase_in_type(ty, Mode::Erase);
                return true;
            }
            Type::Fun {
                fun_kind,
                domain,
                codomain,
                ..
            } => {
                // A sum's candidates stand at the same depth as its domain.
                if self.contexts[self.current()].any_changed {
                    for witness in fun_kind.witnesses_mut() {
                        for ty in witness.types_mut() {
                            changed |= self.erase_in_type(ty, Mode::Preserve);
                        }
                    }
                }
                let input_mode = if fun_kind.resolved().is_data() {
                    Mode::Preserve
                } else {
                    mode
                };
                let input_changed = self.erase_in_type(domain, input_mode);
                self.bind(input_changed.then_some(input_mode));
                changed |= input_changed;
                changed |= self.erase_in_type(codomain, mode);
                self.path.pop();
            }
            // A projection σᵢ(𝑐) still names the same keys. Replay the input's
            // transformation on the read's annotation in its own binder coordinates.
            Type::WitnessProjection(p) => {
                if let TypedExprNode::Var(name) = &p.term.node
                    && let Some(index) = name.pi_bound_index()
                    && let Some(&binder) = self.path.iter().rev().nth(index as usize)
                    && let Some(input_mode) = self.contexts[binder].input
                {
                    let before = p.term.node_id();
                    let current = self.current();
                    let terms = self.contexts[current].terms.get_or_insert_default().clone();
                    terms.rebuild(p, &(), |term| self.erase_in_type(&mut term.ty, input_mode));
                    // A memo hit redirects the read without reporting a fresh edit.
                    changed = p.term.node_id() != before;
                }
            }
            // A nominal argument may be a domain in its declaration.
            Type::Nominal(_, args) => {
                for t in args {
                    changed |= self.erase_in_type(t, Mode::Preserve);
                }
            }
            Type::DepTuple(components) => {
                let outer = self.path.len();
                for (_, component) in components.iter_mut() {
                    let c = self.erase_in_type(component, mode);
                    self.bind(c.then_some(mode));
                    changed |= c;
                }
                self.path.truncate(outer);
                if mode == Mode::Erase {
                    *ty = Type::closed_dep_tuple(
                        &mut Closed::default(),
                        std::mem::take(components),
                        crate::ccl::Ids::Fresh,
                    );
                    changed |= !matches!(ty, Type::DepTuple(_));
                }
            }
            Type::Family { binders, body } => {
                let outer = self.path.len();
                // Family parameters are simultaneous. Only the body sees them.
                let mut inputs = Vec::with_capacity(binders.len());
                for (_, component) in binders.iter_mut() {
                    let c = self.erase_in_type(component, mode);
                    changed |= c;
                    inputs.push(c.then_some(mode));
                }
                for input in inputs {
                    self.bind(input);
                }
                changed |= self.erase_in_type(body, mode);
                self.path.truncate(outer);
            }
            other => other.walk_children_mut(|child| changed |= self.erase_in_type(child, mode)),
        }
        changed
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::planning::test_helpers::{bool_ty, int_ty, refined_ty, var};
    use crate::ccl::ty::unbox_type;
    use std::rc::Rc;

    fn witness_read(stamp: &Type) -> &Rc<Expr> {
        let Type::Fun { codomain, .. } = stamp else {
            panic!("expected an unbox signature")
        };
        let Type::Fun { domain, .. } = codomain.peel_refinements() else {
            panic!("expected a collection")
        };
        let Type::WitnessProjection(p) = domain.as_ref() else {
            panic!("expected the box's domain")
        };
        assert_eq!(p.position, 0);
        &p.term
    }

    #[test]
    fn an_unbox_witness_reads_the_erased_input() {
        let list = Type::list_of(int_ty());
        let fact = var("fact").with_ty(bool_ty());
        let stamp = unbox_type(&refined_ty(list.clone(), fact)).unwrap();
        let before = witness_read(&stamp).clone();
        assert!(!before.ty.refinements().is_empty());
        let pair = var("pair").with_ty(Type::Tuple(vec![
            stamp.clone(),
            stamp.clone(),
            Type::data_fun(stamp, int_ty()),
        ]));
        let erased = run(pair);
        crate::ccl::context::check_unique_node_ids(&erased, "erasure");
        let Type::Tuple(types) = &erased.ty else {
            unreachable!()
        };
        let held = witness_read(&types[0]);
        assert_eq!(types[0].domain(), Some(list.clone()));
        assert_eq!(held.ty, list);
        assert_ne!(held.node_id(), before.node_id());
        assert_eq!(held.node, before.node);
        assert!(Rc::ptr_eq(held, witness_read(&types[1])));
        // The same signature used within a data domain retains its input fact.
        let preserved = types[2].domain().unwrap();
        assert!(Rc::ptr_eq(&before, witness_read(&preserved)));
        let once = Rc::clone(held);
        let again = run(erased);
        let Type::Tuple(types) = &again.ty else {
            unreachable!()
        };
        assert!(Rc::ptr_eq(&once, witness_read(&types[0])));
    }

    #[test]
    fn a_shared_read_sees_its_own_outer_binders() {
        use crate::ccl::Name;
        use crate::ccl::ty::{FunKind, unboxed_type};

        // Both functions erase the inner input. Only the compute function erases
        // the outer input, which appears inside the inner read's annotation.
        let outer = Name::fresh("outer");
        let fact = || var("fact").with_ty(bool_ty());
        let input = refined_ty(Type::list_of(int_ty()), fact());
        let read = Rc::new(Expr::var(outer.clone()).with_ty(input.clone()));
        let elem = unboxed_type(&input, &read).unwrap();
        let inner = unbox_type(&refined_ty(Type::list_of(elem), fact())).unwrap();
        let compute = Type::pi(outer, input, inner);
        let mut data = compute.clone();
        let Type::Fun { fun_kind, .. } = &mut data else {
            unreachable!()
        };
        *fun_kind = FunKind::Data(None);
        let erased = run(var("pair").with_ty(Type::Tuple(vec![compute.clone(), data, compute])));
        crate::ccl::context::check_unique_node_ids(&erased, "erasure");
        let Type::Tuple(types) = &erased.ty else {
            unreachable!()
        };
        // Leaving and re-entering the same path should reuse its read.
        assert!(Rc::ptr_eq(
            witness_read(&types[0].codomain().unwrap()),
            witness_read(&types[2].codomain().unwrap())
        ));
        for (i, ty) in types.iter().enumerate() {
            let inner = ty.codomain().unwrap();
            let read = witness_read(&inner);
            assert!(read.ty.refinements().is_empty());
            let elem = read.ty.codomain().unwrap();
            let Type::WitnessProjection(p) = elem.domain().unwrap() else {
                unreachable!()
            };
            assert_eq!(p.term.ty.refinements().is_empty(), i != 1);
        }
    }
}
