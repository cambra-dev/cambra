//! Facts derived from a term a type holds, computed once per allocation for one compile.
//!
//! A held term is shared by `Rc` across every copy of the type that holds it, and the types of its
//! own nodes hold terms in turn. A walk that derives a fact from each occurrence afresh derives it
//! once per path to the term, a number exponential in the nesting. A fact that depends only on the
//! term is derived once per allocation instead, and every walk asking for it reads the one answer.
//!
//! An entry is keyed by the term's address and holds a [`Weak`] to the allocation. While the
//! `Weak` lives, the allocation is not freed, so no other term can take its address, and an entry
//! found at a live term's address was derived from that term. A held term is not mutated while it
//! is shared: a rewrite builds a new term (`src/ccl/design/type-inference.md`, "Predicates are
//! compared by normal form"), and `Rc::make_mut` on a term the table knows moves it to a new
//! allocation, so a fact is never read for a changed term.
//!
//! The tables live while a [`Scope`] is open. [`crate::ccl::context`] opens one per compile; a
//! walk outside every scope derives its facts as it would without the table.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::rc::{Rc, Weak};

use crate::ccl::{Name, TypedExpr};

/// One fact per held term and per question asked of it.
struct Table<Q, V> {
    entries: HashMap<(*const TypedExpr, Q), (Weak<TypedExpr>, V)>,
    sweep_at: usize,
}

impl<Q: std::hash::Hash + Eq, V: Clone> Table<Q, V> {
    fn new() -> Self {
        Table {
            entries: HashMap::new(),
            sweep_at: 1,
        }
    }

    fn get(&self, term: &Rc<TypedExpr>, question: Q) -> Option<V> {
        self.entries
            .get(&(Rc::as_ptr(term), question))
            .map(|(_, v)| v.clone())
    }

    /// The fact about the term at `term`'s address, if the table holds one: the allocation the
    /// entry's `Weak` pins is the only one at that address, so a live term there is the entry's.
    fn get_at(&self, term: &TypedExpr, question: Q) -> Option<V> {
        self.entries
            .get(&(term as *const TypedExpr, question))
            .map(|(_, v)| v.clone())
    }

    fn insert(&mut self, term: &Rc<TypedExpr>, question: Q, value: V) {
        // A normal form can keep a whole typed tree alive after the last use of the
        // term it answers for. Its address can be released with its fact: no live
        // occurrence can ask again. Scan only after as many additions as survived
        // the last sweep. A scan costs capacity, so shrink a sparsely occupied table.
        if self.entries.len() >= self.sweep_at {
            self.entries.retain(|_, (term, _)| term.strong_count() != 0);
            self.sweep_at = (2 * self.entries.len()).max(1);
            if self.entries.capacity() > 2 * self.sweep_at {
                self.entries.shrink_to_fit();
            }
        }
        self.entries
            .insert((Rc::as_ptr(term), question), (Rc::downgrade(term), value));
    }
}

/// The facts the compile's walks share.
struct Facts {
    /// The names a held term reads free, relative to the term, by whether its type slots and its
    /// writes count ([`crate::ccl::free_names::Reads`]).
    free_names: Table<(bool, bool), Rc<BTreeSet<Name>>>,
    /// The names through which a substitution can act on a held term (`crate::ccl::subst`,
    /// `Subst::binders_reach`).
    substitution_reach: Table<(), Rc<BTreeSet<Name>>>,
    /// Whether a type slot of a held term, or of a term it holds, holds an inference variable
    /// (`crate::ccl::subst`, `holds_infer_var`).
    holds_infer_var: Table<(), bool>,
    /// A held term's normal form, where it is the same in every run.
    normal_forms: Table<(), Rc<TypedExpr>>,
    /// The closings of Pi references that leave a held term as it is.
    close_keeps: Table<CloseQuestion, ()>,
    /// The binders outside a held term that it reads by Pi index (`crate::ccl::subst`,
    /// `outward_pi_reach`).
    pi_reach: Table<(), Rc<BTreeSet<u32>>>,
    /// The held terms a pass of `crate::ccl::simplify` left as they were: a fixed point of its
    /// rules.
    simplify_fixpoints: Table<(), ()>,
}

/// A closing of Pi references over a held term where it stands (`crate::ccl::subst`, `PiWalk`):
/// the functions it closes over, the term's Pi depth, and the names shadowing one of those
/// functions there. Whether a closing changes the term is a function of the term and of these:
/// it rewrites the reads of the closed functions' names that no shadowing binder takes, at an
/// index that the depth fixes, and the projections of whole-input references, which every
/// closing rewrites.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) struct CloseQuestion {
    pub enclosing: Vec<crate::ccl::ty::FunBinder>,
    pub depth: u32,
    pub shadow: Vec<Name>,
}

thread_local! {
    static FACTS: RefCell<Option<Facts>> = const { RefCell::new(None) };
}

/// The span of a compile the tables live for. The outermost scope drops them.
pub(crate) struct Scope {
    outermost: bool,
}

impl Scope {
    pub(crate) fn enter() -> Self {
        let outermost = FACTS.with(|f| {
            let mut f = f.borrow_mut();
            let outermost = f.is_none();
            if outermost {
                *f = Some(Facts {
                    free_names: Table::new(),
                    substitution_reach: Table::new(),
                    holds_infer_var: Table::new(),
                    normal_forms: Table::new(),
                    close_keeps: Table::new(),
                    pi_reach: Table::new(),
                    simplify_fixpoints: Table::new(),
                });
            }
            outermost
        });
        Scope { outermost }
    }
}

impl Drop for Scope {
    fn drop(&mut self) {
        if self.outermost {
            FACTS.with(|f| *f.borrow_mut() = None);
        }
    }
}

/// The names `term` reads free relative to itself under the reads `(types, writes)`, from the
/// table or from `derive`, which the table then holds.
pub(crate) fn free_names(
    term: &Rc<TypedExpr>,
    reads: (bool, bool),
    derive: impl FnOnce() -> Rc<BTreeSet<Name>>,
) -> Rc<BTreeSet<Name>> {
    if let Some(known) = FACTS.with(|f| f.borrow().as_ref()?.free_names.get(term, reads)) {
        return known;
    }
    let derived = derive();
    FACTS.with(|f| {
        if let Some(facts) = f.borrow_mut().as_mut() {
            facts.free_names.insert(term, reads, Rc::clone(&derived));
        }
    });
    derived
}

/// The names through which a substitution can act on `term`, from the table or from `derive`,
/// which the table then holds.
pub(crate) fn substitution_reach(
    term: &Rc<TypedExpr>,
    derive: impl FnOnce() -> Rc<BTreeSet<Name>>,
) -> Rc<BTreeSet<Name>> {
    if let Some(known) = FACTS.with(|f| f.borrow().as_ref()?.substitution_reach.get(term, ())) {
        return known;
    }
    let derived = derive();
    FACTS.with(|f| {
        if let Some(facts) = f.borrow_mut().as_mut() {
            facts
                .substitution_reach
                .insert(term, (), Rc::clone(&derived));
        }
    });
    derived
}

/// [`substitution_reach`] of the held term at `term`'s address, if the table holds it.
pub(crate) fn known_substitution_reach(term: &TypedExpr) -> Option<Rc<BTreeSet<Name>>> {
    FACTS.with(|f| f.borrow().as_ref()?.substitution_reach.get_at(term, ()))
}

/// Whether `term` holds an inference variable, from the table or from `derive`, which the
/// table then holds.
pub(crate) fn holds_infer_var(term: &Rc<TypedExpr>, derive: impl FnOnce() -> bool) -> bool {
    if let Some(known) = FACTS.with(|f| f.borrow().as_ref()?.holds_infer_var.get(term, ())) {
        return known;
    }
    let derived = derive();
    FACTS.with(|f| {
        if let Some(facts) = f.borrow_mut().as_mut() {
            facts.holds_infer_var.insert(term, (), derived);
        }
    });
    derived
}

/// `term`'s normal form if the table holds it.
pub(crate) fn normal_form(term: &Rc<TypedExpr>) -> Option<Rc<TypedExpr>> {
    FACTS.with(|f| f.borrow().as_ref()?.normal_forms.get(term, ()))
}

/// Record `term`'s normal form, which is the same in every run.
pub(crate) fn record_normal_form(term: &Rc<TypedExpr>, normal: &Rc<TypedExpr>) {
    FACTS.with(|f| {
        if let Some(facts) = f.borrow_mut().as_mut() {
            facts.normal_forms.insert(term, (), Rc::clone(normal));
        }
    });
}

/// Whether the closing `question` is known to leave `term` as it is.
pub(crate) fn close_keeps(term: &Rc<TypedExpr>, question: &CloseQuestion) -> bool {
    FACTS.with(|f| {
        f.borrow()
            .as_ref()
            .is_some_and(|facts| facts.close_keeps.get(term, question.clone()).is_some())
    })
}

/// Record that the closing `question` leaves `term` as it is.
pub(crate) fn record_close_keeps(term: &Rc<TypedExpr>, question: CloseQuestion) {
    FACTS.with(|f| {
        if let Some(facts) = f.borrow_mut().as_mut() {
            facts.close_keeps.insert(term, question, ());
        }
    });
}

/// The binders outside `term` it reads by Pi index, from the table or from `derive`, which the
/// table then holds.
pub(crate) fn pi_reach(
    term: &Rc<TypedExpr>,
    derive: impl FnOnce() -> Rc<BTreeSet<u32>>,
) -> Rc<BTreeSet<u32>> {
    if let Some(known) = FACTS.with(|f| f.borrow().as_ref()?.pi_reach.get(term, ())) {
        return known;
    }
    let derived = derive();
    FACTS.with(|f| {
        if let Some(facts) = f.borrow_mut().as_mut() {
            facts.pi_reach.insert(term, (), Rc::clone(&derived));
        }
    });
    derived
}

/// Whether a pass of `crate::ccl::simplify` is known to leave `term` as it is.
pub(crate) fn is_simplify_fixpoint(term: &Rc<TypedExpr>) -> bool {
    FACTS.with(|f| {
        f.borrow()
            .as_ref()
            .is_some_and(|facts| facts.simplify_fixpoints.get(term, ()).is_some())
    })
}

/// Record that a pass of `crate::ccl::simplify` left `term` as it is.
pub(crate) fn record_simplify_fixpoint(term: &Rc<TypedExpr>) {
    FACTS.with(|f| {
        if let Some(facts) = f.borrow_mut().as_mut() {
            facts.simplify_fixpoints.insert(term, (), ());
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    fn term() -> Rc<TypedExpr> {
        Rc::new(TypedExpr::lit(crate::ccl::Lit::Unit))
    }

    #[test]
    fn the_sweep_interval_grows_with_the_live_terms() {
        let mut table = Table::new();
        let live: Vec<_> = (0..256).map(|_| term()).collect();
        for (i, t) in live.iter().enumerate() {
            table.insert(t, (), i);
            assert_eq!(table.sweep_at, (i + 1).next_power_of_two());
        }
        for (i, t) in live.iter().enumerate() {
            assert_eq!(table.get(t, ()), Some(i));
        }
    }

    #[test]
    fn short_lived_terms_do_not_retain_their_answers() {
        let mut table = Table::new();
        let live = term();
        table.insert(&live, (), 0);
        for i in 1..1024 {
            table.insert(&term(), (), i);
            assert_eq!(table.entries.len(), 2);
        }
        assert_eq!(table.get(&live, ()), Some(0));
    }

    #[test]
    fn a_fact_can_keep_another_terms_fact_live() {
        let mut table = Table::new();
        let root = term();
        let bottom = {
            let middle = term();
            let bottom = term();
            table.insert(&root, (), Rc::clone(&middle));
            table.insert(&middle, (), Rc::clone(&bottom));
            Rc::downgrade(&bottom)
        };
        for _ in 0..32 {
            table.insert(&term(), (), term());
        }
        let middle = table.get(&root, ()).unwrap();
        assert!(Rc::ptr_eq(
            &table.get(&middle, ()).unwrap(),
            &bottom.upgrade().unwrap()
        ));
        drop(middle);
        drop(root);
        // The scan can visit the middle before the root, in which case the
        // next scan sees that nothing holds the middle any longer.
        for _ in 0..32 {
            table.insert(&term(), (), term());
        }
        assert!(bottom.upgrade().is_none());
    }
}
