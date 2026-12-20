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
}

impl<Q: std::hash::Hash + Eq, V: Clone> Table<Q, V> {
    fn new() -> Self {
        Table {
            entries: HashMap::new(),
        }
    }

    fn get(&self, term: &Rc<TypedExpr>, question: Q) -> Option<V> {
        self.entries
            .get(&(Rc::as_ptr(term), question))
            .map(|(_, v)| v.clone())
    }

    fn insert(&mut self, term: &Rc<TypedExpr>, question: Q, value: V) {
        self.entries
            .insert((Rc::as_ptr(term), question), (Rc::downgrade(term), value));
    }
}

/// The facts the compile's walks share.
struct Facts {
    /// The names a held term reads free, relative to the term, by whether its type slots and its
    /// writes count ([`crate::ccl::free_names::Reads`]).
    free_names: Table<(bool, bool), Rc<BTreeSet<Name>>>,
    /// A held term's normal form, where it is the same in every run.
    normal_forms: Table<(), Rc<TypedExpr>>,
    /// The Pi conversions that leave a held term as it is.
    pi_keeps: Table<PiQuestion, ()>,
    /// The binders outside a held term that it reads by Pi index (`crate::ccl::subst`,
    /// `outward_pi_reach`).
    pi_reach: Table<(), Rc<BTreeSet<u32>>>,
}

/// Which conversion of Pi references a walk performs, as far as whether it changes a term
/// depends on it (`crate::ccl::subst`, `PiWalk`). An opening changes a term exactly where the term
/// reads the binder being opened, whatever it opens the binder to, so every opening is one class.
/// A shift changes the references past its depth. A closing changes the reads of the names of
/// the functions it closes over.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum PiClass {
    Open,
    Shift(i32),
    Close(Vec<crate::ccl::ty::FunBinder>),
}

/// A conversion of a held term where it stands: its class, the term's Pi depth and element depth,
/// and the names shadowing a closed function there.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) struct PiQuestion {
    pub class: PiClass,
    pub depth: u32,
    pub elems: u32,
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
                    normal_forms: Table::new(),
                    pi_keeps: Table::new(),
                    pi_reach: Table::new(),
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

/// Whether the conversion `question` is known to leave `term` as it is.
pub(crate) fn pi_keeps(term: &Rc<TypedExpr>, question: &PiQuestion) -> bool {
    FACTS.with(|f| {
        f.borrow()
            .as_ref()
            .is_some_and(|facts| facts.pi_keeps.get(term, question.clone()).is_some())
    })
}

/// Record that the conversion `question` leaves `term` as it is.
pub(crate) fn record_pi_keeps(term: &Rc<TypedExpr>, question: PiQuestion) {
    FACTS.with(|f| {
        if let Some(facts) = f.borrow_mut().as_mut() {
            facts.pi_keeps.insert(term, question, ());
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
