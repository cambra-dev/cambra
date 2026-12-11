//! The names an expression or a type reads free, under one rule for what binds where
//! (`src/ccl/design/ir.md`, "Every stored type is well-scoped").
//!
//! A term binder binds over the children [`for_each_scoped_item`] puts under it, and a binder
//! does not bind in its own type. Inside a type, a Pi binder binds over its codomain, a
//! dependent tuple's component over the components after it, and a refinement its element over
//! its predicate. A held term, a predicate or a projected sum, is read where its type slot
//! stands.
//!
//! An element reference `__elem^𝑖` counts the refinements between it and the one whose element
//! it reads. In a predicate, `__elem` is bound by the predicate's refinement, and `__elem^𝑖`
//! for `𝑖 > 0` reads `__elem^(𝑖−1)` where the refinement stands (`src/ccl/design/type-inference.md`,
//! "A refinement's element is referenced by index").
//!
//! One walk answers three questions: every name read free ([`names`]), which of a set of names
//! are ([`among`]), and how many times one name is ([`count`]). A held term shared by `Rc` across slots is read once: [`names`] reads
//! each one's free names once, relative to the term itself, and filters them by the binders
//! in force at each slot it stands in; [`count`] counts each one once.

use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use crate::ccl::scope::{ScopedItem, for_each_scoped_item};
use crate::ccl::subst::Subst;
use crate::ccl::ty::{SubtypeRequirement, TraitRequirement};
use crate::ccl::{
    Expr, Name, Refinement, Type, TypedExprNode,
    ty::{HeldTerm, PredicateId, TypeParamId},
};

/// Which reads a walk counts.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Reads {
    /// Read the names a node's type slots read, as well as its term's.
    pub types: bool,
    /// Read the names a solver type or kind can mention under its telescope.
    pub unresolved: bool,
    /// Include the key scope of a capability variable.
    pub live_clauses: bool,
    /// Count the target of a `Feed`, `Define` or `MutWrite`, a place the write names.
    pub writes: bool,
    /// Include the place names stated by function type clauses.
    pub capabilities: bool,
    /// Whether to omit a projection's operand and a family application's arguments.
    pub skip_type_arguments: bool,
}

/// Every value read: term and types, writes included.
pub(crate) const EVERY_READ: Reads = Reads {
    types: true,
    unresolved: false,
    live_clauses: false,
    writes: true,
    capabilities: false,
    skip_type_arguments: false,
};

/// A parameter's clause may acquire keys in its scope after a call. A
/// type variable alone still takes one type for all preceding values.
pub(crate) const PARAMETER_READS: Reads = Reads {
    capabilities: true,
    live_clauses: true,
    ..EVERY_READ
};

/// A substitution must also preserve the scope of unresolved types and kinds.
pub(crate) const POSSIBLE_READS: Reads = Reads {
    unresolved: true,
    ..PARAMETER_READS
};

/// The term's reads alone, its type slots skipped.
pub(crate) const VALUE_READS: Reads = Reads {
    types: false,
    unresolved: false,
    live_clauses: false,
    writes: true,
    capabilities: false,
    skip_type_arguments: false,
};

type CachedHeldNames = (Rc<HeldTerm>, Rc<BTreeSet<Name>>);

/// The free names of held terms, relative to the terms themselves. An entry owns its source
/// so the address key remains valid across type slots and roots of a walk.
#[derive(Default)]
pub(super) struct HeldNames {
    terms: HashMap<(PredicateId, Reads), CachedHeldNames>,
    omitted_indices: Option<Rc<HashMap<TypeParamId, usize>>>,
}

impl HeldNames {
    /// Count the reads that would remain if these family indices were removed.
    pub(super) fn without_family_indices(indices: HashMap<TypeParamId, usize>) -> Self {
        Self {
            terms: HashMap::new(),
            omitted_indices: Some(Rc::new(indices)),
        }
    }

    pub(super) fn read(&mut self, term: &Rc<HeldTerm>, reads: Reads) -> Rc<BTreeSet<Name>> {
        let key = (Rc::as_ptr(term), reads);
        if let Some((_, names)) = self.terms.get(&key) {
            return Rc::clone(names);
        }
        let mut walk = Walk::all(reads, self);
        walk.expr(term);
        let names = Rc::new(walk.into_names());
        self.terms.insert(key, (Rc::clone(term), Rc::clone(&names)));
        names
    }

    pub(super) fn in_type(&mut self, ty: &Type, reads: Reads) -> BTreeSet<Name> {
        let mut walk = Walk::all(reads, self);
        walk.ty(ty);
        walk.into_names()
    }

    /// Every free name read by an item before the enclosing clause binds it.
    pub(super) fn in_capability(
        &mut self,
        capability: crate::ccl::capabilities::CapabilityRef<'_>,
    ) -> BTreeSet<Name> {
        let mut walk = Walk::all(
            Reads {
                capabilities: true,
                ..EVERY_READ
            },
            self,
        );
        walk.capability(capability);
        walk.into_names()
    }

    /// Names read by the operands and result of a trait proof, outside the
    /// proof's quantified telescope.
    pub(super) fn in_trait_operands(
        &mut self,
        requirement: &TraitRequirement,
        reads: Reads,
    ) -> BTreeSet<Name> {
        let mut walk = Walk::all(reads, self);
        walk.trait_operands(requirement);
        walk.into_names()
    }

    /// The proof binds its own quantified inputs. Only its free reads
    /// can keep an index alive in a different premise.
    pub(super) fn in_trait_requirement(
        &mut self,
        requirement: &TraitRequirement,
        reads: Reads,
    ) -> BTreeSet<Name> {
        let mut walk = Walk::all(reads, self);
        walk.trait_requirement(requirement);
        walk.into_names()
    }

    pub(super) fn in_framed_type(&mut self, ty: &Type, frame: &Subst) -> BTreeSet<Name> {
        let mut walk = Walk::all(EVERY_READ, self);
        walk.framed_endpoint(ty, frame);
        walk.into_names()
    }
}

/// Every name `e` reads free under `reads`, element references as read from `e`.
pub(crate) fn names(e: &Expr, reads: Reads) -> BTreeSet<Name> {
    let mut memo = HeldNames::default();
    let mut walk = Walk::all(reads, &mut memo);
    walk.expr(e);
    walk.into_names()
}

/// Every name `ty` reads free.
pub(crate) fn names_in_type(ty: &Type) -> BTreeSet<Name> {
    names_in_type_reading(ty, EVERY_READ)
}

pub(crate) fn names_in_type_reading(ty: &Type, reads: Reads) -> BTreeSet<Name> {
    HeldNames::default().in_type(ty, reads)
}

/// Every free name in a type, including the places named by its capability clauses.
/// Specialization needs these names in scope even where no value predicate reads them.
pub(crate) fn names_in_type_with_capabilities(ty: &Type) -> BTreeSet<Name> {
    names_in_type_reading(
        ty,
        Reads {
            capabilities: true,
            ..EVERY_READ
        },
    )
}

/// Every name `r`'s predicate reads free, as read from outside the refinement.
pub(crate) fn names_in_refinement(r: &Refinement) -> BTreeSet<Name> {
    let mut memo = HeldNames::default();
    let mut walk = Walk::all(EVERY_READ, &mut memo);
    walk.held(&r.predicate, true);
    walk.into_names()
}

/// Which of `candidates` `e` reads free under `reads`, in one walk that stops below a binder once
/// no candidate is left unshadowed there or every one is found.
pub(crate) fn among<'a>(
    candidates: impl IntoIterator<Item = &'a Name>,
    e: &Expr,
    reads: Reads,
) -> BTreeSet<Name> {
    let mut memo = HeldNames::default();
    let mut walk = Walk::among(candidates, reads, &mut memo);
    walk.expr(e);
    walk.into_names()
}

/// The candidates a type reads, including those in its unresolved slots' telescopes.
pub(crate) fn possible_among_in_type<'a>(
    candidates: impl IntoIterator<Item = &'a Name>,
    ty: &Type,
) -> BTreeSet<Name> {
    among_in_type(candidates, ty, POSSIBLE_READS)
}

/// Which candidates a type reads under the specified notion of a read.
pub(crate) fn among_in_type<'a>(
    candidates: impl IntoIterator<Item = &'a Name>,
    ty: &Type,
    reads: Reads,
) -> BTreeSet<Name> {
    let mut memo = HeldNames::default();
    let mut walk = Walk::among(candidates, reads, &mut memo);
    walk.ty(ty);
    walk.into_names()
}

/// The free occurrences of `name` in `e` under `reads`.
pub(crate) fn count(name: &Name, e: &Expr, reads: Reads) -> usize {
    let mut memo = HeldNames::default();
    let mut walk = Walk::one(name, reads, &mut memo);
    walk.expr(e);
    walk.into_count()
}

/// The free occurrences of `name` in `ty`.
pub(crate) fn count_in_type(name: &Name, ty: &Type) -> usize {
    let mut memo = HeldNames::default();
    let mut walk = Walk::one(name, EVERY_READ, &mut memo);
    walk.ty(ty);
    walk.into_count()
}

/// What a walk is asked.
enum Ask {
    /// Every free name, with the names bound where the walk stands.
    All {
        bound: Vec<Name>,
        out: BTreeSet<Name>,
    },
    /// The free names among a set: `live` holds the ones no binder where the walk stands shadows.
    Among {
        live: BTreeSet<Name>,
        out: BTreeSet<Name>,
    },
    /// The occurrences of one name. An element reference is written one index higher inside
    /// each refinement the walk enters: `shift` higher where the walk stands.
    One {
        target: Name,
        shift: u32,
        count: usize,
        /// The held terms counted, each with the target's shift there: a term shared at two
        /// depths reads two different elements.
        counted: BTreeSet<(PredicateId, u32)>,
    },
}

struct Walk<'m> {
    ask: Ask,
    reads: Reads,
    /// Each held term's free names relative to the term itself, for [`Ask::All`].
    memo: &'m mut HeldNames,
}

impl<'m> Walk<'m> {
    fn all(reads: Reads, memo: &'m mut HeldNames) -> Self {
        Walk {
            ask: Ask::All {
                bound: Vec::new(),
                out: BTreeSet::new(),
            },
            reads,
            memo,
        }
    }

    fn one(name: &Name, reads: Reads, memo: &'m mut HeldNames) -> Self {
        Walk {
            ask: Ask::One {
                target: name.clone(),
                shift: 0,
                count: 0,
                counted: BTreeSet::new(),
            },
            reads,
            memo,
        }
    }

    fn among<'a>(
        candidates: impl IntoIterator<Item = &'a Name>,
        reads: Reads,
        memo: &'m mut HeldNames,
    ) -> Self {
        Walk {
            ask: Ask::Among {
                live: candidates.into_iter().cloned().collect(),
                out: BTreeSet::new(),
            },
            reads,
            memo,
        }
    }

    fn into_names(self) -> BTreeSet<Name> {
        match self.ask {
            Ask::All { out, .. } | Ask::Among { out, .. } => out,
            Ask::One { .. } => unreachable!("a count walk answers a count"),
        }
    }

    fn into_count(self) -> usize {
        match self.ask {
            Ask::One { count, .. } => count,
            Ask::All { .. } | Ask::Among { .. } => unreachable!("a names walk answers names"),
        }
    }

    /// Whether the walk has nothing left to find below where it stands.
    fn done(&self) -> bool {
        match &self.ask {
            Ask::Among { live, out } => live.iter().all(|n| out.contains(n)),
            Ask::All { .. } | Ask::One { .. } => false,
        }
    }

    /// A read of `name`, as written here.
    fn read(&mut self, name: &Name) {
        match &mut self.ask {
            // A `PiBound` is a bound reference to a function of the enclosing type.
            Ask::All { bound, out } => {
                if !bound.contains(name) && name.pi_bound_index().is_none() {
                    out.insert(name.clone());
                }
            }
            Ask::Among { live, out } => {
                if live.contains(name) {
                    out.insert(name.clone());
                }
            }
            Ask::One {
                target,
                shift,
                count,
                ..
            } => *count += usize::from(is_written(target, *shift, name)),
        }
    }

    /// `f` under the binders `names`; a count walk skips what they shadow its name in.
    fn under<'a>(&mut self, names: impl IntoIterator<Item = &'a Name>, f: impl FnOnce(&mut Self)) {
        match &mut self.ask {
            Ask::All { bound, .. } => {
                let depth = bound.len();
                bound.extend(names.into_iter().cloned());
                f(self);
                let Ask::All { bound, .. } = &mut self.ask else {
                    unreachable!("the ask does not change during a walk")
                };
                bound.truncate(depth);
            }
            // A binder shadowing one candidate says nothing about the others, so the set
            // narrows rather than the walk stopping.
            Ask::Among { live, .. } => {
                let names: Vec<&Name> = names.into_iter().collect();
                if !names.iter().any(|n| live.contains(*n)) {
                    f(self);
                    return;
                }
                let narrowed: BTreeSet<Name> = live
                    .iter()
                    .filter(|n| !names.contains(n))
                    .cloned()
                    .collect();
                let around = std::mem::replace(live, narrowed);
                f(self);
                let Ask::Among { live, .. } = &mut self.ask else {
                    unreachable!("the ask does not change during a walk")
                };
                *live = around;
            }
            Ask::One { target, shift, .. } => {
                let (target, shift) = (&*target, *shift);
                if !names.into_iter().any(|n| is_written(target, shift, n)) {
                    f(self);
                }
            }
        }
    }

    fn expr(&mut self, e: &Expr) {
        if self.done() {
            return;
        }
        if self.reads.types {
            // A binder does not bind in its own type, so a slot is read in the scope around the
            // node, unless a binder of the node scopes over it (a [`ScopedItem::TypeSlot`]).
            e.walk_ambient_type_slots(|ty| self.ty(ty));
        }
        // A `VarRef` is a `Var`'s name, a write's target or a borrow's root. Reads mode counts
        // only a `Var`'s, and a projected write's target, which reads the containing value to
        // retain its other parts.
        let counts = self.reads.writes
            || matches!(e.node, TypedExprNode::Var(_))
            || matches!(&e.node, TypedExprNode::MutWrite { place, .. } if !place.is_whole());
        for_each_scoped_item(e, &mut |item| match item {
            ScopedItem::VarRef(n) => {
                if counts {
                    self.read(n);
                }
            }
            // A mutable variable key is a field label, not a variable occurrence.
            ScopedItem::KeyRef(_) => {}
            ScopedItem::TypeSlot { ty, binders } => {
                if self.reads.types {
                    self.under(binders.names(), |w| w.ty(ty));
                }
            }
            ScopedItem::Child { expr, binders } => {
                self.under(binders.names(), |w| w.expr(expr));
            }
        });
    }

    fn ty(&mut self, ty: &Type) {
        if self.done() {
            return;
        }
        match ty {
            Type::Infer(v) if self.reads.unresolved => self.read_telescope(&v.telescope),
            // A bounded annotation binds nothing, so what its bound reads, it reads.
            Type::BoundedHole(t) => self.ty(t),
            Type::Base(_)
            | Type::UIntRange(_)
            | Type::DataSource(_)
            | Type::Undetermined(_)
            | Type::ChanDom(..)
            | Type::Txn(_)
            | Type::Hole
            | Type::SharedHole(_)
            // A witness reference and a type parameter are type-level, never term names; a
            // parameter's bound is a child of its `Poly`.
            | Type::WitnessRef(_)
            | Type::Param(_)
            | Type::BarrierHole(_)
            | Type::Infer(_) => {}
            Type::Poly(poly) => {
                for parameter in &poly.params {
                    if let Some(domains) = parameter.kind.family_domains() {
                        // Each family index's domain stands under the indices before it.
                        let names = parameter.param.index_names();
                        for (i, domain) in domains.iter().enumerate() {
                            self.under(names.iter().take(i), |walk| walk.ty(domain));
                        }
                        if let Some(bound) = parameter.kind.family_bound() {
                            self.under(names.iter(), |walk| walk.ty(bound));
                        }
                    } else {
                        parameter.kind.children().iter().for_each(|t| self.ty(t));
                    }
                    parameter.lower.iter().chain(&parameter.upper).for_each(|(ty, _)| self.ty(ty));
                }
                poly.capability_scheme.catch_types().for_each(|t| self.ty(t));
                self.under_telescope(&poly.function_kinds.term_binders, |walk| {
                    poly.function_kinds.bound_types().for_each(|ty| walk.ty(ty));
                });
                for r in &poly.requires {
                    self.trait_requirement(r);
                }
                for r in &poly.memberships {
                    self.under_telescope(&r.binders, |walk| {
                        walk.ty(&r.ty);
                        r.kind.children().iter().for_each(|t| walk.ty(t));
                    });
                }
                for premise in &poly.subtypes {
                    let binders = premise
                        .context
                        .as_ref()
                        .map_or(&[][..], |context| &context.binders);
                    self.under_telescope(binders, |walk| walk.subtype(premise));
                }
                self.ty(&poly.body);
            }
            // A projected sum and a family's arguments are terms the type holds. They bind no
            // element: a projected term is the collection, not a condition on a key.
            Type::CollectionProjection(_) => {
                if self.reads.skip_type_arguments {
                    return;
                }
                ty.held_terms().for_each(|t| self.held(t, false))
            }
            Type::FamilyApp(app) => {
                if self.reads.skip_type_arguments {
                    return;
                }
                let omitted = self.memo.omitted_indices.as_ref().and_then(|indices| indices.get(&app.param.id)).copied();
                for (i, arg) in app.args.iter().enumerate() {
                    if omitted != Some(i) {
                        self.held(&arg.term, false);
                    }
                }
            }
            Type::Fun {
                binder,
                fun_kind,
                domain,
                codomain,
                capabilities,
            } => {
                if self.reads.unresolved
                    && let crate::ccl::ty::FunKind::Var(kind) = fun_kind
                {
                    self.read_telescope(&kind.telescope);
                }
                // A witness binder binds no term name.
                for w in fun_kind.witnesses() {
                    for t in w.types() {
                        self.ty(t);
                    }
                }
                self.ty(domain);
                self.under(binder.names(), |w| {
                    if let Some(set) = capabilities.stated_set() {
                        set.for_each_key_name(|name| w.read(name));
                    }
                    if w.reads.capabilities {
                        w.capabilities(capabilities);
                    }
                    w.ty(codomain);
                });
            }
            Type::Refinement(base, refinements) => {
                for r in refinements {
                    self.held(&r.predicate, true);
                }
                self.ty(base);
            }
            Type::Tuple(ts) | Type::OpenTuple(ts) | Type::Nominal(_, ts) => {
                ts.iter().for_each(|t| self.ty(t))
            }
            Type::DepTuple(components) => self.under_components(components, |_| ()),
            Type::Family { binders, body } => self.under_components(binders, |w| w.ty(body)),
            Type::Split { input, output } => {
                self.ty(input);
                self.ty(output);
            }
            Type::Record(fields) => fields.iter().for_each(|(_, t)| self.ty(t)),
            Type::Variant(tags, _) => tags.iter().for_each(|(_, t)| self.ty(t)),
            Type::History { function, .. } => self.ty(function),
            // `FN(let 𝑥 = 𝑒 in 𝑇) = FN(𝑒) ∪ (FN(𝑇) − {𝑥})`: the definition, a term binding no
            // element, stands where the `let` does, and the body is under the binder.
            Type::Let(l) => {
                self.held(&l.definition, false);
                self.under(std::iter::once(&l.name), |w| w.ty(&l.body));
            }
        }
    }

    fn read_telescope(&mut self, telescope: &crate::ccl::infer_var::Telescope) {
        if let Ask::Among { live, out } = &mut self.ask {
            out.extend(live.iter().filter(|name| telescope.contains(name)).cloned());
        } else {
            for name in telescope.iter() {
                self.read(name);
            }
        }
    }

    fn under_telescope(&mut self, binders: &[(Name, Type)], f: impl FnOnce(&mut Self)) {
        if let Some(((name, domain), rest)) = binders.split_first() {
            self.ty(domain);
            self.under([name], |walk| walk.under_telescope(rest, f));
        } else {
            f(self);
        }
    }

    fn capabilities(&mut self, caps: &crate::ccl::capabilities::Capabilities) {
        use crate::ccl::capabilities::Repr;
        match caps.repr() {
            Repr::Clause(clause) => {
                for item in clause.set.item_refs() {
                    self.capability(item);
                }
                if self.reads.live_clauses {
                    for source in clause.set.vars.values() {
                        self.read_telescope(source.var.telescope());
                    }
                }
            }
            Repr::Var(var) if self.reads.live_clauses => self.read_telescope(var.telescope()),
            Repr::Split { accepted, provided } if self.reads.live_clauses => {
                self.read_telescope(accepted.telescope());
                self.read_telescope(provided.telescope());
            }
            Repr::Var(_) | Repr::Split { .. } => {}
            Repr::Children(children) => {
                let (parts, _) = children.structure();
                for (part, catches) in parts {
                    self.capabilities(part);
                    for ty in catches.into_iter().flatten() {
                        self.ty(ty);
                    }
                }
            }
        }
    }

    fn capability(&mut self, item: crate::ccl::capabilities::CapabilityRef<'_>) {
        use crate::ccl::capabilities::{CapabilityRef, Effect};
        match item {
            CapabilityRef::Requires(requirement) => {
                self.trait_requirement(requirement.requirement());
                if let Some(order) = requirement.ordering() {
                    self.ty(&order.positions);
                    if let Some(ty) = &order.iter {
                        self.ty(ty);
                    }
                    self.capabilities(&order.capabilities);
                    for assumption in &order.assumptions {
                        self.trait_requirement(assumption);
                    }
                }
            }
            CapabilityRef::Causes(Effect::Raise(raised)) => self.ty(&raised.ty),
            CapabilityRef::Causes(effect) => {
                if let Some(name) = effect.variable() {
                    self.read(name);
                }
            }
            CapabilityRef::Param(member) => {
                for argument in member.arguments.iter().flatten() {
                    if let crate::ccl::place::EvaluatedKey::Value(name) = argument {
                        self.read(name);
                    }
                }
                for excluded in &member.except {
                    self.capability(excluded.as_ref());
                }
                for ty in member.catches.iter().flat_map(|flow| flow.types()) {
                    self.ty(ty);
                }
            }
            CapabilityRef::Every(top) => {
                for excluded in &top.except {
                    self.capability(excluded.as_ref());
                }
            }
        }
    }

    fn trait_requirement(&mut self, r: &TraitRequirement) {
        self.under_telescope(&r.binders, |walk| walk.trait_operands(r));
    }

    fn trait_operands(&mut self, r: &TraitRequirement) {
        for name in &r.terms {
            self.read(name);
        }
        for ty in r.args.iter().chain(r.assoc.iter().map(|(_, ty)| ty)) {
            self.ty(ty);
        }
        if let Some(output) = &r.output_refinement {
            for operand in &output.operands {
                self.held(operand, false);
            }
        }
        if self.reads.capabilities {
            for (_, member) in &r.effect_assoc {
                self.capability(crate::ccl::capabilities::CapabilityRef::Param(member));
            }
        }
    }

    fn subtype(&mut self, premise: &SubtypeRequirement) {
        if let Some(context) = &premise.context {
            for (_, term) in &context.lexical {
                self.held(term, false);
            }
            self.framed_endpoint(&premise.lower, &context.lower);
            self.framed_endpoint(&premise.upper, &context.upper);
            if let Some(guard) = &context.guard {
                self.ty(guard);
            }
        } else {
            self.ty(&premise.lower);
            self.ty(&premise.upper);
        }
    }

    fn framed_endpoint(&mut self, endpoint: &Type, frame: &Subst) {
        self.under(frame.binders(), |walk| walk.ty(endpoint));
        frame.visit_context_reads(self.reads, |name| self.read(&name));
    }

    /// A typed telescope, each domain under the names of the ones before it.
    fn under_components(
        &mut self,
        components: &[(Option<Name>, Type)],
        body: impl FnOnce(&mut Self),
    ) {
        let Some(((name, t), later)) = components.split_first() else {
            body(self);
            return;
        };
        self.ty(t);
        self.under(name, |w| w.under_components(later, body));
    }

    /// A term a type holds: a refinement's predicate, which binds its element when
    /// `binds_elem`, or a projected sum, which binds none.
    fn held(&mut self, term: &Rc<HeldTerm>, binds_elem: bool) {
        let id = Rc::as_ptr(term);
        let entered = u32::from(binds_elem);
        match &mut self.ask {
            Ask::One {
                target,
                shift,
                counted,
                ..
            } => {
                // Only an element reference reads differently at another depth.
                let inside = if target.elem_index().is_some() {
                    *shift + entered
                } else {
                    0
                };
                if !counted.insert((id, inside)) {
                    return;
                }
                *shift += entered;
                self.expr(term);
                let Ask::One { shift, .. } = &mut self.ask else {
                    unreachable!("the ask does not change during a walk")
                };
                *shift -= entered;
            }
            Ask::All { .. } | Ask::Among { .. } => {
                let relative = self.memo.read(term, self.reads);
                // Read where the term stands: an element reference written one index lower
                // there, past the refinement the predicate is in.
                for name in relative.iter() {
                    match name.elem_index() {
                        Some(up) if up < entered => {}
                        Some(up) => self.read(&Name::elem_at(up - entered)),
                        None => self.read(name),
                    }
                }
            }
        }
    }
}

/// Whether `name` is `target` as written `shift` refinements inside where it was asked about.
fn is_written(target: &Name, shift: u32, name: &Name) -> bool {
    match target.elem_index() {
        Some(up) => name.elem_index() == Some(up + shift),
        None => name == target,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::{BaseType, BinOpKind, CompareKind, Occurrence, TypedExpr};

    fn int() -> Type {
        Type::Base(BaseType::Int)
    }

    /// `{Int | __elem == 𝑟}`, each copy over one shared predicate term.
    fn equal_to(read: TypedExpr) -> impl Fn() -> Type {
        let predicate = HeldTerm::new(TypedExpr::binop(
            TypedExpr::var(Name::elem()),
            BinOpKind::Compare(CompareKind::Equals),
            read,
        ));
        move || Type::refined_one(int(), Refinement::sharing(&predicate))
    }

    #[test]
    fn quantified_requirements_bind_their_dependent_domains_and_operands() {
        use crate::ccl::infer::solver::{PolyScheme, traits::Trait};
        use crate::ccl::ty::{MembershipRequirement, TraitRequirement, TypeKind};

        let outer = Name::fresh("outer");
        let key = Name::fresh("key");
        let row = Name::fresh("row");
        let binders = vec![
            (key.clone(), equal_to(TypedExpr::var(outer.clone()))()),
            (row.clone(), equal_to(TypedExpr::var(key))()),
        ];
        let operand = equal_to(TypedExpr::var(row))();
        let mut poly = PolyScheme::poly(0, int()).polymorphic.as_ref().clone();
        poly.requires.push(Rc::new(TraitRequirement {
            trait_: Trait::method("member"),
            args: vec![operand.clone()],
            binders: binders.clone(),
            terms: Vec::new(),
            assoc: Vec::new(),
            effect_assoc: Vec::new(),
            output_refinement: None,
            at: None,
            obligation_source: None,
        }));
        poly.memberships.push(MembershipRequirement {
            ty: operand,
            kind: TypeKind::Type,
            binders,
        });
        assert_eq!(
            names_in_type(&Type::Poly(Rc::new(poly))),
            BTreeSet::from([outer])
        );
    }

    #[test]
    fn family_index_domains_bind_only_the_preceding_indices() {
        use crate::ccl::infer::solver::PolyScheme;
        use crate::ccl::ty::{PolyParam, TypeKind, TypeParam};

        let outer = Name::fresh("outer");
        let first = Name::fresh("first");
        let second = Name::fresh("second");
        let family = |domains: Vec<Type>| {
            let parameter = TypeParam::opened_family("F", 1, None, None, domains.clone())
                .with_index_names([first.clone(), second.clone()]);
            let mut poly = Rc::unwrap_or_clone(PolyScheme::poly(0, int()).polymorphic);
            poly.params.push(PolyParam {
                param: parameter,
                kind: TypeKind::family(domains, None),
                bound_at: None,
                lower: Vec::new(),
                upper: Vec::new(),
            });
            Type::Poly(Rc::new(poly))
        };
        let dependent = family(vec![
            equal_to(TypedExpr::var(&outer))(),
            equal_to(TypedExpr::var(&first))(),
        ]);
        assert_eq!(names_in_type(&dependent), BTreeSet::from([outer]));
        let forward = family(vec![equal_to(TypedExpr::var(&second))(), int()]);
        assert_eq!(names_in_type(&forward), BTreeSet::from([second]));
    }

    #[test]
    fn named_effects_read_the_places_in_scope_of_the_function_binder() {
        use crate::ccl::capabilities::{Capabilities, CapabilitySet, Effect, Raised};
        use crate::ccl::provenance::NodeId;
        use crate::ccl::ty::FunBinder;

        let local = Name::fresh("local");
        let captured = Name::fresh("captured");
        let payload = Name::fresh("payload");
        let raise = Effect::Raise(Raised::at(
            NodeId::fresh(),
            equal_to(TypedExpr::var(payload.clone()))(),
        ));
        let ty = Type::Fun {
            binder: FunBinder::Whole(local.clone()),
            fun_kind: crate::ccl::FunKind::Compute,
            domain: Box::new(int()),
            codomain: Box::new(int()),
            capabilities: Capabilities::known(CapabilitySet {
                causes: [
                    Effect::Write(local.into()),
                    Effect::WriteCell(captured.clone().into()),
                    raise,
                ]
                .into_iter()
                .collect(),
                ..CapabilitySet::default()
            }),
        };

        assert_eq!(
            names_in_type_with_capabilities(&ty),
            BTreeSet::from([captured, payload])
        );
        assert!(names_in_type(&ty).is_empty());
    }

    /// A predicate shared between a slot under a binder and a slot outside it reads the binder
    /// free outside, though the walk met it under the binder first.
    #[test]
    fn a_shared_predicate_reads_a_name_free_where_nothing_binds_it() {
        let x = Name::fresh("x");
        let refined = equal_to(TypedExpr::var(x.clone()));
        let under = TypedExpr::lambda(
            x.clone(),
            Occurrence::mint(),
            int(),
            TypedExpr::var("v").with_ty(refined()),
        );
        let outside = TypedExpr::var("w").with_ty(refined());
        let both = TypedExpr::tuple(vec![under, outside]);
        assert!(names(&both, EVERY_READ).contains(&x));
        assert_eq!(count(&x, &both, EVERY_READ), 1);
    }

    /// A binder shadowing one candidate narrows the set below it and leaves the others: under
    /// `λ 𝑥`, a read of `𝑥` is the binder's, and a read of `𝑦` is free. A binder's own type is
    /// read outside it, so a read of `𝑥` there is free.
    #[test]
    fn among_narrows_the_candidates_a_binder_shadows() {
        let (x, y, z) = (Name::fresh("x"), Name::fresh("y"), Name::fresh("z"));
        let shadowed = TypedExpr::lambda(
            x.clone(),
            Occurrence::mint(),
            int(),
            TypedExpr::tuple(vec![TypedExpr::var(x.clone()), TypedExpr::var(y.clone())]),
        );
        assert_eq!(
            among([&x, &y, &z], &shadowed, EVERY_READ),
            BTreeSet::from([y.clone()])
        );
        let in_its_type = TypedExpr::lambda(
            x.clone(),
            Occurrence::mint(),
            equal_to(TypedExpr::var(x.clone()))(),
            TypedExpr::var(x.clone()),
        );
        assert_eq!(
            among([&x, &y], &in_its_type, EVERY_READ),
            names(&in_its_type, EVERY_READ)
        );
    }

    /// In a predicate, `__elem` is the refinement's own element and `__elem^1` the element of
    /// the refinement around it.
    #[test]
    fn an_element_reference_reads_out_past_its_refinement() {
        let own = equal_to(TypedExpr::var(Name::elem()));
        let outer = equal_to(TypedExpr::var(Name::elem_at(1)));
        assert!(names_in_type(&own()).is_empty());
        assert_eq!(
            names_in_type(&outer()),
            BTreeSet::from([Name::elem()]),
            "a type standing in a predicate reads that predicate's element"
        );
        assert_eq!(count_in_type(&Name::elem(), &outer()), 1);
        assert_eq!(count_in_type(&Name::elem(), &own()), 0);
    }
}
