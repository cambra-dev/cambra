//! A diagnostic's rendering of an inferred polymorphic type as an [`InferredPoly`]
//! (`src/ccl/design/type-parameters.md`, "Printing an inferred polymorphic type").
//!
//! Materialization ([`super::coalesce`]) answers what type a position has, so it
//! drops a variable wherever a concrete contribution stands beside it. A rendering
//! of a polymorphic type keeps the variables instead: each one above the cutoff
//! becomes a parameter, its upper bound at a negative position becomes the
//! parameter's bound, and each trait obligation on one becomes a requirement.

use super::compact::for_each_child;
use crate::ccl::infer::solver::Solver;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use smol_str::SmolStr;

use crate::ccl::capabilities::{CapabilityVarId, ExceptionInstance};
use crate::ccl::provenance::NodeId;
use crate::ccl::ty::{PolyParam, PolyType, TraitRequirement, TypeParam, TypeParamId};
use crate::ccl::{InferVarId, Level, Type};

use super::coalesce::{coalesce_compact, coalesce_position};
use super::compact::{AtomKey, CompactType, TupleWidth, compact_type_for_display};
use super::simplify_type::simplify_type_pinning;
use super::traits::TraitObligation;

/// An inferred type written as the polymorphic type an annotation would state: a
/// [`PolyType`] over declared parameters, as lowering writes one, with the joins and
/// meets the notation cannot write recorded beside it.
#[derive(Debug, Clone, PartialEq)]
pub struct InferredPoly {
    /// The type. Without parameters it is its body alone.
    pub poly: PolyType,
    /// The parameters that stand for a join or meet rather than for a variable. Each
    /// occurs in [`poly`](Self::poly) where the join or meet stands, and is not one of
    /// its parameters.
    pub joins: Vec<Join>,
}

/// A join or meet the notation cannot write, which a diagnostic writes as its
/// operands: `A ∨ Int`, `A ∨ B`, `A ∧ B`.
#[derive(Debug, Clone, PartialEq)]
pub struct Join {
    /// The parameter standing where the join or meet does.
    pub at: Rc<TypeParam>,
    /// `true` for a join (at a positive position), `false` for a meet.
    pub join: bool,
    /// The parameters and the type that meet there.
    pub operands: Vec<Type>,
}

impl InferredPoly {
    /// Apply `f` to every type this holds.
    pub fn map_types(&mut self, f: &mut impl FnMut(&mut Type)) {
        for t in self.poly.types_mut() {
            f(t);
        }
        for join in &mut self.joins {
            join.operands.iter_mut().for_each(&mut *f);
        }
    }

    /// The text each join or meet is written as, given how a type is written.
    pub fn join_texts(&self, mut write: impl FnMut(&Type) -> String) -> Vec<(TypeParamId, String)> {
        self.joins
            .iter()
            .map(|j| {
                let operands: Vec<String> = j.operands.iter().map(&mut write).collect();
                (j.at.id, operands.join(if j.join { " ∨ " } else { " ∧ " }))
            })
            .collect()
    }
}

impl std::fmt::Display for InferredPoly {
    /// In the checker's notation, as [`Display for Type`](Type) writes the `Poly`, with
    /// each join or meet written as its operands.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let texts = self.join_texts(|t| t.to_string());
        let mut shown = self.poly.clone();
        // `Display for Type` writes a parameter by its spelling, so each join's stand-in
        // is written as one spelled as its text, for this rendering only.
        for t in shown.types_mut() {
            replace_params(t, &|p| {
                texts
                    .iter()
                    .find(|(id, _)| *id == p.id)
                    .map(|(_, text)| Type::Param(TypeParam::declared(text.as_str())))
            });
        }
        if shown.params.is_empty() {
            write!(f, "{}", shown.body)
        } else {
            write!(f, "{}", Type::Poly(Rc::new(shown)))
        }
    }
}

/// `ty` with each parameter `with` maps replaced.
fn replace_params(ty: &mut Type, with: &impl Fn(&TypeParam) -> Option<Type>) {
    if let Type::Param(p) = ty
        && let Some(replacement) = with(p)
    {
        *ty = replacement;
        return;
    }
    ty.walk_children_mut(|child| replace_params(child, with));
}

/// `ty` as a polymorphic type over its variables above `cutoff`, with a parameter
/// for each, its bounds, and a requirement for each trait obligation on one.
///
/// The variables are named `A`, `B`, … in order, skipping a spelling a type parameter
/// in `ty` already has. The order puts each parameter after the ones its bound names,
/// as a written `forall` must, and is otherwise the order of first appearance. A part
/// the notation cannot write is a [`Join`]:
///
/// - `A ∨ Int` at a positive position, where a variable and a concrete type meet
///   (`a if c else 1`), and `A ∨ B` where two variables do;
/// - `A ∧ B` at a negative position, where two variables meet, and `A ∧ C` where a
///   variable's second negative occurrence meets another upper bound than its first.
///
/// `None` when `ty` does not materialize, as [`coalesce_compact`] reports: the
/// caller renders it the way it renders any type.
pub fn poly_for_display(solver: &mut Solver, ty: &Type, cutoff: Level) -> Option<InferredPoly> {
    let reach = Reach::of(solver, ty, cutoff);
    let (requirements, obligations): (Vec<TraitRequirement>, Vec<&Rc<TraitObligation>>) = reach
        .obligations
        .iter()
        .filter_map(|o| Some((o.stated_requirement()?, o)))
        .unzip();

    // One term, so a variable is one identity across the body and every requirement.
    let mut parts = vec![ty.clone()];
    // A requirement's operands receive values from the body, so they stand at a positive
    // position. Its associated types are what the body demands of the instance's, `r::A <: T`,
    // so they stand at a negative one: the domain of a function.
    let unit = || Type::Base(crate::ccl::BaseType::Unit);
    parts.extend(requirements.iter().map(|r| {
        let mut tys = r.args.clone();
        if !r.assoc.is_empty() {
            tys.push(Type::fun(
                Type::Tuple(r.assoc.iter().map(|(_, t)| t.clone()).collect()),
                unit(),
            ));
        }
        Type::Tuple(tys)
    }));
    // An ordered loop's positions are a collection's domain, which is invariant: they stand
    // at both polarities.
    let positions: Vec<Type> = reach
        .ordering
        .iter()
        .map(|r| r.ordering().unwrap().position_type(solver))
        .collect();
    parts.extend(positions.iter().cloned());
    if !positions.is_empty() {
        parts.push(Type::fun(Type::Tuple(positions), unit()));
    }
    // The types the functions' capabilities hold ([`capability_operands`]). A requirement's
    // operands are invariant, so they stand at both polarities, as an ordered loop's positions
    // do. An exception's type is an output, so it stands at a positive position, the last part,
    // where its variables take the names the rest of the type gives them.
    let operands = capability_operands(solver, ty);
    let (invariant, positive): (Vec<_>, Vec<_>) = operands
        .iter()
        .cloned()
        .partition(|(slot, _)| matches!(slot, OperandSlot::Required(_)));
    let invariant_types: Vec<Type> = invariant.iter().map(|(_, t)| t.clone()).collect();
    if !invariant_types.is_empty() {
        parts.push(Type::Tuple(invariant_types.clone()));
        parts.push(Type::fun(Type::Tuple(invariant_types), unit()));
    }
    if !positive.is_empty() {
        parts.push(Type::Tuple(
            positive.iter().map(|(_, t)| t.clone()).collect(),
        ));
    }
    let mut pinned: BTreeSet<InferVarId> = BTreeSet::new();
    let mut compacted = compact_type_for_display(solver, &Type::Tuple(parts));
    // A variable at or below the cutoff is one type of the enclosing scope's, not a
    // parameter, so it is pinned at the position it holds: dropped as polar-only, it
    // would leave that position empty, which reads as a parameter of its own.
    let mut enclosing = HashMap::new();
    occurrences(&mut compacted.term, true, &mut enclosing);
    pinned.extend(
        enclosing
            .keys()
            .filter(|v| !reach.quantified(solver, v, cutoff))
            .copied(),
    );
    let mut graph = simplify_type_pinning(compacted, &pinned);
    if !graph.rec_vars.is_empty() {
        return None;
    }
    let members = associated_members(&mut graph.term, &requirements);

    let mut polarities = HashMap::new();
    occurrences(&mut graph.term, true, &mut polarities);
    let mut st = Parametrize {
        reach: &reach,
        cutoff,
        polarities,
        placeholders: HashMap::new(),
        var_placeholders: HashMap::new(),
        bounds: HashMap::new(),
    };
    st.go(solver, &mut graph.term, true)?;
    let Type::Tuple(mut parts) = coalesce_compact(solver, &graph).ok()? else {
        return None;
    };
    let body = parts.remove(0);

    let mut names = Naming::new(&st, &body, &parts, members);
    names.visit(&body);
    for part in &parts {
        names.visit(part);
    }
    names.visit_bounds();
    names.settle();
    let mut body = names.rename(&body);

    let mut params: Vec<PolyParam> = names
        .order
        .iter()
        .map(|v| {
            PolyParam::with_bound(
                names.param(*v),
                match v {
                    Named::Var(_) | Named::Fresh(_) => names.bound(*v).map(|b| names.rename(b)),
                    Named::Meet(_) => {
                        unreachable!("a join or meet is not a parameter of its own")
                    }
                },
                None,
            )
        })
        .collect();
    let mut requires: Vec<Rc<TraitRequirement>> = Vec::new();
    let ordered_positions: HashMap<u32, Type> = reach
        .ordering
        .iter()
        .zip(parts.iter().skip(requirements.len()))
        .map(|(r, ty)| (r.ordering().unwrap().id, names.rename(ty)))
        .collect();
    fn name_ordering(solver: &mut Solver, ty: &mut Type, positions: &HashMap<u32, Type>) {
        use crate::ccl::capabilities::{Capabilities, Repr};
        if let Type::Fun { capabilities, .. } = ty {
            let mut set = capabilities.set_in(solver);
            set.requires = set
                .requires
                .into_iter()
                .map(|r| {
                    let Some(order) = r.ordering() else { return r };
                    let mut causes = order.capabilities.set_in(solver);
                    causes.requires.clear();
                    causes.params.retain(|p| p.of_causes);
                    causes.tops.retain(|t| t.of_causes);
                    if let Repr::Var(v) = order.capabilities.repr() {
                        causes.vars = v.reaching(solver);
                    }
                    r.with_ordering(
                        positions
                            .get(&order.id)
                            .cloned()
                            .unwrap_or_else(|| order.positions.clone()),
                        Capabilities::known(causes),
                    )
                })
                .collect();
            *capabilities = Capabilities::known(set);
        }
        ty.walk_children_mut(|c| name_ordering(solver, c, positions));
    }
    name_ordering(solver, &mut body, &ordered_positions);
    // The invariant operands are the tuple after the positions, and the exceptions' types the
    // last part.
    let invariant_at =
        requirements.len() + reach.ordering.len() + usize::from(!reach.ordering.is_empty());
    let named_part = |at: usize, slots: &[(OperandSlot, Type)]| -> Vec<(OperandSlot, Type)> {
        if slots.is_empty() {
            return Vec::new();
        }
        let Some(Type::Tuple(named)) = parts.get(at) else {
            unreachable!("a group of capability operands is compacted as one tuple part");
        };
        slots
            .iter()
            .map(|(slot, _)| slot.clone())
            .zip(named.iter().map(|t| names.rename(t)))
            .collect()
    };
    let mut operands_named = named_part(invariant_at, &invariant);
    if let Some(last) = parts.len().checked_sub(1) {
        operands_named.extend(named_part(last, &positive));
    }
    // The variables standing for a carried requirement's associated effect types, as the
    // requirement's members: `r::Writes` ([`TraitObligation::effects`]).
    let mut members: HashMap<CapabilityVarId, crate::ccl::capabilities::ClauseParam> =
        HashMap::new();
    for ((stated, obligation), part) in requirements.iter().zip(&obligations).zip(parts) {
        let Type::Tuple(tys) = part else {
            unreachable!("a requirement is compacted as a tuple and materializes as one");
        };
        // An instance row matches a base whatever its refinements, so a requirement
        // states none.
        let tys: Vec<Type> = tys
            .iter()
            .map(|t| crate::ccl::ccl_utils::strip_refinements_in(solver, &names.rename(t)))
            .collect();
        let (args, rest) = tys.split_at(stated.args.len());
        let assoc_tys: Vec<Type> = match rest {
            [] => Vec::new(),
            [Type::Fun { domain, .. }] => match &**domain {
                Type::Tuple(tys) => tys.clone(),
                other => vec![other.clone()],
            },
            _ => unreachable!("a requirement's associated types are one function's domain"),
        };
        let mut effect_assoc = Vec::new();
        for (assoc, var) in obligation.effects() {
            let Some(declared) = stated
                .trait_
                .effect_assocs
                .iter()
                .find(|p| p.param.id == assoc)
            else {
                continue;
            };
            let member = members.entry(var.uid).or_insert_with(|| {
                let param = TypeParam::declared(format!("_::{}", declared.param.spelling).as_str());
                let bound = if declared.of_causes {
                    crate::ccl::nominal::effect()
                } else {
                    crate::ccl::nominal::context()
                };
                params.push(PolyParam::with_bound(
                    Rc::clone(&param),
                    Some(Type::Nominal(bound, Vec::new())),
                    None,
                ));
                crate::ccl::capabilities::ClauseParam::whole(param, declared.of_causes)
            });
            effect_assoc.push((assoc, member.clone()));
        }
        let requirement = TraitRequirement {
            trait_: stated.trait_.clone(),
            args: args.to_vec(),
            terms: Vec::new(),
            effect_assoc,
            assoc: stated
                .assoc
                .iter()
                .map(|(name, _)| name.clone())
                .zip(assoc_tys.iter().cloned())
                .collect(),
            binders: Vec::new(),
            at: None,
        };
        // A requirement about no parameter is one the definition already answered
        // at concrete types.
        if requirement.args.iter().any(|t| names.mentions_param(t))
            && !requires.iter().any(|r| **r == requirement)
        {
            requires.push(Rc::new(requirement));
        }
    }
    name_members(&mut body, &members);
    params.extend(name_capability_vars(solver, &mut body, cutoff, &params));
    name_capability_operands(solver, &mut body, &operands_named);
    Some(InferredPoly {
        poly: PolyType {
            params,
            requires,
            body,
        },
        joins: names.joins.into_inner(),
    })
}

/// The trait obligations a scheme of `ty` over its variables above `cutoff` carries: the
/// ones a variable it quantifies watches, which each use of the scheme copies.
pub fn scheme_obligations(
    solver: &mut Solver,
    ty: &Type,
    cutoff: Level,
) -> Vec<Rc<TraitObligation>> {
    Reach::of(solver, ty, cutoff).obligations
}

/// Name the capability variables `body` keeps open, and return a parameter for each name
/// (`src/ccl/design/type-inference.md`, "Polymorphism and materialization").
///
/// A variable above `cutoff` standing at both an input and an output relates them: what a
/// function given as an argument requires and causes, a call passes on. One standing at
/// inputs alone states nothing a caller needs, and is dropped, as a type variable at one
/// polarity is. A kept variable's requirements are written `R`, and its effects `E`, each
/// where no exact clause closes them, since the two clauses range over different kinds
/// (`docs/chl-spec.md`, "Kinds and bounds").
fn name_capability_vars(
    solver: &mut Solver,
    body: &mut Type,
    cutoff: Level,
    taken: &[PolyParam],
) -> Vec<PolyParam> {
    use crate::ccl::capabilities::{Capabilities, CapabilityVar, CapabilityVarId, Repr};
    fn occurrences(
        solver: &mut Solver,
        ty: &Type,
        pol: bool,
        order: &mut Vec<Rc<CapabilityVar>>,
        seen: &mut HashMap<CapabilityVarId, (bool, bool)>,
    ) {
        if let Type::Fun {
            domain,
            codomain,
            capabilities,
            ..
        } = ty
        {
            if let Repr::Known(set) = capabilities.repr() {
                for r in &set.requires {
                    if let Some(ordering) = r.ordering() {
                        for (id, v) in &ordering.capabilities.set_in(solver).vars {
                            let entry = seen.entry(*id).or_insert_with(|| {
                                order.push(Rc::clone(v));
                                (false, false)
                            });
                            entry.0 = true;
                        }
                    }
                }
                for (id, v) in &set.vars {
                    let entry = seen.entry(*id).or_insert_with(|| {
                        order.push(Rc::clone(v));
                        (false, false)
                    });
                    if pol {
                        entry.0 = true;
                    } else {
                        entry.1 = true;
                    }
                }
            }
            occurrences(solver, domain, !pol, order, seen);
            occurrences(solver, codomain, pol, order, seen);
            return;
        }
        ty.walk_children(|child| occurrences(solver, child, pol, order, seen));
    }
    let mut order = Vec::new();
    let mut seen = HashMap::new();
    occurrences(solver, body, true, &mut order, &mut seen);
    // The variables standing together at an input are the calls' expectations of the one
    // function value there, which compaction meets, so they are one variable under one name:
    // `def twice(f, x): f(f(x))` calls `f` twice, and causes what `f` does once.
    fn joined_at_inputs(
        ty: &Type,
        pol: bool,
        class: &mut HashMap<CapabilityVarId, CapabilityVarId>,
    ) {
        if let Type::Fun {
            domain,
            codomain,
            capabilities,
            ..
        } = ty
        {
            if !pol && let Repr::Known(set) = capabilities.repr() {
                let mut ids = set.vars.keys().map(|id| find(class, *id));
                if let Some(first) = ids.next() {
                    for id in ids.collect::<Vec<_>>() {
                        if id != first {
                            class.insert(id, first);
                        }
                    }
                }
            }
            joined_at_inputs(domain, !pol, class);
            joined_at_inputs(codomain, pol, class);
            return;
        }
        ty.walk_children(|child| joined_at_inputs(child, pol, class));
    }
    fn find(
        class: &HashMap<CapabilityVarId, CapabilityVarId>,
        mut id: CapabilityVarId,
    ) -> CapabilityVarId {
        while let Some(next) = class.get(&id) {
            id = *next;
        }
        id
    }
    let mut class = HashMap::new();
    joined_at_inputs(body, true, &mut class);
    let mut class_seen: HashMap<CapabilityVarId, (bool, bool)> = HashMap::new();
    for (id, (positive, negative)) in &seen {
        let entry = class_seen.entry(find(&class, *id)).or_default();
        entry.0 |= positive;
        entry.1 |= negative;
    }

    let mut spelled: HashSet<SmolStr> = taken.iter().map(|p| p.param.spelling.clone()).collect();
    let mut names: HashMap<CapabilityVarId, (Option<SmolStr>, Option<SmolStr>)> = HashMap::new();
    let mut params = Vec::new();
    for v in &order {
        // A variable a declared parameter opened to is written by the parameter's own name,
        // which its label carries, and the `Poly` declares it.
        let declared = v
            .own(solver)
            .iter()
            .any(|l| matches!(l.item, crate::ccl::capabilities::Capability::Param(_)));
        if declared
            || v.level(solver) <= cutoff
            || find(&class, v.uid) != v.uid
            || class_seen[&v.uid] != (true, true)
        {
            continue;
        }
        let (requires_closed, causes_closed) = v.closed(solver);
        // `R`, `R1`, …, skipping a spelling a parameter already has.
        let mut name = |stem: &str, bound: Rc<crate::ccl::nominal::NominalDecl>| {
            let spelling = (0..)
                .map(|i| match i {
                    0 => SmolStr::new(stem),
                    i => SmolStr::new(format!("{stem}{i}")),
                })
                .find(|s| !spelled.contains(s))
                .expect("an unbounded supply of spellings");
            spelled.insert(spelling.clone());
            params.push(PolyParam::with_bound(
                TypeParam::declared(spelling.as_str()),
                Some(Type::Nominal(bound, Vec::new())),
                None,
            ));
            spelling
        };
        let r = (!requires_closed).then(|| name("R", crate::ccl::nominal::context()));
        let e = (!causes_closed).then(|| name("E", crate::ccl::nominal::effect()));
        names.insert(v.uid, (r, e));
    }
    for v in &order {
        if let Some(named) = names.get(&find(&class, v.uid)).cloned() {
            names.insert(v.uid, named);
        }
    }

    fn rename(
        solver: &mut Solver,
        ty: &mut Type,
        names: &HashMap<CapabilityVarId, (Option<SmolStr>, Option<SmolStr>)>,
    ) {
        fn rename_set(
            solver: &mut Solver,
            mut set: crate::ccl::capabilities::CapabilitySet,
            names: &HashMap<CapabilityVarId, (Option<SmolStr>, Option<SmolStr>)>,
        ) -> crate::ccl::capabilities::CapabilitySet {
            for id in std::mem::take(&mut set.vars).into_keys() {
                if let Some((r, e)) = names.get(&id) {
                    set.named_requires.extend(r.clone());
                    set.named_causes.extend(e.clone());
                }
            }
            set.requires = set
                .requires
                .into_iter()
                .map(|r| {
                    let Some(order) = r.ordering() else { return r };
                    r.with_ordering(
                        order.positions.clone(),
                        Capabilities::known({
                            let set = order.capabilities.set_in(solver);
                            rename_set(solver, set, names)
                        }),
                    )
                })
                .collect();
            set
        }
        if let Type::Fun { capabilities, .. } = ty
            && let Repr::Known(set) = capabilities.repr()
        {
            *capabilities = Capabilities::known(rename_set(solver, set.clone(), names));
        }
        ty.walk_children_mut(|child| rename(solver, child, names));
    }
    rename(solver, body, &names);
    params
}

/// `ty` with each variable `members` maps written as the member it stands for, `r::Writes`.
fn name_members(
    ty: &mut Type,
    members: &HashMap<CapabilityVarId, crate::ccl::capabilities::ClauseParam>,
) {
    use crate::ccl::capabilities::{Capabilities, Repr};
    if members.is_empty() {
        return;
    }
    if let Type::Fun { capabilities, .. } = ty
        && let Repr::Known(set) = capabilities.repr()
        && set.vars.keys().any(|id| members.contains_key(id))
    {
        let mut set = set.clone();
        for (id, member) in members {
            if set.vars.remove(id).is_some() {
                set.params.insert(member.clone());
            }
        }
        *capabilities = Capabilities::known(set);
    }
    ty.walk_children_mut(|child| name_members(child, members));
}

/// What a type reaches through variable bounds and the operands its functions' capabilities
/// hold: each variable's level, and the obligations watching a variable above the cutoff. A
/// realm `Transaction(_)` infers stands only in a capability, and `Realm` is required of it.
struct Reach {
    levels: HashMap<InferVarId, Level>,
    obligations: Vec<Rc<TraitObligation>>,
    ordering: Vec<crate::ccl::capabilities::Requirement>,
}

impl Reach {
    fn of(solver: &mut Solver, ty: &Type, cutoff: Level) -> Reach {
        let mut reach = Reach {
            levels: HashMap::new(),
            obligations: Vec::new(),
            ordering: Vec::new(),
        };
        let mut seen_obligations = HashSet::new();
        let mut pending = vec![ty.clone()];
        while let Some(ty) = pending.pop() {
            fn collect(
                solver: &mut Solver,
                ty: &Type,
                requirements: &mut Vec<crate::ccl::capabilities::Requirement>,
            ) {
                if let Type::Fun { capabilities, .. } = ty {
                    for r in capabilities.set_in(solver).requires {
                        if r.ordering().is_some() && !requirements.contains(&r) {
                            requirements.push(r);
                        }
                    }
                }
                ty.walk_children(|c| collect(solver, c, requirements));
            }
            collect(solver, &ty, &mut reach.ordering);
            pending.extend(capability_operands(solver, &ty).into_iter().map(|(_, t)| t));
            ty.walk_infer_vars(&mut |v| {
                if reach.levels.insert(v.uid, v.level(solver)).is_some()
                    || v.level(solver) <= cutoff
                {
                    // A variable at or below the cutoff is the enclosing scope's: its
                    // bounds name nothing deeper, and its obligations are not this
                    // type's requirements.
                    return;
                }
                let bounds = v.bounds(solver);
                pending.extend(bounds.lower().iter().map(|b| b.ty.clone()));
                pending.extend(
                    bounds
                        .incoming_variables()
                        .iter()
                        .map(|v| Type::Infer(Rc::clone(v))),
                );
                pending.extend(bounds.upper().iter().map(|b| b.ty.clone()));
                for (obligation, _) in v.watches(solver).iter() {
                    if seen_obligations.insert(obligation.uid) {
                        reach.obligations.push(Rc::clone(obligation));
                        pending.extend(obligation.watched_operands());
                        pending.extend(obligation.assoc_types());
                    }
                }
            });
        }
        // Minting order, so the requirements read in the order the body states them.
        reach.obligations.sort_by_key(|o| o.uid);
        reach
    }

    fn quantified(&self, solver: &mut Solver, id: &InferVarId, cutoff: Level) -> bool {
        let level = match self.levels.get(id) {
            Some(level) => *level,
            None => solver.lookup(id).map_or(0, |v| v.level(solver)),
        };
        level > cutoff
    }
}

/// The polarities each variable occurs at in `ct`.
/// A type a function's capability holds, which a contract names with the rest of its type: an
/// exception's type, found by the `raise` and the instance raising it, since materializing the
/// type mints a fresh variable for one still open; or a requirement's operand, as the requirement
/// holds it.
#[derive(Clone, PartialEq)]
enum OperandSlot {
    Raised((NodeId, ExceptionInstance)),
    Required(Type),
}

/// Each type the capabilities of a function in `ty` hold that a contract names, once each, in the
/// order the walk meets them: an exception's type that holds an inference variable, and a
/// requirement's operand that still holds one once resolved. An operand resolved to a type
/// holding none is that type, which [`name_capability_operands`] writes in its place.
fn capability_operands(solver: &mut Solver, ty: &Type) -> Vec<(OperandSlot, Type)> {
    fn go(solver: &mut Solver, ty: &Type, out: &mut Vec<(OperandSlot, Type)>) {
        use crate::ccl::subst::type_contains_infer;
        if let Type::Fun { capabilities, .. } = ty {
            let set = capabilities.set_in(solver);
            for requirement in &set.requires {
                for operand in requirement.types() {
                    let slot = OperandSlot::Required(operand.clone());
                    let open = crate::ccl::infer::solve::resolve_var_type(solver, operand)
                        .map_or(true, |t| type_contains_infer(&t));
                    if type_contains_infer(operand) && open && !out.iter().any(|(s, _)| *s == slot)
                    {
                        out.push((slot, operand.clone()));
                    }
                }
            }
            for effect in &set.causes {
                if let crate::ccl::capabilities::Effect::Raise(raised) = effect
                    && type_contains_infer(&raised.ty)
                {
                    let slot = OperandSlot::Raised(raised.key());
                    if !out.iter().any(|(s, _)| *s == slot) {
                        out.push((slot, raised.ty.clone()));
                    }
                }
            }
        }
        ty.walk_children(|c| go(solver, c, out));
    }
    let mut out = Vec::new();
    go(solver, ty, &mut out);
    out
}

/// `ty` with each type its functions' capabilities hold that `named` holds replaced by the type
/// `named` gives it, and each requirement operand resolved to a type holding no variable replaced
/// by that type ([`capability_operands`]).
fn name_capability_operands(solver: &mut Solver, ty: &mut Type, named: &[(OperandSlot, Type)]) {
    use crate::ccl::capabilities::{Capabilities, Effect, Raised};
    let named_as = |slot: &OperandSlot| named.iter().find(|(s, _)| s == slot).map(|(_, t)| t);
    if let Type::Fun { capabilities, .. } = ty {
        let mut set = capabilities.set_in(solver);
        // An exception compares by where it is raised, not by its type, so a change is noted as
        // it is made rather than read off the sets.
        let mut changed = false;
        set.requires = std::mem::take(&mut set.requires)
            .into_iter()
            .map(|r| {
                r.map_types(|t| {
                    let to = match named_as(&OperandSlot::Required(t.clone())) {
                        Some(to) => Some(to.clone()),
                        None => crate::ccl::infer::solve::resolve_var_type(solver, t)
                            .ok()
                            .filter(|r| *r != *t && !crate::ccl::subst::type_contains_infer(r)),
                    };
                    changed |= to.is_some();
                    to.unwrap_or_else(|| t.clone())
                })
            })
            .collect();
        set.causes = std::mem::take(&mut set.causes)
            .into_iter()
            .map(|e| match e {
                Effect::Raise(r) => match named_as(&OperandSlot::Raised(r.key())) {
                    Some(to) => {
                        changed = true;
                        Effect::Raise(Raised {
                            ty: to.clone(),
                            ..r
                        })
                    }
                    None => Effect::Raise(r),
                },
                other => other,
            })
            .collect();
        if changed {
            *capabilities = Capabilities::known(set);
        }
    }
    ty.walk_children_mut(|c| name_capability_operands(solver, c, named));
}

/// The variables standing for a requirement's associated type and nothing else, each with the
/// member spelling it prints as, `_::Output`.
///
/// `requirements[i]` is the term's part `i + 1`: its operands, then a function whose domain
/// holds its associated types. A slot holding one variable `B` alone states `r::Output <: B`, and
/// where `B` stands nowhere else among the requirements, it is the associated type itself, which
/// the contract writes `r::Output` (`docs/chl-spec.md`, "Trait requirements": a named
/// requirement's associated types are types), wherever `B` stands alone. Where another type is joined with it, `B` stays a
/// parameter: `B ∨ Int` holds more than `Output`. That holds even of an `Int` every instance the
/// definition sees deposits on `Output`, which is a fact of those instances only
/// (`src/ccl/design/type-inference.md`, "What an obligation determines").
fn associated_members(
    term: &mut CompactType,
    requirements: &[TraitRequirement],
) -> HashMap<InferVarId, SmolStr> {
    let mut slots: Vec<(InferVarId, SmolStr)> = Vec::new();
    for (i, r) in requirements.iter().enumerate() {
        for (j, (name, _)) in r.assoc.iter().enumerate() {
            let Some(v) =
                associated_slot(term, i, r.args.len(), j, r.assoc.len()).and_then(bare_var)
            else {
                continue;
            };
            slots.push((v, SmolStr::from(format!("_::{name}"))));
        }
    }
    let mut members = HashMap::new();
    for (v, spelling) in slots {
        let in_requirements: usize = term.rec.as_mut().map_or(0, |parts| {
            parts
                .iter_mut()
                .filter(|(key, _)| match key {
                    crate::ccl::ty::FieldKey::Index(k) => (1..=requirements.len()).contains(k),
                    crate::ccl::ty::FieldKey::Name(_) => false,
                })
                .map(|(_, part)| mentions(part, v))
                .sum()
        });
        if in_requirements == 1 && stands_alone(term, v) {
            members.entry(v).or_insert(spelling);
        }
    }
    members
}

/// The position holding associated type `j` of requirement `i`, which has `args` operands and
/// `count` associated types ([`associated_members`]).
fn associated_slot(
    term: &mut CompactType,
    i: usize,
    args: usize,
    j: usize,
    count: usize,
) -> Option<&mut CompactType> {
    use crate::ccl::ty::FieldKey;
    let part = term.rec.as_mut()?.get_mut(&FieldKey::Index(i + 1))?;
    let slots = &mut part
        .rec
        .as_mut()?
        .get_mut(&FieldKey::Index(args))?
        .fun
        .as_mut()?
        .domain;
    if slots.rec.is_none() {
        return (count == 1).then_some(slots);
    }
    slots.rec.as_mut()?.get_mut(&FieldKey::Index(j))
}

/// The variable `ct` holds, where it holds one and nothing else.
fn bare_var(ct: &mut CompactType) -> Option<InferVarId> {
    let alone = ct.vars.len() == 1
        && ct.atoms.is_empty()
        && ct.rec.is_none()
        && ct.fun.is_none()
        && ct.var.is_none()
        && ct.nominal.is_empty()
        && ct.history_slot.is_none()
        && ct.dep_tuple.is_none()
        && ct.family.is_none();
    alone.then(|| *ct.vars.iter().next().expect("one variable"))
}

/// Whether every position of `ct` holding `v` holds nothing else.
fn stands_alone(ct: &mut CompactType, v: InferVarId) -> bool {
    if ct.vars.contains(&v) && bare_var(ct).is_none() {
        return false;
    }
    let mut alone = true;
    for_each_child(ct, true, &mut |child, _| {
        alone = alone && stands_alone(child, v);
        Some(())
    });
    alone
}

/// How many positions of `ct` hold `v`.
fn mentions(ct: &mut CompactType, v: InferVarId) -> usize {
    let mut count = usize::from(ct.vars.contains(&v));
    for_each_child(ct, true, &mut |child, _| {
        count += mentions(child, v);
        Some(())
    });
    count
}

fn occurrences(ct: &mut CompactType, pol: bool, out: &mut HashMap<InferVarId, (bool, bool)>) {
    for v in &ct.vars {
        let entry = out.entry(*v).or_default();
        if pol {
            entry.0 = true;
        } else {
            entry.1 = true;
        }
    }
    for_each_child(ct, pol, &mut |child, child_pol| {
        occurrences(child, child_pol, out);
        Some(())
    });
    // A data function's domain is invariant: it stands at both polarities.
    if let Some(cf) = &mut ct.fun
        && super::simplify_type::is_data(cf)
    {
        occurrences(&mut cf.domain, pol, out);
    }
}

/// What a placeholder parameter in the rewritten graph stands for.
enum Placeholder {
    /// A variable above the cutoff.
    Var(InferVarId),
    /// A parameter of its own: at a position no variable and no type reached, or at an
    /// open tuple, its bound. An open tuple is written only as a bound (`docs/chl-spec.md`,
    /// "Tuple width"), so the position it holds is a parameter below it.
    Fresh(Option<Type>),
    /// Variables, and possibly a type, meeting where the notation has no form for it:
    /// `true` for a join (a positive position), `false` for a meet.
    Meet(bool, Vec<InferVarId>, Option<Type>),
}

/// The rewrite of a simplified graph that puts a placeholder parameter where each
/// variable above the cutoff stands, so that materialization keeps it.
struct Parametrize<'a> {
    reach: &'a Reach,
    cutoff: Level,
    polarities: HashMap<InferVarId, (bool, bool)>,
    placeholders: HashMap<TypeParamId, (Rc<TypeParam>, Placeholder)>,
    var_placeholders: HashMap<InferVarId, Rc<TypeParam>>,
    /// Each variable's upper bound: what stands beside it at a negative position.
    bounds: HashMap<InferVarId, Type>,
}

impl Parametrize<'_> {
    /// Rewrite `ct` and every position under it, children first, so a bound read
    /// off a position already names its children's placeholders.
    fn go(&mut self, solver: &mut Solver, ct: &mut CompactType, pol: bool) -> Option<()> {
        for_each_child(ct, pol, &mut |child, child_pol| {
            self.go(solver, child, child_pol)
        })?;
        let quantified: Vec<InferVarId> = ct
            .vars
            .iter()
            .copied()
            .filter(|v| self.reach.quantified(solver, v, self.cutoff))
            .collect();
        let has_content = !ct.atoms.is_empty()
            || ct.rec.is_some()
            || ct.var.is_some()
            || ct.fun.is_some()
            || ct.history_slot.is_some()
            || ct.dep_tuple.is_some()
            || ct.family.is_some()
            || !ct.nominal.is_empty();
        if quantified.is_empty() {
            // Nothing reached this position: it is unconstrained, which a parameter
            // of its own states.
            if !has_content && ct.vars.is_empty() {
                let placeholder = self.mint(Placeholder::Fresh(None));
                *ct = Self::param_position(placeholder);
            }
            if matches!(ct.width, Some(TupleWidth::AtLeast { .. })) {
                let bound = coalesce_position(solver, ct, pol).ok()?;
                let placeholder = self.mint(Placeholder::Fresh(Some(bound)));
                *ct = Self::param_position(placeholder);
            }
            return Some(());
        }
        ct.vars.retain(|v| !quantified.contains(v));
        let content = if has_content {
            Some(coalesce_position(solver, ct, pol).ok()?)
        } else {
            None
        };
        let placeholder = if pol {
            // A variable occurring only here, kept for a requirement, adds nothing
            // beside a type: the type is what the position holds.
            let bipolar: Vec<InferVarId> = quantified
                .iter()
                .copied()
                .filter(|v| self.polarities.get(v).is_some_and(|(p, n)| *p && *n))
                .collect();
            match (content, quantified.as_slice()) {
                (Some(_), _) if bipolar.is_empty() => return Some(()),
                (Some(c), _) => self.mint(Placeholder::Meet(true, bipolar, Some(c))),
                (None, [v]) => self.var(*v),
                (None, _) => self.mint(Placeholder::Meet(true, quantified, None)),
            }
        } else {
            match (content, quantified.as_slice()) {
                (Some(c), [v]) => match self.bounds.get(v) {
                    Some(bound) if *bound != c => {
                        self.mint(Placeholder::Meet(false, vec![*v], Some(c)))
                    }
                    _ => {
                        self.bounds.insert(*v, c);
                        self.var(*v)
                    }
                },
                (None, [v]) => self.var(*v),
                (c, _) => self.mint(Placeholder::Meet(false, quantified, c)),
            }
        };
        *ct = Self::param_position(placeholder);
        Some(())
    }

    fn param_position(placeholder: Rc<TypeParam>) -> CompactType {
        let mut ct = CompactType::value();
        ct.atoms.insert(AtomKey::Param(placeholder));
        ct
    }

    fn var(&mut self, v: InferVarId) -> Rc<TypeParam> {
        if let Some(p) = self.var_placeholders.get(&v) {
            return Rc::clone(p);
        }
        let p = self.mint(Placeholder::Var(v));
        self.var_placeholders.insert(v, Rc::clone(&p));
        p
    }

    fn mint(&mut self, placeholder: Placeholder) -> Rc<TypeParam> {
        let p = TypeParam::declared("_");
        self.placeholders.insert(p.id, (Rc::clone(&p), placeholder));
        p
    }
}

/// The parameter names: each parameter after the ones its bound names, which is the
/// order a written `forall` requires (`docs/chl-spec.md`, "Kinds and bounds"), and
/// otherwise in order of first appearance.
struct Naming<'a> {
    st: &'a Parametrize<'a>,
    /// Spellings the type's own parameters have, which a name must not repeat.
    taken: HashSet<SmolStr>,
    /// Each named variable, or a fresh placeholder's id: in order of first appearance until
    /// [`settle`](Self::settle), and in parameter order after it.
    order: Vec<Named>,
    names: HashMap<Named, SmolStr>,
    /// The final parameter each named one becomes, minted once so every occurrence is
    /// the same parameter.
    params: std::cell::RefCell<HashMap<Named, Rc<TypeParam>>>,
    /// The joins and meets [`rename`](Self::rename) has met, each once.
    joins: std::cell::RefCell<Vec<Join>>,
    /// The variables standing for an associated type, each spelled as its member, `_::Output`,
    /// rather than with a letter ([`associated_members`]).
    members: HashMap<InferVarId, SmolStr>,
}

/// What a final parameter stands for: a variable, a position nothing reached, or a
/// join or meet (a [`Placeholder::Meet`], by its placeholder's id).
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Named {
    Var(InferVarId),
    Fresh(TypeParamId),
    Meet(TypeParamId),
}

impl<'a> Naming<'a> {
    fn new(
        st: &'a Parametrize<'a>,
        body: &Type,
        parts: &[Type],
        members: HashMap<InferVarId, SmolStr>,
    ) -> Self {
        let mut taken = HashSet::new();
        let mut collect = |t: &Type| {
            visit_params(t, &mut |p| {
                if !st.placeholders.contains_key(&p.id) {
                    taken.insert(p.spelling.clone());
                }
            })
        };
        collect(body);
        parts.iter().for_each(collect);
        Naming {
            st,
            taken,
            order: Vec::new(),
            names: HashMap::new(),
            params: std::cell::RefCell::new(HashMap::new()),
            joins: std::cell::RefCell::new(Vec::new()),
            members,
        }
    }

    fn visit(&mut self, ty: &Type) {
        for named in self.mentioned(ty) {
            self.name(named);
        }
    }

    /// The parameters `ty` names, in order of first appearance: a join or meet names its
    /// operands.
    fn mentioned(&self, ty: &Type) -> Vec<Named> {
        let mut found = Vec::new();
        visit_params(ty, &mut |p| found.push(p.id));
        let mut out = Vec::new();
        for id in found {
            match self.st.placeholders.get(&id) {
                Some((_, Placeholder::Var(v))) => out.push(Named::Var(*v)),
                Some((_, Placeholder::Fresh(_))) => out.push(Named::Fresh(id)),
                Some((_, Placeholder::Meet(_, vars, content))) => {
                    out.extend(vars.iter().map(|v| Named::Var(*v)));
                    if let Some(c) = content {
                        out.extend(self.mentioned(c));
                    }
                }
                None => {}
            }
        }
        out
    }

    /// Put each parameter after the parameters its bound names, keeping the order of first
    /// appearance otherwise, and spell them `A`, `B`, … in that order.
    fn settle(&mut self) {
        let mut placed: Vec<Named> = Vec::with_capacity(self.order.len());
        let mut waiting = std::mem::take(&mut self.order);
        while !waiting.is_empty() {
            let next = waiting
                .iter()
                .position(|n| {
                    self.bound(*n).is_none_or(|bound| {
                        self.mentioned(bound).iter().all(|m| placed.contains(m))
                    })
                })
                .expect(
                    "bounds naming each other in a cycle are a recursive type, which \
                     `poly_for_display` refuses before naming",
                );
            placed.push(waiting.remove(next));
        }
        for named in &placed {
            if let Named::Var(v) = named
                && let Some(member) = self.members.get(v)
            {
                self.names.insert(*named, member.clone());
                continue;
            }
            let spelling = (0..)
                .map(|n: usize| {
                    let letter = char::from(b'A' + u8::try_from(n % 26).expect("n % 26 < 26"));
                    match n / 26 {
                        0 => SmolStr::from(letter.to_string()),
                        round => SmolStr::from(format!("{letter}{round}")),
                    }
                })
                .find(|s| !self.taken.contains(s))
                .expect("the spellings are unbounded");
            self.taken.insert(spelling.clone());
            self.names.insert(*named, spelling);
        }
        self.order = placed;
    }

    /// Name what the named variables' bounds mention, until nothing new appears.
    fn visit_bounds(&mut self) {
        let mut i = 0;
        while i < self.order.len() {
            if let Some(bound) = self.bound(self.order[i]) {
                self.visit(bound);
            }
            i += 1;
        }
    }

    /// The bound `named` has, before renaming.
    fn bound(&self, named: Named) -> Option<&'a Type> {
        match named {
            Named::Var(v) => self.st.bounds.get(&v),
            Named::Fresh(id) => match &self.st.placeholders.get(&id)?.1 {
                Placeholder::Fresh(bound) => bound.as_ref(),
                _ => None,
            },
            Named::Meet(_) => None,
        }
    }

    fn name(&mut self, named: Named) {
        if !self.order.contains(&named) {
            self.order.push(named);
        }
    }

    fn spelling(&self, named: Named) -> SmolStr {
        self.names[&named].clone()
    }

    /// The final parameter `named` becomes, minted once: a variable's or a fresh
    /// position's spelled by its name, a join's or meet's spelled `_`, its text being
    /// its [`Join`]'s.
    fn param(&self, named: Named) -> Rc<TypeParam> {
        if let Some(p) = self.params.borrow().get(&named) {
            return Rc::clone(p);
        }
        let spelling = match named {
            Named::Var(_) | Named::Fresh(_) => self.spelling(named),
            Named::Meet(_) => SmolStr::new_static("_"),
        };
        let p = TypeParam::declared(spelling);
        self.params.borrow_mut().insert(named, Rc::clone(&p));
        p
    }

    /// `ty` with every placeholder replaced by the parameter it names, a join or
    /// meet's recorded as a [`Join`].
    fn rename(&self, ty: &Type) -> Type {
        let mut out = ty.clone();
        self.rename_in(&mut out);
        out
    }

    fn rename_in(&self, ty: &mut Type) {
        if let Type::Param(p) = ty
            && let Some((_, placeholder)) = self.st.placeholders.get(&p.id)
        {
            let named = match placeholder {
                Placeholder::Var(v) => Named::Var(*v),
                Placeholder::Fresh(_) => Named::Fresh(p.id),
                Placeholder::Meet(..) => Named::Meet(p.id),
            };
            let fresh = !self.params.borrow().contains_key(&named);
            let at = self.param(named);
            if fresh && let Placeholder::Meet(join, vars, content) = placeholder {
                let mut operands: Vec<Type> = vars
                    .iter()
                    .map(|v| Type::Param(self.param(Named::Var(*v))))
                    .collect();
                operands.extend(content.iter().map(|c| self.rename(c)));
                self.joins.borrow_mut().push(Join {
                    at: Rc::clone(&at),
                    join: *join,
                    operands,
                });
            }
            *ty = Type::Param(at);
            return;
        }
        ty.walk_children_mut(|child| self.rename_in(child));
    }

    /// Whether `ty` names a parameter this rendering introduced, a join or meet
    /// included.
    fn mentions_param(&self, ty: &Type) -> bool {
        let params = self.params.borrow();
        ty.holds_type(
            &|ty| matches!(ty, Type::Param(p) if params.values().any(|mine| mine.id == p.id)),
        )
    }
}

fn visit_params(ty: &Type, f: &mut impl FnMut(&Rc<TypeParam>)) {
    if let Type::Param(p) = ty {
        f(p);
    }
    ty.walk_children(|child| visit_params(child, f));
}
