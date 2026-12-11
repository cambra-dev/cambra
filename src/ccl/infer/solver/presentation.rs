//! Rendering a constrained type scheme in the source type notation.

use super::compact::for_each_child;
use crate::ccl::infer::solver::Solver;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use smol_str::SmolStr;

use crate::ccl::capabilities::{CapabilityVarId, ExceptionInstance};
use crate::ccl::provenance::NodeId;
use crate::ccl::ty::{PolyParam, PolyType, TraitRequirement, TypeParam, TypeParamId};
use crate::ccl::{InferVarId, Level, Type};

use super::coalesce::{coalesce_compact_term, coalesce_position};
use super::compact::{AtomKey, CompactType, TupleWidth, compact_type_for_display};
use super::simplify_type::simplify_type_pinning;
use super::traits::{TraitObligation, TraitObligationId};

/// `ty` as a polymorphic type over its variables above `cutoff`, with a parameter
/// for each, its bounds, and a requirement for each trait obligation on one.
///
/// The variables are named `A`, `B`, … in order, skipping a spelling a type parameter
/// in `ty` already has. The order puts each parameter after the ones its bound names,
/// as a written `forall` must, and is otherwise the order of first appearance. A join is a
/// parameter its operands are stated below, after them: where a variable and a concrete type meet
/// at a positive position (`a if c else 1`), `B` under `A <: B, Int <: B`. A meet is dually one
/// stated below its operands: where two variables meet at a negative position, `C` under
/// `C <: A, C <: B`.
///
/// `None` when `ty` does not materialize, as [`super::coalesce::coalesce_compact`] reports: the
/// caller renders it the way it renders any type.
pub(super) fn inferred_type(
    solver: &mut Solver,
    ty: &Type,
    cutoff: Level,
    selected: Option<&[(Rc<TraitObligation>, TraitRequirement)]>,
) -> Option<PolyType> {
    let (ty, written) = match ty {
        Type::Poly(poly) => (&poly.body, Some(poly.as_ref())),
        _ => (ty, None),
    };
    let declared = written.map_or(&[][..], |w| w.params.as_slice());
    let reach = Reach::of(solver, ty, cutoff);
    // An error can supply the native requirements it has already found. For an
    // ordinary rendering, select the requirements whose parameters the notation names.
    let stated: Vec<_> = if let Some(selected) = selected {
        selected.to_vec()
    } else {
        let settled = settled_obligations(solver, ty, cutoff, &reach);
        reach
            .obligations
            .iter()
            .filter(|o| !settled.contains(&o.uid))
            .filter_map(|o| Some((Rc::clone(o), o.stated_requirement()?)))
            .collect()
    };
    let mut requirements = Vec::new();
    let mut obligations = Vec::new();
    for (o, mut requirement) in stated {
        if o.trait_.is_std(super::traits::StdTrait::AddableRefined) {
            for (member, ty) in &mut requirement.assoc {
                if let Some((_, fixed)) = o.refinement_base(member) {
                    *ty = fixed;
                }
            }
        }
        requirements.push(requirement);
        obligations.push(o);
    }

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
    // Loop positions form one invariant data domain. Use that position in the product
    // so simplification sees the same equality it sees on the collection being walked.
    parts.extend(
        reach
            .ordering
            .iter()
            .map(|r| Type::data_fun(r.ordering().unwrap().position_type(solver), unit())),
    );
    // The types the functions' capabilities hold ([`capability_operands`]). A requirement's
    // operands are invariant, so they stand at both polarities. An exception's type is an output,
    // so it stands at a positive position, the last part, where its variables take the names the
    // rest of the type gives them.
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
    let open_collections = add_unboxed_element_bounds(
        solver,
        &mut compacted.term,
        &requirements,
        reach.ordering.len(),
        cutoff,
    );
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
    // This product joins the signature and its requirements for compaction. Its
    // components leave separately, each with the local definitions its type reads.
    let lets = graph.lets.free();
    let Type::Tuple(mut parts) = coalesce_compact_term(solver, &graph).ok()? else {
        return None;
    };
    let body = parts.remove(0);
    for collection in open_collections {
        let requirement = collection.requirement;
        let argument_count = requirements[requirement].args.len();
        let Type::Tuple(types) = &mut parts[requirement] else {
            unreachable!()
        };
        let Type::Fun { domain, .. } = &mut types[argument_count] else {
            unreachable!()
        };
        let slot = match &mut **domain {
            Type::Tuple(types) => &mut types[collection.member],
            slot => slot,
        };
        if let Type::Fun {
            domain, fun_kind, ..
        } = slot
            && st.unconstrained(domain)
        {
            *fun_kind = crate::ccl::FunKind::data_hole();
            if collection.ordering.is_empty() {
                **domain = Type::Hole;
            } else {
                let key = (**domain).clone();
                for order in collection.ordering {
                    let Type::Fun { domain, .. } = &mut parts[requirements.len() + order] else {
                        unreachable!()
                    };
                    **domain = key.clone();
                }
            }
        }
    }

    let mut names = Naming::new(&st, &body, &parts, members, declared);
    names.visit(&body);
    for part in &parts {
        names.visit(part);
    }
    names.visit_bounds();
    names.settle()?;
    let named = |ty: &Type| lets.wrap(names.rename(ty));
    let mut body = named(&body);

    let mut params: Vec<PolyParam> = names
        .order
        .iter()
        .map(|v| {
            let mut param = PolyParam::with_bound(
                names.param(*v),
                match v {
                    Named::Var(_) | Named::Fresh(_) => names.bound(*v).map(&named),
                    Named::Meet(_) => None,
                },
                None,
            );
            // A join is the parameter its operands are stated below, `A <: B, Int <: B`, and a
            // meet the one they are stated above.
            if let Some((join, operands)) = names.meet_operands(*v) {
                let stated = operands.into_iter().map(|t| (lets.wrap(t), None)).collect();
                if join {
                    param.lower = stated;
                } else {
                    param.upper = stated;
                }
            }
            param
        })
        .collect();
    // Proofs refer to requirements by position, including those supplied by the annotation.
    let mut requires = written.map(|w| w.requires.clone()).unwrap_or_default();
    let ordered_positions: HashMap<u32, Type> = reach
        .ordering
        .iter()
        .zip(parts.iter().skip(requirements.len()))
        .map(|(r, ty)| {
            let Type::Fun { domain, .. } = ty else {
                unreachable!("a loop's positions form a data domain")
            };
            (r.ordering().unwrap().id, named(domain))
        })
        .collect();
    fn name_ordering(solver: &mut Solver, ty: &mut Type, positions: &HashMap<u32, Type>) {
        use crate::ccl::capabilities::Capabilities;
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
                    if let Some(v) = order.capabilities.provided_var() {
                        causes.vars = v.sources(solver, true);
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
    let invariant_at = requirements.len() + reach.ordering.len();
    let named_part = |at: usize, slots: &[(OperandSlot, Type)]| -> Vec<(OperandSlot, Type)> {
        if slots.is_empty() {
            return Vec::new();
        }
        let Some(Type::Tuple(operand_parts)) = parts.get(at) else {
            unreachable!("a group of capability operands is compacted as one tuple part");
        };
        slots
            .iter()
            .map(|(slot, _)| slot.clone())
            .zip(operand_parts.iter().map(&named))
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
    for ((stated, obligation), part) in requirements.iter().zip(obligations).zip(parts) {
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
        let mut requirement = TraitRequirement {
            trait_: stated.trait_.clone(),
            args: args.iter().cloned().map(|t| lets.wrap(t)).collect(),
            terms: Vec::new(),
            effect_assoc: Vec::new(),
            assoc: stated
                .assoc
                .iter()
                .map(|(name, _)| name.clone())
                .zip(assoc_tys.into_iter().map(|t| lets.wrap(t)))
                .collect(),
            binders: Vec::new(),
            output_refinement: None,
            at: stated.at,
            obligation_source: stated.obligation_source,
        };
        let duplicate = requires.iter().position(|r| **r == requirement);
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
            let existing = duplicate
                .and_then(|i| requires[i].effect_assoc.iter().find(|(id, _)| *id == assoc));
            let member = members.entry(var.uid).or_insert_with(|| {
                if let Some((_, member)) = existing {
                    return member.clone();
                }
                let param = TypeParam::declared_except(
                    format!("_::{}", declared.param.spelling),
                    declared.param.clause_except.clone(),
                    declared.param.bound_at,
                );
                let bound = if declared.of_causes {
                    crate::ccl::nominal::effect()
                } else {
                    crate::ccl::nominal::context()
                };
                params.push(PolyParam::with_bound(
                    Rc::clone(&param),
                    Some(Type::Nominal(bound, Vec::new())),
                    declared.param.bound_at,
                ));
                crate::ccl::capabilities::ClauseParam::whole(param, declared.of_causes)
            });
            effect_assoc.push((assoc, member.clone()));
        }

        requirement.effect_assoc = effect_assoc;
        if (selected.is_some() || requirement.args.iter().any(|t| names.mentions_param(t)))
            && duplicate.is_none_or(|i| requires[i].effect_assoc != requirement.effect_assoc)
        {
            requires.push(Rc::new(requirement));
        }
    }
    params.splice(..0, declared.iter().cloned());
    params.extend(clauses::generalize(
        solver, &mut body, cutoff, &params, members,
    )?);
    name_capability_operands(solver, &mut body, &operands_named);
    Some(PolyType {
        subtypes: written.map_or_else(Vec::new, |w| w.subtypes.clone()),
        result_barriers: written.map_or_else(Vec::new, |w| w.result_barriers.clone()),
        memberships: written.map_or_else(Vec::new, |w| w.memberships.clone()),
        function_kinds: written.map_or_else(Default::default, |w| w.function_kinds.clone()),
        capability_scheme: written.map_or_else(Default::default, |w| w.capability_scheme.clone()),
        params,
        requires,
        body,
    })
}

mod clauses;

struct OpenCollection {
    requirement: usize,
    member: usize,
    ordering: Vec<usize>,
}

/// Include the demands on an associated collection's elements before naming its
/// variables. An operator on those elements and the collection then name one type. Record
/// which members have an open data kind so an unconstrained key can be left as a domain hole.
fn add_unboxed_element_bounds(
    solver: &mut Solver,
    term: &mut CompactType,
    requirements: &[TraitRequirement],
    order_count: usize,
    cutoff: Level,
) -> Vec<OpenCollection> {
    use crate::ccl::ty::FieldKey;
    // An ordering requirement can share the unboxed collection's unconstrained key type.
    let ordering: Vec<_> = (0..order_count)
        .map(|n| {
            term.rec
                .as_ref()?
                .get(&FieldKey::Index(1 + requirements.len() + n))?
                .fun
                .as_ref()
                .filter(|f| f.domain.imposes_nothing())
                .map(|f| f.domain.vars.clone())
        })
        .collect();
    let mut bounds = Vec::new();
    for (i, requirement) in requirements.iter().enumerate() {
        for (j, (_, associated)) in requirement.assoc.iter().enumerate() {
            let slot = associated_slot(term, i, requirement.args.len(), j, requirement.assoc.len());
            if let Some(fun) = slot.and_then(|s| s.fun.as_mut())
                && fun.kind == crate::ccl::ty::KindPin::Data
                && fun.binders.is_empty()
                && let Some(view) =
                    super::compact::unboxed_element_bound(solver, associated, cutoff)
            {
                let orders: Vec<_> = ordering
                    .iter()
                    .enumerate()
                    .filter_map(|(n, variables)| {
                        variables
                            .as_ref()
                            .is_some_and(|vs| !view.position_variables.is_disjoint(vs))
                            .then_some(n)
                    })
                    .collect();
                bounds.push(OpenCollection {
                    requirement: i,
                    member: j,
                    ordering: orders,
                });
                *fun.codomain = CompactType::merge(
                    solver,
                    false,
                    std::mem::take(&mut fun.codomain),
                    view.elements,
                );
            }
        }
    }
    let mut counts = vec![0; order_count];
    for collection in &bounds {
        for &n in &collection.ordering {
            counts[n] += 1;
        }
    }
    for collection in &mut bounds {
        collection.ordering.retain(|n| counts[*n] == 1);
    }
    bounds
}

/// The obligations among `reach`'s that the definition settles: each the body has answered at
/// operands no use gives a value.
///
/// A use gives values to the variables at the type's argument positions and to the enclosing
/// scope's. A value given to a variable reaches each variable above it, each variable a
/// structural bound of it receives into, and, once it reaches an operand, the obligation's
/// associated types. An operand nothing reaches holds only what the body gives it, so each use
/// answers the obligation as the body has, and the type states no requirement for it.
fn settled_obligations(
    solver: &mut Solver,
    ty: &Type,
    cutoff: Level,
    reach: &Reach,
) -> HashSet<TraitObligationId> {
    use super::traits::Answer;
    if reach
        .obligations
        .iter()
        .all(|o| matches!(o.answer(), Answer::Open | Answer::Assumption))
    {
        return HashSet::new();
    }
    // `𝑢 <: 𝑣` between variables, and each variable's structural bounds on either side.
    let mut edges = Vec::new();
    let mut below = Vec::new();
    let mut above = Vec::new();
    let mut given: HashSet<InferVarId> = HashSet::new();
    let mut demanded: HashSet<InferVarId> = HashSet::new();
    for (id, v) in &reach.variables {
        if v.level(solver) <= cutoff {
            given.insert(*id);
            demanded.insert(*id);
            continue;
        }
        let bounds = v.bounds(solver);
        for b in bounds.lower().iter() {
            match b.ty.peel_refinements() {
                Type::Infer(u) => edges.push((u.uid, *id)),
                _ => above.push((*id, b.ty.clone())),
            }
        }
        for b in bounds.upper().iter() {
            match b.ty.peel_refinements() {
                Type::Infer(u) => edges.push((*id, u.uid)),
                _ => below.push((*id, b.ty.clone())),
            }
        }
    }
    // Each variable of `t` read at `pol`: `Some(true)` positive, `Some(false)` negative, `None`
    // both. A function's domain counts at both, which a data function's invariant domain needs,
    // and so does each position whose variance the walk does not follow.
    fn polar(t: &Type, pol: Option<bool>, f: &mut dyn FnMut(InferVarId, Option<bool>)) {
        match t {
            Type::Infer(v) => f(v.uid, pol),
            Type::Fun {
                domain, codomain, ..
            } => {
                polar(domain, None, f);
                polar(codomain, pol, f);
            }
            Type::Tuple(_)
            | Type::Record(_)
            | Type::Variant(..)
            | Type::Refinement(..)
            | Type::Let(_) => t.walk_children(|c| polar(c, pol, f)),
            _ => t.walk_children(|c| polar(c, None, f)),
        }
    }
    // A variable read where a value arrives (`Some(true)`) is given one; one read where a value
    // is checked (`Some(false)`) is demanded one; `None` is both.
    fn mark(
        given: &mut HashSet<InferVarId>,
        demanded: &mut HashSet<InferVarId>,
        id: InferVarId,
        receives: Option<bool>,
    ) {
        if receives != Some(false) {
            given.insert(id);
        }
        if receives != Some(true) {
            demanded.insert(id);
        }
    }
    // An argument position receives what a use passes; a result position is checked against
    // what the use demands.
    polar(ty, Some(false), &mut |id, receives| {
        mark(&mut given, &mut demanded, id, receives);
    });
    loop {
        let before = given.len() + demanded.len();
        for (u, v) in &edges {
            if given.contains(u) {
                given.insert(*v);
            }
            if demanded.contains(v) {
                demanded.insert(*u);
            }
        }
        // `𝑥 <: 𝑆`: a value given to `𝑥` is checked against `𝑆`, so `𝑆`'s covariant positions
        // receive and its contravariant ones are demanded.
        for (x, s) in &below {
            if given.contains(x) {
                polar(s, Some(true), &mut |id, receives| {
                    mark(&mut given, &mut demanded, id, receives);
                });
            }
        }
        // `𝑆 <: 𝑥`: a demand on `𝑥` is a demand on `𝑆`, whose contravariant positions receive.
        for (x, s) in &above {
            if demanded.contains(x) {
                polar(s, Some(false), &mut |id, receives| {
                    mark(&mut given, &mut demanded, id, receives);
                });
            }
        }
        for o in &reach.obligations {
            let mut reached = false;
            for t in o.watched_operands() {
                t.walk_infer_vars(&mut |v| reached |= given.contains(&v.uid));
            }
            if reached {
                for t in o.assoc_types() {
                    t.walk_infer_vars(&mut |v| {
                        given.insert(v.uid);
                    });
                }
            }
        }
        if given.len() + demanded.len() == before {
            break;
        }
    }
    reach
        .obligations
        .iter()
        .filter(|o| !matches!(o.answer(), Answer::Open | Answer::Assumption))
        .filter(|o| {
            let mut reached = false;
            for t in o.watched_operands() {
                t.walk_infer_vars(&mut |v| reached |= given.contains(&v.uid));
            }
            !reached
        })
        .map(|o| o.uid)
        .collect()
}

/// The variables and trait obligations reachable from one binding's type at its cutoff, through
/// variable bounds and the operands its functions' capabilities hold. A realm `Transaction(_)`
/// infers stands only in a capability, and `Realm` is required of it.
struct Reach {
    variables: HashMap<InferVarId, Rc<crate::ccl::InferVar>>,
    obligations: Vec<Rc<TraitObligation>>,
    ordering: Vec<crate::ccl::capabilities::Requirement>,
}

impl Reach {
    fn of(solver: &mut Solver, ty: &Type, cutoff: Level) -> Reach {
        let mut reach = Reach {
            variables: HashMap::new(),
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
                if reach.variables.insert(v.uid, Rc::clone(v)).is_some()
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
        let level = match self.variables.get(id) {
            Some(v) => v.level(solver),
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
    use crate::ccl::capabilities::{Effect, Raised};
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
            *capabilities = capabilities.with_stated_set(set);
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
/// the renderer writes `r::Output` (`docs/chl-spec.md`, "Trait requirements": a named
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
    /// A parameter of its own at an unconstrained position or below a demand
    /// that can only stand as a bound.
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
    fn unconstrained(&self, ty: &Type) -> bool {
        matches!(ty, Type::Param(p)
            if matches!(self.placeholders.get(&p.id), Some((_, Placeholder::Fresh(None)))))
    }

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
                Self::replace_base(ct, placeholder);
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
                (Some(c), _) => self.meet(true, bipolar, Some(c)),
                (None, [v]) => self.var(*v),
                (None, _) => self.meet(true, quantified, None),
            }
        } else {
            match (content, quantified.as_slice()) {
                (Some(c), [v]) => match self.bounds.get(v) {
                    Some(bound) if *bound != c => self.meet(false, vec![*v], Some(c)),
                    _ => {
                        self.bounds.insert(*v, c);
                        self.var(*v)
                    }
                },
                (None, [v]) => self.var(*v),
                (c, _) => self.meet(false, quantified, c),
            }
        };
        if has_content {
            *ct = Self::param_position(placeholder);
        } else {
            Self::replace_base(ct, placeholder);
        }
        Some(())
    }

    fn replace_base(ct: &mut CompactType, placeholder: Rc<TypeParam>) {
        let mut base = Self::param_position(placeholder);
        base.refinements = ct.refinements.take();
        base.lets = std::mem::take(&mut ct.lets);
        *ct = base;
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

    /// The placeholder of the join or meet of `vars` and `content`, one for each such join or
    /// meet however many positions hold it, so it is one parameter.
    fn meet(
        &mut self,
        join: bool,
        mut vars: Vec<InferVarId>,
        content: Option<Type>,
    ) -> Rc<TypeParam> {
        vars.sort();
        vars.dedup();
        let same = self.placeholders.values().find(|(_, p)| {
            matches!(p, Placeholder::Meet(j, v, c) if *j == join && *v == vars && *c == content)
        });
        if let Some((p, _)) = same {
            return Rc::clone(p);
        }
        self.mint(Placeholder::Meet(join, vars, content))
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
        declared: &[PolyParam],
    ) -> Self {
        let mut taken: HashSet<_> = declared.iter().map(|p| p.param.spelling.clone()).collect();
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
            members,
        }
    }

    fn visit(&mut self, ty: &Type) {
        for named in self.mentioned(ty) {
            self.name(named);
        }
    }

    /// The parameters `ty` names, in order of first appearance: a join or meet names its
    /// operands, then itself.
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
                    // A join or meet is a parameter its operands are stated beside, after them.
                    out.push(Named::Meet(id));
                }
                None => {}
            }
        }
        out
    }

    /// Put each parameter after the parameters its bound names, keeping the order of first
    /// appearance otherwise, and spell them `A`, `B`, … in that order. Cyclic
    /// bounds have no such ordering.
    fn settle(&mut self) -> Option<()> {
        let mut placed: Vec<Named> = Vec::with_capacity(self.order.len());
        let mut waiting = std::mem::take(&mut self.order);
        while !waiting.is_empty() {
            let next = waiting.iter().position(|n| {
                self.bound(*n)
                    .is_none_or(|bound| self.mentioned(bound).iter().all(|m| placed.contains(m)))
                    && self.operands(*n).iter().all(|m| placed.contains(m))
            })?;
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
        Some(())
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

    /// What a join or meet is stated beside, its operands, before renaming: the variables and
    /// what the content names. Nothing for any other parameter.
    fn operands(&self, named: Named) -> Vec<Named> {
        let Named::Meet(id) = named else {
            return Vec::new();
        };
        match self.st.placeholders.get(&id) {
            Some((_, Placeholder::Meet(_, vars, content))) => {
                let mut out: Vec<Named> = vars.iter().map(|v| Named::Var(*v)).collect();
                if let Some(c) = content {
                    out.extend(self.mentioned(c));
                }
                out
            }
            _ => Vec::new(),
        }
    }

    /// Whether `named` is a join, `true`, or a meet, and its operands renamed, the types its
    /// parameter is stated above or below. `None` for any other parameter.
    fn meet_operands(&self, named: Named) -> Option<(bool, Vec<Type>)> {
        let Named::Meet(id) = named else {
            return None;
        };
        let Some((_, Placeholder::Meet(join, vars, content))) = self.st.placeholders.get(&id)
        else {
            return None;
        };
        let mut out: Vec<Type> = vars
            .iter()
            .map(|v| Type::Param(self.param(Named::Var(*v))))
            .collect();
        out.extend(content.iter().map(|c| self.rename(c)));
        Some((*join, out))
    }

    fn name(&mut self, named: Named) {
        if !self.order.contains(&named) {
            self.order.push(named);
        }
    }

    fn spelling(&self, named: Named) -> SmolStr {
        self.names[&named].clone()
    }

    /// The final parameter `named` becomes, minted once and spelled by its name.
    fn param(&self, named: Named) -> Rc<TypeParam> {
        if let Some(p) = self.params.borrow().get(&named) {
            return Rc::clone(p);
        }
        let p = TypeParam::declared(self.spelling(named));
        self.params.borrow_mut().insert(named, Rc::clone(&p));
        p
    }

    /// `ty` with every placeholder replaced by the parameter it names.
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
            *ty = Type::Param(self.param(named));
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
