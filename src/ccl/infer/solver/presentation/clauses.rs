//! Capability parameters and bounds of the generalized function type.
use super::super::generalize::fresh_clause_spelling;
use crate::ccl::capabilities::{
    Capabilities, CapabilityClause, CapabilitySet, CapabilityVar, CapabilityVarId,
};
use crate::ccl::infer::solver::Solver;
use crate::ccl::ty::{PolyParam, TypeParam};
use crate::ccl::{Level, Type};
use smol_str::SmolStr;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

type Names = HashMap<CapabilityVarId, (Option<Rc<TypeParam>>, Option<Rc<TypeParam>>)>;

/// Meet the written limits at an input. The effects observed so far can be empty
/// for both an unused pure callback and an unused callback with an open clause.
fn written_limits(
    solver: &mut Solver,
    sources: &[&CapabilityVar],
    at: chl_parser::ast::Span,
    linked: (bool, bool),
    named: &CapabilitySet,
) -> Option<CapabilityClause> {
    use crate::ccl::capabilities::Blame;
    let limits: Vec<_> = sources
        .iter()
        .flat_map(|v| v.uppers(solver))
        .filter(|u| matches!(u.blame, Blame::Written(_)))
        .collect();
    let limits: Vec<_> = limits
        .into_iter()
        .map(|u| {
            let set = u.allowed.set_in(solver);
            (u, set)
        })
        .collect();
    let mut clause = |causes: bool| {
        let bounds: Vec<_> = limits
            .iter()
            .filter(|(u, _)| if causes { u.of_causes } else { u.of_requires })
            .collect();
        if bounds.is_empty() {
            let open = !(if causes { linked.1 } else { linked.0 });
            return Some((named, open));
        }
        // A bound admitted by all the others states their meet. Check exclusions
        // even when only one bound applies.
        bounds
            .iter()
            .find(|(u, set)| {
                set.items().filter(|i| i.of_causes() == causes).all(|i| {
                    bounds.iter().all(|(other, _)| {
                        (std::ptr::eq(u, other) && other.forbidden.is_empty())
                            || other.admits(solver, &i)
                    })
                })
            })
            .map(|(_, set)| (set, false))
    };
    let (requires, open_requires) = clause(false)?;
    let (causes, open_causes) = clause(true)?;
    let items = requires
        .items()
        .filter(|i| !i.of_causes())
        .chain(causes.items().filter(|i| i.of_causes()));
    Some(CapabilityClause {
        set: CapabilitySet::from_items(solver, items).with_raises_resolved(solver),
        open_requires,
        open_causes,
        at: Some(at),
        check_input: false,
        of_def: false,
        of_instance: None,
    })
}

/// Recover the clauses at this position. Returning either of two functions allows
/// the effects of either. Accepting a function at two calls applies both limits.
fn position_clauses(
    solver: &mut Solver,
    original: &CapabilitySet,
    named: CapabilitySet,
    positive: bool,
    names: &Names,
) -> Option<Capabilities> {
    let mut written_sources = original
        .vars
        .values()
        .filter(|source| source.at_position)
        .filter_map(|source| Some((source.var.as_ref(), source.var.clause_site(solver)?)));
    let Some((first, at)) = written_sources.next() else {
        return Some(Capabilities::known(named));
    };
    let linked = |causes| {
        original
            .vars
            .keys()
            .filter_map(|id| names.get(id))
            .any(|(r, e)| if causes { e.is_some() } else { r.is_some() })
    };
    let linked = (linked(false), linked(true));
    let rest: Vec<_> = written_sources.collect();
    let mut clauses = if positive {
        let mut result = written_limits(solver, &[first], at, linked, &named)?;
        for (source, site) in rest {
            let other = written_limits(solver, &[source], site, linked, &named)?;
            result.set = result.set.union(solver, &other.set);
            result.open_requires |= other.open_requires;
            result.open_causes |= other.open_causes;
        }
        result
    } else {
        let sources: Vec<_> = std::iter::once(first)
            .chain(rest.iter().map(|(v, _)| *v))
            .collect();
        written_limits(solver, &sources, at, linked, &named)?
    };
    if positive {
        clauses.set = clauses.set.union(solver, &named);
    }
    Some(Capabilities::from_clause(clauses))
}

pub(super) fn generalize(
    solver: &mut Solver,
    body: &mut Type,
    cutoff: Level,
    taken: &[PolyParam],
    members: HashMap<CapabilityVarId, crate::ccl::capabilities::ClauseParam>,
) -> Option<Vec<PolyParam>> {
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
            if let Some(set) = capabilities.known_set() {
                for r in &set.requires {
                    if let Some(ordering) = r.ordering() {
                        for (id, v) in &ordering.capabilities.set_in(solver).vars {
                            let entry = seen.entry(*id).or_insert_with(|| {
                                order.push(Rc::clone(&v.var));
                                (false, false)
                            });
                            entry.0 = true;
                        }
                    }
                }
                for (id, v) in &set.vars {
                    let entry = seen.entry(*id).or_insert_with(|| {
                        order.push(Rc::clone(&v.var));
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
        members: &Names,
    ) {
        if let Type::Fun {
            domain,
            codomain,
            capabilities,
            ..
        } = ty
        {
            if !pol && let Some(set) = capabilities.known_set() {
                let mut ids = set
                    .vars
                    .keys()
                    .filter(|id| !members.contains_key(id))
                    .map(|id| find(class, *id));
                if let Some(first) = ids.next() {
                    for id in ids.collect::<Vec<_>>() {
                        if id != first {
                            class.insert(id, first);
                        }
                    }
                }
            }
            joined_at_inputs(domain, !pol, class, members);
            joined_at_inputs(codomain, pol, class, members);
            return;
        }
        ty.walk_children(|child| joined_at_inputs(child, pol, class, members));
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
    // A requirement supplies its member at each call. Name it on the same flow
    // paths as other clause parameters, including handlers between it and the result.
    let mut names: Names = members
        .into_iter()
        .map(|(id, member)| {
            let pair = if member.of_causes {
                (None, Some(member.param))
            } else {
                (Some(member.param), None)
            };
            (id, pair)
        })
        .collect();
    joined_at_inputs(body, true, &mut class, &names);
    let mut class_seen: HashMap<CapabilityVarId, (bool, bool)> = HashMap::new();
    for (id, (positive, negative)) in &seen {
        let entry = class_seen.entry(find(&class, *id)).or_default();
        entry.0 |= positive;
        entry.1 |= negative;
    }

    let mut spelled: HashSet<SmolStr> = taken.iter().map(|p| p.param.spelling.clone()).collect();
    let mut params = Vec::new();
    for v in &order {
        // A variable a declared parameter opened to is written by the parameter's own name,
        // which its label carries, and the `Poly` declares it.
        let declared = v
            .own(solver)
            .iter()
            .any(|l| matches!(l.item, crate::ccl::capabilities::Capability::Param(_)));
        if names.contains_key(&v.uid)
            || declared
            || v.level(solver) <= cutoff
            || find(&class, v.uid) != v.uid
            || class_seen[&v.uid] != (true, true)
        {
            continue;
        }
        let (requires_closed, causes_closed) = v.closed(solver);
        // `R`, `R1`, …, skipping a spelling a parameter already has.
        let mut name = |stem: &str, bound: Rc<crate::ccl::nominal::NominalDecl>| {
            let spelling = fresh_clause_spelling(&mut spelled, stem);
            let param = TypeParam::declared(spelling.as_str());
            params.push(PolyParam::with_bound(
                Rc::clone(&param),
                Some(Type::Nominal(bound, Vec::new())),
                None,
            ));
            param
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

    fn rename(solver: &mut Solver, ty: &mut Type, positive: bool, names: &Names) -> Option<()> {
        fn rename_set(
            solver: &mut Solver,
            mut set: CapabilitySet,
            names: &Names,
            positive: bool,
        ) -> Option<CapabilitySet> {
            use crate::ccl::capabilities::ClauseParam;
            let vars = std::mem::take(&mut set.vars);
            let crossing = positive && solver.capability_run().has_catches();
            let targets: Vec<_> = vars
                .values()
                .filter(|v| crossing && v.at_position)
                .map(|v| Rc::clone(&v.var))
                .collect();
            let mut effects = std::collections::BTreeMap::new();
            for id in vars.into_keys() {
                if let Some((r, e)) = names.get(&id) {
                    if let Some(r) = r {
                        set.params.insert(ClauseParam::whole(Rc::clone(r), false));
                    }
                    if let Some(e) = e {
                        if !crossing {
                            set.params.insert(ClauseParam::whole(Rc::clone(e), true));
                            continue;
                        }
                        effects
                            .entry(e.id)
                            .or_insert_with(|| (e, HashSet::new()))
                            .1
                            .insert(id);
                    }
                }
            }
            for (e, sources) in effects.into_values() {
                let param = ClauseParam::whole(Rc::clone(e), true);
                set.params
                    .insert(param.crossing_catches(solver, &sources, &targets)?);
            }
            for r in std::mem::take(&mut set.requires) {
                let r = if let Some(order) = r.ordering() {
                    let inputs = order.capabilities.set_in(solver);
                    r.with_ordering(
                        order.positions.clone(),
                        Capabilities::known(rename_set(solver, inputs, names, true)?),
                    )
                } else {
                    r
                };
                set.requires.insert(r);
            }
            Some(set)
        }
        if let Type::Fun {
            domain,
            codomain,
            capabilities,
            ..
        } = ty
        {
            if let Some(set) = capabilities.known_set() {
                let named = rename_set(solver, set.clone(), names, positive)?;
                *capabilities = position_clauses(solver, set, named, positive, names)?;
            }
            rename(solver, domain, !positive, names)?;
            rename(solver, codomain, positive, names)?;
        } else {
            let mut status = Some(());
            ty.walk_children_mut(|c| {
                status = status.and_then(|()| rename(solver, c, positive, names));
            });
            status?;
        }
        Some(())
    }
    rename(solver, body, true, &names)?;
    Some(params)
}
