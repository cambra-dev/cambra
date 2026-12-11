//! Generalized types: a polymorphic type a pass gives a use it moves out of the scope of a binder
//! the use's instance named (`src/ccl/design/type-parameters.md`, "Generalized types").
//!
//! Lambda elimination lifts: one point-free morphism serves every value of a parameter it
//! eliminated, so a type written under that parameter, `sum : ({0..4 | key(__elem) == k} ⤇
//! Int) ⇒ Int`, names a binder that no longer encloses it. Where the name sits in what the
//! morphism receives, the type is generalized over that part, `∀ (D <: 0..4). (D ⤇ Int) ⇒
//! Int`, and each use instantiates it from the type it is handed ([`instantiate`]). A part that
//! also reads a binder of the type's own is a family over that binder, applied to it:
//! `∀ (D, D1(_)). ((k : D) ⤇ (D1(k) ⤇ Int)) ⇒ …`.

use crate::ccl::infer::solver::Closed;

use std::collections::HashMap;
use std::rc::Rc;

use crate::ccl::Duplicate;
use crate::ccl::Type;
use crate::ccl::ty::TypeParamId;

/// `ty` instantiated for an input of type `incoming`: a generalized `Poly`'s parameters replaced by
/// what matching its body's domain against `incoming` binds them to. `ty` itself where it is not
/// a generalized `Poly`.
///
/// A parameter `incoming` does not fix stays quantified: an input that is itself generic, a
/// tuple of generalized types handed to `zip` say, leaves the result generic in the same part.
pub(crate) fn instantiate(ty: &Type, incoming: &Type) -> Type {
    let Type::Poly(poly) = ty else {
        return ty.clone();
    };
    if !poly.is_generalized() {
        return ty.clone();
    }
    let domain = poly
        .body
        .domain()
        .unwrap_or_else(|| panic!("a generalized type is a function, got {ty}"));
    let params: Vec<TypeParamId> = poly.params.iter().map(|p| p.param.id).collect();
    let mut bound = HashMap::new();
    match_params(&domain, incoming, &params, &mut bound);
    closed_deep(&instantiate_with(poly, &bound), crate::ccl::Ids::Fresh)
}

/// What a generalized parameter is instantiated to ([`match_params`]).
#[derive(Clone)]
enum Instance {
    /// The type the parameter stands for. A family's reads its `binders` by name, one per
    /// argument, and an application discharges each to its argument ([`substitute`]); a
    /// plain parameter's has none.
    Type {
        binders: Vec<crate::ccl::Name>,
        ty: Type,
    },
    /// Another parameter of the same arity, applied where it was.
    Param(Rc<crate::ccl::ty::TypeParam>),
}

impl Instance {
    /// Whether this instance is `id` itself.
    fn is_param(&self, id: TypeParamId) -> bool {
        match self {
            Instance::Param(q) => q.id == id,
            Instance::Type { binders, ty } => {
                binders.is_empty() && matches!(ty, Type::Param(q) if q.id == id)
            }
        }
    }
}

/// `body` quantified over those of `params` it reads; `body` itself where it reads none.
pub(crate) fn requantify(params: &[crate::ccl::ty::PolyParam], body: Type) -> Type {
    let reads = free_params(&body);
    let kept: Vec<_> = params
        .iter()
        .filter(|p| reads.iter().any(|q| q.id == p.param.id))
        .cloned()
        .collect();
    if kept.is_empty() {
        return body;
    }
    Type::Poly(Rc::new(crate::ccl::ty::PolyType {
        subtypes: Vec::new(),
        result_barriers: Vec::new(),
        memberships: Vec::new(),
        function_kinds: Default::default(),
        capability_scheme: Default::default(),
        params: kept,
        requires: Vec::new(),
        body,
    }))
}

/// `poly` with the parameters `bound` maps replaced, quantified over the rest it still reads.
fn instantiate_with(
    poly: &crate::ccl::ty::PolyType,
    bound: &HashMap<TypeParamId, Instance>,
) -> Type {
    let body = substitute(&poly.body, bound);
    let reads = free_params(&body);
    let unbound: Vec<_> = poly
        .params
        .iter()
        .filter(|p| !bound.contains_key(&p.param.id) && reads.iter().any(|q| q.id == p.param.id))
        .cloned()
        .collect();
    if unbound.is_empty() {
        return body;
    }
    Type::Poly(Rc::new(crate::ccl::ty::PolyType {
        subtypes: Vec::new(),
        result_barriers: Vec::new(),
        memberships: Vec::new(),
        function_kinds: Default::default(),
        capability_scheme: Default::default(),
        params: unbound,
        requires: Vec::new(),
        body,
    }))
}

/// The two sides of a subtyping edge with their generalized types opened for the comparison: a
/// generic supertype by its body, its parameters standing for any type, and a generic subtype
/// instantiated at what the supertype receives in its place. Two generic types meet as one
/// generic type, whatever their parameters are named. A product of generic types, a value
/// `zip` pairs, is opened component by component.
pub(crate) fn align(sub: &Type, sup: &Type) -> (Type, Type) {
    if !holds_generalized_type(sub) && !holds_generalized_type(sup) {
        return (sub.clone(), sup.clone());
    }
    let sup = generalized_bodies(sup);
    (align_sub(sub, &sup), sup)
}

/// `ty` with the generalized types it is, or its product's components are, read at their bodies.
fn generalized_bodies(ty: &Type) -> Type {
    match ty {
        Type::Poly(p) if p.is_generalized() => generalized_bodies(&p.body),
        Type::Tuple(components) => Type::Tuple(components.iter().map(generalized_bodies).collect()),
        Type::Record(fields) => Type::Record(
            fields
                .iter()
                .map(|(label, t)| (label.clone(), generalized_bodies(t)))
                .collect(),
        ),
        _ => ty.clone(),
    }
}

/// `codomain`, the codomain of the function `fun`, with `fun`'s references to its binder read
/// as the name `b`.
fn codomain_opened_as(fun: &Type, codomain: &Type, b: &crate::ccl::FunBinder) -> Type {
    let fun = fun.lets_distributed();
    let Type::Fun { domain, .. } = fun.peel_refinements() else {
        unreachable!("only a function has a codomain")
    };
    crate::ccl::subst::open_at_binder(b, domain, codomain, crate::ccl::Ids::Fresh)
}

/// `ty` with every named function's references to its own binder read by name, the terms the
/// opening copies copied as `ids` says.
pub(crate) fn opened_deep(ty: &Type, ids: crate::ccl::Ids) -> Type {
    match ty {
        Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            capabilities,
        } if !binder.is_none() => {
            let binder = crate::ccl::subst::named_binder(binder);
            let codomain = crate::ccl::subst::open_at_binder(&binder, domain, codomain, ids);
            Type::Fun {
                binder,
                fun_kind: fun_kind.clone(),
                domain: Box::new(opened_deep(domain, ids)),
                codomain: Box::new(opened_deep(&codomain, ids)),
                capabilities: capabilities.clone(),
            }
        }
        // A family's body reads its binders by their names.
        Type::Family { binders, body } if binders.iter().all(|(n, _)| n.is_some()) => {
            let opened =
                crate::ccl::subst::opened_family_body(&mut Closed::default(), binders, body, ids);
            Type::Family {
                binders: binders
                    .iter()
                    .map(|(n, t)| (n.clone(), opened_deep(t, ids)))
                    .collect(),
                body: Box::new(opened_deep(opened.as_ref().unwrap_or(body), ids)),
            }
        }
        // A component's references to the components before it are read by their names, as a
        // codomain's to its function's binder. A tuple naming each component has them.
        Type::DepTuple(cs) if cs.iter().all(|(n, _)| n.is_some()) => {
            let opened = crate::ccl::subst::open_tuple_components(
                &mut Closed::default(),
                cs,
                |j, _| {
                    crate::ccl::subst::Mapping::Rename(
                        cs[j]
                            .0
                            .clone()
                            .unwrap_or_else(|| unreachable!("every component is named")),
                    )
                },
                ids,
            );
            Type::DepTuple(
                cs.iter()
                    .zip(opened)
                    .map(|((n, _), t)| (n.clone(), opened_deep(&t, ids)))
                    .collect(),
            )
        }
        _ => {
            let mut out = ty.clone();
            out.walk_children_mut(|c| *c = opened_deep(c, ids));
            out
        }
    }
}

/// [`opened_deep`] undone: every named function closed over its binder (`Type::pi_kinded`), the
/// terms the closing copies copied as `ids` says.
pub(crate) fn closed_deep(ty: &Type, ids: crate::ccl::Ids) -> Type {
    match ty {
        Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            capabilities,
        } if !binder.is_none() => Type::Fun {
            binder: binder.clone(),
            fun_kind: fun_kind.clone(),
            domain: Box::new(closed_deep(domain, ids)),
            codomain: Box::new(crate::ccl::subst::close_at_binder(
                &mut Closed::default(),
                binder,
                &closed_deep(codomain, ids),
                ids,
            )),
            capabilities: capabilities.clone(),
        },
        Type::Family { binders, body } if binders.iter().all(|(n, _)| n.is_some()) => {
            Type::family_with_ids(
                &mut Closed::default(),
                binders
                    .iter()
                    .map(|(n, t)| (n.clone().expect("matched named"), closed_deep(t, ids)))
                    .collect(),
                closed_deep(body, ids),
                ids,
            )
        }
        // Closed over the components' names, and the plain tuple where none reads another.
        Type::DepTuple(cs) => Type::dep_tuple_with_ids(
            &mut Closed::default(),
            cs.iter()
                .map(|(n, t)| (n.clone(), closed_deep(t, ids)))
                .collect(),
            ids,
        ),
        _ => {
            let mut out = ty.clone();
            out.walk_children_mut(|c| *c = closed_deep(c, ids));
            out
        }
    }
}

fn align_sub(sub: &Type, sup: &Type) -> Type {
    if let Type::Poly(p) = sub
        && p.is_generalized()
    {
        // Types generalized alike share their parameters, so the supertype can read free
        // the very parameters the subtype quantifies; those are renamed apart first, or
        // matching binds a parameter to a type that reads it.
        let avoid: Vec<TypeParamId> = free_params(sup).iter().map(|q| q.id).collect();
        let renamed = params_renamed_apart(p, &avoid);
        let (sub, p) = (&Type::Poly(Rc::clone(&renamed)), &renamed);
        let opened = match sup.lets_distributed().peel_refinements().domain() {
            Some(input) => instantiate(sub, &input),
            // A generic value meets the type it is expected at whole.
            None => {
                let mut bound = HashMap::new();
                match_params(
                    &p.body,
                    sup,
                    &p.params.iter().map(|q| q.param.id).collect::<Vec<_>>(),
                    &mut bound,
                );
                instantiate_with(p, &bound)
            }
        };
        // A parameter the supertype's input names abstractly binds the subtype's to it: the
        // two generic types are compared with one parameter for both.
        return match &opened {
            Type::Poly(still) => {
                // Matched with every binder read by name ([`match_params`]), and closed over
                // them again.
                let mut bound = HashMap::new();
                match_params(
                    &still.body,
                    sup,
                    &still.params.iter().map(|q| q.param.id).collect::<Vec<_>>(),
                    &mut bound,
                );
                closed_deep(&substitute(&still.body, &bound), crate::ccl::Ids::Fresh)
            }
            // An instance can hold generalized types of its own, a pair of generic morphisms whose
            // pairing is generic too, which meet the supertype's components in turn.
            done => align_sub(done, sup),
        };
    }
    match (sub, sup.peel_refinements()) {
        (
            Type::Fun {
                binder,
                fun_kind,
                domain,
                codomain,
                capabilities,
            },
            sup_fun @ Type::Fun {
                binder: sup_name,
                domain: sd,
                codomain: sc,
                ..
            },
        ) => {
            let domain = Box::new(align_sub(domain, sd));
            // A sum's candidates align as the parts they are.
            let mut fun_kind = fun_kind.clone();
            for part in crate::ccl::pairing::paired_parts(sub, sup_fun)
                .map(|p| p.parts)
                .unwrap_or_default()
            {
                if let crate::ccl::pairing::PartAt::Candidate { witness, index } = part.at {
                    fun_kind.witnesses_mut()[witness].types_mut()[index] =
                        align_sub(part.left, part.right);
                }
            }
            let fun_kind = &fun_kind;
            // The codomains are aligned with the binder read by name in both: an index would
            // be loose in either alone, and a type a parameter is bound to would carry it to a
            // depth where it reads a different function.
            let named = if binder.is_none() { sup_name } else { binder };
            if named.is_none() {
                return Type::Fun {
                    binder: crate::ccl::FunBinder::None,
                    fun_kind: fun_kind.clone(),
                    domain,
                    codomain: Box::new(align_sub(codomain, sc)),
                    capabilities: capabilities.clone(),
                };
            }
            let b = crate::ccl::subst::named_binder(named);
            let aligned = align_sub(
                &codomain_opened_as(sub, codomain, &b),
                &codomain_opened_as(sup_fun, sc, &b),
            );
            // The subtype keeps its binder, read or not; one it lacks is taken only where the
            // aligned codomain reads it.
            let b = if binder.is_none() && !crate::ccl::subst::binder_reads(&b, &aligned) {
                b.unread()
            } else {
                b
            };
            Type::Fun {
                codomain: Box::new(crate::ccl::subst::close_at_binder(
                    &mut Closed::default(),
                    &b,
                    &aligned,
                    crate::ccl::Ids::Fresh,
                )),
                binder: b,
                fun_kind: fun_kind.clone(),
                domain,
                capabilities: capabilities.clone(),
            }
        }
        // A tuple instantiated at a dependent tuple's components reads the earlier ones as they
        // do, by index, so it is that dependent tuple, under its names. One whose components
        // read none is the plain tuple still ([`Type::closed_dep_tuple`]).
        (Type::Tuple(subs), Type::DepTuple(sups)) if subs.len() == sups.len() => {
            Type::closed_dep_tuple(
                &mut Closed::default(),
                subs.iter()
                    .zip(sups)
                    .map(|(a, (name, b))| (name.clone(), align_sub(a, b)))
                    .collect(),
                crate::ccl::Ids::Fresh,
            )
        }
        // Every other shape aligns position by position, a position the supertype lacks kept.
        (sub, sup) => {
            crate::ccl::pairing::rebuilt(sub, sup, &mut |part| align_sub(part.left, part.right))
        }
    }
}

/// The structure a generalized parameter has: its bound's, read the same way, since it ranges over
/// subtypes of the bound. Any other type is its own.
pub(crate) fn shape(ty: &Type) -> Type {
    match ty.lets_distributed().peel_refinements() {
        Type::Param(p) if p.generalized => p.bound.as_ref().map_or_else(|| ty.clone(), shape),
        Type::FamilyApp(app) => app.param.bound.as_ref().map_or_else(|| ty.clone(), shape),
        _ => ty.clone(),
    }
}

/// `part` with the generalized parameters `pattern` reads replaced by what matching `pattern`
/// against `actual` binds them to: a part of one type read in the parameters of another, which
/// names the same structure by parameters of its own.
///
/// The result stands beside the type it is read from, so the terms it holds are recorded
/// copies with identities of their own, where [`substitute`] rewrites a type in place.
pub(crate) fn renamed_by_match(part: &Type, pattern: &Type, actual: &Type) -> Type {
    let params: Vec<TypeParamId> = free_params(pattern).iter().map(|q| q.id).collect();
    let mut bound = HashMap::new();
    match_params(pattern, actual, &params, &mut bound);
    bound.retain(|id, to| !to.is_param(*id));
    if bound.is_empty() {
        return part.clone();
    }
    let mut out = substitute(part, &bound);
    let _copy = crate::ccl::provenance::copy_frame("generalize.renamed_by_match");
    crate::ccl::ccl_utils::walk_held_terms_mut(
        &mut out,
        &crate::ccl::ccl_utils::PredMemo::default(),
        &(),
        &mut |term, _| {
            *term = term.duplicate();
            true
        },
    );
    out
}

/// `ty` at its body where it is a generalized `Poly`, its refinements kept: a node's slot read
/// where the node is checked at its body, its parameters standing for any type.
pub(crate) fn body(ty: &Type) -> &Type {
    match ty {
        Type::Poly(p) if p.is_generalized() => body(&p.body),
        other => other,
    }
}

/// `ty`'s structure for a pass that reads a type's parts: a generalized type's body, its
/// parameters standing for any type, refinements peeled. A pass that builds types from those
/// parts leaves the parameters outside their `Poly` until [`close_free_params`] closes them.
pub(crate) fn opened(ty: &Type) -> &Type {
    match ty {
        Type::Poly(p) if p.is_generalized() => opened(&p.body),
        other => other.peel_refinements(),
    }
}

/// Whether `ty` holds a generalized `Poly` anywhere in its structure.
pub(crate) fn holds_generalized_type(ty: &Type) -> bool {
    if let Type::Poly(poly) = ty
        && poly.is_generalized()
    {
        return true;
    }
    let mut found = false;
    ty.walk_children(|c| found |= holds_generalized_type(c));
    found
}

/// Bind each parameter of `params` that `pattern` holds where `actual` has a type, outermost
/// first.
///
/// Both are matched with every binder read by name: a type a parameter is bound to can read
/// `actual`'s binders, and an index would read a different binder at the depth it lands at. A
/// family applied to binders of `pattern` is bound to the type `actual` has there over the
/// binders of `actual` they correspond to.
fn match_params(
    pattern: &Type,
    actual: &Type,
    params: &[TypeParamId],
    out: &mut HashMap<TypeParamId, Instance>,
) {
    let mut met = Vec::new();
    match_direct(
        &opened_deep(pattern, crate::ccl::Ids::Fresh),
        &opened_deep(actual, crate::ccl::Ids::Fresh),
        params,
        &[],
        out,
        &mut met,
    );
    // A parameter's bound reads parameters the input fixes only through it: in `∀ (𝐷 <: 𝑅,
    // 𝑃 <: ((𝐷 ⤇ 𝑉), 𝐷)). 𝑃 ⇒ (𝐷 ⤇ 𝑉)`, the type 𝑃 is handed is a subtype of its bound, and
    // a collection's domain is invariant, so that type's structure names 𝐷. Matched after
    // every direct position, which binds a parameter first. A bound that is a parameter itself
    // is only an upper bound and fixes nothing.
    while let Some((p, actual)) = met.pop() {
        let Some(bound) = &p.bound else { continue };
        if matches!(bound.former(), Type::Param(_)) {
            continue;
        }
        let structure = match actual.lets_distributed().peel_refinements() {
            Type::Param(q) if q.generalized => match &q.bound {
                Some(b) => b.clone(),
                None => continue,
            },
            other => other.clone(),
        };
        match_direct(bound, &structure, params, &[], out, &mut met);
    }
}

/// The parameter `pattern` is, applied to the terms it is applied to, with the refinements it
/// states beside it: `𝐷`, `𝐷₁(𝑘)`, or either refined.
fn param_at(
    pattern: &Type,
) -> Option<(
    &Rc<crate::ccl::ty::TypeParam>,
    &[crate::ccl::ty::FamilyArg],
    Option<&crate::ccl::RefinementSet>,
)> {
    let (base, stated) = match pattern {
        Type::Refinement(base, stated) => (base.as_ref(), Some(stated)),
        other => (other, None),
    };
    match base {
        Type::Param(p) => Some((p, &[], stated)),
        Type::FamilyApp(app) => Some((&app.param, &app.args, stated)),
        _ => None,
    }
}

/// [`match_params`] at one position, `pairs` the binders of `pattern` around it with the
/// binders of `actual` each corresponds to, innermost last.
fn match_direct(
    pattern: &Type,
    actual: &Type,
    params: &[TypeParamId],
    pairs: &[(crate::ccl::Name, crate::ccl::Name)],
    out: &mut HashMap<TypeParamId, Instance>,
    met: &mut Vec<(Rc<crate::ccl::ty::TypeParam>, Type)>,
) {
    // The actual's type `let`s go into its parts, so a part a parameter is bound to holds the
    // ones it reads.
    if !matches!(pattern, Type::Let(_))
        && param_at(pattern).is_none()
        && let Type::Let(_) = actual
    {
        let distributed = actual.lets_distributed().into_owned();
        if !matches!(distributed, Type::Let(_)) {
            return match_direct(pattern, &distributed, params, pairs, out, met);
        }
    }
    if let Some((p, args, stated)) = param_at(pattern)
        && params.contains(&p.id)
    {
        // A refined parameter, `{D | 𝑝}`, is what `actual` is without the refinements the
        // pattern states.
        let rest = match (stated, actual) {
            (Some(stated), Type::Refinement(abase, refinements)) => Type::refined(
                (**abase).clone(),
                refinements
                    .iter()
                    .filter(|r| !stated.iter().any(|s| s == *r))
                    .cloned()
                    .collect(),
            ),
            _ => actual.clone(),
        };
        // A family is bound only where each argument is a binder of the pattern, which names
        // the binder of `actual` the type there reads in its place.
        let binders: Option<Vec<crate::ccl::Name>> = args
            .iter()
            .map(|a| match &a.term.node {
                crate::ccl::TypedExprNode::Var(n) => pairs
                    .iter()
                    .rev()
                    .find(|(ours, _)| ours == n)
                    .map(|(_, theirs)| theirs.clone()),
                _ => None,
            })
            .collect();
        if let Some(binders) = binders {
            out.entry(p.id).or_insert_with(|| Instance::Type {
                binders,
                ty: rest.clone(),
            });
        }
        if args.is_empty() {
            met.push((Rc::clone(p), rest));
        }
        return;
    }
    let (pattern, actual) = (pattern.peel_refinements(), actual.peel_refinements());
    // Each part under the binders the pattern names around it, paired with the actual's.
    for part in crate::ccl::pairing::paired_parts(pattern, actual)
        .map(|p| p.parts)
        .unwrap_or_default()
    {
        let mut inner = pairs.to_vec();
        for (ours, theirs) in &part.binders {
            if let Some(ours) = ours {
                inner.push(((*ours).clone(), (*theirs).unwrap_or(ours).clone()));
            }
        }
        match_direct(part.left, part.right, params, &inner, out, met);
    }
    // A sum over one candidate is the instance whose every candidate is that one:
    // `Σ (σ : [𝑋]). σ ⤇ 𝑉` is `Σ (σ : [𝑋, 𝑋]). σ ⤇ 𝑉`. A planned conditional that kept one arm
    // hands a consumer stated over every arm that arm's sum. Candidates as many as the
    // pattern's are paired above. Planning keeps every arm of a conditional or exactly one, so
    // no other count reaches here: pairing a shorter list by position would pair a kept arm with
    // another arm's candidate. If planning comes to keep some arms and drop others, it records the
    // kept arms' positions on the witness kind, and each actual candidate pairs with the generic
    // candidate at its recorded position.
    if let (Type::Fun { fun_kind: pk, .. }, Type::Fun { fun_kind: ak, .. }) = (pattern, actual) {
        for (pw, aw) in pk.witnesses().iter().zip(ak.witnesses()) {
            let (generic, actual) = (pw.types(), aw.types());
            if actual.is_empty() || generic.len() <= actual.len() {
                continue;
            }
            assert!(
                actual.len() == 1,
                "a sum over {} candidates instantiates a generic sum over {}: planning keeps \
                 every arm of a conditional or exactly one, so the kept candidates' positions \
                 are unknown",
                actual.len(),
                generic.len()
            );
            for p in generic {
                match_direct(p, &actual[0], params, pairs, out, met);
            }
        }
    }
}

/// `ty` with each parameter `bound` maps replaced, in the terms it holds as well. A refined
/// parameter's refinements join what replaces it ([`Type::refined`]), and a family's
/// application is its instance with the instance's binders discharged to the arguments.
fn substitute(ty: &Type, bound: &HashMap<TypeParamId, Instance>) -> Type {
    substitute_sharing(ty, bound, &crate::ccl::ccl_utils::PredMemo::default())
}

/// [`substitute`], rewriting each held term once however many type slots it is reached
/// through: a predicate's type slots hold predicates of their own, and a predicate shared by
/// every slot (a group's membership) would otherwise be rewritten again at each level.
fn substitute_sharing(
    ty: &Type,
    bound: &HashMap<TypeParamId, Instance>,
    memo: &crate::ccl::ccl_utils::PredMemo,
) -> Type {
    // An application's arguments read the binders around it, so they are discharged into the
    // instance with those binders read by name, an index being loose there.
    let families = bound
        .values()
        .any(|i| matches!(i, Instance::Type { binders, .. } if !binders.is_empty()));
    let mut out = if families {
        closed_deep(
            &substitute_go(&opened_deep(ty, crate::ccl::Ids::Fresh), bound),
            crate::ccl::Ids::Fresh,
        )
    } else {
        substitute_go(ty, bound)
    };
    // The terms a type holds carry type slots of their own, written over the same
    // parameters. The instance lives on beside the type it instantiates, so the rewrite
    // duplicates the terms it copies, each recorded as a copy of its origin.
    crate::ccl::ccl_utils::walk_held_terms_mut(&mut out, memo, &(), &mut |term, memo| {
        fn in_term(
            e: &mut crate::ccl::Expr,
            bound: &HashMap<TypeParamId, Instance>,
            memo: &crate::ccl::ccl_utils::PredMemo,
        ) {
            e.walk_type_slots_mut(|t| *t = substitute_sharing(t, bound, memo));
            e.walk_children_mut(|c| in_term(c, bound, memo));
        }
        in_term(term, bound, memo);
        true
    });
    out
}

fn substitute_go(ty: &Type, bound: &HashMap<TypeParamId, Instance>) -> Type {
    match ty {
        Type::Param(p) => match bound.get(&p.id) {
            Some(Instance::Type { ty, .. }) => ty.clone(),
            Some(Instance::Param(q)) => Type::Param(Rc::clone(q)),
            None => ty.clone(),
        },
        Type::FamilyApp(app) => match bound.get(&app.param.id) {
            // The arguments are the application's own terms, moved into the instance, so
            // they keep their identities.
            Some(Instance::Type { binders, ty: at }) => {
                let is_itself = |b: &crate::ccl::Name, a: &crate::ccl::ty::FamilyArg| matches!(&a.term.node, crate::ccl::TypedExprNode::Var(n) if n == b);
                let env: HashMap<crate::ccl::Name, crate::ccl::Expr> = binders
                    .iter()
                    .zip(&app.args)
                    .filter(|(b, a)| !is_itself(b, a))
                    .map(|(b, a)| (b.clone(), (*a.term).clone_preserving_ids()))
                    .collect();
                if env.is_empty() {
                    at.clone()
                } else {
                    crate::ccl::subst::Subst::discharging(&env, crate::ccl::Ids::Kept)
                        .apply_type(at)
                }
            }
            Some(Instance::Param(q)) => Type::FamilyApp(crate::ccl::ty::FamilyApp {
                param: Rc::clone(q),
                args: app.args.clone(),
            }),
            None => ty.clone(),
        },
        Type::Refinement(base, refinements) => {
            Type::refined(substitute_go(base, bound), refinements.clone())
        }
        Type::Poly(poly) => {
            let mut inner = (**poly).clone();
            inner.body = substitute_go(&poly.body, bound);
            Type::Poly(Rc::new(inner))
        }
        _ => {
            let mut out = ty.clone();
            out.walk_children_mut(|c| *c = substitute_go(c, bound));
            renormalized(out)
        }
    }
}

/// Generalize every type in `root` that names a binder no term binder around it binds: lambda
/// elimination and the passes after it move uses out of the binders their instances were stated
/// under.
///
/// A function's input that names such a binder is abstracted over the refined types that name
/// it, each a parameter bounded by the type without those refinements
/// ([`generalized`]).
///
/// # Errors
///
/// The first type no generalizing makes well-scoped ([`Ungeneralizable`]).
// The cache keys on `Type`, whose refinement predicates carry interior mutability that
// equality and hashing do not read (matching the solver's allow).
#[allow(clippy::mutable_key_type)]
pub(crate) fn generalize_out_of_scope(root: &mut crate::ccl::Expr) -> Result<(), Ungeneralizable> {
    let mut cache = HashMap::new();
    let memo = crate::ccl::ccl_utils::PredMemo::new();
    let mut lets = TreeLets {
        read: names_types_read(root),
        lets: Vec::new(),
    };
    walk(root, &mut Vec::new(), &mut cache, &memo, &mut lets).map(|_| ())
}

/// The tree's transparent `let`s around the position a walk has reached whose binders a type
/// reads, outermost first. A type under one spells a part with the binder or with its
/// definition alike ([`Definitions`]).
struct TreeLets {
    /// The names some type slot in the tree reads.
    read: std::collections::HashSet<crate::ccl::Name>,
    lets: Vec<crate::ccl::ty::TypeLet>,
}

/// The definitions a type is generalized under, by binder: the `let`s it holds and the tree's
/// `let`s around it. A part spelled with a binder and the same part spelled with the binder's
/// definition are one part, so the parts a parameter abstracts are grouped as equal under these
/// ([`crate::ccl::ty::type_eq_under_definitions`]), and no definition is discharged.
#[derive(Clone, Default)]
struct Definitions {
    /// Every definition, by binder. Binders are unique, so one map serves every position.
    all: HashMap<crate::ccl::Name, Rc<crate::ccl::ty::HeldTerm>>,
    /// The type's own type `let`s, outermost first: a bound taken out of the type holds the
    /// ones it reads ([`Self::holding`]).
    held: Vec<(crate::ccl::Name, Rc<crate::ccl::ty::HeldTerm>)>,
}

impl Definitions {
    /// The tree's `let`s around a position.
    fn around(tree: &TreeLets) -> Self {
        Definitions {
            all: tree
                .lets
                .iter()
                .map(|l| (l.name.clone(), Rc::clone(&l.definition)))
                .collect(),
            held: Vec::new(),
        }
    }

    /// These, and the `let`s `ty` holds, in its structure and in the terms it holds
    /// ([`type_let_definitions`]).
    fn with(&self, ty: &Type) -> Self {
        let mut out = self.clone();
        type_let_definitions(ty, &mut |name, definition, of_the_type| {
            if out.all.contains_key(name) {
                return;
            }
            let definition = definition();
            out.all.insert(name.clone(), Rc::clone(&definition));
            if of_the_type {
                out.held.push((name.clone(), definition));
            }
        });
        out
    }

    /// The binders whose definitions read a binder `out_of_scope` reports, directly or through
    /// another's definition. A part reading one reads out of scope, and the `let` binding it
    /// cannot stay where the type goes.
    fn reading_out_of_scope(
        &self,
        out_of_scope: &dyn Fn(&crate::ccl::Name) -> bool,
    ) -> std::collections::HashSet<crate::ccl::Name> {
        let mut found = std::collections::HashSet::new();
        let reads: Vec<(
            &crate::ccl::Name,
            std::collections::BTreeSet<crate::ccl::Name>,
        )> = self
            .all
            .iter()
            .map(|(n, d)| (n, crate::ccl::ccl_utils::free_names(d)))
            .collect();
        let mut changed = true;
        while changed {
            changed = false;
            for (n, read) in &reads {
                if !found.contains(*n) && read.iter().any(|r| out_of_scope(r) || found.contains(r))
                {
                    found.insert((*n).clone());
                    changed = true;
                }
            }
        }
        found
    }

    /// `names`, and the names each type `let`'s binder among them reads through its definition, in
    /// turn: what a part reading `names` reads.
    fn reads_through(
        &self,
        names: impl IntoIterator<Item = crate::ccl::Name>,
    ) -> std::collections::BTreeSet<crate::ccl::Name> {
        let mut out = std::collections::BTreeSet::new();
        let mut pending: Vec<crate::ccl::Name> = names.into_iter().collect();
        while let Some(n) = pending.pop() {
            if out.insert(n.clone())
                && let Some(d) = self.all.get(&n)
            {
                pending.extend(crate::ccl::ccl_utils::free_names(d));
            }
        }
        out
    }

    /// Whether `a` and `b` are one part: equal under these definitions.
    fn same(&self, a: &Type, b: &Type) -> bool {
        crate::ccl::ty::type_eq_under_definitions(a, b, &|n| self.definition(n))
    }

    /// Whether `a` and `b` are one refinement: equal under these definitions.
    fn same_refinement(&self, a: &crate::ccl::Refinement, b: &crate::ccl::Refinement) -> bool {
        crate::ccl::ty::refinement_eq_under_definitions(a, b, &|n| self.definition(n))
    }

    fn definition(&self, n: &crate::ccl::Name) -> Option<&crate::ccl::TypedExpr> {
        self.all.get(n).map(|d| d.term())
    }

    /// `part`, taken out of the type, holding each of the type's `let`s it reads, directly or
    /// through another's definition ([`crate::ccl::ty::TypeLet::innermost`]).
    fn holding(&self, part: Type) -> Type {
        if self.held.is_empty() {
            return part;
        }
        let lets: Vec<crate::ccl::ty::TypeLet> = self
            .held
            .iter()
            .map(|(n, d)| crate::ccl::ty::TypeLet::new(n.clone(), Rc::clone(d), Type::Hole))
            .collect();
        let lets: Vec<&crate::ccl::ty::TypeLet> = lets.iter().collect();
        let read =
            crate::ccl::ty::TypeLet::read_by(&lets, crate::ccl::subst::type_free_vars(&part));
        let read: Vec<&crate::ccl::ty::TypeLet> = lets
            .iter()
            .zip(read)
            .filter_map(|(l, r)| r.then_some(*l))
            .collect();
        crate::ccl::ty::TypeLet::innermost_each(&read, part)
    }
}

/// Each definition `ty` holds, in its structure and in the terms it holds, outermost first:
/// `found(name, definition, of_the_type)`, `definition` giving it on demand, `of_the_type` false
/// for a transparent `let` inside a held term. Such a `let` binds its name as a type `let` does, for the types below it: a
/// predicate standing alone holds the definitions it reads so
/// ([`crate::ccl::ty::TypeLet::refinement_under`]). It is no `let` of the type, so a part taken
/// out of the type does not hold it. Binders are unique, so the names identify the definitions.
pub(crate) fn type_let_definitions(ty: &Type, found: &mut Found<'_>) {
    fn in_type(
        ty: &Type,
        found: &mut Found<'_>,
        seen: &mut std::collections::HashSet<*const crate::ccl::ty::HeldTerm>,
    ) {
        if let Type::Let(l) = ty {
            found(&l.name, &|| Rc::clone(&l.definition), true);
        }
        for term in ty
            .own_refinements()
            .iter()
            .map(|r| &r.predicate)
            .chain(ty.held_terms())
        {
            if seen.insert(Rc::as_ptr(term)) {
                in_term(term, found, seen);
            }
        }
        ty.walk_children(|c| in_type(c, found, seen));
    }
    fn in_term(
        e: &crate::ccl::TypedExpr,
        found: &mut Found<'_>,
        seen: &mut std::collections::HashSet<*const crate::ccl::ty::HeldTerm>,
    ) {
        if let crate::ccl::TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } = &e.node
            && binding.transparency == crate::ccl::BindingTransparency::Transparent
        {
            found(
                &binding.name,
                &|| crate::ccl::ty::HeldTerm::new((**bound_expr).clone_preserving_ids()),
                false,
            );
        }
        e.walk_type_slots(|t| in_type(t, found, seen));
        e.walk_children(|c| in_term(c, found, seen));
    }
    in_type(ty, found, &mut std::collections::HashSet::new());
}

/// What [`type_let_definitions`] reports each definition to.
pub(crate) type Found<'f> =
    dyn FnMut(&crate::ccl::Name, &dyn Fn() -> Rc<crate::ccl::ty::HeldTerm>, bool) + 'f;

/// The names the type slots of `e` and of the terms below it read free.
fn names_types_read(e: &crate::ccl::Expr) -> std::collections::HashSet<crate::ccl::Name> {
    fn go(e: &crate::ccl::Expr, out: &mut std::collections::HashSet<crate::ccl::Name>) {
        e.walk_type_slots(|t| out.extend(crate::ccl::subst::type_free_vars(t)));
        e.walk_children(|c| go(c, out));
    }
    let mut out = std::collections::HashSet::new();
    go(e, &mut out);
    out
}

/// What [`generalized`] memoizes: a type with the names it reads that are out of scope where it
/// is generalized, which decide the result.
type GeneralizedCache = HashMap<(Type, Vec<crate::ccl::Name>), Type>;

/// The binders of the type `let`s in `ty`, which bind their names over their bodies as
/// [`type_binders`]'s do over parts of the type. A held name has one definition, so it is no
/// index a family ranges over, and [`quantified`] leaves it out of those.
fn type_let_binders(ty: &Type, out: &mut Vec<crate::ccl::Name>) {
    if let Type::Let(l) = ty {
        out.push(l.name.clone());
    }
    ty.walk_children(|c| type_let_binders(c, out));
}

/// The names `ty` binds over parts of itself: Pi binders, dependent-tuple components and
/// family binders.
fn type_binders(ty: &Type, out: &mut Vec<crate::ccl::Name>) {
    match ty {
        Type::Fun { binder, .. } => out.extend(binder.names().cloned()),
        Type::DepTuple(cs) => out.extend(cs.iter().filter_map(|(n, _)| n.clone())),
        Type::Family { binders, .. } => out.extend(binders.iter().filter_map(|(n, _)| n.clone())),
        _ => {}
    }
    ty.walk_children(|c| type_binders(c, out));
}

#[allow(clippy::mutable_key_type)]
fn walk(
    e: &mut crate::ccl::Expr,
    scope: &mut Vec<crate::ccl::Name>,
    cache: &mut GeneralizedCache,
    memo: &crate::ccl::ccl_utils::PredMemo<Vec<crate::ccl::Name>>,
    tree_lets: &mut TreeLets,
) -> Result<bool, Ungeneralizable> {
    let mut changed = false;
    // The traversals below take closures, so a failure inside one is held here, the rest of the
    // traversal skipped, and returned after it.
    let mut failed = None;
    // The terms a type slot holds hold types of their own, under the node's scope, the
    // refinement's `__elem`, and the binders of the type around them, its type `let`s' among
    // them. Every binder of the type is taken as in scope, which can leave a type
    // ungeneralized but never generalizes one over a name the type binds.
    e.walk_type_slots_mut(|ty| {
        if failed.is_some() {
            return;
        }
        let free = crate::ccl::subst::type_free_vars(ty);
        if !free
            .iter()
            .any(|n| n.elem_index().is_none() && !scope.contains(n))
        {
            return;
        }
        let mut own = vec![crate::ccl::Name::elem()];
        type_binders(ty, &mut own);
        type_let_binders(ty, &mut own);
        let mut inner = scope.clone();
        inner.extend(own.iter().cloned());
        // A term the type holds reads only names free in the type and the type's own binders,
        // so those of the scope are what its walk depends on: the memo answers a term reached
        // again under a scope differing elsewhere.
        let relevant: Vec<crate::ccl::Name> = scope
            .iter()
            .filter(|n| free.contains(*n))
            .cloned()
            .chain(own)
            .collect();
        changed |=
            crate::ccl::ccl_utils::walk_held_terms_mut(ty, memo, &relevant, &mut |term, memo| {
                if failed.is_some() {
                    return false;
                }
                walk(term, &mut inner.clone(), cache, memo, tree_lets).unwrap_or_else(|u| {
                    failed = Some(u);
                    false
                })
            });
    });
    if let Some(u) = failed {
        return Err(u);
    }
    let out_of_scope = |n: &crate::ccl::Name| !scope.contains(n);
    // Whether a type is a morphism is its shape's, under the type `let`s at its root.
    fn shape(t: &Type) -> &Type {
        opened(crate::ccl::ty::TypeLet::peel(t).1)
    }
    let is_morphism =
        |c: &Type| matches!(shape(c), Type::Fun { fun_kind, .. } if !fun_kind.resolved().is_data());
    let morphisms = match shape(&e.ty) {
        Type::Fun { fun_kind, .. } => !fun_kind.resolved().is_data(),
        Type::Tuple(components) => components.iter().any(is_morphism),
        Type::Record(fields) => fields.iter().any(|(_, c)| is_morphism(c)),
        Type::Variant(..) => constructs_variant(e),
        _ => false,
    };
    if morphisms
        && crate::ccl::subst::type_free_vars(&e.ty)
            .iter()
            .any(out_of_scope)
    {
        // The terms the generalized type holds are minted for the node it types.
        let _g = crate::ccl::provenance::enter(
            e.node_id(),
            "generalize.generalize",
            crate::ccl::provenance::Nature::Machinery,
        );
        changed = true;
        let around = Definitions::around(tree_lets);
        e.ty = if constructs_variant(e) {
            constructor_generalized(&e.ty, &out_of_scope, &around)?
        } else {
            generalized_under(
                &e.ty,
                &out_of_scope,
                &around,
                &crate::ccl::symbolic::symbolic(e),
                cache,
            )?
        };
    }
    // `const` and `map` are parametric in what they are applied to: `const : ∀ 𝐴. 𝐴 ⇒ (𝑃 ⇒ 𝐴)`,
    // and `map` over a step generic in the position each value is read at. So the type of
    // either applied is its instance there, the argument's type, generic or not, to the
    // application's, under the application's own parameters where it is generic. Lambda
    // elimination writes the type from the instance under the parameter it eliminated, where
    // the argument's read of it and the application's are one dependence, which generalizing
    // the type on its own would separate.
    if let crate::ccl::TypedExprNode::Apply { function, argument } = &mut e.node
        && matches!(
            function.node,
            crate::ccl::TypedExprNode::Builtin(
                crate::ccl::Builtin::Const | crate::ccl::Builtin::Map
            )
        )
        && crate::ccl::subst::type_free_vars(&function.ty)
            .iter()
            .any(out_of_scope)
    {
        walk(argument, scope, cache, memo, tree_lets)?;
        let Type::Fun { fun_kind, .. } = opened(&function.ty) else {
            panic!(
                "an applied builtin's type is a function, got {}",
                function.ty
            )
        };
        let instance = |codomain: Type| Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: fun_kind.clone(),
            domain: Box::new(argument.ty.clone()),
            codomain: Box::new(codomain),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        function.ty = match &e.ty {
            Type::Poly(p) if p.is_generalized() => {
                let mut generic = (**p).clone();
                generic.body = instance(p.body.clone());
                Type::Poly(Rc::new(generic))
            }
            applied => instance(applied.clone()),
        };
        return Ok(true);
    }
    // A `let` or `letrec` binder's type is the morphism its definition is, so it is generalized
    // as that type is where it reads a name out of scope: a writer's binding of what it writes,
    // under a loop whose rows read the loop's position.
    let binders: Vec<&mut crate::ccl::TypedBinding> = match &mut e.node {
        crate::ccl::TypedExprNode::Let { binding, .. } => vec![binding],
        crate::ccl::TypedExprNode::LetRec { bindings, .. } => {
            bindings.iter_mut().map(|(b, _)| b).collect()
        }
        _ => Vec::new(),
    };
    for binding in binders {
        if is_morphism(&binding.ty)
            && crate::ccl::subst::type_free_vars(&binding.ty)
                .iter()
                .any(out_of_scope)
        {
            changed = true;
            binding.ty = generalized_under(
                &binding.ty,
                &out_of_scope,
                &Definitions::around(tree_lets),
                &binding.name.to_string(),
                cache,
            )?;
        }
    }
    let depth = scope.len();
    // A transparent `let`'s binder a type reads stands for its definition below it.
    let held = match &e.node {
        crate::ccl::TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } if binding.transparency == crate::ccl::BindingTransparency::Transparent
            && tree_lets.read.contains(&binding.name) =>
        {
            tree_lets.lets.push(crate::ccl::ty::TypeLet::new(
                binding.name.clone(),
                crate::ccl::ty::HeldTerm::new((**bound_expr).clone_preserving_ids()),
                Type::Hole,
            ));
            true
        }
        _ => false,
    };
    crate::ccl::scope::for_each_scoped_item_mut(e, &mut |item| match item {
        crate::ccl::scope::ScopedItemMut::Scope(names) => {
            scope.truncate(depth);
            scope.extend(names.iter().cloned());
        }
        crate::ccl::scope::ScopedItemMut::Child(expr) if failed.is_none() => {
            match walk(expr, scope, cache, memo, tree_lets) {
                Ok(c) => changed |= c,
                Err(u) => failed = Some(u),
            }
        }
        _ => {}
    });
    scope.truncate(depth);
    if held {
        tree_lets.lets.pop();
    }
    match failed {
        Some(u) => Err(u),
        None => Ok(changed),
    }
}

/// Whether `e` is a builtin whose output its use states, or one applied: a variant
/// constructor, `variant_wrap(𝑡)`, whose arms besides `𝑡` it does not build, and `map_domain`,
/// which passes its input through and restates its domain.
fn constructs_variant(e: &crate::ccl::Expr) -> bool {
    use crate::ccl::{Builtin, TypedExprNode};
    let states_its_output = |b: &Builtin| matches!(b, Builtin::VariantWrap(_) | Builtin::MapDomain);
    match &e.node {
        TypedExprNode::Builtin(b) => states_its_output(b),
        TypedExprNode::Apply { function, .. } => {
            matches!(&function.node, TypedExprNode::Builtin(b) if states_its_output(b))
        }
        _ => false,
    }
}

/// The type of a builtin whose output its use states ([`constructs_variant`]), or the value
/// it builds, generalized over every part out of scope, its output's included: the builtin is
/// parametric in what its use states, a constructor's other arms or `map_domain`'s restated
/// domain. A use fixes the parameters its input does not from the type it is stated at
/// ([`align`]).
fn constructor_generalized(
    ty: &Type,
    out_of_scope: &dyn Fn(&crate::ccl::Name) -> bool,
    around: &Definitions,
) -> Result<Type, Ungeneralizable> {
    // A type generic already is generalized at its body, its parameters kept.
    if let Type::Poly(p) = ty
        && p.is_generalized()
    {
        let inner = constructor_generalized(&p.body, out_of_scope, around)?;
        return Ok(match inner {
            Type::Poly(q) => {
                let mut merged = (*q).clone();
                merged.params.splice(0..0, p.params.iter().cloned());
                Type::Poly(Rc::new(merged))
            }
            body => requantify(&p.params, body),
        });
    }
    let free = crate::ccl::subst::type_free_vars(ty);
    with_open_binders(ty, &free, out_of_scope, |opened, out_of_scope| {
        // A part reading a type `let`'s binder whose definition reads out of scope reads out of scope.
        let definitions = around.with(opened);
        let reading = definitions.reading_out_of_scope(out_of_scope);
        let out_of_scope = |n: &crate::ccl::Name| out_of_scope(n) || reading.contains(n);
        let mut groups = Vec::new();
        refined_parts_naming(opened, &out_of_scope, &definitions, &mut groups);
        quantified(
            opened,
            groups,
            &out_of_scope,
            &definitions,
            "a builtin whose output its use states",
        )
    })
}

/// A type no generalizing makes well-scoped ([`generalized`]): it reads a binder no term binder
/// around it binds in a collection's domain its input does not determine, or in a part whose
/// base names one too ([`part_range`]).
#[derive(Debug)]
pub(crate) struct Ungeneralizable(pub(crate) String);

/// Whether `ty` generalizes over the binders `out_of_scope` reports ([`generalized`]) to a type
/// reading none of them: whether every part reading one is determined by what the morphism
/// receives.
pub(crate) fn generalizes(ty: &Type, out_of_scope: &dyn Fn(&crate::ccl::Name) -> bool) -> bool {
    // The generalized type is discarded. Its copies of the terms it holds take fresh ids,
    // which no tree reaches (`src/ccl/design/provenance.md`, "Duplication").
    generalized(ty, out_of_scope, "", &mut HashMap::new()).is_ok_and(|t| {
        !crate::ccl::subst::type_free_vars(&t)
            .iter()
            .any(out_of_scope)
    })
}

/// `ty` generalized over the parts of its input that name a binder `out_of_scope` reports, at the
/// first function on its spine whose input names one; the value facts its output still states
/// about such a binder dropped.
///
/// # Errors
///
/// Where the output reads such a binder in a collection's domain after generalizing: the
/// domain is data, so the dependence is one the morphism's input has to carry, and the pass
/// that built the type did not pass it in. Where a part's base names such a binder
/// ([`part_range`]).
///
/// Memoized in `cache` by the type generalized and the names it reads out of scope: a builtin's
/// type and the application of it state one type twice, as the builtin's codomain and as the
/// application's own, and the two stay equal only if they generalize to one `Poly`.
#[allow(clippy::mutable_key_type)]
pub(crate) fn generalized(
    ty: &Type,
    out_of_scope: &dyn Fn(&crate::ccl::Name) -> bool,
    at: &str,
    cache: &mut GeneralizedCache,
) -> Result<Type, Ungeneralizable> {
    generalized_under(ty, out_of_scope, &Definitions::default(), at, cache)
}

/// [`generalized`] under `around`, the definitions of the tree's `let`s and of the types' around
/// `ty`.
///
/// A type `let` stays where the type goes, read where it was read. One whose definition reads a
/// binder out of scope cannot, and its binder is out of scope as that binder is: a part reading
/// it is abstracted, and the `let` goes where nothing reads it
/// ([`Definitions::reading_out_of_scope`]).
#[allow(clippy::mutable_key_type)]
fn generalized_under(
    ty: &Type,
    out_of_scope: &dyn Fn(&crate::ccl::Name) -> bool,
    around: &Definitions,
    at: &str,
    cache: &mut GeneralizedCache,
) -> Result<Type, Ungeneralizable> {
    let free = crate::ccl::subst::type_free_vars(ty);
    let key = (
        ty.clone(),
        free.iter().filter(|n| out_of_scope(n)).cloned().collect(),
    );
    if let Some(done) = cache.get(&key) {
        return Ok(done.clone());
    }
    // A type generic already is generalized at its body, its parameters kept.
    if let Type::Poly(p) = ty
        && p.is_generalized()
    {
        let done = match generalized_under(&p.body, out_of_scope, around, at, cache)? {
            Type::Poly(q) => {
                let mut merged = (*q).clone();
                merged.params.splice(0..0, p.params.iter().cloned());
                Type::Poly(Rc::new(merged))
            }
            body => requantify(&p.params, body),
        };
        cache.insert(key, done.clone());
        return Ok(done);
    }
    let done = with_open_binders(ty, &free, out_of_scope, |opened, out_of_scope| {
        let definitions = around.with(opened);
        let reading = definitions.reading_out_of_scope(out_of_scope);
        let out_of_scope = |n: &crate::ccl::Name| out_of_scope(n) || reading.contains(n);
        generalized_go(opened, &out_of_scope, &definitions, at, cache)
    })?;
    cache.insert(key, done.clone());
    Ok(done)
}

/// Generalize with each type binder read by name, then close over it again. A binder's
/// spelling can also occur free elsewhere in the type, so the two scopes are renamed apart.
fn with_open_binders(
    ty: &Type,
    free: &std::collections::BTreeSet<crate::ccl::Name>,
    out_of_scope: &dyn Fn(&crate::ccl::Name) -> bool,
    derive: impl FnOnce(&Type, &dyn Fn(&crate::ccl::Name) -> bool) -> Result<Type, Ungeneralizable>,
) -> Result<Type, Ungeneralizable> {
    let mut renames = Vec::new();
    let apart = renamed_apart(ty, free, &mut renames);
    // A type `let`'s binder is in scope over its body; one whose definition reads out of scope
    // is out of scope through it ([`Definitions::reading_out_of_scope`]).
    let mut own = Vec::new();
    type_binders(&apart, &mut own);
    type_let_binders(&apart, &mut own);
    let out_of_scope_here = |n: &crate::ccl::Name| out_of_scope(n) && !own.contains(n);
    let generalized = closed_deep(
        &derive(
            &opened_deep(&apart, crate::ccl::Ids::Fresh),
            &out_of_scope_here,
        )?,
        crate::ccl::Ids::Fresh,
    );
    Ok(restored_names(&generalized, &renames))
}

/// `ty` with each Pi binder spelled like a name in `free` renamed to a fresh spelling, one per
/// original, so binders spelled alike stay alike; each renaming recorded in `renames` as
/// (fresh, original).
fn renamed_apart(
    ty: &Type,
    free: &std::collections::BTreeSet<crate::ccl::Name>,
    renames: &mut Vec<(crate::ccl::Name, crate::ccl::Name)>,
) -> Type {
    match ty {
        Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            capabilities,
        } if binder.names().any(|b| free.contains(b)) => {
            let fresh = binder.map_names(|b| {
                if !free.contains(b) {
                    return b.clone();
                }
                if let Some((fresh, _)) = renames.iter().find(|(_, original)| original == b) {
                    return fresh.clone();
                }
                let fresh = b.refreshed();
                renames.push((fresh.clone(), b.clone()));
                fresh
            });
            let opened = codomain_opened_as(ty, codomain, &fresh);
            let codomain = renamed_apart(&opened, free, renames);
            Type::Fun {
                codomain: Box::new(crate::ccl::subst::close_at_binder(
                    &mut Closed::default(),
                    &fresh,
                    &codomain,
                    crate::ccl::Ids::Fresh,
                )),
                binder: fresh,
                domain: Box::new(renamed_apart(domain, free, renames)),
                fun_kind: fun_kind.clone(),
                capabilities: capabilities.clone(),
            }
        }
        _ => {
            let mut out = ty.clone();
            out.walk_children_mut(|c| *c = renamed_apart(c, free, renames));
            out
        }
    }
}

/// [`renamed_apart`] undone: each binder `renames` records gets its original spelling back,
/// unless its codomain still reads that spelling free.
fn restored_names(ty: &Type, renames: &[(crate::ccl::Name, crate::ccl::Name)]) -> Type {
    if renames.is_empty() {
        return ty.clone();
    }
    match ty {
        Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            capabilities,
        } => {
            let names = binder.map_names(|b| match renames.iter().find(|(fresh, _)| fresh == b) {
                Some((_, original))
                    if !crate::ccl::subst::type_free_vars(codomain).contains(original) =>
                {
                    original.clone()
                }
                _ => b.clone(),
            });
            Type::Fun {
                binder: names,
                fun_kind: fun_kind.clone(),
                domain: Box::new(restored_names(domain, renames)),
                codomain: Box::new(restored_names(codomain, renames)),
                capabilities: capabilities.clone(),
            }
        }
        _ => {
            let mut out = ty.clone();
            out.walk_children_mut(|c| *c = restored_names(c, renames));
            out
        }
    }
}

#[allow(clippy::mutable_key_type)]
fn generalized_go(
    ty: &Type,
    out_of_scope: &dyn Fn(&crate::ccl::Name) -> bool,
    definitions: &Definitions,
    at: &str,
    cache: &mut GeneralizedCache,
) -> Result<Type, Ungeneralizable> {
    // A type `let` stays over what it holds, generalized: its binder is in scope there, and a
    // part abstracted to a parameter stops reading it, so the `let` goes where nothing reads
    // it ([`crate::ccl::ty::TypeLet::over`]). It goes inside a generic result whose bounds do
    // not read it, where the parameters are quantified outside the function.
    if let Type::Let(l) = ty {
        return Ok(
            match generalized_go(&l.body, out_of_scope, definitions, at, cache)? {
                Type::Poly(p)
                    if p.is_generalized()
                        && p.params.iter().all(|q| {
                            q.param.bound.as_ref().is_none_or(|t| {
                                !crate::ccl::subst::type_free_vars(t).contains(&l.name)
                            })
                        }) =>
                {
                    let mut held = (*p).clone();
                    held.body = l.over(p.body.clone());
                    Type::Poly(Rc::new(held))
                }
                body => l.over(body),
            },
        );
    }
    let names = |t: &Type| {
        crate::ccl::subst::type_free_vars(t)
            .into_iter()
            .any(|n| out_of_scope(&n))
    };
    let Type::Fun {
        binder,
        fun_kind,
        domain,
        codomain,
        capabilities,
    } = ty.peel_refinements()
    else {
        // A component that is a compute function is generalized on its own; a collection is its
        // data, and stays as it is.
        let mut component = |c: &Type| match c.former() {
            Type::Fun { fun_kind, .. } if !fun_kind.resolved().is_data() => {
                generalized_under(c, out_of_scope, definitions, at, cache)
            }
            _ => Ok(c.clone()),
        };
        // A record of morphisms is a product of them by label, each generalized alike.
        if let Type::Record(fields) = ty {
            return Ok(Type::Record(
                fields
                    .iter()
                    .map(|(label, c)| Ok((label.clone(), component(c)?)))
                    .collect::<Result<_, Ungeneralizable>>()?,
            ));
        }
        // A product of morphisms, the argument `zip` pairs: each component is generalized.
        if let Type::Tuple(components) = ty {
            return Ok(Type::Tuple(
                components
                    .iter()
                    .map(component)
                    .collect::<Result<_, Ungeneralizable>>()?,
            ));
        }
        return drop_facts_naming(ty, out_of_scope, at);
    };
    // A collection is not generic in its domain: the domain is its data, so a collection over
    // a domain that names the binder is a value that depends on it, which the term that builds
    // it has to state. Only a compute function is generalized.
    if fun_kind.resolved().is_data() {
        return Ok(ty.clone());
    }
    if !names(domain) {
        // A curried function receives what names the binder further in: generalize there.
        // The parameters are quantified outside the function where their bounds do not read
        // its binder, the one place Check's derivation of an application puts them.
        let inner = product_hoisted(generalized_under(
            codomain,
            out_of_scope,
            definitions,
            at,
            cache,
        )?);
        let fun = |codomain: Type| Type::Fun {
            binder: binder.clone(),
            fun_kind: fun_kind.clone(),
            domain: domain.clone(),
            codomain: Box::new(codomain),
            capabilities: capabilities.clone(),
        };
        return Ok(match inner {
            Type::Poly(p)
                if p.is_generalized()
                    && binder.names().all(|b| {
                        p.params.iter().all(|q| {
                            q.param
                                .bound
                                .as_ref()
                                .is_none_or(|t| !crate::ccl::subst::type_free_vars(t).contains(b))
                        })
                    }) =>
            {
                let mut hoisted = (*p).clone();
                hoisted.body = fun(p.body.clone());
                Type::Poly(Rc::new(hoisted))
            }
            inner => fun(inner),
        });
    }
    let mut groups: Vec<Type> = Vec::new();
    refined_parts_naming(domain, out_of_scope, definitions, &mut groups);
    quantified(ty.peel_refinements(), groups, out_of_scope, definitions, at)
}

/// A product whose components are generalized types, quantified once outside it: the form Check
/// derives for a function's result, the instantiation leaving one quantifier over the whole.
/// `ty` itself where no component is generic.
fn product_hoisted(ty: Type) -> Type {
    let is_generalized = |t: &Type| matches!(t, Type::Poly(p) if p.is_generalized());
    let mut params = Vec::new();
    let mut body = |t: &Type| match t {
        Type::Poly(p) if is_generalized(t) => {
            params.extend(p.params.iter().cloned());
            p.body.clone()
        }
        other => other.clone(),
    };
    let rebuilt = match &ty {
        Type::Tuple(cs) if cs.iter().any(is_generalized) => {
            Type::Tuple(cs.iter().map(&mut body).collect())
        }
        Type::Record(fs) if fs.iter().any(|(_, c)| is_generalized(c)) => {
            Type::Record(fs.iter().map(|(l, c)| (l.clone(), body(c))).collect())
        }
        _ => return ty,
    };
    Type::Poly(Rc::new(crate::ccl::ty::PolyType {
        subtypes: Vec::new(),
        result_barriers: Vec::new(),
        memberships: Vec::new(),
        function_kinds: Default::default(),
        capability_scheme: Default::default(),
        params,
        requires: Vec::new(),
        body: rebuilt,
    }))
}

/// `ty` quantified over `groups`, each a parameter ranging as [`part_range`] says, with the
/// value facts it still states about a binder out of scope dropped.
fn quantified(
    ty: &Type,
    groups: Vec<Type>,
    out_of_scope: &dyn Fn(&crate::ccl::Name) -> bool,
    definitions: &Definitions,
    at: &str,
) -> Result<Type, Ungeneralizable> {
    let mut params = Vec::new();
    let mut body = ty.clone();
    let mut groups = contained_first(groups, definitions);
    // The parameters are quantified outside every binder of the type, so a refinement reading
    // one of those binders stays where the binder is in scope, around its parameter.
    let mut own = Vec::new();
    type_binders(ty, &mut own);
    // The type is opened, so a predicate reads its binders by name, a dependent tuple's
    // components included.
    // A refinement reads what the type `let` binders it reads read.
    let reads_own = |r: &crate::ccl::Refinement| {
        definitions
            .reads_through(crate::ccl::subst::refinement_free_vars(r))
            .iter()
            .any(|n| own.contains(n))
    };
    for i in 0..groups.len() {
        let group = groups[i].clone();
        // A part that read out of scope only through a part abstracted before it is that part
        // refined, and takes no parameter of its own.
        if !crate::ccl::subst::type_free_vars(&group)
            .iter()
            .any(out_of_scope)
        {
            continue;
        }
        let (kind, bound) = part_range(&group, out_of_scope, &reads_own, definitions, at)?;
        // A part's refinements are read under the type `let`s at its root, and a refinement
        // staying around the parameter takes the ones it reads with it.
        let (group_lets, group_refined) = crate::ccl::ty::TypeLet::peel(&group);
        let staying_here: Vec<&crate::ccl::Refinement> = match group_refined {
            Type::Refinement(_, refinements) => refinements
                .iter()
                .filter(|r| reads_own(r) && !reads(r, out_of_scope))
                .collect(),
            _ => Vec::new(),
        };
        let staying: crate::ccl::RefinementSet = staying_here
            .iter()
            .map(|r| crate::ccl::ty::TypeLet::refinement_under(&group_lets, r))
            .collect();
        // The type's own binders the parameter's part reads, outermost first: the part is a
        // type per value of them, so the parameter is a family over them, applied to them
        // where the part stands.
        let part_reads = match group_refined {
            Type::Refinement(base, refinements) => {
                let mut names = crate::ccl::subst::type_free_vars(base);
                for r in refinements.iter().filter(|r| !staying_here.contains(r)) {
                    names.extend(crate::ccl::subst::refinement_free_vars(r));
                }
                names
            }
            other => crate::ccl::subst::type_free_vars(other),
        };
        let part_reads = definitions.reads_through(part_reads);
        let mut indices: Vec<crate::ccl::Name> = Vec::new();
        for b in &own {
            if part_reads.contains(b) && !indices.contains(b) {
                indices.push(b.clone());
            }
        }
        let param =
            crate::ccl::ty::TypeParam::generalized_family(spelling(i), bound, indices.len());
        let d = if indices.is_empty() {
            Type::Param(Rc::clone(&param))
        } else {
            let args = indices
                .iter()
                .map(|b| {
                    let mut read = crate::ccl::Expr::var(b.clone());
                    read.ty = binder_domain(&body, b)
                        .unwrap_or_else(|| unreachable!("`{b}` is a binder of the type `{body}`"));
                    crate::ccl::ty::HeldTerm::new(read)
                })
                .collect();
            Type::FamilyApp(crate::ccl::ty::FamilyApp::new(Rc::clone(&param), args))
        };
        let d = Type::refined(d, staying);
        body = abstract_deep(&body, &group, &d, definitions);
        // A later part can hold this one inside the terms it holds; it is matched as the
        // abstraction leaves it.
        for later in groups.iter_mut().skip(i + 1) {
            *later = abstract_deep(later, &group, &d, definitions);
        }
        // The part read at other values of its indices is the family applied there: an
        // application's result reads the part at the argument, `__args.0`, where the function
        // it applies reads it at its own binder.
        // The part holds the `let`s it reads while it is read at other values of its indices,
        // whose definitions can read the indices.
        let group_with_lets = definitions.holding(group.clone());
        for args in index_instances(&body, &indices, &own) {
            let args: Vec<_> = args
                .into_iter()
                .map(|a| {
                    crate::ccl::HeldTerm::new(
                        Rc::try_unwrap(a).unwrap_or_else(|a| a.clone_preserving_ids()),
                    )
                })
                .collect();
            let instance = crate::ccl::subst::discharge_binders(
                &mut Closed::default(),
                &indices,
                &group_with_lets,
                &args,
            );
            if definitions.same(&instance, &group_with_lets) {
                continue;
            }
            let at =
                crate::ccl::subst::discharge_binders(&mut Closed::default(), &indices, &d, &args);
            body = abstract_deep(&body, &instance, &at, definitions);
        }
        params.push(crate::ccl::ty::PolyParam {
            param,
            kind,
            bound_at: None,
            lower: Vec::new(),
            upper: Vec::new(),
        });
    }
    let body = drop_facts_naming(&body, out_of_scope, at)?;
    if params.is_empty() {
        return Ok(body);
    }
    Ok(Type::Poly(Rc::new(crate::ccl::ty::PolyType {
        subtypes: Vec::new(),
        result_barriers: Vec::new(),
        memberships: Vec::new(),
        function_kinds: Default::default(),
        capability_scheme: Default::default(),
        params,
        requires: Vec::new(),
        body,
    })))
}

/// The argument lists a family over `indices` may be read at in `body`: for each index, every
/// term `body` holds that reads one of the type's own binders `own` through projections only,
/// as `__args.0` does, and has the index's type. A part read at such a term is the family applied
/// there ([`quantified`]).
fn index_instances(
    body: &Type,
    indices: &[crate::ccl::Name],
    own: &[crate::ccl::Name],
) -> Vec<Vec<Rc<crate::ccl::TypedExpr>>> {
    fn own_path(e: &crate::ccl::TypedExpr, own: &[crate::ccl::Name]) -> bool {
        match &e.node {
            crate::ccl::TypedExprNode::Var(n) => own.contains(n),
            crate::ccl::TypedExprNode::Apply { function, argument } => {
                matches!(function.node, crate::ccl::TypedExprNode::Proj(_))
                    && own_path(argument, own)
            }
            _ => false,
        }
    }
    fn collect(
        e: &crate::ccl::TypedExpr,
        own: &[crate::ccl::Name],
        out: &mut Vec<crate::ccl::TypedExpr>,
    ) {
        if own_path(e, own) {
            if !out.iter().any(|o| o == e) {
                out.push(e.duplicate());
            }
            return;
        }
        e.walk_children(|c| collect(c, own, out));
    }
    // A path's root reads one of the type's own binders, so it takes the type that binder
    // states in `body`, which reads the parts already abstracted, rather than the type the
    // held copy carried.
    fn retype_root(e: &mut crate::ccl::TypedExpr, body: &Type) {
        match &mut e.node {
            crate::ccl::TypedExprNode::Var(n) => {
                if let Some(ty) = binder_domain(body, n) {
                    e.ty = ty;
                }
            }
            crate::ccl::TypedExprNode::Apply { argument, .. } => retype_root(argument, body),
            _ => {}
        }
    }
    // The paths are copies of terms `body` holds, which the instances below place in the
    // generalized type beside the originals.
    let _copy = crate::ccl::provenance::copy_frame("generalize.index_instances");
    let mut paths = Vec::new();
    body.walk_held_terms(&mut |q| collect(q, own, &mut paths));
    for path in &mut paths {
        retype_root(path, body);
    }
    let per_index: Vec<Vec<Rc<crate::ccl::TypedExpr>>> = indices
        .iter()
        .map(|b| {
            let domain = binder_domain(body, b);
            paths
                .iter()
                .filter(|p| !matches!(&p.node, crate::ccl::TypedExprNode::Var(n) if n == b))
                .filter(|p| {
                    domain
                        .as_ref()
                        .is_some_and(|d| p.ty.peel_refinements() == d.peel_refinements())
                })
                .map(|p| Rc::new(p.duplicate()))
                .collect()
        })
        .collect();
    // Every combination of one term per index.
    per_index.iter().fold(vec![Vec::new()], |lists, terms| {
        lists
            .iter()
            .flat_map(|list| {
                terms.iter().map(move |t| {
                    let mut next = list.clone();
                    next.push(Rc::clone(t));
                    next
                })
            })
            .collect()
    })
}

/// The type `ty` gives its binder `b`: a function's domain, a dependent tuple's component, or a
/// family binder's domain.
fn binder_domain(ty: &Type, b: &crate::ccl::Name) -> Option<Type> {
    match ty {
        Type::Fun {
            binder: crate::ccl::FunBinder::Whole(n),
            domain,
            ..
        } if n == b => return Some((**domain).clone()),
        Type::DepTuple(cs) | Type::Family { binders: cs, .. } => {
            if let Some((_, t)) = cs.iter().find(|(n, _)| n.as_ref() == Some(b)) {
                return Some(t.clone());
            }
        }
        _ => {}
    }
    let mut found = None;
    ty.walk_children(|c| {
        if found.is_none() {
            found = binder_domain(c, b);
        }
    });
    found
}

/// `groups` ordered so that each comes after every other it contains, as a nested type or as
/// its base with a subset of its refinements ([`abstract_go`]): a part is quantified once,
/// and a part holding it reads its parameter.
fn contained_first(mut groups: Vec<Type>, definitions: &Definitions) -> Vec<Type> {
    let contains = |outer: &Type, inner: &Type| {
        let mut replaced = false;
        abstract_go(outer, inner, &Type::Hole, definitions, &mut replaced);
        !definitions.same(outer, inner) && replaced
    };
    let mut ordered = Vec::with_capacity(groups.len());
    while !groups.is_empty() {
        let next = groups
            .iter()
            .position(|g| !groups.iter().any(|h| contains(g, h)))
            .unwrap_or(0);
        ordered.push(groups.remove(next));
    }
    ordered
}

/// What a part a type is generalized over ranges over, and the bound its parameter states: a
/// refined type's base with the refinements that read nothing out of scope, or, where that base
/// is a sum's witness read through a term out of scope, the witness's kind, bounded only where
/// that kind is `SubtypesOf`. A parameter with no bound is below nothing but itself, which is
/// all a body generic in the choice of a sum's domain needs; instantiation replaces it before
/// operator conversion reads an extent off it.
///
/// A part whose base still names a binder out of scope does not generalize
/// (`src/ccl/design/type-parameters.md`, "Generalized types").
fn part_range(
    group: &Type,
    out_of_scope: &dyn Fn(&crate::ccl::Name) -> bool,
    reads_own: &dyn Fn(&crate::ccl::Refinement) -> bool,
    definitions: &Definitions,
    at: &str,
) -> Result<(crate::ccl::ty::TypeKind, Option<Type>), Ungeneralizable> {
    // A part's refinements are read under the type `let`s at its root, and its base holds the
    // ones it reads.
    let (lets, refined) = crate::ccl::ty::TypeLet::peel(group);
    let base = match refined {
        Type::Refinement(..) => crate::ccl::ty::TypeLet::innermost_each(
            &lets,
            refinements_in_scope(refined, out_of_scope, reads_own),
        ),
        _ => group.clone(),
    };
    if let Type::CollectionProjection(p) = base.former() {
        let kind = p
            .witness()
            .map(|w| w.type_kind())
            .unwrap_or(crate::ccl::ty::TypeKind::Type);
        // A candidate naming a binder out of scope is bounded as a part is: by its base, without
        // the refinements that name the binder.
        let in_scope = |c: &Type| -> Result<Type, Ungeneralizable> {
            if !crate::ccl::subst::type_free_vars(c)
                .iter()
                .any(out_of_scope)
            {
                return Ok(c.clone());
            }
            let base = refinements_in_scope(c, out_of_scope, reads_own);
            if crate::ccl::subst::type_free_vars(&base)
                .iter()
                .any(out_of_scope)
            {
                return Err(Ungeneralizable(format!(
                    "`{at}`'s type reads `{group}`, whose candidate `{c}` still names a binder \
                     out of scope once its refinements naming it are dropped"
                )));
            }
            Ok(closed_deep(
                &definitions.holding(base),
                crate::ccl::Ids::Fresh,
            ))
        };
        let kind = match kind {
            crate::ccl::ty::TypeKind::Enumerated(candidates) => {
                let mut kept: Vec<Type> = Vec::with_capacity(candidates.len());
                for c in &candidates {
                    let c = in_scope(c)?;
                    if !kept.contains(&c) {
                        kept.push(c);
                    }
                }
                crate::ccl::ty::TypeKind::Enumerated(kept)
            }
            crate::ccl::ty::TypeKind::SubtypesOf(b) => {
                crate::ccl::ty::TypeKind::SubtypesOf(Box::new(in_scope(&b)?))
            }
            other => other,
        };
        let bound = match &kind {
            crate::ccl::ty::TypeKind::SubtypesOf(b) => Some((**b).clone()),
            _ => None,
        };
        return Ok((kind, bound));
    }
    if crate::ccl::subst::type_free_vars(&base)
        .iter()
        .any(out_of_scope)
    {
        return Err(Ungeneralizable(format!(
            "`{at}`'s type reads `{group}`, whose base `{base}` still names a binder out of \
             scope: no bound states it once the binder is out of scope"
        )));
    }
    // Stated closed: closing the quantified type ([`generalized`]) rebuilds the kind's copy of
    // the bound but not the parameter's, which would keep terms no tree holds.
    let bound = closed_deep(&definitions.holding(base), crate::ccl::Ids::Fresh);
    Ok((
        crate::ccl::ty::TypeKind::SubtypesOf(Box::new(bound.clone())),
        Some(bound),
    ))
}

fn spelling(i: usize) -> String {
    match i {
        0 => "D".to_string(),
        _ => format!("D{i}"),
    }
}

/// The refined types in `ty` whose own refinements read a binder `out_of_scope` reports, each
/// once, innermost first: a part inside another is quantified first, so the outer one's bound
/// reads the inner one's parameter, and the inner one's other occurrences are abstracted too.
fn refined_parts_naming(
    ty: &Type,
    out_of_scope: &dyn Fn(&crate::ccl::Name) -> bool,
    definitions: &Definitions,
    out: &mut Vec<Type>,
) {
    let names = match ty {
        Type::Refinement(_, refinements) => refinements.iter().any(|r| reads(r, out_of_scope)),
        Type::CollectionProjection(_) => crate::ccl::subst::type_free_vars(ty)
            .iter()
            .any(out_of_scope),
        _ => false,
    };
    if !matches!(ty, Type::CollectionProjection(_)) {
        ty.walk_children(|c| refined_parts_naming(c, out_of_scope, definitions, out));
    }
    if names && !out.iter().any(|g| definitions.same(g, ty)) {
        out.push(ty.clone());
    }
}

fn reads(r: &crate::ccl::Refinement, out_of_scope: &dyn Fn(&crate::ccl::Name) -> bool) -> bool {
    crate::ccl::subst::refinement_free_vars(r)
        .iter()
        .any(out_of_scope)
}

/// `ty`, a refined type, with only the refinements that read no binder `out_of_scope` reports
/// and none of the type's own (`reads_own`). A refinement that reads one keeps its top-level
/// `and` conjuncts that read none: a comprehension joins its guards into one conjunction
/// (`comprehension::run`).
fn refinements_in_scope(
    ty: &Type,
    out_of_scope: &dyn Fn(&crate::ccl::Name) -> bool,
    reads_own: &dyn Fn(&crate::ccl::Refinement) -> bool,
) -> Type {
    fn conjuncts_in_scope(
        e: &crate::ccl::Expr,
        out_of_scope: &dyn Fn(&crate::ccl::Name) -> bool,
        reads_own: &dyn Fn(&crate::ccl::Refinement) -> bool,
        out: &mut Vec<crate::ccl::Refinement>,
    ) {
        use crate::ccl::{BinOpKind, LogicKind, TypedExprNode};
        if let TypedExprNode::BinOp {
            left,
            op: BinOpKind::BoolLogic(LogicKind::And),
            right,
            ..
        } = &e.node
        {
            conjuncts_in_scope(left, out_of_scope, reads_own, out);
            conjuncts_in_scope(right, out_of_scope, reads_own, out);
            return;
        }
        let conjunct =
            crate::ccl::Refinement::born(crate::ccl::ty::HeldTerm::new(e.clone_preserving_ids()));
        if !reads(&conjunct, out_of_scope) && !reads_own(&conjunct) {
            out.push(conjunct);
        }
    }
    // The type `let`s around the part stay around what is kept of it.
    let (lets, ty) = crate::ccl::ty::TypeLet::peel(ty);
    let Type::Refinement(base, refinements) = ty else {
        unreachable!("a part found by refined_parts_naming is refined")
    };
    let mut kept = Vec::new();
    for r in refinements.iter() {
        if reads(r, out_of_scope) || reads_own(r) {
            conjuncts_in_scope(&r.predicate, out_of_scope, reads_own, &mut kept);
        } else {
            kept.push(r.clone());
        }
    }
    crate::ccl::ty::TypeLet::innermost_each(
        &lets,
        Type::refined((**base).clone(), kept.into_iter().collect()),
    )
}

/// `ty` with `group` replaced by `d`, and a refinement of `group`'s base that holds all of
/// `group`'s refinements by `d` refined by the rest, in held annotations as well.
/// Held `Cast` computations transport their values and retain their filters.
///
/// The generalized type is a new type beside the ones that keep the held terms as they were,
/// so the terms it rewrites are derived ones, minted under the caller's recording.
fn abstract_deep(ty: &Type, group: &Type, d: &Type, definitions: &Definitions) -> Type {
    let mut out = ty.clone();
    abstract_type(
        &mut out,
        group,
        d,
        &crate::ccl::ccl_utils::PredMemo::default(),
        definitions,
    );
    out
}

/// [`abstract_deep`] in place, answering whether it replaced anything. Reported rather than read
/// off the result: a type compares a Σ's binder by identity, not by its candidates, so a rewrite
/// of a candidate leaves the type equal to what it was, and equality ignores annotations inside
/// held terms.
///
/// `memo` is shared by the whole walk, as [`substitute`]'s is, so a held term reached through
/// many type slots is rewritten once.
fn abstract_type(
    ty: &mut Type,
    group: &Type,
    d: &Type,
    memo: &crate::ccl::ccl_utils::PredMemo,
    definitions: &Definitions,
) -> bool {
    let mut changed = false;
    *ty = abstract_go(ty, group, d, definitions, &mut changed);
    changed |= crate::ccl::ccl_utils::walk_held_terms_mut(ty, memo, &(), &mut |term, memo| {
        abstract_held_term(term, group, d, memo, definitions)
    });
    changed
}

fn abstract_held_term(
    term: &mut crate::ccl::Expr,
    group: &Type,
    d: &Type,
    memo: &crate::ccl::ccl_utils::PredMemo,
    definitions: &Definitions,
) -> bool {
    if let crate::ccl::TypedExprNode::Cast { value, target } = &mut term.node {
        let mut changed = abstract_held_term(value, group, d, memo, definitions);
        // A target's predicates define its filter. Rewrite their annotations, then derive
        // both stored types from the transported value instead of abstracting the filter.
        changed |=
            crate::ccl::ccl_utils::walk_held_terms_mut(target, memo, &(), &mut |held, memo| {
                abstract_held_term(held, group, d, memo, definitions)
            });
        let (born, result) = crate::ccl::ccl_utils::canonical_cast_types(
            &mut Closed::default(),
            target,
            &value.ty,
            value.ty.clone(),
        );
        changed |= term.ty != result || *target != born;
        term.ty = result;
        *target = born;
        if let Some(annotation) = &mut term.user_annotation {
            changed |= abstract_type(annotation, group, d, memo, definitions);
        }
        return changed;
    }
    let mut changed = false;
    term.walk_type_slots_mut(|ty| changed |= abstract_type(ty, group, d, memo, definitions));
    term.walk_children_mut(|child| {
        changed |= abstract_held_term(child, group, d, memo, definitions);
    });
    changed
}

/// `ty` with `group` replaced by `d` ([`abstract_deep`] outside the terms `ty` holds), setting
/// `replaced` where it replaced anything.
fn abstract_go(
    ty: &Type,
    group: &Type,
    d: &Type,
    definitions: &Definitions,
    replaced: &mut bool,
) -> Type {
    if definitions.same(ty, group) {
        *replaced = true;
        return d.clone();
    }
    // A type `let` around a refined part is read through: the part's refinements are its body's.
    let (lets, under) = crate::ccl::ty::TypeLet::peel(ty);
    if let (Type::Refinement(base, refinements), Type::Refinement(gbase, grefinements)) =
        (under, group)
        && definitions.same(base, gbase)
        && grefinements.iter().all(|g| {
            refinements
                .iter()
                .any(|r| definitions.same_refinement(r, g))
        })
    {
        let rest: crate::ccl::RefinementSet = refinements
            .iter()
            .filter(|r| {
                !grefinements
                    .iter()
                    .any(|g| definitions.same_refinement(g, r))
            })
            .cloned()
            .collect();
        *replaced = true;
        return crate::ccl::ty::TypeLet::rewrap(&lets, Type::refined(d.clone(), rest));
    }
    // The type is abstracted opened, its dependent tuples reading their components by name;
    // closing it again ([`closed_deep`]) makes a tuple whose components read none plain.
    let mut out = ty.clone();
    out.walk_children_mut(|c| *c = abstract_go(c, group, d, definitions, replaced));
    out
}

/// `ty`, a dependent tuple a rewrite may have left with no component reading an earlier one,
/// as the plain tuple it then is ([`Type::dep_tuple`]).
fn renormalized(ty: Type) -> Type {
    match ty {
        Type::DepTuple(components) => Type::dep_tuple(components),
        other => other,
    }
}

/// `ty` without the refinements that read a binder `out_of_scope` reports, where each is a fact
/// about a value.
///
/// [`Ungeneralizable`] where such a refinement sits on a collection's domain, which is data
/// ([`generalized`]).
fn drop_facts_naming(
    ty: &Type,
    out_of_scope: &dyn Fn(&crate::ccl::Name) -> bool,
    at: &str,
) -> Result<Type, Ungeneralizable> {
    fn go(
        ty: &Type,
        on_domain: bool,
        out_of_scope: &dyn Fn(&crate::ccl::Name) -> bool,
        at: &str,
        whole: &Type,
    ) -> Result<Type, Ungeneralizable> {
        Ok(match ty {
            Type::Refinement(base, refinements) => {
                let (naming, kept): (Vec<_>, Vec<_>) = refinements
                    .iter()
                    .cloned()
                    .partition(|r| reads(r, out_of_scope));
                if on_domain && !naming.is_empty() {
                    return Err(Ungeneralizable(format!(
                        "`{at}`'s type `{whole}` reads a binder no term binder around it binds, \
                         in a collection's domain its input does not determine: the dependence \
                         is on a value, which the morphism's input has to carry"
                    )));
                }
                Type::refined(
                    go(base, false, out_of_scope, at, whole)?,
                    kept.into_iter().collect(),
                )
            }
            // A type `let` stands where its body does: around a collection's domain, its body
            // is that domain.
            Type::Let(l) => {
                let mut held = (**l).clone();
                held.body = go(&l.body, on_domain, out_of_scope, at, whole)?;
                Type::Let(Rc::new(held))
            }
            Type::Fun {
                binder,
                fun_kind,
                domain,
                codomain,
                capabilities,
            } => Type::Fun {
                binder: binder.clone(),
                fun_kind: fun_kind.clone(),
                domain: Box::new(go(
                    domain,
                    fun_kind.resolved().is_data(),
                    out_of_scope,
                    at,
                    whole,
                )?),
                codomain: Box::new(go(codomain, false, out_of_scope, at, whole)?),
                capabilities: capabilities.clone(),
            },
            _ => {
                let mut out = ty.clone();
                let mut failed = None;
                out.walk_children_mut(|c| match go(c, false, out_of_scope, at, whole) {
                    Ok(t) => *c = t,
                    Err(e) => failed = failed.take().or(Some(e)),
                });
                if let Some(e) = failed {
                    return Err(e);
                }
                renormalized(out)
            }
        })
    }
    go(ty, false, out_of_scope, at, ty)
}

/// Wrap every type in `root` that reads a generalized parameter no `Poly` in it binds back into one
/// over those parameters.
///
/// A pass that reads a generic type's structure sees its body, the parameters standing for
/// any type ([`opened`], [`Type::domain`], [`Type::codomain`]), and the types it builds from
/// those parts read the parameters outside their `Poly`. A morphism built from such parts is
/// generic in them the same way, so it is quantified over them again.
pub(crate) fn close_free_params(root: &mut crate::ccl::Expr) {
    // A parameter whose `Poly` a pass replaced is declared again from its own bound
    // (`close_go`), so a tree declaring none can still read one.
    let mut declared = HashMap::new();
    collect_params(root, &mut declared);
    close_go(root, &declared);
}

fn collect_params(e: &crate::ccl::Expr, out: &mut HashMap<TypeParamId, crate::ccl::ty::PolyParam>) {
    fn in_type(t: &Type, out: &mut HashMap<TypeParamId, crate::ccl::ty::PolyParam>) {
        if let Type::Poly(p) = t {
            for q in &p.params {
                if q.param.generalized {
                    out.entry(q.param.id).or_insert_with(|| q.clone());
                }
            }
        }
        t.walk_children(|c| in_type(c, out));
    }
    e.walk_type_slots(|t| in_type(t, out));
    e.walk_children(|c| collect_params(c, out));
}

fn close_go(e: &mut crate::ccl::Expr, declared: &HashMap<TypeParamId, crate::ccl::ty::PolyParam>) {
    // Every type slot, the node's type and the slots beside it: a `let` binder states its
    // definition's morphism, and a nested `Transact`'s domain the pair its writers take.
    e.walk_type_slots_mut(|ty| close_type(ty, declared));
    e.walk_children_mut(|c| close_go(c, declared));
}

/// `ty` quantified over the generalized parameters it reads that no `Poly` in it binds.
fn close_type(ty: &mut Type, declared: &HashMap<TypeParamId, crate::ccl::ty::PolyParam>) {
    let free = free_params(ty);
    if free.is_empty() {
        return;
    }
    // A parameter whose `Poly` a pass replaced is declared again from its own bound.
    let params: Vec<_> = free
        .iter()
        .map(|p| {
            declared
                .get(&p.id)
                .cloned()
                .unwrap_or_else(|| crate::ccl::ty::PolyParam {
                    param: Rc::clone(p),
                    kind: match &p.bound {
                        Some(b) => crate::ccl::ty::TypeKind::SubtypesOf(Box::new(b.clone())),
                        None => crate::ccl::ty::TypeKind::Type,
                    },
                    bound_at: None,
                    lower: Vec::new(),
                    upper: Vec::new(),
                })
        })
        .collect();
    *ty = match &*ty {
        Type::Poly(p) if p.is_generalized() => {
            let mut inner = (**p).clone();
            inner.params.extend(params);
            Type::Poly(Rc::new(inner))
        }
        other => Type::Poly(Rc::new(crate::ccl::ty::PolyType {
            subtypes: Vec::new(),
            result_barriers: Vec::new(),
            memberships: Vec::new(),
            function_kinds: Default::default(),
            capability_scheme: Default::default(),
            params,
            requires: Vec::new(),
            body: other.clone(),
        })),
    };
}

/// `p` with each of its parameters in `avoid` replaced by a fresh one of the same spelling and
/// bound, the parameters after it and the body reading the fresh one.
fn params_renamed_apart(
    p: &Rc<crate::ccl::ty::PolyType>,
    avoid: &[TypeParamId],
) -> Rc<crate::ccl::ty::PolyType> {
    if !p.params.iter().any(|q| avoid.contains(&q.param.id)) {
        return Rc::clone(p);
    }
    let mut fresh: HashMap<TypeParamId, Instance> = HashMap::new();
    let params = p
        .params
        .iter()
        .map(|q| {
            let bound = q.param.bound.as_ref().map(|b| substitute(b, &fresh));
            let param = crate::ccl::ty::TypeParam::generalized_family(
                q.param.spelling.clone(),
                bound.clone(),
                q.param.arity,
            );
            fresh.insert(q.param.id, Instance::Param(Rc::clone(&param)));
            crate::ccl::ty::PolyParam {
                param,
                kind: match bound {
                    Some(b) => crate::ccl::ty::TypeKind::SubtypesOf(Box::new(b)),
                    None => q.kind.clone(),
                },
                bound_at: q.bound_at,
                lower: q
                    .lower
                    .iter()
                    .map(|(t, at)| (substitute(t, &fresh), *at))
                    .collect(),
                upper: q
                    .upper
                    .iter()
                    .map(|(t, at)| (substitute(t, &fresh), *at))
                    .collect(),
            }
        })
        .collect();
    Rc::new(crate::ccl::ty::PolyType {
        function_kinds: p.map_function_kind_types(|t| substitute(t, &fresh)),
        capability_scheme: p.capability_scheme.map_types(|t| substitute(t, &fresh)),
        memberships: p
            .memberships
            .iter()
            .map(|r| r.map_types(|t| substitute(t, &fresh)))
            .collect(),
        subtypes: p
            .subtypes
            .iter()
            .map(|r| r.map_types(|t| substitute(t, &fresh)))
            .collect(),
        result_barriers: p
            .result_barriers
            .iter()
            .map(|check| {
                let Instance::Param(parameter) = &fresh[&check.parameter] else {
                    unreachable!("renaming preserves a checked result's declaration")
                };
                crate::ccl::ty::ResultBarrier {
                    parameter: parameter.id,
                    private: check.private.clone(),
                }
            })
            .collect(),
        params,
        requires: p.requires.clone(),
        body: substitute(&p.body, &fresh),
    })
}

/// The generalized parameters `ty` reads that no `Poly` in it binds, in first-occurrence order.
pub(crate) fn free_params(ty: &Type) -> Vec<Rc<crate::ccl::ty::TypeParam>> {
    fn go(ty: &Type, bound: &mut Vec<TypeParamId>, out: &mut Vec<Rc<crate::ccl::ty::TypeParam>>) {
        match ty {
            Type::Param(p)
                if p.generalized && !bound.contains(&p.id) && !out.iter().any(|q| q.id == p.id) =>
            {
                out.push(Rc::clone(p));
            }
            Type::FamilyApp(app)
                if !bound.contains(&app.param.id) && !out.iter().any(|q| q.id == app.param.id) =>
            {
                out.push(Rc::clone(&app.param));
            }
            Type::Poly(p) => {
                let depth = bound.len();
                bound.extend(p.params.iter().map(|q| q.param.id));
                go(&p.body, bound, out);
                bound.truncate(depth);
            }
            _ => ty.walk_children(|c| go(c, bound, out)),
        }
    }
    let mut out = Vec::new();
    go(ty, &mut Vec::new(), &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::{
        BaseType, BinOpKind, CompareKind, Expr, FunKind, Lit, LogicKind, Name, Refinement,
    };

    #[rstest::rstest]
    #[case(1)]
    #[case(2)]
    fn a_held_cast_is_rebuilt_from_its_value_and_keeps_its_filter(#[case] filters: usize) {
        let int = Type::Base(BaseType::Int);
        let above_outer = Expr::binop(
            Expr::var(Name::elem()).with_ty(int.clone()),
            BinOpKind::Compare(CompareKind::Greater),
            Expr::var("outer").with_ty(int.clone()),
        )
        .with_ty(Type::Base(BaseType::Bool));
        let group = Type::refined_one(
            int.clone(),
            Refinement::born(crate::ccl::ty::HeldTerm::new(above_outer)),
        );
        let source_ty = Type::data_fun(group.clone(), Type::Base(BaseType::Bool));
        let mut value = Expr::var("g").with_ty(source_ty.clone());
        for limit in 0..filters {
            let predicate = Expr::binop(
                Expr::var(Name::elem()).with_ty(value.ty.domain().unwrap()),
                BinOpKind::Compare(CompareKind::Greater),
                Expr::lit(Lit::Int(limit as i64)).with_ty(int.clone()),
            )
            .with_ty(Type::Base(BaseType::Bool));
            let target = Type::data_fun(
                Type::refined_one(
                    int.clone(),
                    Refinement::born(crate::ccl::ty::HeldTerm::new(predicate)),
                ),
                Type::Base(BaseType::Bool),
            );
            let result = crate::ccl::ccl_utils::canonical_cast_ty(
                &mut Closed::default(),
                &target,
                Some(&value.ty),
                value.ty.clone(),
            );
            value = Expr::cast(value, target).with_ty(result);
        }
        let held = Expr::lambda("g", crate::ccl::Occurrence::mint(), source_ty, value);
        crate::ccl::infer::check_against_std(&held).unwrap();
        let mut ty = Type::FamilyApp(crate::ccl::ty::FamilyApp::new(
            crate::ccl::ty::TypeParam::generalized_family("F".to_owned(), None, 1),
            vec![crate::ccl::HeldTerm::new(held)],
        ));
        let d = Type::Param(crate::ccl::ty::TypeParam::generalized_family(
            "D".to_owned(),
            Some(int),
            0,
        ));
        assert!(abstract_type(
            &mut ty,
            &group,
            &d,
            &crate::ccl::ccl_utils::PredMemo::default(),
            &Definitions::default(),
        ));
        assert!(!crate::ccl::subst::type_free_vars(&ty).contains(&Name::from("outer")));
        let Type::FamilyApp(app) = &ty else {
            unreachable!()
        };
        let held = &app.args[0].term;
        let crate::ccl::TypedExprNode::Lambda { params, body } = &held.node else {
            unreachable!()
        };
        let param = &params[0];
        let crate::ccl::TypedExprNode::Cast { target, .. } = &body.node else {
            unreachable!()
        };
        assert_eq!(param.ty.domain().unwrap(), d);
        assert_eq!(target.domain().unwrap().refinements().len(), 1);
        assert_eq!(body.ty.domain().unwrap().refinements().len(), filters);
        crate::ccl::infer::check_against_std(held).unwrap();
    }

    #[test]
    fn parameter_list_binders_round_trip_through_name_form() {
        let int = Type::Base(BaseType::Int);
        let result = Type::refined_one(
            int.clone(),
            Refinement::born(crate::ccl::ty::HeldTerm::new(
                Expr::binop(
                    Expr::var(Name::elem()).with_ty(int.clone()),
                    BinOpKind::Compare(CompareKind::GreaterOrEq),
                    Expr::var("a").with_ty(int.clone()),
                )
                .with_ty(Type::Base(BaseType::Bool)),
            )),
        );
        let ty = Type::fun_of_params(
            vec![(Name::from("a"), int.clone()), (Name::from("b"), int)],
            result,
            FunKind::Compute,
        );
        let named = opened_deep(&ty, crate::ccl::Ids::Fresh);
        let Type::Fun { codomain, .. } = &named else {
            unreachable!()
        };
        assert!(crate::ccl::subst::type_free_vars(codomain).contains(&Name::from("a")));
        assert_eq!(closed_deep(&named, crate::ccl::Ids::Fresh), ty);
        let mut binders = Vec::new();
        type_binders(&ty, &mut binders);
        assert_eq!(binders, vec![Name::from("a"), Name::from("b")]);
    }

    /// A comprehension joins its guards into one conjunction, so a guard reading a binder out of
    /// scope leaves its siblings in the bound: `{Int | __elem < 4 and __elem > i}` with `i` out of
    /// scope is bounded by `{Int | __elem < 4}`.
    #[test]
    fn a_bound_keeps_the_conjuncts_that_read_nothing_out_of_scope() {
        let int = Type::Base(BaseType::Int);
        let bool_ty = Type::Base(BaseType::Bool);
        let elem = || Expr::var(Name::elem()).with_ty(int.clone());
        let compare = |kind, rhs: Expr| {
            Expr::binop(elem(), BinOpKind::Compare(kind), rhs).with_ty(bool_ty.clone())
        };
        let below_four = compare(
            CompareKind::Less,
            Expr::lit(Lit::Int(4)).with_ty(int.clone()),
        );
        let above_i = compare(CompareKind::Greater, Expr::var("i").with_ty(int.clone()));
        let both = Expr::binop(
            below_four.duplicate(),
            BinOpKind::BoolLogic(LogicKind::And),
            above_i,
        )
        .with_ty(bool_ty.clone());
        let part = Type::refined_one(
            int.clone(),
            Refinement::born(crate::ccl::ty::HeldTerm::new(both)),
        );
        let i = Name::from("i");
        assert_eq!(
            refinements_in_scope(&part, &|n| *n == i, &|_| false),
            Type::refined_one(
                int,
                Refinement::born(crate::ccl::ty::HeldTerm::new(below_four))
            ),
        );
    }

    /// One cache serves every node of the walk, and nodes sit under different binders: a type
    /// generalized where `k` is in scope stays as it is, and the same type where `k` is out of
    /// scope is generalized, the first answer notwithstanding.
    #[test]
    #[allow(clippy::mutable_key_type)]
    fn the_cache_answers_per_set_of_names_out_of_scope() {
        let int = Type::Base(BaseType::Int);
        let above_k = Expr::binop(
            Expr::var(Name::elem()).with_ty(int.clone()),
            BinOpKind::Compare(CompareKind::Greater),
            Expr::var("k").with_ty(int.clone()),
        )
        .with_ty(Type::Base(BaseType::Bool));
        let ty = Type::fun(
            Type::refined_one(
                int.clone(),
                Refinement::born(crate::ccl::ty::HeldTerm::new(above_k)),
            ),
            int,
        );
        let k = Name::from("k");
        let mut cache = HashMap::new();
        let in_scope = generalized(&ty, &|_| false, "f", &mut cache).unwrap();
        assert_eq!(in_scope, ty);
        let out_of_scope = generalized(&ty, &|n| *n == k, "f", &mut cache).unwrap();
        assert!(
            matches!(&out_of_scope, Type::Poly(p) if p.is_generalized()),
            "expected a generalized type, got {out_of_scope}"
        );
    }

    /// `((𝑘 : σ₁(𝑟)) ⤇ (σ₁(𝑘 ▷ 𝑟) ⤇ Int)) ⇒ ((𝑘 : σ₁(𝑟)) × σ₁(𝑘 ▷ 𝑟) ⤇ Int)`: `uncurry`'s type
    /// over the rows of `𝑟`, each with domains of its own, its binder spelled `k`.
    fn uncurry_over_rows_of(r: &str, k: &str) -> Type {
        let projected = |term: Expr| {
            Type::CollectionProjection(crate::ccl::ty::CollectionProjection::witness_at(
                crate::ccl::HeldTerm::new(term),
                0,
            ))
        };
        let k = Name::from(k);
        let row_of = || projected(Expr::var(r));
        let inner_of = || projected(Expr::apply(Expr::var(k.clone()), Expr::var(r)));
        let int = Type::Base(BaseType::Int);
        let curried = Type::pi_kinded(
            k.clone(),
            row_of(),
            Type::pi_kinded(
                Name::from("j"),
                inner_of(),
                int.clone(),
                FunKind::Data(None),
            ),
            FunKind::Data(None),
        );
        let flat = Type::pi_kinded(
            Name::from("p"),
            Type::dep_tuple(vec![
                (Some(k.clone()), row_of()),
                (Some(Name::from("j")), inner_of()),
            ]),
            int,
            FunKind::Data(None),
        );
        Type::pi_kinded(Name::from("g"), curried, flat, FunKind::Compute)
    }

    #[test]
    fn a_constructor_retains_the_family_between_nested_collection_domains() {
        let rows = uncurry_over_rows_of("rows", "k").domain().unwrap();
        let ty = Type::fun(
            rows.clone(),
            crate::ccl::ccl_utils::tap_variant_ty(rows.clone()),
        );
        let generic =
            constructor_generalized(&ty, &|n| *n == Name::from("rows"), &Definitions::default())
                .unwrap();
        let Type::Poly(poly) = &generic else {
            panic!("the constructor's payload reads `rows`: {generic}")
        };
        let arities: Vec<_> = poly.params.iter().map(|p| p.param.arity).collect();
        assert_eq!(arities, vec![0, 1], "{generic}");
        assert!(crate::ccl::subst::type_free_vars(&generic).is_empty());
        assert_eq!(instantiate(&generic, &rows), ty);
    }

    /// A part reading the type's own binder generalizes to a family applied to it, and a use
    /// instantiates the family at the binder of the type it is handed, keeping the tuple
    /// dependent.
    #[test]
    fn a_part_reading_the_types_binder_is_a_family_instantiated_at_it() {
        let uncurry = uncurry_over_rows_of("xss", "k");
        let out_of_scope = |n: &Name| *n == Name::from("xss");
        let generic = generalized(&uncurry, &out_of_scope, "uncurry", &mut HashMap::new()).unwrap();
        let Type::Poly(poly) = &generic else {
            panic!("the type reads `xss`, so it is generic: {generic}")
        };
        let arities: Vec<usize> = poly.params.iter().map(|p| p.param.arity).collect();
        assert_eq!(arities, vec![0, 1], "{generic}");
        assert!(
            crate::ccl::subst::type_free_vars(&generic).is_empty(),
            "{generic}"
        );
        // Handed a function whose binder is spelled apart from the type's, the family is read
        // at the type's own binder.
        let incoming = uncurry_over_rows_of("row", "i")
            .domain()
            .unwrap_or_else(|| unreachable!("a function"));
        assert_eq!(
            instantiate(&generic, &incoming),
            uncurry_over_rows_of("row", "k")
        );
    }
}
