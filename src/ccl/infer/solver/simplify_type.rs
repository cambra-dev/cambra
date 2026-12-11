//! Type simplification: polar co-occurrence analysis.
//!
//! [`simplify_type`] sits between [`super::compact::compact_type`] and
//! [`super::coalesce::coalesce_compact`], merging or dropping inference
//! variables that carry no information (polar-only, co-occurring, or
//! atom-absorbed). It operates on the shared [`CompactGraph`] currency
//! defined in [`super::compact`].
//!
//! Named `simplify_type` to distinguish it from the top-level
//! [`crate::ccl::simplify`] pass, which operates on the AST.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::ccl::InferVarId;

use super::compact::{
    AtomKey, CompactFun, CompactGraph, CompactType, CompactTypeKind, CompactVariant, CompactWitness,
};

// ---------------------------------------------------------------------------
// Type simplification: co-occurrence analysis
// ---------------------------------------------------------------------------

/// An item that can appear in a co-occurrence set during [`simplify_type`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum CoOccItem {
    Var(InferVarId),
    Atom(AtomKey),
}

/// Rewrite variable identities in a [`CompactGraph`] by polar co-occurrence.
///
/// Concrete contributions and position refinements survive variable elimination.
/// [`simplify_reconstruct`] preserves them while applying `var_subst`.
/// The four elimination/merge rules are specified in
/// `src/ccl/design/type-inference.md`, "Simplification".
///
/// Recursive variables must not merge with non-recursive ones, though the current
/// solver does not supply recursive types for that path.
pub fn simplify_type(cty: CompactGraph) -> CompactGraph {
    simplify_type_pinning(cty, &BTreeSet::new())
}

/// Simplify a type being materialized, retaining variable identity where no concrete type
/// reached a position. Dropping every variable there would make coalescing mint an unrelated
/// placeholder at each read, so the annotation check could not recognize one undetermined
/// variable across its uses.
pub fn simplify_type_for_resolution(mut cty: CompactGraph) -> CompactGraph {
    fn collect(ct: &mut CompactType, pinned: &mut BTreeSet<InferVarId>) {
        if ct.refinements.is_none() {
            pinned.extend(ct.vars.iter().copied());
        }
        super::compact::for_each_child(ct, true, &mut |child, _| {
            collect(child, pinned);
            Some(())
        });
    }
    let mut pinned = BTreeSet::new();
    collect(&mut cty.term, &mut pinned);
    for bound in cty.rec_vars.values_mut() {
        collect(bound, &mut pinned);
    }
    simplify_type_pinning(cty, &pinned)
}

/// [`simplify_type`], keeping every variable in `pinned`: neither polar-only
/// elimination nor atomic absorption drops one, though another variable may still
/// merge into it.
///
/// For a reading in which a variable carries information the term does not show.
/// A trait requirement on a variable is such information, and a variable that
/// occurs at one polarity of the term may be what links it to the requirement
/// (`super::display`).
pub fn simplify_type_pinning(cty: CompactGraph, pinned: &BTreeSet<InferVarId>) -> CompactGraph {
    // A variable a pinned one merges into stands for it, so it is pinned too.
    let mut pinned = pinned.clone();
    // All variable UIDs encountered during the walk.
    let mut all_vars: BTreeSet<InferVarId> = cty.rec_vars.keys().cloned().collect();
    // Guards against re-entering a rec-var bound during analysis.
    let mut rec_processed: BTreeSet<InferVarId> = BTreeSet::new();
    // co_occurrences[(pol, uid)] = set of items that ALWAYS co-occur with uid at polarity pol.
    let mut co_occurrences: HashMap<(bool, InferVarId), std::rc::Rc<HashSet<CoOccItem>>> =
        HashMap::new();
    // The variables of each data function's domain, an invariant position.
    let mut invariant_sites: Vec<BTreeSet<InferVarId>> = Vec::new();

    // Phase 1: analysis — walk the term, collecting co-occurrence sets.
    simplify_analyze(
        &[&cty.term],
        true,
        &cty.rec_vars,
        &mut all_vars,
        &mut rec_processed,
        &mut co_occurrences,
        &mut invariant_sites,
    );

    // Phase 2: decision — determine substitutions.
    let mut var_subst: HashMap<InferVarId, Option<InferVarId>> = HashMap::new();

    // The variables standing at one invariant position are one type, and merge into one. A
    // group standing at one invariant position and nowhere else relates nothing, so it goes as
    // a polar-only variable does; any other stands at both polarities and stays.
    for group in invariant_groups(&invariant_sites) {
        let rep = *group.first().expect("a group holds a variable");
        let sites = invariant_sites
            .iter()
            .filter(|site| group.iter().any(|v| site.contains(v)))
            .count();
        let alone = sites == 1
            && !group.iter().any(|v| {
                pinned.contains(v)
                    || cty.rec_vars.contains_key(v)
                    || outside_invariant_sites(&cty.term, *v)
            });
        for &v in &group {
            if alone {
                var_subst.insert(v, None);
            } else if v != rep {
                var_subst.insert(v, Some(rep));
            }
        }
        if !alone {
            pinned.insert(rep);
        }
    }

    // Eliminate polar-only non-recursive variables.
    for &v in &all_vars {
        // A variable an invariant site merged or removed is decided.
        if !cty.rec_vars.contains_key(&v) && !pinned.contains(&v) && !var_subst.contains_key(&v) {
            let has_pos = co_occurrences.contains_key(&(true, v));
            let has_neg = co_occurrences.contains_key(&(false, v));
            if has_pos != has_neg {
                var_subst.insert(v, None);
            }
        }
    }

    // Unify co-occurring variables; absorb atom-sandwiched variables.
    let all_vars_vec: Vec<InferVarId> = all_vars.iter().cloned().collect();
    for &v in &all_vars_vec {
        if var_subst.contains_key(&v) {
            continue;
        }
        for pol in [true, false] {
            let Some(occs) = co_occurrences.get(&(pol, v)).cloned() else {
                continue;
            };
            for item in occs.iter().cloned() {
                if var_subst.contains_key(&v) {
                    break; // v was just eliminated; stop processing
                }
                match item {
                    CoOccItem::Var(w) if w != v && !var_subst.contains_key(&w) => {
                        // Only merge rec↔rec or non-rec↔non-rec.
                        if cty.rec_vars.contains_key(&v) != cty.rec_vars.contains_key(&w) {
                            continue;
                        }
                        // Merge w into v when v always co-occurs in w's set at pol.
                        let v_in_w = co_occurrences
                            .get(&(pol, w))
                            .map(|s| s.contains(&CoOccItem::Var(v)))
                            .unwrap_or(false);
                        if v_in_w {
                            var_subst.insert(w, Some(v));
                            if pinned.contains(&w) {
                                pinned.insert(v);
                            }
                            if cty.rec_vars.contains_key(&w) {
                                // Both recursive: rec-bound merging deferred until recursive types land.
                                // (Never reached today — rec_vars is always empty.)
                            } else {
                                // Non-recursive: intersect v's !pol co-occs with w's !pol co-occs.
                                #[allow(clippy::mutable_key_type)]
                                // `AtomKey::Witness` holds a `RefCell` kind; ordering reads its `uid` alone.
                                let w_neg =
                                    co_occurrences.get(&(!pol, w)).cloned().unwrap_or_default();
                                if let Some(v_neg) = co_occurrences.get_mut(&(!pol, v))
                                    && !std::rc::Rc::ptr_eq(v_neg, &w_neg)
                                    && v_neg
                                        .iter()
                                        .any(|t| *t != CoOccItem::Var(v) && !w_neg.contains(t))
                                {
                                    std::rc::Rc::make_mut(v_neg)
                                        .retain(|t| *t == CoOccItem::Var(v) || w_neg.contains(t));
                                }
                            }
                        }
                    }
                    CoOccItem::Atom(ref atom) => {
                        // v is sandwiched: atom co-occurs with v at both polarities.
                        let neg_has_atom = co_occurrences
                            .get(&(!pol, v))
                            .map(|s| s.contains(&CoOccItem::Atom(atom.clone())))
                            .unwrap_or(false);
                        if neg_has_atom && !pinned.contains(&v) {
                            var_subst.insert(v, None);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    // Phase 3: reconstruction — apply var_subst to the term and rec_var bounds.
    let new_rec_vars: BTreeMap<InferVarId, CompactType> = cty
        .rec_vars
        .iter()
        .filter(|&(&uid, _)| !var_subst.contains_key(&uid))
        .map(|(&uid, bound)| (uid, simplify_reconstruct(bound.clone(), &var_subst)))
        .collect();

    CompactGraph {
        term: simplify_reconstruct(cty.term, &var_subst),
        rec_vars: new_rec_vars,
        join_violations: cty.join_violations,
    }
}

/// Walk a position, recording per-polarity co-occurrences for each variable.
///
/// At each position, the co-occurrence set for variable `v` is intersected
/// with the set of items present at that position. This implements the
/// "always appears with" invariant: after a full walk, `co_occurrences[(pol,
/// v)]` contains only items that appeared alongside `v` every time `v` was
/// seen at polarity `pol`.
///
/// `parts` are what the position materializes from. A function slot's operands materialize as one
/// domain and one codomain (`src/ccl/design/type-inference.md`, "A function slot keeps its
/// operands"), so their domains are one position's parts, as are their codomains, and so are the
/// children those parts hold at one key.
fn simplify_analyze(
    parts: &[&CompactType],
    pol: bool,
    input_rec_vars: &BTreeMap<InferVarId, CompactType>,
    all_vars: &mut BTreeSet<InferVarId>,
    rec_processed: &mut BTreeSet<InferVarId>,
    co_occurrences: &mut HashMap<(bool, InferVarId), std::rc::Rc<HashSet<CoOccItem>>>,
    invariant_sites: &mut Vec<BTreeSet<InferVarId>>,
) {
    // Items present at this position (vars + atoms).
    #[allow(clippy::mutable_key_type)]
    // `AtomKey::Witness` holds a `RefCell` kind; ordering reads its `uid` alone.
    let here: std::rc::Rc<HashSet<CoOccItem>> = std::rc::Rc::new(
        parts
            .iter()
            .flat_map(|ct| {
                ct.vars
                    .iter()
                    .map(|&v| CoOccItem::Var(v))
                    .chain(ct.atoms.iter().map(|a| CoOccItem::Atom(a.clone())))
            })
            .collect(),
    );

    for &tv in parts.iter().flat_map(|ct| &ct.vars) {
        all_vars.insert(tv);
        // Intersect existing co-occurrence set with items here, or initialize it.
        match co_occurrences.entry((pol, tv)) {
            std::collections::hash_map::Entry::Occupied(mut e) => {
                if !std::rc::Rc::ptr_eq(e.get(), &here) && e.get().iter().any(|x| !here.contains(x))
                {
                    std::rc::Rc::make_mut(e.get_mut()).retain(|x| here.contains(x));
                }
            }
            std::collections::hash_map::Entry::Vacant(e) => {
                e.insert(std::rc::Rc::clone(&here));
            }
        }
        // If tv has a recursive bound in the input, process it once (guards cycles).
        if let Some(bound) = input_rec_vars.get(&tv)
            && rec_processed.insert(tv)
        {
            simplify_analyze(
                &[bound],
                pol,
                input_rec_vars,
                all_vars,
                rec_processed,
                co_occurrences,
                invariant_sites,
            );
        }
    }
    let mut go = |children: &[&CompactType], pol: bool| {
        simplify_analyze(
            children,
            pol,
            input_rec_vars,
            all_vars,
            rec_processed,
            co_occurrences,
            invariant_sites,
        )
    };

    // Children at one key are one position's parts. Records, tuples, families and variants keep
    // the position's polarity; a function's domain flips it.
    fn grouped<'c, K: Ord>(
        children: impl Iterator<Item = (K, &'c CompactType)>,
    ) -> BTreeMap<K, Vec<&'c CompactType>> {
        let mut groups: BTreeMap<K, Vec<&'c CompactType>> = BTreeMap::new();
        for (key, child) in children {
            groups.entry(key).or_default().push(child);
        }
        groups
    }
    for group in grouped(
        parts
            .iter()
            .filter_map(|ct| ct.rec.as_ref())
            .flat_map(|r| r.fields.iter()),
    )
    .values()
    {
        go(group, pol);
    }
    // A family's domains and body recurse as a tuple's positions do, each index one group.
    for group in grouped(
        parts
            .iter()
            .filter_map(|ct| ct.family.as_ref())
            .flat_map(|family| {
                family
                    .domains
                    .iter()
                    .map(Some)
                    .chain(std::iter::once(None))
                    .enumerate()
                    .map(|(i, d)| (i, d.unwrap_or(&*family.body)))
                    .collect::<Vec<_>>()
            }),
    )
    .values()
    {
        go(group, pol);
    }
    // Variant payloads recurse at the same polarity (covariant depth),
    // matching how records' payloads behave.
    for group in grouped(
        parts
            .iter()
            .filter_map(|ct| ct.var.as_ref())
            .flat_map(|tags| tags.tags.iter()),
    )
    .values()
    {
        go(group, pol);
    }
    let funs: Vec<&CompactFun> = parts.iter().filter_map(|ct| ct.fun.as_ref()).collect();
    let mut invariant_site = None;
    if !funs.is_empty() {
        let operands: Vec<_> = funs.iter().flat_map(|cf| cf.operands.iter()).collect();
        let domains: Vec<&CompactType> = operands.iter().map(|o| &o.domain).collect();
        let codomains: Vec<&CompactType> = operands.iter().map(|o| &o.codomain).collect();
        go(&domains, !pol);
        go(&codomains, pol);
        // A data function's domain is invariant: the variables standing at it, in every
        // operand's domain, are one type.
        let domain_vars: BTreeSet<InferVarId> = domains
            .iter()
            .flat_map(|d| d.vars.iter().copied())
            .collect();
        if funs.iter().any(|cf| is_data(cf)) && !domain_vars.is_empty() {
            invariant_site = Some(domain_vars);
        }
    }
    // A history's children (value + domain) recurse at the same polarity
    // (invariant payload, materialization-only depth; see
    // `CompactType::history_slot`).
    let histories: Vec<_> = parts
        .iter()
        .filter_map(|ct| ct.history_slot.as_ref())
        .collect();
    if !histories.is_empty() {
        let values: Vec<&CompactType> = histories.iter().map(|h| &*h.value).collect();
        let domains: Vec<&CompactType> = histories.iter().map(|h| &*h.domain).collect();
        go(&values, pol);
        go(&domains, pol);
    }
    // A nominal type's arguments recurse at the polarity their variance gives them
    // (`CompactType::nominal`). Arguments of one declaration at one position are one
    // position's parts.
    let mut nominals: Vec<(
        &std::rc::Rc<crate::ccl::nominal::NominalDecl>,
        Vec<Vec<&CompactType>>,
    )> = Vec::new();
    for (decl, args) in parts.iter().flat_map(|ct| &ct.nominal) {
        let at = match nominals
            .iter()
            .position(|(d, _)| std::rc::Rc::ptr_eq(d, decl))
        {
            Some(at) => at,
            None => {
                nominals.push((decl, vec![Vec::new(); args.len()]));
                nominals.len() - 1
            }
        };
        for (group, arg) in nominals[at].1.iter_mut().zip(args) {
            group.push(arg);
        }
    }
    for (decl, groups) in &nominals {
        for (group, v) in groups.iter().zip(decl.sided_variances()) {
            go(group, v.polarity(pol));
        }
    }
    invariant_sites.extend(invariant_site);
}

/// Apply `var_subst` to a binder's kind — variant for variant, since every type a kind
/// carries is a position.
fn reconstruct_type_kind(
    type_kind: CompactTypeKind,
    var_subst: &HashMap<InferVarId, Option<InferVarId>>,
) -> CompactTypeKind {
    match type_kind {
        CompactTypeKind::Enumerated(candidates) => CompactTypeKind::Enumerated(
            candidates
                .into_iter()
                .map(|c| simplify_reconstruct(c, var_subst))
                .collect(),
        ),
        CompactTypeKind::SubtypesOf(bound) => {
            CompactTypeKind::SubtypesOf(Box::new(simplify_reconstruct(*bound, var_subst)))
        }
        other @ (CompactTypeKind::UIntRanges | CompactTypeKind::Type) => other,
    }
}

/// Apply `var_subst` to a [`CompactType`], producing the simplified version.
fn simplify_reconstruct(
    ct: CompactType,
    var_subst: &HashMap<InferVarId, Option<InferVarId>>,
) -> CompactType {
    let new_vars: BTreeSet<InferVarId> = ct
        .vars
        .iter()
        // A variable merged into one merged in turn takes the last's identity.
        .flat_map(|&tv| {
            let mut v = tv;
            loop {
                match var_subst.get(&v) {
                    Some(Some(w)) if *w != v => v = *w,
                    Some(None) => return None,
                    _ => return Some(v),
                }
            }
        })
        .collect();

    let new_rec = ct.rec.map(|record| super::compact::CompactRecord {
        fields: record
            .fields
            .into_iter()
            .map(|(k, v)| (k, simplify_reconstruct(v, var_subst)))
            .collect(),
        rows: record.rows,
        names: record.names,
    });

    // Rebuilding the payloads leaves the arm set's shape — and so its
    // [`Openness`] — untouched.
    let new_var = ct.var.map(|v| CompactVariant {
        tags: v
            .tags
            .into_iter()
            .map(|(k, t)| (k, simplify_reconstruct(t, var_subst)))
            .collect(),
        openness: v.openness,
    });

    let new_fun = ct.fun.map(|cf| CompactFun {
        binder: cf.binder,
        kind: cf.kind,
        capabilities: cf.capabilities,
        // A binder's candidates are ordinary positions, so they are reconstructed like any
        // other. The binder's identity carries through unchanged: a binder is not a
        // position, and simplification merges positions.
        binders: cf
            .binders
            .into_iter()
            .map(|w| CompactWitness {
                id: w.id,
                type_kind: reconstruct_type_kind(w.type_kind, var_subst),
            })
            .collect(),
        operands: cf.operands.map(|o| super::compact::FunOperand {
            domain: simplify_reconstruct(o.domain, var_subst),
            codomain: simplify_reconstruct(o.codomain, var_subst),
        }),
    });

    let new_history_slot = ct.history_slot.map(|h| super::compact::CompactHistory {
        value: Box::new(simplify_reconstruct(*h.value, var_subst)),
        domain: Box::new(simplify_reconstruct(*h.domain, var_subst)),
        ..h
    });

    let new_family = ct.family.map(|f| super::compact::CompactFamily {
        names: f.names,
        domains: f
            .domains
            .into_iter()
            .map(|d| simplify_reconstruct(d, var_subst))
            .collect(),
        body: Box::new(simplify_reconstruct(*f.body, var_subst)),
    });

    let new_nominal = ct
        .nominal
        .into_iter()
        .map(|(decl, args)| {
            let args = args
                .into_iter()
                .map(|a| simplify_reconstruct(a, var_subst))
                .collect();
            (decl, args)
        })
        .collect();

    CompactType {
        vars: new_vars,
        atoms: ct.atoms,
        // Carried through unchanged: the constraint is already a property of this
        // *position*, so merging away the variable that contributed it must not drop it.
        kinds: ct.kinds,
        rec: new_rec,
        width: ct.width,
        var: new_var,
        fun: new_fun,
        refinements: ct.refinements,
        pending_join: ct.pending_join,
        combined_refinements: ct.combined_refinements,
        history_slot: new_history_slot,
        family: new_family,
        nominal: new_nominal,
        origins: ct.origins,
        nominal_conflict: ct.nominal_conflict.map(|(decl, a, b)| {
            (
                decl,
                Box::new(simplify_reconstruct(*a, var_subst)),
                Box::new(simplify_reconstruct(*b, var_subst)),
            )
        }),
    }
}

/// The variables of `sites` that stand at one invariant position together, transitively, each
/// group in order with its least variable first.
fn invariant_groups(sites: &[BTreeSet<InferVarId>]) -> Vec<Vec<InferVarId>> {
    let mut groups: Vec<BTreeSet<InferVarId>> = Vec::new();
    for site in sites {
        let mut merged = site.clone();
        groups.retain(|g| {
            if g.is_disjoint(&merged) {
                true
            } else {
                merged.extend(g.iter().copied());
                false
            }
        });
        groups.push(merged);
    }
    groups
        .into_iter()
        .map(|g| g.into_iter().collect())
        .collect()
}

/// Whether `v` stands in `ct` anywhere but at the top of a data function's domain, the
/// invariant position [`simplify_analyze`] collects.
fn outside_invariant_sites(ct: &CompactType, v: InferVarId) -> bool {
    stands_outside_invariant_sites(ct, v, false)
}

/// [`outside_invariant_sites`], where `invariant_site` says `ct` is the top of a data
/// function's domain, whose own variables stand at the invariant site.
fn stands_outside_invariant_sites(ct: &CompactType, v: InferVarId, invariant_site: bool) -> bool {
    if !invariant_site && ct.vars.contains(&v) {
        return true;
    }
    let below = |c: &CompactType| stands_outside_invariant_sites(c, v, false);
    ct.rec.iter().flat_map(|r| r.fields.values()).any(below)
        || ct
            .family
            .iter()
            .flat_map(|f| f.domains.iter().chain(std::iter::once(&*f.body)))
            .any(below)
        || ct.var.iter().flat_map(|tags| tags.tags.values()).any(below)
        || ct.fun.as_ref().is_some_and(|cf| {
            cf.operands.iter().any(|o| {
                stands_outside_invariant_sites(&o.domain, v, is_data(cf)) || below(&o.codomain)
            })
        })
        || ct
            .history_slot
            .as_ref()
            .is_some_and(|h| below(&h.value) || below(&h.domain))
        || ct.nominal.iter().flat_map(|(_, args)| args).any(below)
}

/// Whether `cf` is a data function, whose domain is invariant.
pub(super) fn is_data(cf: &CompactFun) -> bool {
    !matches!(
        cf.kind,
        crate::ccl::ty::KindPin::Compute | crate::ccl::ty::KindPin::Unpinned
    )
}

#[cfg(test)]
mod tests {

    use super::*;
    use crate::ccl::infer::solver::Solver;
    use crate::ccl::ty::KindPin;
    use crate::ccl::{BaseType, InferVar};

    /// A single-domain compute `fun` slot, for the simplify tests below.
    fn compute_fun(dom: CompactType, cod: CompactType) -> Option<CompactFun> {
        Some(CompactFun {
            binders: Vec::new(),
            capabilities: Default::default(),
            binder: crate::ccl::FunBinder::None,
            kind: KindPin::Compute,
            operands: super::super::compact::FunOperands::one(dom, cod),
        })
    }

    /// Build a fresh [`InferVarId`] for use in hand-constructed CompactTypes.
    fn fresh_uid(solver: &mut Solver) -> InferVarId {
        InferVar::fresh(solver, 0).uid
    }

    #[test]
    fn simplify_polar_only_elimination() {
        let solver = &mut Solver::new();
        // term: Fun(dom={a}, cod={a,b})
        // b appears only at positive polarity (cod) → eliminated.
        // a appears at both → kept.
        let uid_a = fresh_uid(solver);
        let uid_b = fresh_uid(solver);

        let dom = CompactType {
            vars: [uid_a].into_iter().collect(),
            ..Default::default()
        };
        let cod = CompactType {
            vars: [uid_a, uid_b].into_iter().collect(),
            ..Default::default()
        };
        let graph = CompactGraph {
            term: CompactType {
                fun: compute_fun(dom, cod),
                ..Default::default()
            },
            rec_vars: BTreeMap::new(),
            join_violations: Vec::new(),
        };

        let simplified = simplify_type(graph);
        let cf = simplified.term.fun.unwrap();
        let only = cf.operands.only().expect("one function");
        let (dom_s, cod_s) = (&only.domain, &only.codomain);
        assert!(dom_s.vars.contains(&uid_a), "a kept in dom");
        assert!(cod_s.vars.contains(&uid_a), "a kept in cod");
        assert!(!cod_s.vars.contains(&uid_b), "b eliminated from cod");
    }

    #[test]
    fn simplify_atomic_absorption() {
        let solver = &mut Solver::new();
        // term: Fun(dom={a,Int}, cod={a,Int})
        // Int co-occurs with a at both polarities → a is sandwiched and eliminated.
        let uid_a = fresh_uid(solver);
        let int_key = AtomKey::Prim(BaseType::Int);

        let make_side = |vars: BTreeSet<InferVarId>| CompactType {
            vars,
            atoms: [int_key.clone()].into_iter().collect(),
            ..Default::default()
        };
        let graph = CompactGraph {
            term: CompactType {
                fun: compute_fun(
                    make_side([uid_a].into_iter().collect()),
                    make_side([uid_a].into_iter().collect()),
                ),
                ..Default::default()
            },
            rec_vars: BTreeMap::new(),
            join_violations: Vec::new(),
        };

        let simplified = simplify_type(graph);
        let cf = simplified.term.fun.unwrap();
        let only = cf.operands.only().expect("one function");
        let (dom_s, cod_s) = (&only.domain, &only.codomain);
        assert!(dom_s.vars.is_empty(), "a absorbed in dom");
        assert!(cod_s.vars.is_empty(), "a absorbed in cod");
        assert!(dom_s.atoms.contains(&int_key), "Int remains in dom");
        assert!(cod_s.atoms.contains(&int_key), "Int remains in cod");
    }

    #[test]
    fn simplify_co_occurrence_merge() {
        let solver = &mut Solver::new();
        // term: Fun(dom={a,b}, cod={a,b})
        // a and b always appear together at both polarities → one merged into the other.
        let uid_a = fresh_uid(solver);
        let uid_b = fresh_uid(solver);
        let both: BTreeSet<InferVarId> = [uid_a, uid_b].into_iter().collect();

        let graph = CompactGraph {
            term: CompactType {
                fun: compute_fun(
                    CompactType {
                        vars: both.clone(),
                        ..Default::default()
                    },
                    CompactType {
                        vars: both,
                        ..Default::default()
                    },
                ),
                ..Default::default()
            },
            rec_vars: BTreeMap::new(),
            join_violations: Vec::new(),
        };

        let simplified = simplify_type(graph);
        let cf = simplified.term.fun.unwrap();
        let only = cf.operands.only().expect("one function");
        let (dom_s, cod_s) = (&only.domain, &only.codomain);
        assert_eq!(dom_s.vars.len(), 1, "one var after merge in dom");
        assert_eq!(cod_s.vars.len(), 1, "one var after merge in cod");
        assert_eq!(dom_s.vars, cod_s.vars, "same representative in dom and cod");
    }

    #[test]
    fn simplify_identity_both_polarities_preserved() {
        let solver = &mut Solver::new();
        // term: Fun(dom={a}, cod={a})
        // a appears at both polarities; no simplification applies.
        let uid_a = fresh_uid(solver);

        let graph = CompactGraph {
            term: CompactType {
                fun: compute_fun(
                    CompactType {
                        vars: [uid_a].into_iter().collect(),
                        ..Default::default()
                    },
                    CompactType {
                        vars: [uid_a].into_iter().collect(),
                        ..Default::default()
                    },
                ),
                ..Default::default()
            },
            rec_vars: BTreeMap::new(),
            join_violations: Vec::new(),
        };

        let simplified = simplify_type(graph);
        let cf = simplified.term.fun.unwrap();
        let only = cf.operands.only().expect("one function");
        let (dom_s, cod_s) = (&only.domain, &only.codomain);
        assert!(dom_s.vars.contains(&uid_a), "a preserved in dom");
        assert!(cod_s.vars.contains(&uid_a), "a preserved in cod");
    }
}
