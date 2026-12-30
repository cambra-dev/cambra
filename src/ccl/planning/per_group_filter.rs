//! Per-group filter planning: materialize a refinement that rides an inner
//! collection's domain as `map(filter_values(𝑞))`.

use super::{join::combine_predicates, *};
use crate::ccl::Duplicate;
use crate::ccl::{Name, Refinement, application_order, subst::Subst, subst::open_codomain};

/// Insert a per-group filter wherever a morphism's codomain refines the collection its
/// domain carries.
///
/// The site is `𝑚 : (𝑔: {𝐷 | 𝑟} ⤇ 𝑊) ⇒ ({𝐷 | 𝑟, 𝑝(𝑔)} ⤇ 𝑉)` — a morphism taking a
/// collection and returning one over a *narrower* domain, with the binder `𝑔` free in
/// the refinements the codomain adds. Only a per-group filter produces that: an inner
/// comprehension over the outer binder (`sum([s.amount for s in g if s.qty > 2])`),
/// where the surviving elements differ per key. `wrap_with_iterate` cannot reach it —
/// it materializes refinements on a node's own domain, and this one is a codomain in.
///
/// The narrowing is the **difference** between the two refinement sets, not whichever
/// refinement sits outermost: a set has no outermost member, and the site's domain
/// already carries every refinement its upstream materialized (the group predicate,
/// for a per-group filter).
///
/// Each added predicate reads `__elem ▷ (𝑔 ≫ 𝑞)`: index `__elem`, looked up in the
/// collection, satisfies 𝑞. The lookup is what makes the predicate mention 𝑔 at all,
/// so filtering the collection whose values 𝑔 denotes leaves 𝑞 as the value
/// predicate, and the rewrite is
///
/// ```text
/// 𝑢 ≫ 𝑚   ⟹   𝑢 ≫ map(filter_values(𝑞₁ and … and 𝑞ₙ)) ≫ 𝑚'
/// ```
///
/// with `𝑚'` re-typed to take the narrowed collection. A refinement set narrows by the
/// conjunction of its members, so a whole difference materializes as one filter
/// over the conjoined value predicate rather than a chain of them, and every 𝑞ₖ stays
/// stated against the collection the site is handed. The conjunction is built in
/// [`application_order`], so the emitted term is a function of which refinements the
/// difference holds rather than of the order they accumulated in.
///
/// The predicates the site's Pi binder `𝑔` bound read the site's input. The filter inserted
/// before the site takes that input, so it takes `𝑔` as its binder, and the site's new
/// domain reads it by that name (`src/ccl/design/type-inference.md`, "A chain names each
/// position").
///
/// A site whose added refinements do not all dereference 𝑔 is left alone: nothing here
/// knows what stream to evaluate such a predicate against, and materializing the rest
/// would leave the site claiming a narrowing it no longer performs. Such a site is rejected
/// by name afterwards ([`reject_unmaterialized_narrowings`]) rather than compiled without its
/// filter.
pub(super) fn insert_per_group_filters(
    expr: &mut Expr,
    ctx: &mut PlanningCtx,
) -> Result<(), String> {
    let mut result = Ok(());
    expr.walk_children_mut(|child| {
        if result.is_ok() {
            result = insert_per_group_filters(child, ctx);
        }
    });
    result?;
    let node_id = expr.node_id();
    if let TypedExprNode::Compose(elts) = &mut expr.node {
        // The compose is what the recording names: the filter is spliced into it,
        // and the site it narrows keeps its own id, re-typed in place. `Machinery`, for
        // the reason `planning.iterate` is — a per-group filter is how a refinement the site's
        // type already carries gets materialised, and the user wrote an inner
        // comprehension with an `if`.
        //
        // The recording spans the *match*: `per_group_filter_site` clones a candidate's value
        // predicate out of its refinements while probing, so a scan that rewrites nothing
        // still copies. Those copies reach no output tree and compose away as transients
        // of this node, as `planning.hash_join`'s rejected attempts do.
        let _g = provenance::enter(
            node_id,
            "planning.per_group_filter",
            provenance::Nature::Machinery,
        );
        // A site may head the chain: a component of a `zip`, `(𝑚 ≫ sum, sum) ▷ zip`, receives
        // the collection as the chain's own input, and the filter inserted before it takes
        // that input.
        if let Some(site) = elts.iter().position(|e| per_group_filter_site(e).is_some()) {
            insert_before(elts, site, ctx)?;
        }
        return Ok(());
    }
    // **A site standing alone**, a component of a `zip` or an argument rather than an element
    // of a chain, is a chain of one: the filter goes before it in a chain built in its place,
    // which has the site's type.
    let mut result = Ok(());
    expr.walk_children_mut(|child| {
        if result.is_err() || matches!(child.node, TypedExprNode::Compose(_)) {
            return;
        }
        // Spanning the match, as for a chain's elements.
        let _g = provenance::enter(
            child.node_id(),
            "planning.per_group_filter",
            provenance::Nature::Machinery,
        );
        if per_group_filter_site(child).is_none() {
            return;
        }
        let site_ty = child.ty.clone();
        let mut elts = vec![std::mem::take(child)];
        result = insert_before(&mut elts, 0, ctx);
        *child = match <[Expr; 1]>::try_from(elts) {
            Ok([only]) => only,
            Err(elts) => Expr::compose(elts).with_ty(site_ty),
        };
    });
    result
}

/// Materialize the narrowing of the site at `elts[site]` ([`insert_per_group_filters`]).
fn insert_before(elts: &mut Vec<Expr>, site: usize, ctx: &mut PlanningCtx) -> Result<(), String> {
    let Some((binder, site_codomain, value_predicate)) = per_group_filter_site(&elts[site]) else {
        unreachable!("position found it")
    };
    // The filter evaluates its predicate per value, so it is planned as a `restrict`'s
    // predicate is ([`iterate::planned_restrict`]): a collection it aggregates is an
    // iteration site.
    let value_predicate = plan_lifted(value_predicate, PlanningPhase::InsertPerGroupFilters, ctx)?;
    let narrowed = site_codomain
        .domain()
        .expect("a per-group filter site returns a collection");
    // `map(filter_values(𝑞)) : (𝐷 ⤇ 𝑊) ⇒ ({𝐷 | 𝑝} ⤇ 𝑊)` — same values, fewer of them.
    // `filter_values(𝑞) : 𝑊 ⇒ 𝑊` keeps the values 𝑞 holds of, and `map` lifts it over the
    // collection, so the keys it drops are the narrowing. `map` has no scheme of its own,
    // so the narrowed type is stamped here, as the one-level filter's is.
    let upstream_codomain = elts[site]
        .ty
        .domain()
        .expect("a per-group filter site's own type is a function");
    let carried = upstream_codomain
        .codomain()
        .expect("a per-group filter site takes a collection");
    let filtered = Type::fun_like(&upstream_codomain, narrowed.clone(), carried.clone());
    let filter_values = apply_primitive(
        value_predicate,
        Builtin::FilterValues,
        Type::fun(carried.clone(), carried),
    );
    let filter = apply_primitive(
        filter_values,
        Builtin::Map,
        Type::pi(binder.clone(), upstream_codomain.clone(), filtered.clone()),
    );
    // **A site pairing each row with its keys**, `(𝐹, 𝑔) ▷ curry_over`, hands `𝑔` the whole
    // enclosing value, which `𝑔` may read beyond the keys the narrowing keeps (`sum(g)` in
    // `[sum(g) for x in g if x > 1]`). Filtering upstream would change that value, so the
    // narrowing goes into the keys instead: `𝐹` reads the filtered collection.
    let site_ty = elts[site].ty.clone();
    if let TypedExprNode::Apply { argument, function } = &mut elts[site].node
        && is_builtin(function, Builtin::CurryOver)
        && let TypedExprNode::Tuple(parts) = &mut argument.node
        && let [family, _] = parts.as_mut_slice()
    {
        // `map_domain` keys a site by the row's own collection. No program is known to reach
        // here with another family, `const(𝐾)` or a dependent tuple's: a boxed row's site, the
        // one keyed by `unbox ≫ map_domain`, does not match [`narrowing`].
        assert!(
            is_builtin(family, Builtin::MapDomain),
            "a row-filtered site whose keys are not the row's own collection's has no rewrite \
             putting the narrowing into its keys: its keys are {}",
            symbolic(family)
        );
        let keys = Type::data_fun(narrowed.clone(), narrowed);
        let map_domain = std::mem::replace(family, Expr::builtin(Builtin::Id))
            .with_ty(Type::fun(filtered, keys.clone()));
        // The keys read the collection they are the keys of, by the filter's binder.
        *family = Expr::compose(vec![filter, map_domain]).with_ty(Type::pi(
            binder,
            upstream_codomain,
            keys,
        ));
        let family_ty = family.ty.clone();
        if let TypedExprNode::Tuple(parts) = &argument.node {
            argument.ty = Type::Tuple(vec![family_ty, parts[1].ty.clone()]);
        }
        // `curry_over` carries no scheme, so its type follows its argument.
        function.ty = Type::fun(argument.ty.clone(), site_ty);
        return Ok(());
    }
    // The site now takes the narrowed collection, and its Pi binder is the filter's. An
    // `Apply`'s function slot carries the same function type, so it is re-typed with the node:
    // leaving it behind makes the node disagree with itself.
    let retyped = Type::fun(filtered, site_codomain);
    if let TypedExprNode::Apply { argument, function } = &mut elts[site].node {
        function.ty = Type::fun(argument.ty.clone(), retyped.clone());
    }
    elts[site].ty = retyped;
    elts.insert(site, filter);
    Ok(())
}

/// The site's codomain and the value predicate to filter by, if `expr` is a per-group
/// filter site. See [`insert_per_group_filters`] for the shape.
fn per_group_filter_site(expr: &Expr) -> Option<(Name, Type, Expr)> {
    let Narrowing {
        binder,
        opened,
        consumed,
        added,
    } = narrowing(expr)?;
    // `application_order` is the one place planning fixes an order on a refinement
    // set. One filter materializes the whole conjunction, so the element types
    // it pairs with — the stages of a filter *pipeline* — have no counterpart here.
    let mut conjoined = None;
    for (r, _) in application_order(&added, &consumed) {
        conjoined = combine_predicates(conjoined, Some(value_predicate(&r.predicate, &binder)?));
    }
    Some((binder, opened, conjoined?))
}

/// A morphism whose codomain refines the collection its domain carries, before asking
/// whether a per-group filter can materialize the refinements it adds.
struct Narrowing {
    /// The Pi binder the added refinements read.
    binder: Name,
    /// The codomain, **opened**: a reference to the Pi binder is stored as an index, and
    /// every use needs the name — matching a predicate against the binder, and emitting
    /// types in which that binder no longer exists.
    opened: Type,
    /// The domain of the collection the morphism consumes.
    consumed: Type,
    /// The refinements the codomain's domain carries beyond `consumed`'s, never empty.
    added: Vec<Refinement>,
}

fn narrowing(expr: &Expr) -> Option<Narrowing> {
    let Type::Fun {
        binder: crate::ccl::FunBinder::Whole(binder),
        domain,
        codomain,
        ..
    } = crate::ccl::generalize::opened(&expr.ty)
    else {
        return None;
    };
    let consumed = domain.domain()?;
    let opened = open_codomain(crate::ccl::generalize::opened(&expr.ty), codomain);
    // **A row whose collection is a sum** — a jagged row, its domain a witness — narrows
    // under a sum of its own: the codomain binds a second witness over the same kind, and
    // the two domains name different binders for the one row's domain. Reading the codomain
    // at the domain's binder is what lets them compare, and what the emitted filter's type
    // then says.
    let opened = match (domain.sum(), opened.sum()) {
        // A substitution rather than `Type::rename_witnesses`, because the refinement's
        // predicate types its `__elem` at the witness and only a substitution reaches it.
        (Some([row, ..]), Some([narrowed, ..])) if row.type_kind() == narrowed.type_kind() => {
            Subst::rename_witness(narrowed.id(), row.id()).apply_type(&opened)
        }
        _ => opened,
    };
    let narrowed = opened.domain()?;
    // The narrowing must be of the collection the site consumes; a refinement over
    // some unrelated domain is not this shape, and neither is a codomain that *drops*
    // one of the refinements the domain carries — the rewrite only ever adds filters.
    if narrowed.peel_refinements() != consumed.peel_refinements() {
        return None;
    }
    let already = consumed.refinements();
    if !already.iter().all(|r| narrowed.refinements().contains(r)) {
        return None;
    }
    let added: Vec<Refinement> = narrowed
        .refinements()
        .iter()
        .filter(|r| !already.contains(r))
        .cloned()
        .collect();
    if added.is_empty() {
        return None;
    }
    Some(Narrowing {
        binder: binder.clone(),
        opened,
        consumed,
        added,
    })
}

/// Whether `e` is the filter [`insert_per_group_filters`] emits, `map(filter_values(𝑞))`: the
/// operator that performs the narrowing its type states, so it is no narrowing left standing.
fn is_per_group_filter(e: &Expr) -> bool {
    matches!(&e.node, TypedExprNode::Apply { argument, function }
        if is_builtin(function, Builtin::Map)
            && matches!(&argument.node, TypedExprNode::Apply { function, .. }
                if is_builtin(function, Builtin::FilterValues)))
        || filters_its_keys(e)
        || filters_its_pairs(e)
}

/// Whether `e` is a site pairing each row with keys whose morphism filters the pairs first,
/// `(𝐹, filter_values(𝑝) ≫ 𝑔) ▷ curry_over`: a correlated filter, which
/// `correlated::emit_pair_filter` puts at the head of the morphism, drops the keys the site's
/// codomain leaves out.
fn filters_its_pairs(e: &Expr) -> bool {
    let is_filter = |e: &Expr| {
        matches!(&e.node, TypedExprNode::Apply { function, .. }
            if is_builtin(function, Builtin::FilterValues))
    };
    matches!(&e.node, TypedExprNode::Apply { argument, function }
    if is_builtin(function, Builtin::CurryOver)
        && matches!(&argument.node, TypedExprNode::Tuple(parts)
            if parts.get(1).is_some_and(|g| match &g.node {
                TypedExprNode::Compose(steps) => steps.first().is_some_and(is_filter),
                _ => is_filter(g),
            })))
}

/// Whether `e` is a site pairing each row with keys its family filters,
/// `(map(filter_values(𝑞)) ≫ 𝐹, 𝑔) ▷ curry_over`: the narrowing [`insert_per_group_filters`]
/// puts into the keys.
fn filters_its_keys(e: &Expr) -> bool {
    matches!(&e.node, TypedExprNode::Apply { argument, function }
        if is_builtin(function, Builtin::CurryOver)
            && matches!(&argument.node, TypedExprNode::Tuple(parts)
                if matches!(&parts[0].node, TypedExprNode::Compose(steps)
                    if steps.first().is_some_and(is_per_group_filter))))
}

/// Reject a narrowing [`insert_per_group_filters`] left standing.
///
/// The site keeps claiming a narrowing no operator performs, and op-conversion reads a
/// collection's extent with its refinements stripped, so compiling it would drop the filter
/// and answer as though it were absent. Runs after [`insert_per_group_filters`] over the same
/// positions it inspects: the elements of a composition, and a site standing alone.
///
/// A site is rejected wherever its codomain claims a narrowing, not only where it has the shape
/// [`narrowing`] matches: a codomain whose domain adds a refinement reading the site's input,
/// over a base other than the one the site consumes, is a narrowing no operator performs either.
pub(super) fn reject_unmaterialized_narrowings(expr: &Expr) -> Result<(), String> {
    let unmaterialized =
        |e: &Expr| (narrowing(e).is_some() || refines_by_its_input(e)) && !is_per_group_filter(e);
    // A chain's elements, or a site standing alone among another node's children.
    let mut candidates: Vec<&Expr> = Vec::new();
    match &expr.node {
        TypedExprNode::Compose(elts) => candidates.extend(elts.iter()),
        _ => expr.walk_children(|c| {
            if !matches!(c.node, TypedExprNode::Compose(_)) {
                candidates.push(c);
            }
        }),
    }
    if let Some(site) = candidates.into_iter().find(|e| unmaterialized(e)) {
        let opened = crate::ccl::generalize::opened(&site.ty);
        let codomain = match opened {
            Type::Fun { codomain, .. } => open_codomain(opened, codomain).to_string(),
            _ => String::new(),
        };
        return Err(format!(
            "a filter on an inner collection that planning cannot materialize is not \
             supported yet: `{}` narrows the collection it is handed to {codomain}",
            symbolic(site),
        ));
    }
    let mut result = Ok(());
    expr.walk_children(|child| {
        if result.is_ok() {
            result = reject_unmaterialized_narrowings(child);
        }
    });
    result
}

/// Whether `e`'s codomain is a collection whose domain carries a refinement that looks `e`'s
/// input up at the key ([`looks_up_at_the_key`]), and that the collection `e` consumes does not carry: a
/// filter of the input's values, whatever the two domains' bases are. A refinement reading the
/// input as a value (a correlated filter, `{𝑣 : 𝐷 | 𝑣 > 𝑟}`) and a membership refinement are not
/// filters of the input's values.
fn refines_by_its_input(e: &Expr) -> bool {
    let Type::Fun {
        binder: crate::ccl::FunBinder::Whole(binder),
        domain,
        codomain,
        ..
    } = crate::ccl::generalize::opened(&e.ty)
    else {
        return false;
    };
    let consumed = domain.domain().map(|d| d.refinements().to_vec());
    let Some(narrowed) = open_codomain(crate::ccl::generalize::opened(&e.ty), codomain).domain()
    else {
        return false;
    };
    narrowed.refinements().iter().any(|r| {
        !r.is_collection_membership()
            && looks_up_at_the_key(&r.predicate, binder)
            && !consumed.as_ref().is_some_and(|c| c.contains(r))
    })
}

/// Whether `predicate` looks the collection `binder` names up at `__elem`: `__elem ▷ 𝑔`, or
/// `__elem ▷ (𝑔 ≫ 𝑞)`. A predicate reading another collection there, whose filter reads `binder`
/// as a value, is a correlated filter.
fn looks_up_at_the_key(predicate: &Expr, binder: &Name) -> bool {
    if lookup_suffix(predicate, binder).is_some() {
        return true;
    }
    let mut found = false;
    predicate.walk_children(|child| found |= looks_up_at_the_key(child, binder));
    found
}

/// Whether `e` is the binder `binder`, in any spelling of it: simplification can leave a read
/// of a pairing's component in a type, `(𝑔 ▷ ⟨id, 𝑓⟩).0`, where the pairing it removed stood,
/// and that reads back to `𝑔` ([`ccl_utils::normal_form`]).
fn reads_the_binder(e: &Expr, binder: &Name) -> bool {
    let is_binder = |e: &Expr| matches!(&e.node, TypedExprNode::Var(n) if n == binder);
    is_binder(e) || is_binder(&ccl_utils::normal_form(e))
}

/// The functions following the lookup, including an empty suffix for a bare read.
fn lookup_suffix<'a>(predicate: &'a Expr, binder: &Name) -> Option<Vec<&'a Expr>> {
    let mut steps = crate::ccl::matching::application(
        predicate,
        |e| matches!(&e.node, TypedExprNode::Var(n) if n.is_elem()),
    )?;
    if !reads_the_binder(steps[0], binder) {
        return None;
    }
    steps.remove(0);
    Some(steps)
}

/// Strip `__elem ▷ (𝑔 ≫ 𝑞)` down to `𝑞`, the predicate on the collection's values, where 𝑔 is
/// the site's binder, its input.
///
/// Returns `None` for any other shape, including a predicate that never dereferences
/// the site's input: the rewrite is only sound when the collection being filtered is the one
/// the predicate reads through.
fn value_predicate(predicate: &Expr, binder: &Name) -> Option<Expr> {
    let rest = lookup_suffix(predicate, binder)?;
    let q = match rest.as_slice() {
        [] => return None,
        [only] => only.duplicate(),
        many => {
            let ty = match (many.first()?.ty.domain(), many.last()?.ty.codomain()) {
                (Some(d), Some(c)) => Type::fun(d, c),
                _ => Type::Hole,
            };
            ccl_utils::chain_typed(many.iter().copied().map(Duplicate::duplicate).collect(), ty)
        }
    };
    // The filter is handed the values alone, so a value predicate reading the site's input
    // has nothing to read: `[v for v in r.xs if v > r.lim]`.
    (!ccl_utils::is_free(binder, &q)).then_some(q)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::rc::Rc;

    use crate::ccl::{RefinementSet, planning::test_helpers::*};

    /// A collection over the indices `0..3` carrying records, narrowed by
    /// `refinements` on its domain.
    fn collection(refinements: RefinementSet, value: Type) -> Type {
        let idx = Type::UIntRange(3);
        Type::data_fun(Type::refined(idx, refinements), value)
    }

    #[test]
    fn a_nested_lookup_keeps_the_whole_value_predicate() {
        let binder = Name::from("g");
        let lookup = Expr::apply(
            Expr::var(Name::elem()).with_ty(Type::UIntRange(3)),
            var("g").with_ty(collection(RefinementSet::new(), int_ty())),
        )
        .with_ty(int_ty());
        let f = var("f").with_ty(fun_ty(int_ty(), int_ty()));
        let q = var("q").with_ty(fun_ty(int_ty(), bool_ty()));
        let chain =
            Expr::compose(vec![f.duplicate(), q.duplicate()]).with_ty(fun_ty(int_ty(), bool_ty()));
        let nested =
            Expr::apply(Expr::apply(lookup.duplicate(), f).with_ty(int_ty()), q).with_ty(bool_ty());
        assert!(looks_up_at_the_key(&nested, &binder));
        assert_eq!(value_predicate(&nested, &binder).unwrap(), chain);
        assert!(value_predicate(&nested, &Name::from("other")).is_none());
        assert!(value_predicate(&lookup, &binder).is_none());
        let correlated = Expr::apply(lookup, var("g"));
        assert!(value_predicate(&correlated, &binder).is_none());
    }

    /// The bare predicate `__elem ▷ (𝑔 ≫ 𝑞)` a per-group filter leaves on the inner
    /// collection's domain, with `q` a named stand-in for the compiled value
    /// predicate.
    fn group_filter_predicate(binder: &Name, q: &str, value: Type) -> Refinement {
        let idx = Type::UIntRange(3);
        let lookup = Expr::compose(vec![
            var(binder.base()).with_ty(collection(RefinementSet::new(), value.clone())),
            var(q).with_ty(fun_ty(value, bool_ty())),
        ])
        .with_ty(fun_ty(idx.clone(), bool_ty()));
        let predicate =
            Expr::apply(Expr::var(Name::elem()).with_ty(idx), lookup).with_ty(bool_ty());
        Refinement::born(Rc::new(predicate))
    }

    /// `𝑢 ≫ 𝑚` with `𝑚 : (𝑔: 𝐷 ⤇ 𝑊) ⇒ ({𝐷 | 𝑝₁(𝑔), 𝑝₂(𝑔)} ⤇ Int)`.
    fn site_adding(predicates: &[&str]) -> (Expr, Name) {
        let value = tuple_ty(vec![int_ty()]);
        let binder = Name::from("g");
        let mut added = RefinementSet::new();
        for q in predicates {
            added.insert(group_filter_predicate(&binder, q, value.clone()));
        }
        let unfiltered = collection(RefinementSet::new(), value.clone());
        let site = var("m").with_ty(Type::pi(
            binder.clone(),
            unfiltered.clone(),
            collection(added, value),
        ));
        let chain = Expr::compose(vec![var("u").with_ty(unfiltered), site]);
        (chain, binder)
    }

    /// The filter inserted at a site, and the type the site was left with.
    fn planned(expr: &Expr) -> (Option<&Expr>, Type) {
        let TypedExprNode::Compose(elts) = &expr.node else {
            panic!("planning kept the chain a Compose");
        };
        match elts.as_slice() {
            [_, filter, site] => (Some(filter), site.ty.clone()),
            [_, site] => (None, site.ty.clone()),
            other => panic!("unexpected chain of {} elements", other.len()),
        }
    }

    /// A whole refinement-set difference materializes as **one** filter over the
    /// conjoined value predicate: the set narrows by the conjunction of its members,
    /// and one filter keeps every conjunct stated against the collection the site is
    /// handed rather than against a chain of intermediate ones.
    #[test]
    fn two_added_refinements_become_one_conjoined_filter() {
        let (mut expr, _) = site_adding(&["q1", "q2"]);
        insert_per_group_filters(&mut expr, &mut PlanningCtx::of(std_checker())).unwrap();
        let (filter, site_ty) = planned(&expr);
        let filter = filter.expect("the site narrows, so a filter was inserted");
        assert_eq!(
            symbolic(filter),
            "((q1, q2) ▷ zip ≫ and) ▷ filter_values ▷ map"
        );
        // The filter delivers exactly what the site now takes: one type, so the
        // post-planning `typecheck` chains them. The filter binds the site's former binder,
        // which the site's domain reads, so its codomain is read opened at it.
        let filtered = filter.ty.codomain().expect("the filter is a function");
        let filtered = open_codomain(&filter.ty, &filtered);
        assert_eq!(site_ty.domain(), Some(filtered));
    }

    /// All-or-nothing: an added refinement that never dereferences the binder leaves
    /// the whole site alone. Materializing only its siblings would leave the site
    /// claiming a narrowing it no longer performs, and
    /// [`reject_unmaterialized_narrowings`] reports it instead.
    #[test]
    fn a_refinement_that_does_not_dereference_the_binder_blocks_the_site() {
        let (mut expr, _) = site_adding(&["q1"]);
        let TypedExprNode::Compose(elts) = &mut expr.node else {
            unreachable!("built a Compose")
        };
        let idx = Type::UIntRange(3);
        let closed = Refinement::born(Rc::new(
            Expr::apply(
                Expr::var(Name::elem()).with_ty(idx.clone()),
                var("closed").with_ty(fun_ty(idx, bool_ty())),
            )
            .with_ty(bool_ty()),
        ));
        let Type::Fun { codomain, .. } = &mut elts[1].ty else {
            unreachable!("built a Pi")
        };
        let Type::Fun { domain, .. } = codomain.as_mut() else {
            unreachable!("built a collection codomain")
        };
        let Type::Refinement(_, refinements) = domain.as_mut() else {
            unreachable!("built a refined domain")
        };
        refinements.insert(closed);

        let before = expr.duplicate();
        insert_per_group_filters(&mut expr, &mut PlanningCtx::of(std_checker())).unwrap();
        assert_eq!(planned(&expr).0, None, "no filter was inserted");
        assert_eq!(expr, before, "the site is untouched");
        let rejected = reject_unmaterialized_narrowings(&expr)
            .expect_err("the narrowing no operator performs is rejected");
        assert!(rejected.contains("cannot materialize"), "{rejected}");
    }

    /// A site whose codomain filters its input over a base other than the one it consumes
    /// has no per-group filter, and is rejected rather than compiled without its filter.
    #[test]
    fn a_narrowing_over_another_base_is_rejected() {
        let value = tuple_ty(vec![int_ty()]);
        let binder = Name::from("g");
        let mut added = RefinementSet::new();
        added.insert(group_filter_predicate(&binder, "q1", value.clone()));
        let unfiltered = collection(RefinementSet::new(), value.clone());
        let elsewhere = Type::data_fun(Type::refined(Type::UIntRange(4), added), value);
        let site = var("m").with_ty(Type::pi(binder, unfiltered.clone(), elsewhere));
        let mut expr = Expr::compose(vec![var("u").with_ty(unfiltered), site]);
        insert_per_group_filters(&mut expr, &mut PlanningCtx::of(std_checker())).unwrap();
        assert_eq!(planned(&expr).0, None, "no filter was inserted");
        let rejected = reject_unmaterialized_narrowings(&expr)
            .expect_err("the narrowing no operator performs is rejected");
        assert!(rejected.contains("cannot materialize"), "{rejected}");
    }

    /// A site the insertion materialized narrows nothing any more, so the check passes it.
    #[test]
    fn a_materialized_site_is_not_rejected() {
        let (mut expr, _) = site_adding(&["q1"]);
        insert_per_group_filters(&mut expr, &mut PlanningCtx::of(std_checker())).unwrap();
        assert_eq!(reject_unmaterialized_narrowings(&expr), Ok(()));
    }
}
