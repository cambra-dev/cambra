//! A **correlated** comprehension's `curry` site, rewritten through [`Builtin::StrengthOver`].
//!
//! An inner comprehension whose body reads the outer binder runs once per outer row, and
//! `lambda_elim` writes that as `curry(𝑔)` over the outer collection, where `𝑔` takes the pair
//! `(outer value, inner element)`. Op-conversion has no operator for `curry`, so planning
//! rewrites each site to the combinators it compiles:
//!
//! ```text
//! curry(𝑔)  ⟹  const(𝐾) ▷ strength_over ≫ map(𝑔)
//! ```
//!
//! `𝐾 : 𝐷 ⤇ 𝐷` is the collection the inner comprehension ranges over, holding its keys as its
//! values, so `strength_over` ([`Builtin::StrengthOver`]) pairs each outer value with each key, and
//! `map(𝑔)` runs `𝑔` over the pairs. It is the rule `simplify` applies to a generator over a
//! sum (`src/ccl/design/optimization.md`, "A generator over a sum composes with its source"),
//! with a collection that is the same for every row: `const` shares one collection between
//! all of them.
//!
//! **The filter riding the pair is emitted first** ([`emit_pair_filter`]). `lambda_elim` puts
//! a filter on the inner binder onto the pair, as a refinement on the product whose own
//! `__elem` binds both halves. Applying it is what is left: a refinement is a fact about the
//! domain, and only a term filters. The site is a morphism under `curry` rather than an
//! iteration site, so `planning::iterate`'s `iterate`-then-`restrict` chain never reaches
//! it, and `filter_values` is emitted here instead.
//!
//! **`𝐾` is the inner source where the body names one.** `𝑔` reaches the inner source only by
//! applying it at the pair's `.1`, and that source re-viewed at its own domain,
//! `map_domain(𝑠)`, is `𝐾`. A type cannot stand in for it in general: a list literal's
//! domain is an index range, which `extent_of` reads straight off as a bound
//! [`IterateExtent`](crate::interpreter::tile_operators::IterateExtent) can enumerate, but a map's is the membership refinement
//! `{𝐾 | 𝑘 ▷ (𝑚 ▷ collection_contains)}`, whose keys are in the data.
//!
//! **A body that never applies the inner source leaves nothing to name.** `sum([r for v in
//! xs])` under a correlated site reads the outer binder alone, so `𝑔` is `.0` and the source
//! occurs nowhere in the term. The inner domain then supplies the keys. A membership
//! supplies its image, a witness projection the keys of its sum, and a static range its
//! extent.
//!
//! **A dependent site stays one node.** A correlated filter narrows the inner domain by the
//! outer value, so `curry(𝑔)`'s type is `(𝑟 : 𝑋) ⇒ ({𝑣 : 𝐷 | 𝑣 > 𝑟} ⤇ 𝑊)`, and the chain has
//! no spelling for it. Such a site becomes `(const(𝐾), 𝑔) ▷ curry_over` under that type
//! ([`Builtin::CurryOver`]), and op-conversion builds the operators the chain compiles to.

use super::*;
use crate::ccl::Occurrence;
use std::rc::Rc;

use crate::ccl::TypedExpr;
use crate::ccl::lambda_elim::strength_over;

use super::predicates::fn_of_bare_predicate;
use crate::ccl::Duplicate;

/// Emit the filter riding every correlated `curry` site's pair ([`emit_pair_filter`]).
///
/// Runs before planning's first `simplify`, which reads the pair domain the filter leaves.
/// The error is planning's, from the filter it lifts ([`plan_lifted`]).
pub(super) fn emit_correlated_filters(
    expr: &mut Expr,
    ctx: &mut PlanningCtx,
) -> Result<(), String> {
    let node_id = expr.node_id();
    if let TypedExprNode::Apply { argument, function } = &mut expr.node
        && is_builtin(function, Builtin::Curry)
    {
        let _g = provenance::enter(
            node_id,
            "planning.correlated_filter",
            provenance::Nature::Machinery,
        );
        if emit_pair_filter(argument, ctx)? {
            // `curry`'s own stamp says what it takes; the argument's domain just moved.
            function.ty = Type::fun(argument.ty.clone(), expr.ty.clone());
        }
    }
    let mut result = Ok(());
    expr.walk_children_mut(|child| {
        if result.is_ok() {
            result = emit_correlated_filters(child, ctx);
        }
    });
    result
}

/// Rewrite every correlated `curry` site through [`Builtin::StrengthOver`].
///
/// Runs after planning's first `simplify`, so a `curry` exponential eta reduces is gone
/// first, and before the iteration-site walk, so the `map_domain` this mints is marked like
/// any other iteration source.
pub(super) fn pair_correlated_sites(expr: &mut Expr, ctx: &mut PlanningCtx) -> Result<(), String> {
    let rewritten = {
        let _g = provenance::enter(
            expr.node_id(),
            "planning.correlated",
            provenance::Nature::Machinery,
        );
        through_strength(expr, ctx)?
    };
    if let Some(rewritten) = rewritten {
        *expr = rewritten;
    }
    let mut result = Ok(());
    expr.walk_children_mut(|child| {
        if result.is_ok() {
            result = pair_correlated_sites(child, ctx);
        }
    });
    result
}

/// `curry(𝑔)` rewritten to `const(𝐾) ▷ strength_over ≫ map(𝑔)`, `𝐾` being the
/// collection the site ranges over (the module doc says which). `None` where `expr` is not a
/// correlated site: a `curry` of a builtin is a partial application, which op-conversion
/// compiles as one.
fn through_strength(expr: &Expr, ctx: &mut PlanningCtx) -> Result<Option<Expr>, String> {
    let TypedExprNode::Apply {
        argument: g,
        function,
    } = &expr.node
    else {
        return Ok(None);
    };
    if !is_builtin(function, Builtin::Curry) || matches!(g.node, TypedExprNode::Builtin(_)) {
        return Ok(None);
    }
    // **A dependent tuple's entries are a family**: for each enclosing value, the keys of
    // the component its type picks (`src/ccl/design/type-inference.md`, "Iterating a
    // dependent tuple"). The site pairs each enclosing value with its own keys rather
    // than with one collection every row shares.
    if let Some(Type::DepTuple(components)) = g.ty.domain().map(|d| d.peel_refinements().clone()) {
        let family = keys_family(&components, ctx)?;
        let family_ty = family.ty.clone();
        let pair = Expr::tuple(vec![family, g.as_ref().clone_preserving_ids()])
            .with_ty(Type::Tuple(vec![family_ty, g.ty.clone()]));
        return Ok(Some(apply_primitive(
            pair,
            Builtin::CurryOver,
            expr.ty.clone(),
        )));
    }
    // A generic morphism's domain may be a parameter, whose structure is its bound's.
    let g_domain = g.ty.domain().unwrap_or(Type::Hole);
    let Type::Tuple(pair) = crate::ccl::generalize::shape(&g_domain) else {
        return Err(format!(
            "a curried morphism takes the pair of what it is curried over and what it \
             iterates, so its domain is a two-element tuple; got {}",
            g.ty
        ));
    };
    let [enclosing, component] = pair.as_slice() else {
        return Err(format!(
            "a curried morphism's domain pairs exactly two, got {}",
            g.ty
        ));
    };
    // The component states what the element is, which includes a filter reading only the
    // element; the domain ranged over is the keys before any filter. The filter rides the
    // pair as well, which [`emit_pair_filter`] has applied, so the collection is matched — and
    // its keys enumerated — at the component's membership alone.
    let inner_domain = collection_domain(component);
    // **A collection the row carries**: the body reads the element out of the enclosing
    // value, not out of a collection every row shares, so each row's keys are that
    // collection's own. The site pairs each enclosing value with them, as a dependent
    // tuple's family does. A body that reads no element names no collection, and the
    // site's type does: a domain that differs per row is the domain of a collection the
    // enclosing value holds.
    let carried = inner_source(g, &inner_domain)
        .is_none()
        .then(|| {
            row_collection(g, &g_domain, &inner_domain)
                .or_else(|| collection_typed_at(enclosing, &inner_domain))
        })
        .flatten();
    if let Some(path) = carried {
        let keys_ty = Type::data_fun(inner_domain.clone(), inner_domain.clone());
        let map_domain = Expr::builtin(Builtin::MapDomain).with_ty(Type::fun(
            path.last().map_or_else(
                || enclosing.clone(),
                |p| p.ty.codomain().unwrap_or(Type::Hole),
            ),
            keys_ty.clone(),
        ));
        let family = if path.is_empty() {
            map_domain
        } else {
            let mut steps = path;
            steps.push(map_domain);
            Expr::compose(steps).with_ty(Type::fun(enclosing.clone(), keys_ty))
        };
        let family_ty = family.ty.clone();
        let pair = Expr::tuple(vec![family, g.as_ref().clone_preserving_ids()])
            .with_ty(Type::Tuple(vec![family_ty, g.ty.clone()]));
        return Ok(Some(apply_primitive(
            pair,
            Builtin::CurryOver,
            expr.ty.clone(),
        )));
    }
    let keys = match inner_source(g, &inner_domain) {
        Some(source) => {
            // A **recorded copy**: the source stays where it is inside `𝑔`, which applies it
            // at each element, and this second occurrence re-views it at its domain. A
            // duplicate re-mints the ids and the frame records the parentage, as entry
            // iteration's kept collection does.
            let copy = {
                let _frame = provenance::copy_frame("planning.correlated_source");
                source.duplicate()
            };
            apply_primitive(
                copy,
                Builtin::MapDomain,
                Type::data_fun(inner_domain.clone(), inner_domain.clone()),
            )
        }
        // **A membership's keys are its collection's image**, as an iteration site's are
        // (`iterate::membership_keys`): a body that never applies the collection still ranges
        // over the keys it holds. Only a collection the row does not read is one set of keys
        // every row shares; one that reads it is a dependent tuple's, which `keys_family` reads.
        None if let [membership] = inner_domain.refinements()
            && let Some(collection) = membership.membership_collection()
            && ccl_utils::free_names(collection).is_empty() =>
        {
            iterate::membership_keys(collection, &inner_domain, ctx)?
        }
        None if inner_domain
            .refinements()
            .iter()
            .any(|r| r.is_collection_membership()) =>
        {
            return Err(format!(
                "a correlated inner comprehension over a collection its body never applies is \
                 not supported yet: its domain {inner_domain} carries a membership whose \
                 collection reads the enclosing row, or refinements besides the membership"
            ));
        }
        // A generalized parameter is a domain that differs per row; `iterate` would enumerate its
        // bound, every key any row could hold, and look each row up at keys it lacks.
        None if inner_domain
            .peel_refinements()
            .generalized_param()
            .is_some() =>
        {
            return Err(format!(
                "a correlated inner comprehension whose domain differs per row, over a \
                 collection the enclosing value does not hold, is not supported yet: its \
                 domain is {inner_domain}, the enclosing value {enclosing}"
            ));
        }
        None if let Type::WitnessProjection(projection) = &inner_domain => {
            iterate::keys_of(&projection.term, ctx)?
        }
        None => make_iterate(trivially_true_predicate(inner_domain.clone())),
    };
    // **A dependent site** — a correlated filter narrows the inner domain by the outer
    // value, `(𝑟 : 𝑋) ⇒ ({𝑣 : 𝐷 | 𝑣 > 𝑟} ⤇ 𝑊)` — has no spelling as a chain: the narrowed
    // domain names the chain's input, which no element after the first takes. It stays one
    // node, `(const(𝐾), 𝑔) ▷ curry_over`, under `curry`'s own type, and op-conversion builds
    // the same operators the chain compiles to. The keys are the family every row shares,
    // `const(𝐾)`, as a dependent tuple's are the family [`keys_family`] builds.
    if crate::ccl::subst::is_dependent(crate::ccl::generalize::opened(&expr.ty)) {
        let collection = keys.ty.clone();
        let family = apply_primitive(
            keys,
            Builtin::Const,
            Type::fun(enclosing.clone(), collection),
        );
        let family_ty = family.ty.clone();
        let pair = Expr::tuple(vec![family, g.as_ref().clone_preserving_ids()])
            .with_ty(Type::Tuple(vec![family_ty, g.ty.clone()]));
        return Ok(Some(apply_primitive(
            pair,
            Builtin::CurryOver,
            expr.ty.clone(),
        )));
    }
    let Some(curried) = expr.ty.codomain() else {
        unreachable!("`curry(𝑔)` is a function, got {}", expr.ty)
    };
    let Some(fun_kind) = expr.ty.fun_kind() else {
        unreachable!("`curry(𝑔)` is a function, got {}", expr.ty)
    };
    let collection = keys.ty.clone();
    let strengthened = Type::fun_like(
        &collection,
        inner_domain.clone(),
        Type::Tuple(vec![enclosing.clone(), inner_domain.clone()]),
    );
    let with_keys = strength_over(
        apply_primitive(
            keys,
            Builtin::Const,
            Type::fun(enclosing.clone(), collection.clone()),
        ),
        fun_kind,
    );
    // `map`'s stamp takes the pairs `strength_over` makes, which is what the rewritten chain feeds
    // it; `𝑔` keeps the pair type it was written at, as it did under `curry`.
    let map = apply_primitive(
        g.as_ref().clone_preserving_ids(),
        Builtin::Map,
        Type::fun(strengthened, curried),
    );
    Ok(Some(
        Expr::compose(vec![with_keys, map]).with_ty(expr.ty.clone()),
    ))
}

/// The morphism taking an enclosing value `𝑥` to the keys of a dependent tuple's second
/// component at `𝑥`, as a collection holding its keys as its values: `𝐹 : (𝑥 : 𝑋) ⇒ (𝐷(𝑥) ⤇
/// 𝐷(𝑥))`.
///
/// The component is read under a name for `𝑥`. A membership refinement `{𝐾 | 𝑘 ∈ 𝑀(𝑥)}`
/// states the keys as the image of the collection `𝑀(𝑥)`, so the keys are
/// `map_domain(converse(𝑀(𝑥)))`, and `𝐹` is `(λ 𝑥 → 𝑀(𝑥)) ≫ converse ≫ map_domain`.
pub(super) fn keys_family(
    components: &[(Option<Name>, Type)],
    ctx: &mut PlanningCtx,
) -> Result<Expr, String> {
    let [(name, enclosing), (_, component)] = components else {
        return Err(format!(
            "a dependent tuple of {} components under one `curry` is not supported yet",
            components.len()
        ));
    };
    let x = name.clone().unwrap_or_else(|| Name::fresh("__x"));
    let component = crate::ccl::subst::open_pi_binder(
        &crate::ccl::subst::Mapping::Rename(x.clone()),
        enclosing,
        component,
        crate::ccl::Ids::Fresh,
    );
    // **A projection through the row**: the inner collection is a sum the row holds, whose
    // keys are its own, so the family is that collection unboxed and re-viewed at its keys,
    // `(λ 𝑥 → unbox(𝑡(𝑥))) ≫ map_domain` (`src/ccl/design/collections.md`, "A `for` loop over a
    // sum").
    if let Type::WitnessProjection(projection) = &component
        && ccl_utils::is_free(&x, &projection.term)
    {
        let collection = unbox_row(&projection.term)?;
        return row_keys_family(&x, enclosing, &component, collection, ctx);
    }
    let Some(image) = component.refinements().iter().find_map(|r| {
        r.membership_collection()
            .filter(|collection| ccl_utils::is_free(&x, collection))
            .map(Duplicate::duplicate)
    }) else {
        // A row can hold a collection keyed by the whole component. Its domain is stated
        // at earlier fields of that row, so compare the projections opened at the same 𝑥.
        let row = Expr::var(&x).with_ty(enclosing.clone());
        let collection = carried_collection(&row, &component).ok_or_else(|| {
            format!(
                "no collection in the enclosing row has domain {component}, and that domain \
                 is neither a projection nor a membership reading the row"
            )
        })?;
        return row_keys_family(&x, enclosing, &component, collection, ctx);
    };
    let keys = component.peel_refinements().clone();
    let indices = image
        .ty
        .domain()
        .ok_or_else(|| format!("a membership's collection is a function, got {}", image.ty))?;
    let image_ty = image.ty.clone();
    // Indexed, as a comprehension reaches lambda elimination: `λ 𝑟 → 𝑟 ▷ 𝑠 ▷ 𝑓` for the
    // chain `𝑠 ≫ 𝑓`, so the collection per `𝑥` is a correlated site planning rewrites
    // through `strength_over` rather than a `compose` of morphisms.
    let r = Name::fresh("__iter_record");
    let elements = match image.node {
        TypedExprNode::Compose(elements) => elements,
        node => vec![TypedExpr { node, ..image }],
    };
    let indexed = elements
        .into_iter()
        .fold(Expr::var(&r).with_ty(indices.clone()), |acc, f| {
            let ty = f.ty.codomain().unwrap_or_else(|| {
                panic!(
                    "a step of a membership's collection is a function, got {}",
                    f.ty
                )
            });
            Expr::apply(acc, f).with_ty(ty)
        });
    // Planning eliminates a lambda it builds as it compiles a refinement predicate:
    // `eliminate_lifted` runs the passes the term skipped, and the post-planning check types
    // what it returns.
    let per_row = predicates::eliminate_lifted(
        Expr::lambda(
            &x,
            Occurrence::mint(),
            enclosing.clone(),
            Expr::lambda(&r, Occurrence::mint(), indices.clone(), indexed)
                .with_ty(image_ty.clone()),
        )
        .with_ty(Type::pi(x.clone(), enclosing.clone(), image_ty.clone())),
    )
    .map_err(|e| format!("eliminating a dependent tuple's key collection: {e:?}"))?;
    let mut per_row = plan_lifted(per_row, PlanningPhase::PairCorrelatedSites, ctx)?;
    // **The head binds `𝑥` for the whole chain**, whether or not its own codomain reads it:
    // the keys `map_domain` yields are the component at `𝑥`, so its type does, and a
    // chain scopes a morphism's binder over every morphism after it.
    if let Type::Fun {
        fun_kind,
        domain,
        codomain,
        ..
    } = crate::ccl::generalize::opened(&per_row.ty)
    {
        per_row.ty = Type::pi_kinded(
            x.clone(),
            (**domain).clone(),
            (**codomain).clone(),
            fun_kind.clone(),
        );
    }
    let groups = Type::data_fun(
        keys.clone(),
        Type::data_fun(indices.clone(), indices.clone()),
    );
    let converse = Expr::builtin(Builtin::Converse).with_ty(Type::fun(image_ty, groups.clone()));
    let key_set = Type::data_fun(component.clone(), component.clone());
    let map_domain = Expr::builtin(Builtin::MapDomain).with_ty(Type::fun(groups, key_set.clone()));
    // Only the family itself binds `𝑥`, so only its type closes it. `converse` and
    // `map_domain` read it by name, as every morphism after a dependent head of a chain
    // reads that head's binder.
    Ok(
        Expr::compose(vec![per_row, converse, map_domain]).with_ty(Type::pi(
            x,
            enclosing.clone(),
            key_set,
        )),
    )
}

/// The collection in `row` with domain `keys`. A dependent product carries each later
/// field at the earlier fields of the same row, which [`Expr::projection_of`] substitutes.
fn carried_collection(row: &Expr, keys: &Type) -> Option<Expr> {
    let part = |i| carried_collection(&Expr::projection_of(row, i), keys);
    match row.ty.peel_refinements() {
        Type::Fun {
            fun_kind, domain, ..
        } if fun_kind.resolved().is_data() && domain.as_ref() == keys => {
            Some(row.clone_preserving_ids())
        }
        Type::Tuple(fields) => (0..fields.len()).find_map(part),
        Type::DepTuple(fields) => (0..fields.len()).find_map(part),
        Type::Record(fields) => fields.iter().find_map(|(label, ty)| {
            let projection =
                Expr::proj_field(label.clone()).with_ty(Type::fun(row.ty.clone(), ty.clone()));
            let field = Expr::apply(row.clone_preserving_ids(), projection).with_ty(ty.clone());
            carried_collection(&field, keys)
        }),
        _ => None,
    }
}

/// The collection whose domain the projection through `row` names.
fn unbox_row(row: &Rc<Expr>) -> Result<Expr, String> {
    let _g = provenance::enter(
        row.node_id(),
        "planning.row_keys",
        provenance::Nature::Machinery,
    );
    let stamp = crate::ccl::ty::unbox_type(&row.ty)
        .ok_or_else(|| format!("a projected value has a sum type, got {}", row.ty))?;
    let unboxed_ty = crate::ccl::ty::unboxed_type(&row.ty, row)
        .ok_or_else(|| format!("a projected value has a sum type, got {}", row.ty))?;
    let term = {
        let _frame = provenance::copy_frame("planning.row_keys_term");
        (**row).duplicate()
    };
    Ok(Expr::apply(term, Expr::builtin(Builtin::Unbox).with_ty(stamp)).with_ty(unboxed_ty))
}

/// [`keys_family`] for the collection the row carries: `𝑥 ↦ map_domain(𝑡(𝑥))`.
fn row_keys_family(
    x: &Name,
    enclosing: &Type,
    component: &Type,
    collection: Expr,
    ctx: &mut PlanningCtx,
) -> Result<Expr, String> {
    let collection_ty = collection.ty.clone();
    let per_row = predicates::eliminate_lifted(
        Expr::lambda(x, Occurrence::mint(), enclosing.clone(), collection).with_ty(Type::pi(
            x.clone(),
            enclosing.clone(),
            collection_ty,
        )),
    )
    .map_err(|e| format!("eliminating a dependent tuple's row collection: {e:?}"))?;
    let mut per_row = plan_lifted(per_row, PlanningPhase::PairCorrelatedSites, ctx)?;
    // The head binds `𝑥` for the whole chain, as in [`keys_family`].
    if let Type::Fun {
        fun_kind,
        domain,
        codomain,
        ..
    } = crate::ccl::generalize::opened(&per_row.ty)
    {
        per_row.ty = Type::pi_kinded(
            x.clone(),
            (**domain).clone(),
            (**codomain).clone(),
            fun_kind.clone(),
        );
    }
    // `map_domain` reads the collection at the position the last morphism yields it, which a
    // type after that morphism names by its binder (`src/ccl/design/type-inference.md`, "A
    // chain names each position"); the chain's own type then reads that position as the row
    // carried there.
    let mut elements = match per_row.node {
        TypedExprNode::Compose(elements) => elements,
        node => vec![TypedExpr { node, ..per_row }],
    };
    let last = elements.last().expect("a chain has a morphism");
    let yielded = crate::ccl::subst::open_codomain(
        &last.ty,
        &last
            .ty
            .codomain()
            .ok_or_else(|| format!("a row's collection is a morphism, got {}", last.ty))?,
    );
    let keys = yielded
        .domain()
        .ok_or_else(|| format!("a row's collection is a function, got {yielded}"))?;
    let map_domain = Expr::builtin(Builtin::MapDomain)
        .with_ty(Type::fun(yielded, Type::data_fun(keys.clone(), keys)));
    elements.push(map_domain);
    Ok(ccl_utils::chain_typed(
        elements,
        Type::pi(
            x.clone(),
            enclosing.clone(),
            Type::data_fun(component.clone(), component.clone()),
        ),
    ))
}

/// `component` with only its membership refinements: the domain of the collection
/// it ranges over, without the filters a comprehension applies to the elements.
fn collection_domain(component: &Type) -> Type {
    let membership: Vec<_> = component
        .refinements()
        .iter()
        .filter(|r| r.is_collection_membership())
        .cloned()
        .collect();
    let base = component.peel_refinements().clone();
    match membership.is_empty() {
        true => base,
        false => {
            let mut set = crate::ccl::ty::RefinementSet::new();
            set.extend(membership);
            Type::refined(base, set)
        }
    }
}

/// The projections out of the enclosing value that reach the collection `g` applies at the
/// pair's second component, where that collection is the enclosing value's own: `g` reads the
/// element as `(.1, .0 ≫ path) ▷ zip ≫ apply`. Empty where the enclosing value is the
/// collection.
///
/// The collection is read at `incoming`, `g`'s domain: a generalized type names its own
/// parameters, and only instantiated at the pair `g` is handed does its domain read `g`'s.
fn row_collection(g: &Expr, incoming: &Type, inner_domain: &Type) -> Option<Vec<Expr>> {
    if let TypedExprNode::Apply { function, .. } = &g.node
        && is_builtin(function, Builtin::Curry)
    {
        return None;
    }
    if let TypedExprNode::Compose(elements) = &g.node
        && let [pairing, apply, ..] = elements.as_slice()
        && is_builtin(apply, Builtin::Apply)
        && let TypedExprNode::Apply {
            argument: components,
            function: zip,
        } = &pairing.node
        && is_builtin(zip, Builtin::Zip)
        && let TypedExprNode::Tuple(parts) = &components.node
        && let [key, collection] = parts.as_slice()
        && matches!(&key.node, TypedExprNode::Proj(ProjKey::Index(1)))
        && crate::ccl::generalize::instantiate(&collection.ty, incoming)
            .codomain()
            .and_then(|c| c.domain())
            .is_some_and(|d| &d == inner_domain)
    {
        let steps: Vec<&Expr> = match &collection.node {
            TypedExprNode::Compose(steps) => steps.iter().collect(),
            _ => vec![collection],
        };
        if let [head, rest @ ..] = steps.as_slice()
            && matches!(&head.node, TypedExprNode::Proj(ProjKey::Index(0)))
            && rest
                .iter()
                .all(|s| matches!(s.node, TypedExprNode::Proj(_)))
        {
            // A recorded copy: the path stays where it is inside `𝑔`.
            let _frame = provenance::copy_frame("planning.correlated_source");
            return Some(rest.iter().map(|s| (*s).duplicate()).collect());
        }
    }
    let mut found = None;
    g.walk_children(|child| {
        if found.is_none() {
            found = row_collection(child, incoming, inner_domain);
        }
    });
    found
}

/// The projections out of a value of type `enclosing` that reach a collection over
/// `inner_domain`, where that domain differs per row: a generalized parameter, which names one
/// domain within the type it is read from. Empty where the enclosing value is the collection.
fn collection_typed_at(enclosing: &Type, inner_domain: &Type) -> Option<Vec<Expr>> {
    inner_domain.peel_refinements().generalized_param()?;
    match crate::ccl::generalize::shape(enclosing) {
        Type::Fun {
            fun_kind, domain, ..
        } if fun_kind.resolved().is_data() && domain.as_ref() == inner_domain => Some(Vec::new()),
        Type::Tuple(components) => components.iter().enumerate().find_map(|(i, component)| {
            let mut path = collection_typed_at(component, inner_domain)?;
            path.insert(
                0,
                Expr::proj_index(i).with_ty(Type::fun(enclosing.clone(), component.clone())),
            );
            Some(path)
        }),
        // A dependent tuple's first component reads no other, so it projects out as a tuple's
        // does.
        Type::DepTuple(components) => {
            let (_, first) = components.first()?;
            let mut path = collection_typed_at(first, inner_domain)?;
            path.insert(
                0,
                Expr::proj_index(0).with_ty(Type::fun(enclosing.clone(), first.clone())),
            );
            Some(path)
        }
        Type::Record(fields) => fields.iter().find_map(|(label, field)| {
            let mut path = collection_typed_at(field, inner_domain)?;
            path.insert(
                0,
                Expr::proj_field(label.clone())
                    .with_ty(Type::fun(enclosing.clone(), field.clone())),
            );
            Some(path)
        }),
        _ => None,
    }
}

/// The collection `g` applies at the pair's second component, whose domain is the one the
/// curried collection is over.
///
/// The search is for the spelling `lambda_elim` leaves — a chain headed by `.1` — and is
/// coupled to it the way a site matcher is. The domain check is what keeps an unrelated
/// `.1` out: a pair's second component is projected wherever the body reads the element,
/// and only the one feeding a collection over that domain names the source. Two collections
/// over one domain type hold the same keys, so which of them is found does not change `𝐾`.
fn inner_source<'a>(g: &'a Expr, inner_domain: &Type) -> Option<&'a Expr> {
    // A nested `curry` is a different site, reaching its own source at its own pair's `.1`,
    // and [`pair_correlated_sites`] visits it separately. Descending lets this site name
    // that one's collection wherever the two domains agree — which two literal ranges of the
    // same length routinely do.
    if let TypedExprNode::Apply { function, .. } = &g.node
        && is_builtin(function, Builtin::Curry)
    {
        return None;
    }
    if let TypedExprNode::Compose(elements) = &g.node
        && let [head, source, ..] = elements.as_slice()
        && matches!(&head.node, TypedExprNode::Proj(ProjKey::Index(1)))
        && source.ty.domain().is_some_and(|d| &d == inner_domain)
        // The result is `map_domain`'s argument, so it has to be a collection. The
        // domain check alone lets a projection through wherever its domain happens to
        // equal the inner one — two pairs of the same type routinely do — and
        // `map_domain` of a projection denotes nothing.
        && source
            .ty
            .fun_kind()
            .is_some_and(|k| k.resolved().is_data())
    {
        return Some(source);
    }
    let mut found = None;
    g.walk_children(|child| {
        if found.is_none() {
            found = inner_source(child, inner_domain);
        }
    });
    found
}

/// Emit the filter riding a correlated site's pair domain, as a term.
///
/// `lambda_elim` puts a filter on the inner binder onto the pair as a refinement on the
/// product, where the refinement's own `__elem` binds both halves and nothing is free. What
/// it cannot do is *apply* it: a refinement is a fact about the domain, and only a term
/// filters. Nothing else applies this one, because the site is a morphism under `curry`
/// rather than an iteration site, so `planning::iterate`'s `iterate`-then-`restrict` chain
/// never reaches it.
///
/// `filter_values` is the value-preserving mid-chain filter lambda elimination already emits
/// for a gate that varies with the element (`src/ccl/ops.rs`, `Builtin::FilterValues`), and a
/// gate that varies with the row is the same thing. The domain loses the refinement in every
/// slot the chain is written at, because the term now carries it.
fn emit_pair_filter(g: &mut Expr, ctx: &mut PlanningCtx) -> Result<bool, String> {
    if emit_component_filter(g, ctx)? {
        return Ok(true);
    }
    let Type::Fun {
        binder,
        fun_kind,
        domain,
        codomain,
        ..
    } = crate::ccl::generalize::opened(&g.ty)
    else {
        return Ok(false);
    };
    let Type::Refinement(bare, filters) = domain.as_ref() else {
        return Ok(false);
    };
    // Membership can already make the pair dependent. The keys then come from the
    // row, and the lifted predicate still decides which of those keys to keep.
    match bare.as_ref() {
        Type::Tuple(parts) if parts.len() == 2 => {}
        Type::DepTuple(parts) if parts.len() == 2 => {}
        _ => return Ok(false),
    }
    let pair_ty = (**bare).clone();
    let predicates = applied_last_first(filters.as_slice(), &pair_ty);
    let old_domain = (**domain).clone();
    // The binder stays: a row whose keys depend on the pair reads it in the codomain, which
    // is stored closed against it.
    let binder = binder.clone();
    let fun_kind = fun_kind.clone();
    let codomain = (**codomain).clone();
    retype_subtree(g, &old_domain, &pair_ty);
    g.ty = Type::Fun {
        binder: binder.clone(),
        fun_kind,
        domain: Box::new(pair_ty.clone()),
        codomain: codomain.clone().into(),
        capabilities: crate::ccl::capabilities::Capabilities::none(),
    };
    let mut chain = std::mem::replace(g, Expr::builtin(Builtin::Id));
    for predicate in predicates {
        let p = plan_lifted(
            fn_of_bare_predicate(&pair_ty, &predicate, &[]),
            PlanningPhase::EmitCorrelatedFilters,
            ctx,
        )?;
        let filter = apply_primitive(
            p,
            Builtin::FilterValues,
            Type::fun(pair_ty.clone(), pair_ty.clone()),
        );
        chain = compose(filter, chain).with_ty(Type::Fun {
            binder: binder.clone(),
            fun_kind: crate::ccl::FunKind::Compute,
            domain: Box::new(pair_ty.clone()),
            codomain: Box::new(codomain.clone()),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        });
    }
    *g = chain;
    Ok(true)
}

#[test]
fn a_filter_on_a_dependent_pair_keeps_the_rows_own_keys() {
    use crate::ccl::planning::test_helpers::{bool_ty, int_ty, refined_ty, var};

    let x = Name::from("x");
    let values = Type::data_fun(Type::UIntRange(3), int_ty());
    let contains = apply_primitive(
        Expr::var(&x).with_ty(values.clone()),
        Builtin::CollectionContains,
        Type::fun(int_ty(), bool_ty()),
    );
    let member =
        Expr::apply(Expr::var(Name::elem()).with_ty(int_ty()), contains).with_ty(bool_ty());
    let keys = refined_ty(int_ty(), member);
    let pair = Type::dep_tuple(vec![(Some(x), values), (None, keys)]);
    assert!(matches!(pair, Type::DepTuple(_)));
    let keep = var("keep").with_ty(Type::fun(pair.clone(), bool_ty()));
    let predicate =
        Expr::apply(Expr::var(Name::elem()).with_ty(pair.clone()), keep).with_ty(bool_ty());
    let narrowed = refined_ty(pair.clone(), predicate);
    let mut g = var("read").with_ty(Type::fun(narrowed, int_ty()));
    assert!(emit_pair_filter(&mut g, &mut PlanningCtx::of(std_checker())).unwrap());
    assert_eq!(g.ty.domain(), Some(pair));
    let TypedExprNode::Compose(chain) = &g.node else {
        panic!("the filter must run before the read");
    };
    let TypedExprNode::Apply { function, .. } = &chain[0].node else {
        panic!("expected a filter on the pair");
    };
    assert!(is_builtin(function, Builtin::FilterValues));
}

/// The predicates of `filters` on `base`, the one applied last first: each is composed in
/// front of the chain built so far, which puts the first one applied at the chain's head. The
/// order is [`application_order`](crate::ccl::application_order)'s, so a filter reading a value
/// another narrowed, as a group read at a key is defined only at its group's keys, runs after it.
fn applied_last_first(filters: &[crate::ccl::Refinement], base: &Type) -> Vec<Rc<TypedExpr>> {
    let mut ordered: Vec<Rc<TypedExpr>> = crate::ccl::application_order(filters, base)
        .map(|(r, _)| Rc::clone(&r.predicate))
        .collect();
    ordered.reverse();
    ordered
}

/// Emit the filter a dependent pair's second component carries: `(𝑎 : 𝐴) × {𝐾 | 𝑝(𝑎, ·)}`, a
/// correlated filter that `lambda_elim` keeps on the component. Each row ranges over `𝐾`'s keys,
/// so the site runs over the product `(𝐴, 𝐾)`, or `(𝑎 : 𝐴) × 𝐾(𝑎)` where the keys read the row,
/// and `filter_values` keeps the pairs `𝑝` holds for, `λ 𝑞 → 𝑝(𝑞.0, 𝑞.1)`. The pairs it keeps are
/// the dependent tuple's elements, so it is typed from the product to the dependent tuple, and
/// `𝑔` keeps the domain it was written at.
fn emit_component_filter(g: &mut Expr, ctx: &mut PlanningCtx) -> Result<bool, String> {
    let Some(Type::DepTuple(components)) = g.ty.domain().map(|d| d.peel_refinements().clone())
    else {
        return Ok(false);
    };
    let [(first_name, first), (_, second)] = components.as_slice() else {
        return Ok(false);
    };
    let a = first_name.clone().unwrap_or_else(|| Name::fresh("__x"));
    let second = crate::ccl::subst::open_pi_binder(
        &crate::ccl::subst::Mapping::Rename(a.clone()),
        first,
        second,
        crate::ccl::Ids::Fresh,
    );
    let filters: Vec<crate::ccl::Refinement> = second
        .refinements()
        .iter()
        .filter(|r| !r.is_collection_membership())
        .cloned()
        .collect();
    if filters.is_empty()
        || second
            .refinements()
            .iter()
            .any(|r| r.is_collection_membership() && ccl_utils::is_free(&a, &r.predicate))
    {
        return Ok(false);
    }
    // The filters move onto the chain as `filter_values`; a membership refinement says which
    // keys exist, which the collection the row is read from demands on its domain, so it stays.
    let keys = Type::refined(
        second.peel_refinements().clone(),
        second
            .refinements()
            .iter()
            .filter(|r| r.is_collection_membership())
            .cloned()
            .collect(),
    );
    let dependent = g.ty.domain().expect("matched a function's domain");
    // **Keys reading the row**, each row's own collection (a boxed row's `σ₁(𝑎)`), keep the
    // product dependent: `(𝑎 : 𝐴) × 𝐾(𝑎)`, whose second component is typed at the first.
    let product = Type::dep_tuple(vec![(Some(a.clone()), first.clone()), (None, keys.clone())]);
    let reads_row = matches!(product, Type::DepTuple(_));
    let proj = |of: Expr, index: usize, ty: &Type| {
        Expr::apply(
            of,
            Expr::proj_index(index).with_ty(Type::fun(product.clone(), ty.clone())),
        )
        .with_ty(ty.clone())
    };
    let component_at = |p: &Name, index: usize| {
        product
            .component_type(index, |j, ty| {
                proj(Expr::var(p).with_ty(product.clone()), j, ty)
            })
            .expect("a pair has two components")
    };
    let at = |index: usize| {
        let ty = component_at(&Name::elem(), index);
        // `.1` out of a dependent pair is a Pi: its own binder reads the pair it is handed.
        let proj_ty = if reads_row && index == 1 {
            let own = Name::fresh("__pair");
            Type::pi(own.clone(), product.clone(), component_at(&own, index))
        } else {
            Type::fun(product.clone(), ty.clone())
        };
        Expr::apply(
            Expr::var(Name::elem()).with_ty(product.clone()),
            Expr::proj_index(index).with_ty(proj_ty),
        )
        .with_ty(ty)
    };
    let mut chain = std::mem::replace(g, Expr::builtin(Builtin::Id));
    // The chain keeps `𝑔`'s binder: a row whose keys depend on the pair reads it in the
    // codomain, which is stored closed against it. A generic type is read at its body
    // (`crate::ccl::generalize::close_free_params` closes what is built from it).
    let Type::Fun {
        binder, codomain, ..
    } = crate::ccl::generalize::opened(&chain.ty).clone()
    else {
        unreachable!("matched a function")
    };
    let mut kept = Type::fun(product.clone(), dependent.clone());
    for predicate in applied_last_first(&filters, &keys) {
        // The element read first, then `𝑎`, which a nested refinement reads as `__elem^1.0`
        // (`src/ccl/design/type-inference.md`, "Lifting a filter onto the pair").
        let on_element =
            crate::ccl::subst::Subst::discharge(Name::elem(), at(1)).apply_expr(&predicate);
        let over_pair =
            crate::ccl::subst::Subst::discharge(a.clone(), at(0)).apply_expr(&on_element);
        let p = plan_lifted(
            fn_of_bare_predicate(&product, &over_pair, &[]),
            PlanningPhase::EmitCorrelatedFilters,
            ctx,
        )?;
        let filter = apply_primitive(p, Builtin::FilterValues, kept.clone());
        chain = compose(filter, chain).with_ty(Type::Fun {
            binder: binder.clone(),
            fun_kind: crate::ccl::FunKind::Compute,
            domain: Box::new(product.clone()),
            codomain: codomain.clone(),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        });
        kept = Type::fun(product.clone(), product.clone());
    }
    *g = chain;
    Ok(true)
}

/// Rewrite the refined pair domain to its bare product in every type slot at or below `e`:
/// the domain is the type every morphism in the chain is written at, so one slot is never
/// the only one. A refinement predicate's own slots count: a row whose keys depend on the
/// pair reads it in its domain's predicate, through projections written at the pair.
fn retype_subtree(e: &mut Expr, old: &Type, bare: &Type) {
    retype_subtree_in(e, old, bare, &PredMemo::default());
}

fn retype_subtree_in(e: &mut Expr, old: &Type, bare: &Type, memo: &PredMemo<()>) {
    e.walk_type_slots_mut(|ty| replace_domain(ty, old, bare, memo));
    e.walk_children_mut(|child| retype_subtree_in(child, old, bare, memo));
}

/// Replace the refined pair with its bare product wherever it occurs inside `ty`, not only
/// where `ty` is it: a morphism in the chain is written at `pair ⇒ 𝑉`, so the occurrence
/// is the domain of a function type rather than the slot itself.
fn replace_domain(ty: &mut Type, old: &Type, bare: &Type, memo: &PredMemo<()>) {
    if ty == old {
        *ty = bare.clone();
        return;
    }
    if let Type::Refinement(_, refinements) = ty {
        refinements.rewrite_each(|_, refinement| {
            memo.rebuild(refinement, &(), |pred| {
                if !mentions_type(pred, old) {
                    return false;
                }
                retype_subtree_in(pred, old, bare, memo);
                true
            });
        });
    }
    ty.walk_children_mut(|child| replace_domain(child, old, bare, memo));
}

/// Whether `old` occurs in a type slot at or below `e`, its predicates' slots included.
fn mentions_type(e: &Expr, old: &Type) -> bool {
    fn in_type(ty: &Type, old: &Type) -> bool {
        ty == old
            || ty
                .refinements()
                .iter()
                .any(|r| mentions_type(&r.predicate, old))
            || ty.any_child(|c| in_type(c, old))
    }
    let mut found = false;
    e.walk_type_slots(|ty| found = found || in_type(ty, old));
    found || e.any_child(|c| mentions_type(c, old))
}

#[cfg(test)]
mod tests {
    use super::super::test_helpers::*;
    use super::*;

    /// `λ 𝑘 → λ 𝑖 : σ₁(𝑚) → 𝑘` has one value per key of `𝑚`, even though the body
    /// never applies `𝑚`.
    #[test]
    fn a_correlated_projection_ranges_over_the_keys_of_its_sum() {
        let m = var("m").with_ty(Type::map_of(int_ty(), int_ty()));
        let keys = crate::ccl::typed::unbox(m).ty.domain().unwrap();
        let pair = tuple_ty(vec![int_ty(), keys.clone()]);
        let projection =
            Expr::new(TypedExprNode::Proj(ProjKey::Index(0))).with_ty(fun_ty(pair, int_ty()));
        let site = apply_builtin(
            projection.duplicate(),
            Builtin::Curry,
            projection.ty,
            fun_ty(int_ty(), data_fun_ty(keys, int_ty())),
        );
        let planned = through_strength(&site, &mut PlanningCtx::of(std_checker()))
            .unwrap()
            .unwrap();
        let plan = symbolic(&planned);
        assert!(plan.contains("m ▷ unbox ▷ map_domain"), "{plan}");
    }
}
