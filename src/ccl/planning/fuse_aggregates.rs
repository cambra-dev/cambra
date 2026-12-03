//! Fold several aggregations of one collection as one `aggregates`
//! (`src/ccl/design/optimization.md`, "Aggregations of one collection fold as one").

use smol_str::SmolStr;

use super::*;
use crate::ccl::expr::RecordEntry;
use crate::ccl::ty::FunKind;
use crate::ccl::{AggregateComponent, AggregateKind, Aggregates, Label};

/// Rewrite every `zip` whose arms each aggregate an element-wise map of the zip's input into a
/// map to records followed by one `aggregates`:
///
/// ```text
/// (𝑎₁: 𝑔₁ ▷ map ≫ 𝛼₁, …, 𝑎ₙ: 𝑔ₙ ▷ map ≫ 𝛼ₙ) ▷ zip
///     ⟹  (𝑎₁: 𝑔₁, …, 𝑎ₙ: 𝑔ₙ) ▷ zip ▷ map ≫ aggregates(𝑎₁: 𝛼₁, …, 𝑎ₙ: 𝛼ₙ)
/// ```
///
/// The zip's input is a collection, `𝐷 ⤇ 𝑉`, and each `𝑔ᵢ` maps one element `𝑉 ⇒ 𝑊ᵢ`. A tuple
/// zip fuses the same way, its fields named by position. Bottom-up, so a zip inside an arm is
/// fused before the arm is read.
///
/// A run of adjacent `let`s that each aggregate an element-wise map of one let-bound collection
/// `𝑋` folds the same way, into one `let` of the `aggregates` that each binding projects:
///
/// ```text
/// let 𝑥₁ = (𝑋 ≫ 𝑔₁) ▷ 𝛼₁ in … let 𝑥ₙ = (𝑋 ≫ 𝑔ₙ) ▷ 𝛼ₙ in body
///     ⟹  let 𝑥 = (𝑋 ≫ (𝑔₁, …, 𝑔ₙ) ▷ zip) ▷ aggregates(_0: 𝛼₁, …) in let 𝑥₁ = 𝑥.0 in … body
/// ```
///
/// The `let` rewrite runs before the walk descends, so it reads a run from its first binding: a
/// run fused from its second binding would leave the first beside an `aggregates`, which is no
/// component. The `zip` rewrite runs after the walk, so it reads arms already fused.
pub(super) fn fuse_aggregates(expr: &mut Expr) {
    fuse_let_run(expr);
    expr.walk_children_mut(fuse_aggregates);
    if let Some(fused) = fused_zip(expr) {
        *expr = fused;
    }
}

/// The fused form of `expr` where it is a zip of at least two aggregations of element-wise maps
/// of its input.
fn fused_zip(expr: &Expr) -> Option<Expr> {
    let TypedExprNode::Apply { argument, function } = &expr.node else {
        return None;
    };
    if !is_builtin(function, Builtin::Zip) {
        return None;
    }
    // Each arm with the field its result is stored under: a record's label, or a tuple
    // position's field name.
    let arms: Vec<(Option<&Label>, SmolStr, &Expr)> = match &argument.node {
        TypedExprNode::Record(entries) => entries
            .iter()
            .map(|e| (Some(&e.label), e.label.runtime_key(), &e.value))
            .collect(),
        TypedExprNode::Tuple(elts) => elts
            .iter()
            .enumerate()
            .map(|(i, e)| (None, crate::interpreter::tuple_field(i), e))
            .collect(),
        _ => return None,
    };
    if arms.len() < 2 || !reads_no_binder(&expr.ty) {
        return None;
    }
    // The zip's input, the collection every arm folds.
    let input = expr.ty.domain()?.peel_refinements().clone();
    let Type::Fun {
        fun_kind: FunKind::Data(_),
        codomain: element,
        ..
    } = &input
    else {
        return None;
    };
    let element = (**element).clone();
    // The recording spans the match: reading an arm duplicates its element map, and a zip whose
    // later arm does not match drops the copies, as transients of this node.
    let _g = provenance::enter(
        expr.node_id(),
        "planning.fuse_aggregates",
        provenance::Nature::Machinery,
    );
    let mut maps = Vec::with_capacity(arms.len());
    let mut components = Vec::with_capacity(arms.len());
    for (_, field, arm) in &arms {
        let (map, kind) = aggregated_map(arm, &element)?;
        maps.push(map);
        components.push(AggregateComponent {
            field: Some(field.clone()),
            kind,
        });
    }

    // `(𝑎₁: 𝑔₁, …) ▷ zip : 𝑉 ⇒ {𝑎₁: 𝑊₁, …}`, the record each element maps to.
    let row_ty = match &argument.node {
        TypedExprNode::Record(_) => Type::record(
            arms.iter()
                .zip(&maps)
                .map(|((label, _, _), map)| {
                    (
                        (*label).expect("a record arm has a label").clone(),
                        map.ty.codomain().expect("an element map").clone(),
                    )
                })
                .collect(),
        ),
        _ => Type::Tuple(
            maps.iter()
                .map(|map| map.ty.codomain().expect("an element map").clone())
                .collect(),
        ),
    };
    let row_arg = match &argument.node {
        TypedExprNode::Record(entries) => {
            let entries: Vec<RecordEntry> = entries
                .iter()
                .zip(maps)
                .map(|(entry, map)| RecordEntry {
                    label: entry.label.clone(),
                    label_occurrence: entry.label_occurrence.duplicate(),
                    value: map,
                })
                .collect();
            let ty = Type::record(
                entries
                    .iter()
                    .map(|e| (e.label.clone(), e.value.ty.clone()))
                    .collect(),
            );
            Expr::new(TypedExprNode::Record(entries)).with_ty(ty)
        }
        _ => {
            let ty = Type::Tuple(maps.iter().map(|m| m.ty.clone()).collect());
            Expr::tuple(maps).with_ty(ty)
        }
    };
    let row = apply_primitive(row_arg, Builtin::Zip, Type::fun(element, row_ty.clone()));
    // `row ▷ map : (𝐷 ⤇ 𝑉) ⇒ (𝐷 ⤇ {𝑎₁: 𝑊₁, …})`: the input's own domain and binder, holding
    // records. The refinements of the input as a whole are peeled: they constrain values, which
    // the records replace.
    let rows_ty = with_codomain(&input, row_ty);
    let mapped = apply_primitive(row, Builtin::Map, Type::fun(input, rows_ty.clone()));
    let result_ty = expr.ty.codomain()?.clone();
    let aggregate = Expr::builtin(Builtin::Aggregates(Aggregates::new(components)))
        .with_ty(Type::fun(rows_ty, result_ty));
    Some(Expr::compose(vec![mapped, aggregate]).with_ty(expr.ty.clone()))
}

/// The element map and the aggregation of an arm that folds an element-wise map of its input,
/// `𝑔 ▷ map ≫ 𝛼`, with the map retyped to take one `element`. A constant arm reaches here as
/// planning writes a comprehension whose body reads no element, `(map_domain, 𝑐 ▷ const) ▷
/// curry_over ≫ 𝛼`: over the input's own keys, which is `(𝑐 ▷ const) ▷ map`.
fn aggregated_map(arm: &Expr, element: &Type) -> Option<(Expr, AggregateKind)> {
    // A bare aggregation folds the elements as they are: `simplify` removed its `id ▷ map`.
    if let TypedExprNode::Builtin(fold) = &arm.node {
        let kind = fold.as_aggregate().filter(is_component)?;
        let id = Expr::builtin(Builtin::Id).with_ty(Type::fun(element.clone(), element.clone()));
        return Some((id, kind));
    }
    let TypedExprNode::Compose(elts) = &arm.node else {
        return None;
    };
    let [map, fold] = elts.as_slice() else {
        return None;
    };
    let TypedExprNode::Builtin(fold) = &fold.node else {
        return None;
    };
    let kind = fold.as_aggregate().filter(is_component)?;
    let TypedExprNode::Apply { argument, function } = &map.node else {
        return None;
    };
    if is_builtin(function, Builtin::Map) {
        // `𝑔 ▷ map`: 𝑔 already maps one element. It must keep every element: one it drops,
        // at a `variant_project` say, would drop from every component's row.
        let g = (**argument).duplicate();
        if g.ty.domain()?.peel_refinements() != element.peel_refinements()
            || !crate::ccl::simplify::preserves_domain(&g)
        {
            return None;
        }
        return Some((g, kind));
    }
    if is_builtin(function, Builtin::CurryOver) {
        let TypedExprNode::Tuple(pair) = &argument.node else {
            return None;
        };
        let [keys, morphism] = pair.as_slice() else {
            return None;
        };
        if !is_builtin(keys, Builtin::MapDomain) {
            return None;
        }
        let TypedExprNode::Apply {
            argument: constant,
            function: konst,
        } = &morphism.node
        else {
            return None;
        };
        if !is_builtin(konst, Builtin::Const) {
            return None;
        }
        let value_ty = constant.ty.clone();
        let g = apply_primitive(
            (**constant).duplicate(),
            Builtin::Const,
            Type::fun(element.clone(), value_ty),
        );
        return Some((g, kind));
    }
    None
}

/// `collection`, a data function, with its codomain replaced by `codomain`.
fn with_codomain(collection: &Type, codomain: Type) -> Type {
    let Type::Fun {
        binder,
        fun_kind,
        domain,
        capabilities,
        ..
    } = collection
    else {
        unreachable!("the zip's input is a collection: {collection}")
    };
    Type::Fun {
        binder: binder.clone(),
        fun_kind: fun_kind.clone(),
        domain: domain.clone(),
        codomain: Box::new(codomain),
        capabilities: capabilities.clone(),
    }
}

/// One `let` of a run that [`fuse_let_run`] folds: its source, and its element map and
/// aggregation.
struct Folded {
    source: Source,
    map: Expr,
    kind: AggregateKind,
}

/// The collection an aggregated `let` reads.
enum Source {
    /// A let-bound collection, read by name.
    Var(Name, Type),
    /// The `iterate` that enumerates a domain, for a comprehension whose body reads no element.
    Domain(Type),
}

/// Fold the run of aggregated `let`s that starts at `expr` into one, where the run holds at
/// least two over one let-bound collection.
fn fuse_let_run(expr: &mut Expr) {
    if !matches!(expr.node, TypedExprNode::Let { .. }) {
        return;
    }
    let _g = provenance::enter(
        expr.node_id(),
        "planning.fuse_aggregates",
        provenance::Nature::Machinery,
    );
    // The run's `let`s, outermost first, each read as a fold.
    let mut run: Vec<(Name, Folded)> = Vec::new();
    let mut node = &*expr;
    while let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &node.node
    {
        let Some(folded) = folded_let(bound_expr) else {
            break;
        };
        // A later binding's map must not read an earlier one, which the fused `let` binds
        // only after the fold.
        if run
            .iter()
            .any(|(name, _)| ccl_utils::count_free(name, &folded.map) > 0)
        {
            break;
        }
        run.push((binding.name.clone(), folded));
        node = body;
    }
    // The run's collection, which every `let` reads by name or by its domain.
    let Some((name, collection)) = run.iter().find_map(|(_, f)| match &f.source {
        Source::Var(name, ty) => Some((name.clone(), ty.clone())),
        Source::Domain(_) => None,
    }) else {
        return;
    };
    // An `iterate` enumerates its domain, refinements included, so it reads the collection's
    // keys exactly where the two domains are one type.
    let domain = collection.peel_refinements().domain();
    let same = |f: &Folded| match &f.source {
        Source::Var(n, _) => *n == name,
        Source::Domain(d) => Some(d) == domain.as_ref(),
    };
    let len = run.iter().take_while(|(_, f)| same(f)).count();
    if len < 2 {
        return;
    }
    run.truncate(len);
    let Type::Fun {
        codomain: element, ..
    } = collection.peel_refinements()
    else {
        return;
    };
    let element = (**element).clone();

    let mut maps = Vec::with_capacity(len);
    let mut components = Vec::with_capacity(len);
    let mut results = Vec::with_capacity(len);
    for (i, (_, folded)) in run.into_iter().enumerate() {
        components.push(AggregateComponent {
            field: Some(crate::interpreter::tuple_field(i)),
            kind: folded.kind,
        });
        maps.push(match folded.source {
            Source::Var(..) => folded.map,
            // A constant read per key is the same constant per element.
            Source::Domain(_) => {
                let TypedExprNode::Apply { argument, .. } = folded.map.node else {
                    unreachable!("a domain's map is a constant")
                };
                let value_ty = argument.ty.clone();
                apply_primitive(
                    *argument,
                    Builtin::Const,
                    Type::fun(element.clone(), value_ty),
                )
            }
        });
    }
    // Each `let`'s result type, its binder's type.
    let mut node = &*expr;
    for _ in 0..len {
        let TypedExprNode::Let { binding, body, .. } = &node.node else {
            unreachable!("the run is a chain of `let`s")
        };
        results.push(binding.ty.clone());
        node = body;
    }
    let row_ty = Type::Tuple(
        maps.iter()
            .map(|m| m.ty.codomain().expect("an element map").clone())
            .collect(),
    );
    let maps_ty = Type::Tuple(maps.iter().map(|m| m.ty.clone()).collect());
    let row = apply_primitive(
        Expr::tuple(maps).with_ty(maps_ty),
        Builtin::Zip,
        Type::fun(element, row_ty),
    );
    let rows = typed_compose(vec![Expr::var(name).with_ty(collection), row]);
    let result_ty = Type::Tuple(results.clone());
    let fused = apply_primitive(
        rows,
        Builtin::Aggregates(Aggregates::new(components)),
        result_ty.clone(),
    );
    let aggregates = Name::fresh("__aggregates");

    // Each `let` of the run binds its projection of the `aggregates`.
    let mut node = &mut *expr;
    for (i, result) in results.into_iter().enumerate() {
        let TypedExprNode::Let {
            bound_expr, body, ..
        } = &mut node.node
        else {
            unreachable!("the run is a chain of `let`s")
        };
        let projection = Expr::new(TypedExprNode::Proj(ProjKey::Index(i)))
            .with_ty(Type::fun(result_ty.clone(), result.clone()));
        **bound_expr = Expr::apply(
            Expr::var(aggregates.clone()).with_ty(result_ty.clone()),
            projection,
        )
        .with_ty(result);
        node = body;
    }
    let run = std::mem::replace(expr, Expr::new(TypedExprNode::Abstract));
    let ty = run.ty.clone();
    *expr =
        Expr::let_bind(aggregates, crate::ccl::expr::Occurrence::mint(), fused, run).with_ty(ty);
}

/// A `let`'s initializer read as a fold of an element-wise map of a collection: `(𝑋 ≫ 𝑔) ▷ 𝛼`
/// over a let-bound `𝑋`, `𝑋 ▷ 𝛼` folding its elements as they are, or `(iterate ≫ 𝑐 ▷ const)
/// ▷ 𝛼` over a domain. A domain's map is `𝑐 ▷ const` as written; the fused map retypes it.
fn folded_let(bound: &Expr) -> Option<Folded> {
    let TypedExprNode::Apply { argument, function } = &bound.node else {
        return None;
    };
    let TypedExprNode::Builtin(fold) = &function.node else {
        return None;
    };
    let kind = fold.as_aggregate().filter(is_component)?;
    let collection_var = |e: &Expr| match &e.node {
        TypedExprNode::Var(name)
            if matches!(
                e.ty.peel_refinements(),
                Type::Fun {
                    fun_kind: FunKind::Data(_),
                    ..
                }
            ) =>
        {
            Some(Source::Var(name.clone(), e.ty.clone()))
        }
        _ => None,
    };
    if let Some(source) = collection_var(argument) {
        let element = argument.ty.peel_refinements().codomain()?.clone();
        let id = Expr::builtin(Builtin::Id).with_ty(Type::fun(element.clone(), element));
        return Some(Folded {
            source,
            map: id,
            kind,
        });
    }
    let TypedExprNode::Compose(elts) = &argument.node else {
        return None;
    };
    let (head, rest) = elts.split_first()?;
    if ccl_utils::is_iterate_marker(head) {
        let [constant] = rest else {
            return None;
        };
        let TypedExprNode::Apply { function, .. } = &constant.node else {
            return None;
        };
        if !is_builtin(function, Builtin::Const) {
            return None;
        }
        return Some(Folded {
            source: Source::Domain(head.ty.domain()?.clone()),
            map: constant.duplicate(),
            kind,
        });
    }
    let source = collection_var(head)?;
    // The maps must keep every key: one they drop would drop from every component's row.
    if !rest.iter().all(crate::ccl::simplify::preserves_domain) {
        return None;
    }
    let map = match rest {
        [] => return None,
        [g] => g.duplicate(),
        gs => typed_compose(gs.iter().map(Duplicate::duplicate).collect()),
    };
    Some(Folded { source, map, kind })
}

/// Whether the function type `ty` reads its input through no binder, so a rewrite may build its
/// steps' types from its domain and codomain alone.
fn reads_no_binder(ty: &Type) -> bool {
    match ty.peel_refinements() {
        Type::Poly(p) if p.is_generalized() => reads_no_binder(&p.body),
        Type::Fun { binder, .. } => matches!(binder, crate::ccl::ty::FunBinder::None),
        _ => false,
    }
}

/// Whether `kind` can be one component of several ([`Aggregates`]): a total fold.
fn is_component(kind: &AggregateKind) -> bool {
    !kind.is_partial()
}
