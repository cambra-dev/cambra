//! A group-by's aggregation, folded from the rows into the groups their keys name.
//!
//! The group-by rewrite ([`super::groupby`]) leaves `(iterate ≫ 𝐶 ≫ 𝑘) ▷ converse ≫ 𝐶 ▷ map`,
//! the groups of `𝐶`'s rows by their key `𝑘`, and the aggregation over each group composes after
//! it. Where every step between them acts on one element of a group at a time, the groups are
//! never needed as collections:
//!
//! ```text
//! (iterate ≫ C ≫ k) ▷ converse ≫ C ▷ map ≫ s1 ≫ … ≫ sn ≫ agg
//!     ⟹  (iterate ≫ C ≫ (k, c) ▷ zip) ▷ agg{keyed}
//! ```
//!
//! Over a let-bound collection `𝐶`, the keys are `𝐶 ≫ 𝑘` and the rows `𝐶 ≫ (𝑘, 𝑐) ▷ zip`, with no
//! `iterate`.
//!
//! The contribution `𝑐` is the steps read as a function of one element. A step `𝑓 ▷ map` applies
//! `𝑓`, `(map_domain, 𝑣 ▷ const) ▷ curry_over` replaces the element by `𝑣`, and `id ▷ map` does
//! nothing. A filter step `(𝑞 ▷ filter_values) ▷ map` makes `𝑐` an option: the rows `𝑞` keeps
//! continue, and the rows it drops contribute `` `none ``, so a group whose rows a filter drops
//! keeps its key and folds nothing:
//!
//! ```text
//! (q ▷ filter_values ≫ c′) ⊔ ((q ≫ not_fn) ▷ filter_values ≫ `none(unit) ▷ const)
//! ```
//!
//! where `𝑐′` is the steps after the filter, ending in `` variant_wrap(`some) ``. The
//! conditional computes `𝑐′` only on the rows `𝑞` keeps, so a step that faults on a dropped row
//! does not run there.
//!
//! The design is in `src/ccl/design/optimization.md`, "A group-by's aggregation folds the rows".

use super::*;
use crate::ccl::expr::Occurrence;
use crate::ccl::{AggregateKind, Aggregation, Duplicate, FieldKey, V_NONE, V_SOME};

/// Fold every group-by's aggregation that is not lifted over an enclosing level.
pub(super) fn fold_group_bys(expr: &mut Expr) {
    fold_in(expr);
}

/// [`fold_group_bys`] beneath `expr`. A term that a node lifts over the elements of its input
/// is converted with that input, beneath an enclosing level, so the walk does not descend into
/// one.
fn fold_in(expr: &mut Expr) {
    if let TypedExprNode::Apply { function, .. } = &expr.node
        && let TypedExprNode::Builtin(
            Builtin::Map | Builtin::CurryOver | Builtin::StrengthOver | Builtin::Curry,
        ) = &function.node
    {
        return;
    }
    if matches!(
        expr.node,
        TypedExprNode::Lambda { .. } | TypedExprNode::Transact { .. }
    ) {
        return;
    }
    expr.walk_children_mut(fold_in);
    let TypedExprNode::Compose(elems) = &expr.node else {
        return;
    };
    // Recorded as the group-by rewrite's: the keyed fold is what the user's `groupby` and the
    // aggregation over its groups denote, as the bucketize chain is.
    let _g = provenance::enter(
        expr.node_id(),
        "planning.groupby",
        provenance::Nature::Expansion,
    );
    let Some((fused, consumed)) = folded(elems, &expr.ty) else {
        return;
    };
    let TypedExprNode::Compose(elems) = &mut expr.node else {
        unreachable!("matched above")
    };
    elems.splice(..consumed, [fused]);
    if elems.len() == 1 {
        let ty = expr.ty.clone();
        let TypedExprNode::Compose(mut elems) =
            std::mem::replace(&mut expr.node, TypedExprNode::Tuple(vec![]))
        else {
            unreachable!("matched above")
        };
        *expr = elems.pop().expect("one element").with_ty(ty);
    }
}

/// One step between a group-by and its aggregation, read as a function of one element.
enum Step<'a> {
    /// `𝑓 ▷ map`: the element becomes `𝑓` of it.
    Map(&'a Expr),
    /// `(𝑞 ▷ filter_values) ▷ map`: the element continues where `𝑞` holds. Holds the
    /// `𝑞 ▷ filter_values` node and `𝑞`.
    Filter {
        filter: &'a Expr,
        predicate: &'a Expr,
    },
    /// `(map_domain, 𝑣 ▷ const) ▷ curry_over`: the element becomes `𝑣`.
    Constant(&'a Expr),
}

/// The keyed fold of the group-by heading `elems`, a chain of type `chain`, and how many of
/// `elems` it replaces.
fn folded(elems: &[Expr], chain: &Type) -> Option<(Expr, usize)> {
    let [head, read, rest @ ..] = elems else {
        return None;
    };
    let TypedExprNode::Apply {
        argument: keys,
        function,
    } = &head.node
    else {
        return None;
    };
    if !is_builtin(function, Builtin::Converse) {
        return None;
    }
    let TypedExprNode::Compose(key_elems) = &keys.node else {
        return None;
    };
    // The keys read the collection's elements, after the `iterate` that enumerates its rows or,
    // for a let-bound collection, from the collection itself.
    let is_iterate = |e: &Expr| is_builtin(e, Builtin::Iterate) || ccl_utils::is_iterate_marker(e);
    let (iterate, collection, key) = match key_elems.as_slice() {
        [iterate, collection, key @ ..] if is_iterate(iterate) => (Some(iterate), collection, key),
        [collection, key @ ..] if matches!(collection.node, TypedExprNode::Var(_)) => {
            (None, collection, key)
        }
        _ => return None,
    };
    if key.is_empty() {
        return None;
    }
    // The groups read back the collection the keys were read from.
    let TypedExprNode::Apply {
        argument: read_back,
        function,
    } = &read.node
    else {
        return None;
    };
    if !is_builtin(function, Builtin::Map)
        || crate::ccl::ty::cmp_term_modulo_ty_slots(read_back, collection).is_ne()
    {
        return None;
    }
    let aggregation = rest.iter().position(|e| as_aggregation(e).is_some())?;
    let kind = as_aggregation(&rest[aggregation])?;
    let steps: Vec<Step> = rest[..aggregation]
        .iter()
        .map(step)
        .collect::<Option<Vec<_>>>()?
        .into_iter()
        .flatten()
        .collect();
    let element = collection.ty.codomain()?;
    let (contribution, filtered) = contribution(&element, &steps)?;
    let key = match key {
        [one] => one.duplicate(),
        many => typed_compose(many.iter().map(Duplicate::duplicate).collect()),
    };
    let key_ty = key.ty.codomain()?;
    let row_ty = Type::Tuple(vec![key_ty, contribution.ty.codomain()?]);
    let pair_ty = Type::Tuple(vec![key.ty.clone(), contribution.ty.clone()]);
    let zip = apply_primitive(
        Expr::tuple(vec![key, contribution]).with_ty(pair_ty),
        Builtin::Zip,
        Type::fun(element, row_ty),
    );
    let rows = typed_compose(
        iterate
            .into_iter()
            .chain([collection])
            .map(Duplicate::duplicate)
            .chain([zip])
            .collect(),
    );
    let consumed = 2 + aggregation + 1;
    let result_ty = match consumed == elems.len() {
        true => chain.clone(),
        false => typed_compose(elems[..consumed].iter().map(Duplicate::duplicate).collect()).ty,
    };
    let fused = apply_primitive(
        rows,
        Builtin::KeyedFold(Aggregation { kind, filtered }),
        result_ty,
    );
    Some((fused, consumed))
}

/// The aggregation `expr` composes after the groups, if it is one.
fn as_aggregation(expr: &Expr) -> Option<AggregateKind> {
    match &expr.node {
        TypedExprNode::Builtin(b) => b.as_aggregate(),
        _ => None,
    }
}

/// `expr` read as a step on one element: `Some(None)` for a step that does nothing, and `None`
/// for one that is not a step on one element.
fn step(expr: &Expr) -> Option<Option<Step<'_>>> {
    let TypedExprNode::Apply { argument, function } = &expr.node else {
        return None;
    };
    let TypedExprNode::Builtin(builtin) = &function.node else {
        return None;
    };
    match builtin {
        Builtin::Map => match &argument.node {
            TypedExprNode::Builtin(Builtin::Id) => Some(None),
            TypedExprNode::Apply {
                argument: predicate,
                function,
            } if is_builtin(function, Builtin::FilterValues) => Some(Some(Step::Filter {
                filter: argument,
                predicate,
            })),
            // A function `map` lifts over a group applies to each of its elements.
            _ => Some(Some(Step::Map(argument))),
        },
        Builtin::CurryOver => {
            let TypedExprNode::Tuple(parts) = &argument.node else {
                return None;
            };
            let [domain, constant] = parts.as_slice() else {
                return None;
            };
            let TypedExprNode::Apply {
                argument: value,
                function,
            } = &constant.node
            else {
                return None;
            };
            (is_builtin(domain, Builtin::MapDomain) && is_builtin(function, Builtin::Const))
                .then_some(Some(Step::Constant(value)))
        }
        _ => None,
    }
}

/// The contribution of an element of type `element` after `steps`, a function of the element,
/// and whether it is an option.
fn contribution(element: &Type, steps: &[Step]) -> Option<(Expr, bool)> {
    let filtered = steps.iter().any(|s| matches!(s, Step::Filter { .. }));
    let chain = match filtered {
        false => plain(element, steps)?,
        true => optional(element, steps)?,
    };
    Some((chain, filtered))
}

/// `steps`, none of them a filter, as a function of an element of type `element`.
fn plain(element: &Type, steps: &[Step]) -> Option<Expr> {
    let mut chain = Vec::with_capacity(steps.len());
    let mut current = element.clone();
    for step in steps {
        let next = match step {
            // A function of something other than the element, of a whole group say, is no step
            // on one element.
            Step::Map(f)
                if f.ty
                    .domain()
                    .is_some_and(|domain| same_type(&domain, &current)) =>
            {
                f.duplicate()
            }
            Step::Map(_) => return None,
            Step::Constant(value) => apply_primitive(
                value.duplicate(),
                Builtin::Const,
                Type::fun(current.clone(), value.ty.clone()),
            ),
            Step::Filter { .. } => unreachable!("a plain contribution has no filter"),
        };
        current = next.ty.codomain()?;
        chain.push(next);
    }
    Some(match chain.len() {
        0 => Expr::builtin(Builtin::Id).with_ty(Type::fun(element.clone(), element.clone())),
        1 => chain.pop().expect("one step"),
        _ => typed_compose(chain),
    })
}

/// `steps` as a function of an element of type `element` to an option: `` `some `` of the
/// contribution where every filter holds, and `` `none `` where one does not.
fn optional(element: &Type, steps: &[Step]) -> Option<Expr> {
    let Some(at) = steps.iter().position(|s| matches!(s, Step::Filter { .. })) else {
        // Past the last filter: the contribution, wrapped.
        let value = plain(element, steps)?;
        let value_ty = value.ty.codomain()?;
        let wrap = Expr::builtin(Builtin::VariantWrap(FieldKey::Name(V_SOME)))
            .with_ty(Type::fun(value_ty.clone(), option_of(value_ty)));
        return Some(typed_compose(vec![value, wrap]));
    };
    let before = plain(element, &steps[..at])?;
    let filtered = before.ty.codomain()?;
    let Step::Filter { filter, predicate } = &steps[at] else {
        unreachable!("found a filter")
    };
    let kept = typed_compose(vec![
        filter.duplicate(),
        optional(&filtered, &steps[at + 1..])?,
    ]);
    let option = kept.ty.codomain()?;
    let negated = typed_compose(vec![
        predicate.duplicate(),
        Expr::builtin(Builtin::NotFn).with_ty(Type::fun(
            Type::Base(BaseType::Bool),
            Type::Base(BaseType::Bool),
        )),
    ]);
    let none_ty = Type::variant(vec![(FieldKey::Name(V_NONE), Type::Base(BaseType::Unit))]);
    let none = Expr::variant_ctor(
        V_NONE,
        Occurrence::mint(),
        Expr::lit(Lit::Unit).with_ty(Type::Base(BaseType::Unit)),
    )
    .with_ty(none_ty);
    let dropped = typed_compose(vec![
        apply_primitive(
            negated,
            Builtin::FilterValues,
            Type::fun(filtered.clone(), filtered.clone()),
        ),
        apply_primitive(
            none,
            Builtin::Const,
            Type::fun(filtered.clone(), option.clone()),
        ),
    ]);
    let join = Expr::new(TypedExprNode::DisjointJoin(vec![kept, dropped]))
        .with_ty(Type::fun(filtered, option));
    Some(match at {
        0 => join,
        _ => typed_compose(vec![before, join]),
    })
}

/// `` {`none | `some{𝑉}} ``, the contribution of a filtered fold.
fn option_of(value: Type) -> Type {
    Type::variant(vec![
        (FieldKey::Name(V_NONE), Type::Base(BaseType::Unit)),
        (FieldKey::Name(V_SOME), value),
    ])
}

/// Whether `a` and `b` are one type, refinements aside: a step's domain is written at the element
/// it reads, which a filter before it may have refined.
fn same_type(a: &Type, b: &Type) -> bool {
    a.peel_refinements() == b.peel_refinements()
}
