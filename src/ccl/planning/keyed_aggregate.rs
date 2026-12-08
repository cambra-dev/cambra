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
//! The aggregation can sit inside a function of the group that reads the group through it alone,
//! as `(agg, 2 ▷ const) ▷ zip ≫ mul` does. That function stays after the keyed aggregate, with the
//! aggregation replaced by `id` ([`retarget`]).
//!
//! The design is in `src/ccl/design/optimization.md`, "A group-by's aggregation folds the rows".

use super::*;
use crate::ccl::expr::Occurrence;
use crate::ccl::symbolic::symbolic;
use crate::ccl::{
    AggregateKind, Aggregation, Contribution, Duplicate, FieldKey, FunBinder, V_NONE, V_SOME,
};
use log::trace;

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
    // Recorded as the group-by rewrite's: the keyed aggregate is what the user's `groupby` and the
    // aggregation over its groups denote, as the bucketize chain is.
    let _g = provenance::enter(
        expr.node_id(),
        "planning.groupby",
        provenance::Nature::Expansion,
    );
    let Some((replacement, consumed)) = folded(elems, &expr.ty) else {
        return;
    };
    let TypedExprNode::Compose(elems) = &mut expr.node else {
        unreachable!("matched above")
    };
    elems.splice(..consumed, replacement);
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

/// The elements that replace the group-by heading `elems`, a chain of type `chain`, and how many of
/// `elems` they replace: the keyed aggregate, followed by what the chain computes from each
/// group's aggregation where it computes more than the aggregation.
fn folded(elems: &[Expr], chain: &Type) -> Option<(Vec<Expr>, usize)> {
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
    // The steps on one element, then the function of a group that aggregates it.
    let mut steps = Vec::new();
    let mut at = None;
    for (i, e) in rest.iter().enumerate() {
        match step(e) {
            Some(Some(s)) => steps.push(s),
            Some(None) => {}
            None => {
                at = Some(i);
                break;
            }
        }
    }
    let Some(at) = at else {
        trace!(
            "fold_group_bys: no aggregation follows the group-by in {}",
            symbolic(&elems[0])
        );
        return None;
    };
    let per_group = &rest[at];
    let Some(Reads::Aggregation(aggregation)) = reads(per_group) else {
        trace!(
            "fold_group_bys: `{}` reads a group other than through one aggregation",
            symbolic(per_group)
        );
        return None;
    };
    let kind = as_aggregation(aggregation)?;
    let element = collection.ty.codomain()?;
    let Some((contributed, contribution)) = contribution(&element, &steps) else {
        trace!(
            "fold_group_bys: a step before `{}` reads something other than one element",
            symbolic(per_group)
        );
        return None;
    };
    let key = match key {
        [one] => one.duplicate(),
        many => typed_compose(many.iter().map(Duplicate::duplicate).collect()),
    };
    let key_ty = key.ty.codomain()?;
    let row_ty = Type::Tuple(vec![key_ty, contributed.ty.codomain()?]);
    let pair_ty = Type::Tuple(vec![key.ty.clone(), contributed.ty.clone()]);
    let zip = apply_primitive(
        Expr::tuple(vec![key, contributed]).with_ty(pair_ty),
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
    let consumed = 2 + at + 1;
    let bare = std::ptr::eq(aggregation, per_group);
    let result_ty = match bare && consumed == elems.len() {
        true => chain.clone(),
        false => {
            typed_compose(
                elems[..consumed - 1]
                    .iter()
                    .chain([aggregation])
                    .map(Duplicate::duplicate)
                    .collect(),
            )
            .ty
        }
    };
    let fused = apply_primitive(
        rows,
        Builtin::KeyedAggregate(Aggregation { kind, contribution }),
        result_ty,
    );
    if bare {
        return Some((vec![fused], consumed));
    }
    // What the chain computes from each group, now from its aggregation's value.
    let mut of_value = per_group.duplicate();
    retarget(&mut of_value, &aggregation.ty.codomain()?);
    Some((vec![fused, of_value], consumed))
}

/// How a function of one group reads the group.
enum Reads<'a> {
    /// Not at all: every part of it that takes the group is a `const`.
    Nothing,
    /// Through this one aggregation, and otherwise not at all.
    Aggregation(&'a Expr),
}

/// How `per_group`, a function of one group, reads it, or `None` where it reads it any other way.
/// The group reaches the head of a chain and every arm of a `zip`; an aggregation and a `const`
/// are where it stops.
fn reads(per_group: &Expr) -> Option<Reads<'_>> {
    match &per_group.node {
        TypedExprNode::Builtin(_) => {
            as_aggregation(per_group).map(|_| Reads::Aggregation(per_group))
        }
        TypedExprNode::Compose(elems) => reads(elems.first()?),
        TypedExprNode::Apply { function, .. } if is_builtin(function, Builtin::Const) => {
            Some(Reads::Nothing)
        }
        TypedExprNode::Apply { argument, function } if is_builtin(function, Builtin::Zip) => {
            let arms: Vec<&Expr> = match &argument.node {
                TypedExprNode::Tuple(arms) => arms.iter().collect(),
                TypedExprNode::Record(entries) => entries.iter().map(|e| &e.value).collect(),
                _ => return None,
            };
            let mut found = Reads::Nothing;
            for arm in arms {
                match (reads(arm)?, &found) {
                    (Reads::Nothing, _) => {}
                    (Reads::Aggregation(aggregation), Reads::Nothing) => {
                        found = Reads::Aggregation(aggregation)
                    }
                    // A second aggregation of the group is a product of aggregations.
                    (Reads::Aggregation(_), Reads::Aggregation(_)) => return None,
                }
            }
            Some(found)
        }
        _ => None,
    }
}

/// `per_group`, a function of one group that [`reads`] it through one aggregation, retyped to take
/// that aggregation's value, `value`, in place of the group: the aggregation becomes `id`, and
/// every node the group reaches takes `value` instead.
fn retarget(per_group: &mut Expr, value: &Type) {
    let codomain = per_group
        .ty
        .codomain()
        .expect("a function of a group has a codomain");
    // The codomain names no group: a binder read there would now name the aggregation's value.
    debug_assert!(
        matches!(
            crate::ccl::generalize::opened(&per_group.ty),
            Type::Fun {
                binder: FunBinder::None,
                ..
            }
        ),
        "a function of a group read through one aggregation has an independent codomain: {}",
        per_group.ty
    );
    let ty = Type::fun_like(&per_group.ty, value.clone(), codomain);
    match &mut per_group.node {
        TypedExprNode::Builtin(_) => {
            *per_group =
                Expr::builtin(Builtin::Id).with_ty(Type::fun(value.clone(), value.clone()));
            return;
        }
        TypedExprNode::Compose(elems) => retarget(&mut elems[0], value),
        // A `const`'s argument is the value it answers, which reads no group.
        TypedExprNode::Apply { argument, function } if is_builtin(function, Builtin::Const) => {
            function.ty = Type::fun(argument.ty.clone(), ty.clone());
        }
        TypedExprNode::Apply { argument, function } if is_builtin(function, Builtin::Zip) => {
            match &mut argument.node {
                TypedExprNode::Tuple(arms) => {
                    arms.iter_mut().for_each(|arm| retarget(arm, value));
                    argument.ty = Type::Tuple(arms.iter().map(|arm| arm.ty.clone()).collect());
                }
                TypedExprNode::Record(entries) => {
                    entries
                        .iter_mut()
                        .for_each(|e| retarget(&mut e.value, value));
                    argument.ty = Type::record(
                        entries
                            .iter()
                            .map(|e| (e.label.clone(), e.value.ty.clone()))
                            .collect(),
                    );
                }
                other => {
                    unreachable!("`reads` admits a `zip` of a tuple or a record, not {other:?}")
                }
            }
            function.ty = Type::fun(argument.ty.clone(), ty.clone());
        }
        other => unreachable!("`reads` admits no {other:?}"),
    }
    per_group.ty = ty;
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
/// and how it is read: an option where a step filters.
fn contribution(element: &Type, steps: &[Step]) -> Option<(Expr, Contribution)> {
    match steps.iter().any(|s| matches!(s, Step::Filter { .. })) {
        false => Some((plain(element, steps)?, Contribution::Value)),
        true => Some((optional(element, steps)?, Contribution::Optional)),
    }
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
