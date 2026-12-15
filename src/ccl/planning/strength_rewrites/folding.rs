//! One strength for a strength whose mapped body pairs the values of each value again
//! (`src/ccl/design/optimization.md`, "A strength over a collection of collections pairs in one
//! step").
//!
//! `(𝑆, 𝑝) ▷ strength_over(𝑑) ≫ ((.1 ≫ 𝑞, 𝑠) ▷ strength_over(𝑒) ≫ 𝑟) ▷ mapᵈ`, where `𝑠` reads
//! only `.0`, becomes `(𝑆 ≫ 𝑞 ▷ mapᵈ, 𝑠[.0 ↦ 𝑝]) ▷ strength_over(𝑑 + 𝑒) ≫ 𝑟 ▷ mapᵈ`. The outer
//! strength pairs each row `𝑝(𝑎)` with each value `𝑔` of `𝑆(𝑎)`, and the body pairs `𝑠` of that
//! row with each value of `𝑞(𝑔)`. Both pair the same row with the values of one collection of
//! collections, `𝑆` with `𝑞` mapped over its values, so one strength over that collection pairs
//! them, and nothing builds the intermediate pairs `(𝑝(𝑎), 𝑔)`.
//!
//! The rewrite runs bottom-up, so an inner nest merges first and the chain of any depth becomes
//! one strength.

use super::{compose, pushdown::scalar_step};
use crate::ccl::ccl_utils::{apply_primitive, is_builtin};
use crate::ccl::generalize::{opened, renamed_by_match};
use crate::ccl::infer::solver::Closed;
use crate::ccl::lambda_elim::strength_over_at_depth;
use crate::ccl::ty::FunKind;
use crate::ccl::{Builtin, Duplicate, Expr, ProjKey, Type, TypedExprNode, provenance};

/// The steps replacing `strength ≫ next`, where `strength` is `(𝑆, 𝑝) ▷ strength_over(𝑑)` and
/// `next` maps a body starting with a strength over the row's value `𝑑` levels down.
pub(super) fn rewrite_pair(
    site: provenance::NodeId,
    strength: &Expr,
    next: &Expr,
) -> Option<Vec<Expr>> {
    let _recording = provenance::enter(
        site,
        "planning.strength_rewrites.folding",
        provenance::Nature::Machinery,
    );
    let TypedExprNode::Apply { argument, function } = &strength.node else {
        return None;
    };
    let TypedExprNode::Builtin(Builtin::StrengthOver(depth)) = function.node else {
        return None;
    };
    let (source, part) = match &argument.node {
        TypedExprNode::Tuple(operands) => match operands.as_slice() {
            [source, part] => (source, Some(part)),
            _ => return None,
        },
        _ => (argument.as_ref(), None),
    };
    // `next` is the body under one `map` per level the strength pairs beneath.
    let mut maps = Vec::with_capacity(depth);
    let mut body = next;
    for _ in 0..depth {
        let TypedExprNode::Apply { argument, function } = &body.node else {
            return None;
        };
        if !is_builtin(function, Builtin::Map) {
            return None;
        }
        maps.push(body);
        body = argument;
    }
    let (head, rest) = match &body.node {
        TypedExprNode::Compose(steps) => (steps.first()?, &steps[1..]),
        _ => (body, &[][..]),
    };
    let TypedExprNode::Apply {
        argument: operands,
        function: inner,
    } = &head.node
    else {
        return None;
    };
    let TypedExprNode::Builtin(Builtin::StrengthOver(inner_depth)) = inner.node else {
        return None;
    };
    // The inner strength pairs a part of the row: without one it pairs the row `(𝑝(𝑎), 𝑔)`
    // whole, which the merged strength does not build.
    let TypedExprNode::Tuple(operands) = &operands.node else {
        return None;
    };
    let [group, inner_part] = operands.as_slice() else {
        return None;
    };
    let reads_the_value = group_steps(group)?;
    // The merged strength's operands both read the input in the source's frame: the outer
    // strength's own type may quantify another copy of a type parameter the input mentions.
    let input = opened(&source.ty).domain()?;
    let collections = opened(&source.ty).codomain()?;
    let part = match rebased(inner_part, part, &input)? {
        Rebased::Id => None,
        Rebased::Expr(part) => {
            let mut part = *part;
            // The part reads the source's input, whatever frame its own nodes are typed in. Its
            // leaf is shared between frames, so it names no type parameter.
            let leaf = opened(&part.ty).codomain()?;
            if crate::ccl::generalize::mentions_a_param(&leaf) {
                return None;
            }
            part.ty = Type::fun(input.clone(), leaf);
            Some(part)
        }
    };
    let row = opened(&body.ty).domain()?;
    let mut source = source.duplicate();
    source.ty = opened(&source.ty).clone();
    // An `id` step reads the value as it is.
    let reads_the_value: Vec<Expr> = reads_the_value
        .iter()
        .filter(|step| !is_builtin(step, Builtin::Id))
        .map(Duplicate::duplicate)
        .collect();
    if let Some(mut q) = chained(&reads_the_value)? {
        weaken_unbound_refinements(&mut q);
        let values = collections.values_beneath(depth)?;
        // `𝑞` is typed in the body's frame; its codomain is read in the source's. Mapped over
        // the values, the codomain no longer names the value it was computed from.
        let q_ty = opened(&q.ty);
        let q_codomain = without_unbound_refinements(&q_ty.codomain()?);
        let q_codomain = renamed_by_match(&q_codomain, &q_ty.domain()?, &unrefined(&values));
        let mapped = mapped_beneath(q, &unrefined(&collections), depth, &q_codomain)?;
        let ty = Type::fun(input.clone(), mapped.ty.codomain()?);
        source = compose([source, mapped], ty);
    }
    let fun_kind = strength.ty.fun_kind().cloned().unwrap_or(FunKind::Compute);
    let merged = strength_over_at_depth(source, part, depth + inner_depth, &fun_kind);
    let Some(mut r) = chained(rest)? else {
        return Some(vec![merged]);
    };
    weaken_unbound_refinements(&mut r);
    // `𝑟` takes what the inner strength gives, under each of the outer strength's levels. Its
    // domain no longer names the row the body took.
    let r_domain = without_unbound_refinements(&r.ty.domain()?);
    let mut mapped = r;
    for (levels, map) in maps.iter().enumerate().rev() {
        let levels = depth - levels;
        let map_ty = opened(&map.ty);
        let (domain, codomain) = (unrefined(&map_ty.domain()?), map_ty.codomain()?);
        let in_frame =
            renamed_by_match(&r_domain, &row, &unrefined(&domain.values_beneath(levels)?));
        let domain = domain
            .with_values_beneath_in(&mut Closed::default(), levels, &mut |_| in_frame.clone())?;
        mapped = apply_primitive(mapped, Builtin::Map, Type::fun(domain, codomain));
    }
    Some(vec![merged, mapped])
}

/// The steps after `.1` that read the row's value: none for `.1` itself, `𝑞` for `.1 ≫ 𝑞`.
fn group_steps(group: &Expr) -> Option<&[Expr]> {
    let is_value = |e: &Expr| matches!(e.node, TypedExprNode::Proj(ProjKey::Index(1)));
    match &group.node {
        _ if is_value(group) => Some(&[]),
        TypedExprNode::Compose(steps) if steps.first().is_some_and(is_value) => Some(&steps[1..]),
        _ => None,
    }
}

/// `steps` as one function: `Some(None)` for no steps, the step for one, their composition
/// otherwise. `None` where the composition's ends have no function type to type it by, which
/// refuses the merge rather than dropping the steps.
fn chained(steps: &[Expr]) -> Option<Option<Expr>> {
    match steps {
        [] => Some(None),
        [only] => Some(Some(only.duplicate())),
        [first, .., last] => {
            let ty = Type::fun(opened(&first.ty).domain()?, opened(&last.ty).codomain()?);
            Some(Some(compose(steps.iter().map(Duplicate::duplicate), ty)))
        }
    }
}

/// `f ▷ mapᵈ` over `collections`, whose values `levels` levels down `f` takes, giving
/// `codomain` in their place.
fn mapped_beneath(f: Expr, collections: &Type, levels: usize, codomain: &Type) -> Option<Expr> {
    let mut mapped = f;
    for above in (0..levels).rev() {
        let over = collections.values_beneath(above)?;
        let out =
            over.with_values_beneath_in(&mut Closed::default(), levels - above, &mut |_| {
                codomain.clone()
            })?;
        mapped = apply_primitive(mapped, Builtin::Map, Type::fun(over, out));
    }
    Some(mapped)
}

/// A part of the row rebased onto the outer strength's input.
enum Rebased {
    /// The row's first component is the input itself.
    Id,
    Expr(Box<Expr>),
}

/// `part`, which reads the row `(𝑝(𝑎), 𝑔)` only through `.0`, as a function of the input `𝑎`:
/// `.0` becomes `outer` (`𝑝`), or the input itself where the outer strength has no part. `None`
/// where `part` reads the row any other way.
fn rebased(part: &Expr, outer: Option<&Expr>, input: &Type) -> Option<Rebased> {
    match &part.node {
        TypedExprNode::Proj(ProjKey::Index(0)) => Some(match outer {
            Some(p) => Rebased::Expr(Box::new(p.duplicate())),
            None => Rebased::Id,
        }),
        TypedExprNode::Compose(steps) => {
            let (first, after) = steps.split_first()?;
            if !after.iter().all(scalar_step) {
                return None;
            }
            let mut steps: Vec<Expr> = match rebased(first, outer, input)? {
                Rebased::Id => Vec::new(),
                Rebased::Expr(first) => vec![*first],
            };
            steps.extend(after.iter().map(Duplicate::duplicate));
            let ty = Type::fun(input.clone(), steps.last()?.ty.codomain()?);
            Some(Rebased::Expr(Box::new(match steps.len() {
                1 => steps.pop()?,
                _ => compose(steps, ty),
            })))
        }
        TypedExprNode::Apply { argument, function } if is_builtin(function, Builtin::Zip) => {
            let TypedExprNode::Tuple(components) = &argument.node else {
                return None;
            };
            let components = components
                .iter()
                .map(|component| {
                    Some(match rebased(component, outer, input)? {
                        Rebased::Id => crate::ccl::lambda_elim::id()
                            .with_ty(Type::fun(input.clone(), input.clone())),
                        Rebased::Expr(e) => *e,
                    })
                })
                .collect::<Option<Vec<Expr>>>()?;
            let leaves = components
                .iter()
                .map(|c| c.ty.codomain())
                .collect::<Option<Vec<Type>>>()?;
            let tuple_ty = Type::Tuple(components.iter().map(|c| c.ty.clone()).collect());
            Some(Rebased::Expr(Box::new(apply_primitive(
                Expr::tuple(components).with_ty(tuple_ty),
                Builtin::Zip,
                Type::fun(input.clone(), Type::Tuple(leaves)),
            ))))
        }
        TypedExprNode::Apply { argument, function }
            if is_builtin(function, Builtin::Const) && scalar_step(part) =>
        {
            let value = argument.as_ref().duplicate();
            let ty = Type::fun(input.clone(), argument.ty.clone());
            Some(Rebased::Expr(Box::new(apply_primitive(
                value,
                Builtin::Const,
                ty,
            ))))
        }
        _ => None,
    }
}

/// `ty` with each refinement of a type parameter removed, at any depth: `{𝐷 | 𝑝}` becomes `𝐷`.
/// Matching or aligning `𝐷` against `{𝐷 | 𝑝}` binds the parameter to a refinement of itself, and
/// substituting that binding into the terms `𝑝` holds never ends. Refinements of other types, as
/// a key domain's, are kept: a collection's domain is invariant.
fn unrefined(ty: &Type) -> Type {
    match ty {
        Type::Refinement(base, _) if matches!(base.peel_refinements(), Type::Param(_)) => {
            unrefined(base.peel_refinements())
        }
        _ => {
            let mut ty = ty.clone();
            ty.walk_children_mut(|child| *child = unrefined(child));
            ty
        }
    }
}

/// [`without_unbound_refinements`] on every type slot of `e` and of the terms beneath it: `e` is
/// moved out of the body that typed it.
fn weaken_unbound_refinements(e: &mut Expr) {
    e.walk_type_slots_mut(|ty| *ty = unrefined(&without_unbound_refinements(ty)));
    e.walk_children_mut(weaken_unbound_refinements);
}

/// `ty` without each refinement, at any depth, whose predicate reads a name that no binder
/// within `ty` binds. A type moved out of the body that typed it no longer has the body's names
/// in scope. The result is not a supertype in a function's domain or a collection's key domain.
/// The post-planning check is refinement-blind, and op-conversion reads a type's extent without
/// its refinements, so neither reads a dropped refinement.
fn without_unbound_refinements(ty: &Type) -> Type {
    without_refinements_beyond(ty, &mut Vec::new())
}

fn without_refinements_beyond(ty: &Type, bound: &mut Vec<crate::ccl::Name>) -> Type {
    match ty {
        Type::Refinement(base, refinements) => Type::refined(
            without_refinements_beyond(base, bound),
            refinements
                .iter()
                .filter(|r| {
                    crate::ccl::ccl_utils::free_names(&r.predicate)
                        .iter()
                        .all(|name| name.elem_index().is_some() || bound.contains(name))
                })
                .cloned()
                .collect(),
        ),
        Type::Fun {
            binder: crate::ccl::FunBinder::Whole(name),
            ..
        } => {
            bound.push(name.clone());
            let mut ty = ty.clone();
            ty.walk_children_mut(|child| *child = without_refinements_beyond(child, bound));
            bound.pop();
            ty
        }
        _ => {
            let mut ty = ty.clone();
            ty.walk_children_mut(|child| *child = without_refinements_beyond(child, bound));
            ty
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::lambda_elim::strength_over_part;
    use crate::ccl::planning::test_helpers::{data_fun_ty, fun_ty, int_ty, tuple_ty};
    use crate::ccl::symbolic::symbolic;

    #[rstest::rstest]
    #[case::comparison(
        crate::ccl::BinOpKind::Compare(crate::ccl::CompareKind::Greater),
        Type::Base(crate::ccl::BaseType::Bool),
        "(.1, .0 ≫ (id, 2 ▷ const) ▷ zip ≫ gt) ▷ strength_over(2) ≫ .0 ▷ map ▷ map"
    )]
    #[case::division(
        crate::ccl::BinOpKind::Arithmetic(crate::ccl::ArithmeticKind::FloorDiv),
        int_ty(),
        "(.1, .0 ≫ (id, 2 ▷ const) ▷ zip ≫ floor_div) ▷ strength_over(2) ≫ .0 ▷ map ▷ map"
    )]
    fn pushdown_exposes_the_inner_part_for_folding(
        #[case] op: crate::ccl::BinOpKind,
        #[case] value: Type,
        #[case] expected: &str,
    ) {
        use crate::ccl::Lit;
        use crate::ccl::lambda_elim::{id, strength_over, zip_pair};

        let member_keys = Type::UIntRange(5);
        let group_keys = Type::UIntRange(3);
        let members = data_fun_ty(member_keys.clone(), int_ty());
        let groups = data_fun_ty(group_keys.clone(), members.clone());
        let input = tuple_ty(vec![int_ty(), groups.clone()]);
        let outer = strength_over_part(
            Expr::proj_index(1).with_ty(fun_ty(input.clone(), groups)),
            Expr::proj_index(0).with_ty(fun_ty(input.clone(), int_ty())),
            &FunKind::Compute,
        );

        let group_row = tuple_ty(vec![int_ty(), members.clone()]);
        let inner = strength_over(
            Expr::proj_index(1).with_ty(fun_ty(group_row.clone(), members)),
            &FunKind::Compute,
        );
        let member_row = tuple_ty(vec![group_row.clone(), int_ty()]);
        let two = apply_primitive(
            Expr::lit(Lit::Int(2)).with_ty(int_ty()),
            Builtin::Const,
            fun_ty(int_ty(), int_ty()),
        );
        let operands = zip_pair(
            id().with_ty(fun_ty(int_ty(), int_ty())),
            two,
            &FunKind::Compute,
        );
        let body = Expr::compose(vec![
            Expr::proj_index(0).with_ty(fun_ty(member_row.clone(), group_row.clone())),
            Expr::proj_index(0).with_ty(fun_ty(group_row.clone(), int_ty())),
            operands,
            Expr::builtin(Builtin::BinOp(op))
                .with_ty(fun_ty(tuple_ty(vec![int_ty(), int_ty()]), value.clone())),
        ])
        .with_ty(fun_ty(member_row, value.clone()));
        let inner_output = data_fun_ty(member_keys, value);
        let inner_map = apply_primitive(
            body,
            Builtin::Map,
            fun_ty(inner.ty.codomain().unwrap(), inner_output.clone()),
        );
        let inner_body =
            Expr::compose(vec![inner, inner_map]).with_ty(fun_ty(group_row, inner_output.clone()));
        let output = data_fun_ty(group_keys, inner_output);
        let outer_map = apply_primitive(
            inner_body,
            Builtin::Map,
            fun_ty(outer.ty.codomain().unwrap(), output.clone()),
        );
        let mut term = Expr::compose(vec![outer, outer_map]).with_ty(fun_ty(input, output));
        let checker = crate::ccl::planning::FragmentChecker::default();
        checker.check(&term).unwrap();

        // Without pushdown, the inner strength still pairs the whole group row.
        let TypedExprNode::Compose(steps) = &term.node else {
            unreachable!("the test built a composition");
        };
        assert!(rewrite_pair(term.node_id(), &steps[0], &steps[1]).is_none());

        super::super::run(&mut term);
        assert_eq!(symbolic(&term), expected);
        checker.check(&term).unwrap();
    }

    #[test]
    fn three_nested_strengths_merge_into_one() {
        let collection = |size, values| data_fun_ty(Type::UIntRange(size), values);
        let with_part = |values| tuple_ty(vec![int_ty(), values]);
        let strength = |values: Type| {
            let input = with_part(values.clone());
            let source = Expr::proj_index(1).with_ty(fun_ty(input.clone(), values));
            let part = Expr::proj_index(0).with_ty(fun_ty(input, int_ty()));
            strength_over_part(source, part, &FunKind::Compute)
        };
        let map_body = |strength: Expr, body: Expr, output: Type| {
            let input = strength.ty.domain().unwrap();
            let rows = strength.ty.codomain().unwrap();
            let map = apply_primitive(body, Builtin::Map, fun_ty(rows, output.clone()));
            Expr::compose(vec![strength, map]).with_ty(fun_ty(input, output))
        };

        let members = collection(5, int_ty());
        let groups = collection(3, members.clone());
        let blocks = collection(2, groups.clone());
        let paired_members = collection(5, with_part(int_ty()));
        let paired_groups = collection(3, paired_members);
        let paired_blocks = collection(2, paired_groups.clone());
        let inner = strength(members);
        let middle = map_body(strength(groups), inner, paired_groups);
        let mut term = map_body(strength(blocks.clone()), middle, paired_blocks.clone());

        crate::ccl::planning::FragmentChecker::default()
            .check(&term)
            .unwrap();
        super::super::run(&mut term);

        assert_eq!(symbolic(&term), "(.1, .0) ▷ strength_over(3)");
        assert_eq!(term.ty, fun_ty(with_part(blocks), paired_blocks));
        crate::ccl::planning::FragmentChecker::default()
            .check(&term)
            .unwrap();
    }

    #[test]
    fn folding_drops_a_refinement_that_reads_the_map_body() {
        use crate::ccl::ccl_utils::free_names;
        use crate::ccl::planning::test_helpers::{bool_ty, refined_ty};
        use crate::ccl::{BinOpKind, CompareKind, Name};

        let group_keys = Type::UIntRange(3);
        let member_keys = Type::UIntRange(5);
        let members = data_fun_ty(member_keys.clone(), int_ty());
        let groups = data_fun_ty(group_keys.clone(), members.clone());
        let input = tuple_ty(vec![int_ty(), groups.clone()]);
        let carry = |row: Type| Expr::proj_index(0).with_ty(fun_ty(row, int_ty()));
        let outer = strength_over_part(
            Expr::proj_index(1).with_ty(fun_ty(input.clone(), groups)),
            carry(input.clone()),
            &FunKind::Compute,
        );
        let group_row = tuple_ty(vec![int_ty(), members.clone()]);
        let inner = strength_over_part(
            Expr::proj_index(1).with_ty(fun_ty(group_row.clone(), members.clone())),
            carry(group_row.clone()),
            &FunKind::Compute,
        );

        // The open fragment models a residual whose refinement reads the
        // original map body's row through its ambient scope.
        let body_binder = Name::fresh("body_row");
        let row_value = || {
            Expr::apply(
                Expr::var(body_binder.clone()).with_ty(group_row.clone()),
                carry(group_row.clone()),
            )
            .with_ty(int_ty())
        };
        let comparison = Expr::binop(
            row_value(),
            BinOpKind::Compare(CompareKind::Equals),
            row_value(),
        )
        .with_ty(bool_ty());
        let refined = refined_ty(
            int_ty(),
            apply_primitive(comparison, Builtin::Const, fun_ty(int_ty(), bool_ty())),
        );
        let residual =
            Expr::proj_index(1).with_ty(fun_ty(tuple_ty(vec![int_ty(), refined]), int_ty()));
        let inner_map = apply_primitive(
            residual,
            Builtin::Map,
            fun_ty(inner.ty.codomain().unwrap(), members.clone()),
        );
        let body =
            Expr::compose(vec![inner, inner_map]).with_ty(fun_ty(group_row, members.clone()));
        let output = data_fun_ty(group_keys.clone(), members);
        let outer_map = apply_primitive(
            body,
            Builtin::Map,
            fun_ty(outer.ty.codomain().unwrap(), output.clone()),
        );
        let mut term =
            Expr::compose(vec![outer, outer_map]).with_ty(fun_ty(input.clone(), output.clone()));
        assert_eq!(free_names(&term), [body_binder].into_iter().collect());
        super::super::run(&mut term);

        assert!(free_names(&term).is_empty());
        assert_eq!(
            symbolic(&term),
            "(.1, .0) ▷ strength_over(2) ≫ .1 ▷ map ▷ map"
        );
        let TypedExprNode::Compose(steps) = &term.node else {
            panic!("folding keeps the residual after the merged strength");
        };
        let paired = data_fun_ty(
            group_keys,
            data_fun_ty(member_keys, tuple_ty(vec![int_ty(), int_ty()])),
        );
        assert_eq!(steps[0].ty, fun_ty(input, paired.clone()));
        assert_eq!(steps[1].ty, fun_ty(paired, output));
        crate::ccl::planning::FragmentChecker::default()
            .check(&term)
            .unwrap();
    }

    #[test]
    fn unrefined_removes_parameter_refinements_but_keeps_written_key_refinements() {
        use crate::ccl::Lit;
        use crate::ccl::planning::test_helpers::{bool_ty, refined_ty};
        use crate::ccl::ty::TypeParam;

        let keys = Type::UIntRange(5);
        let parameter = Type::Param(TypeParam::generalized("K", Some(keys.clone())));
        let refine = |ty: Type| {
            let yes = Expr::lit(Lit::Bool(true)).with_ty(bool_ty());
            refined_ty(
                ty.clone(),
                apply_primitive(yes, Builtin::Const, fun_ty(ty, bool_ty())),
            )
        };
        let written_key = refine(keys);
        let collection = data_fun_ty(written_key.clone(), refine(parameter.clone()));
        assert_eq!(unrefined(&collection), data_fun_ty(written_key, parameter));
    }
}
