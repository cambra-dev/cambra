//! Push eligible computations before strength and fold nested strengths after projection pruning.

mod folding;
mod pushdown;
use crate::ccl::ccl_utils::is_builtin;
use crate::ccl::{Builtin, Expr, Name, Type, TypedExprNode as Node};
use std::collections::HashMap;

pub(super) fn run(expr: &mut Expr) {
    run_in_scope(expr, &mut HashMap::new());
}

fn run_in_scope(expr: &mut Expr, complete_bindings: &mut HashMap<Name, bool>) {
    if let Node::Let {
        binding,
        bound_expr,
        body,
        ..
    } = &mut expr.node
    {
        crate::util::ensure_sufficient_stack(|| {
            run_in_scope(bound_expr, complete_bindings);
            let previous = complete_bindings
                .insert(binding.name.clone(), delivers_scalar_with_key(bound_expr));
            run_in_scope(body, complete_bindings);
            if let Some(previous) = previous {
                complete_bindings.insert(binding.name.clone(), previous);
            } else {
                complete_bindings.remove(&binding.name);
            }
        });
        return;
    }
    expr.walk_children_mut(|child| run_in_scope(child, complete_bindings));
    let chain = expr.node_id();
    let Node::Compose(steps) = &mut expr.node else {
        return;
    };
    let mut i = 0;
    while i + 1 < steps.len() {
        let (before, after) = steps.split_at_mut(i + 1);
        let (prefix, pair_head) = before.split_at_mut(i);
        if pushdown::rewrite_pair(
            chain,
            prefix.last(),
            complete_bindings,
            &mut pair_head[0],
            &mut after[0],
        ) {
            for step in &mut steps[i..i + 2] {
                run_in_scope(step, complete_bindings);
            }
        } else if let Some(replacement) = folding::rewrite_pair(chain, &before[i], &after[0]) {
            let end = i + replacement.len();
            steps.splice(i..i + 2, replacement);
            for step in &mut steps[i..end] {
                run_in_scope(step, complete_bindings);
            }
        } else {
            i += 1;
            continue;
        }
        i = i.saturating_sub(1);
    }
    if steps.len() == 1 {
        *expr = steps.pop().unwrap();
    }
}

/// These producers return a cell for each delivered key. A scalar type alone does not imply
/// that: a producer can deliver a held key first and its scalar in a later tile.
fn delivers_scalar_with_key(expr: &Expr) -> bool {
    if !matches!(expr.ty.codomain(), Some(Type::Base(_))) {
        return false;
    }
    let Node::Compose(steps) = &expr.node else {
        return false;
    };
    let [iterate, values] = steps.as_slice() else {
        return false;
    };
    if !matches!(&iterate.node, Node::Apply { function, .. } if is_builtin(function, Builtin::Iterate))
    {
        return false;
    }
    match &values.node {
        // A direct source reads one value for each key the iteration delivers.
        Node::Source(_, paths) => paths.is_empty(),
        Node::List(values) => values
            .iter()
            .all(|value| matches!(value.node, Node::Lit(_))),
        _ => false,
    }
}

/// Join operands in evaluation order, keeping the flat chains that planning cleanup produced.
fn compose(operands: impl IntoIterator<Item = Expr>, ty: Type) -> Expr {
    let mut steps = Vec::new();
    for operand in operands {
        match operand.node {
            Node::Compose(inner) => steps.extend(inner),
            _ => steps.push(operand),
        }
    }
    Expr::compose(steps).with_ty(ty)
}
