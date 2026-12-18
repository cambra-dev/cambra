//! Push eligible computations before strength and fold nested strengths after projection pruning.

mod folding;
mod pushdown;
use crate::ccl::{Expr, Type, TypedExprNode};

pub(super) fn run(expr: &mut Expr) {
    push_down(expr);
    crate::ccl::simplify::simplify_constant_strength_sources(expr);
}

fn push_down(expr: &mut Expr) {
    expr.walk_children_mut(push_down);
    let chain = expr.node_id();
    let TypedExprNode::Compose(steps) = &mut expr.node else {
        return;
    };
    let mut i = 0;
    while i + 1 < steps.len() {
        let (before, after) = steps.split_at_mut(i + 1);
        if pushdown::rewrite_pair(chain, &mut before[i], &mut after[0]) {
            for step in &mut steps[i..i + 2] {
                push_down(step);
            }
        } else if let Some(replacement) = folding::rewrite_pair(chain, &before[i], &after[0]) {
            let end = i + replacement.len();
            steps.splice(i..i + 2, replacement);
            for step in &mut steps[i..end] {
                push_down(step);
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

/// Join flat operands in evaluation order. The final simplification makes existing
/// chains flat, and construction here keeps new chains flat.
fn compose(operands: impl IntoIterator<Item = Expr>, ty: Type) -> Expr {
    let mut steps = Vec::new();
    for operand in operands {
        match operand.node {
            TypedExprNode::Compose(inner) => steps.extend(inner),
            _ => steps.push(operand),
        }
    }
    Expr::compose(steps).with_ty(ty)
}
