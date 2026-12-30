//! Patterns for application and composition. A rule binds the input and an ordered
//! sequence of functions once, regardless of where the expression groups the steps.
//! Matching borrows the original nodes, including their types and provenance.

use super::{Expr, TypedExprNode, eq_term_modulo_ty_slots};

/// Matches a composition modulo associativity. A single function is a chain of one.
pub(super) fn composition(expr: &Expr) -> Vec<&Expr> {
    let mut steps = Vec::new();
    append(expr, &mut steps);
    steps
}

fn append<'a>(expr: &'a Expr, steps: &mut Vec<&'a Expr>) {
    match &expr.node {
        TypedExprNode::Compose(parts) => {
            for part in parts {
                append(part, steps);
            }
        }
        _ => steps.push(expr),
    }
}

/// Matches `input ▷ (f ≫ g)` and `(input ▷ f) ▷ g` with the same bindings.
/// Only the argument spine associates. In `x ▷ (y ▷ f)` the entire function
/// `y ▷ f` is one step, even when it is itself an application.
pub(super) fn application(expr: &Expr, input: impl FnOnce(&Expr) -> bool) -> Option<Vec<&Expr>> {
    fn collect<'a>(expr: &'a Expr, steps: &mut Vec<&'a Expr>) -> &'a Expr {
        let TypedExprNode::Apply { argument, function } = &expr.node else {
            return expr;
        };
        let root = collect(argument, steps);
        append(function, steps);
        root
    }
    let mut steps = Vec::new();
    let root = collect(expr, &mut steps);
    (!steps.is_empty() && input(root)).then_some(steps)
}

/// Binds the suffix after an exact sequence of functions. Type slots follow the
/// same comparison rule as other term matches in dependent refinements.
pub(super) fn after_prefix<'a, 'e>(
    steps: &'a [&'e Expr],
    prefix: &[&Expr],
) -> Option<&'a [&'e Expr]> {
    let (head, rest) = steps.split_at_checked(prefix.len())?;
    head.iter()
        .zip(prefix)
        .all(|(a, b)| eq_term_modulo_ty_slots(a, b))
        .then_some(rest)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::Duplicate;

    #[test]
    fn a_prefix_can_end_inside_a_composition() {
        let r = Expr::var("r");
        let f = Expr::var("f");
        let g = Expr::var("g");
        let h = Expr::var("h");
        let mixed = Expr::apply(
            Expr::apply(r.duplicate(), f.duplicate()),
            Expr::compose(vec![g.duplicate(), h.duplicate()]),
        );
        let nested = Expr::apply(
            r.duplicate(),
            Expr::compose(vec![
                Expr::compose(vec![f.duplicate(), g.duplicate()]),
                h.duplicate(),
            ]),
        );
        for expr in [mixed, nested] {
            let path = application(&expr, |e| eq_term_modulo_ty_slots(e, &r)).unwrap();
            assert_eq!(after_prefix(&path, &[&f, &g]).unwrap(), &[&h]);
            assert!(after_prefix(&path, &[&g, &f]).is_none());
            assert!(application(&expr, |_| false).is_none());
        }
    }

    #[test]
    fn a_computed_function_stays_one_step() {
        let function = Expr::apply(Expr::var("y"), Expr::var("f"));
        let call = Expr::apply(Expr::var("x"), function.duplicate());
        assert_eq!(application(&call, |_| true).unwrap(), [&function]);
    }
}
