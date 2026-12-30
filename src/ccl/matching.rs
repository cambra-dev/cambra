//! Patterns for application and composition. A rule binds the input and an ordered
//! sequence of functions once, regardless of where the expression groups the steps.
//! Matching borrows the original nodes, including their types and provenance.

use super::{
    Builtin, Expr, ProjKey, TypedExprNode, ccl_utils::is_builtin, eq_term_modulo_ty_slots,
};

// A node pattern returns its captures on success. A sequence pattern consumes
// consecutive functions and returns its captures in the same way. The types
// keep a node pattern from being used in place of a sequence pattern.
pub(super) enum Steps<'a> {
    Flat(&'a [Expr]),
    Nested(std::vec::IntoIter<&'a Expr>),
}

impl<'a> Steps<'a> {
    fn next(&mut self) -> Option<&'a Expr> {
        match self {
            Self::Flat(slice) => {
                let (head, rest) = slice.split_first()?;
                *slice = rest;
                Some(head)
            }
            Self::Nested(steps) => steps.next(),
        }
    }
}

pub(super) fn remaining(steps: Steps<'_>) -> Option<usize> {
    Some(match steps {
        Steps::Flat(slice) => slice.len(),
        Steps::Nested(steps) => steps.len(),
    })
}

/// The first adjacent pair accepted by `pattern`, at its index in the
/// stored chain. Rewriting uses the same index to move the pair out.
pub(super) fn pairwise<T>(
    pattern: impl Fn(&Expr, &Expr) -> Option<T>,
) -> impl Fn(&Expr) -> Option<(usize, T)> {
    move |expr| {
        let TypedExprNode::Compose(steps) = &expr.node else {
            return None;
        };
        steps
            .windows(2)
            .enumerate()
            .find_map(|(i, pair)| pattern(&pair[0], &pair[1]).map(|bindings| (i, bindings)))
    }
}

/// Captures all remaining functions, including an empty chain.
pub(super) fn rest(steps: Steps<'_>) -> Option<Vec<&Expr>> {
    Some(match steps {
        Steps::Flat(slice) => slice.iter().collect(),
        Steps::Nested(steps) => steps.collect(),
    })
}

/// Captures a head pattern and the pattern following it in order.
pub(super) fn then<'a, A, B>(
    head: impl Fn(&'a Expr) -> Option<A>,
    tail: impl Fn(Steps<'a>) -> Option<B>,
) -> impl Fn(Steps<'a>) -> Option<(A, B)> {
    move |mut steps| Some((head(steps.next()?)?, tail(steps)?))
}

/// A required step without a capture.
pub(super) fn skip<'a, T>(
    test: impl Fn(&Expr) -> bool,
    tail: impl Fn(Steps<'a>) -> Option<T>,
) -> impl Fn(Steps<'a>) -> Option<T> {
    move |mut steps| {
        if !test(steps.next()?) {
            return None;
        }
        tail(steps)
    }
}

/// A known sequence, compared as terms in a refinement, followed by `tail`.
pub(super) fn prefix<'a, T>(
    expected: &[impl std::borrow::Borrow<Expr>],
    tail: impl Fn(Steps<'a>) -> Option<T>,
) -> impl Fn(Steps<'a>) -> Option<T> {
    move |mut steps| {
        for step in expected {
            if !eq_term_modulo_ty_slots(steps.next()?, step.borrow()) {
                return None;
            }
        }
        tail(steps)
    }
}

/// A composition modulo associativity. A single function is a chain of one.
pub(super) fn compose<'a, T>(
    pattern: impl Fn(Steps<'a>) -> Option<T>,
) -> impl Fn(&'a Expr) -> Option<T> {
    move |expr| pattern(steps(expr))
}

/// A flat chain already owns a contiguous slice. Only a chain spanning
/// several arrays needs an index of borrowed leaves.
fn steps(expr: &Expr) -> Steps<'_> {
    let TypedExprNode::Compose(parts) = &expr.node else {
        return Steps::Flat(std::slice::from_ref(expr));
    };
    if parts
        .iter()
        .all(|e| !matches!(e.node, TypedExprNode::Compose(_)))
    {
        return Steps::Flat(parts);
    }
    let mut leaves = Vec::new();
    append(expr, &mut leaves);
    Steps::Nested(leaves.into_iter())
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
pub(super) fn apply<'a, T>(
    input: impl Fn(&Expr) -> bool,
    pattern: impl Fn(Steps<'a>) -> Option<T>,
) -> impl Fn(&'a Expr) -> Option<T> {
    fn collect<'a>(expr: &'a Expr, steps: &mut Vec<&'a Expr>) -> &'a Expr {
        let TypedExprNode::Apply { argument, function } = &expr.node else {
            return expr;
        };
        let root = collect(argument, steps);
        append(function, steps);
        root
    }
    move |expr| {
        let TypedExprNode::Apply { argument, function } = &expr.node else {
            return None;
        };
        if !matches!(argument.node, TypedExprNode::Apply { .. }) {
            return if input(argument) {
                pattern(steps(function))
            } else {
                None
            };
        }
        let mut leaves = Vec::new();
        let root = collect(expr, &mut leaves);
        if !input(root) {
            return None;
        }
        pattern(Steps::Nested(leaves.into_iter()))
    }
}

pub(super) fn curry<'a, T>(body: impl Fn(&'a Expr) -> Option<T>) -> impl Fn(&'a Expr) -> Option<T> {
    move |expr| body(as_curry(expr)?)
}

pub(super) fn zip<'a, T>(
    left: impl Fn(&Expr) -> bool,
    right: impl Fn(&'a Expr) -> Option<T>,
) -> impl Fn(&'a Expr) -> Option<T> {
    move |expr| {
        let (a, b) = as_zip(expr)?;
        if !left(a) {
            return None;
        }
        right(b)
    }
}

pub(super) fn proj(index: usize) -> impl Fn(&Expr) -> bool {
    move |expr| is_proj_idx(expr, index)
}

/// Returns `(f, g)` if `expr` is `zip_pair(f, g)` i.e.
/// `Apply { argument: Tuple([f, g]), function: Builtin(Zip) }`.
pub(super) fn as_zip(expr: &Expr) -> Option<(&Expr, &Expr)> {
    if let TypedExprNode::Apply { argument, function } = &expr.node
        && is_builtin(function, Builtin::Zip)
        && let TypedExprNode::Tuple(elts) = &argument.node
        && elts.len() == 2
    {
        return Some((&elts[0], &elts[1]));
    }
    None
}

/// Returns the inner `f` if `expr` is `curry(f)` i.e.
/// `Apply { argument: f, function: Builtin(Curry) }`.
pub(super) fn as_curry(expr: &Expr) -> Option<&Expr> {
    if let TypedExprNode::Apply { argument, function } = &expr.node
        && is_builtin(function, Builtin::Curry)
    {
        return Some(argument);
    }
    None
}

/// Returns `true` if `expr` is `Proj(Index(n))` for the given `n`.
pub(super) fn is_proj_idx(expr: &Expr, n: usize) -> bool {
    matches!(&expr.node, TypedExprNode::Proj(ProjKey::Index(m)) if *m == n)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::Duplicate;

    #[test]
    fn one_pattern_binds_the_same_predicate_in_each_spelling() {
        let x = Expr::var("x");
        let g = Expr::var("g");
        let p = Expr::var("p");
        let q = Expr::var("q");
        let forms = [
            Expr::apply(
                x.duplicate(),
                Expr::compose(vec![g.duplicate(), p.duplicate(), q.duplicate()]),
            ),
            Expr::apply(
                Expr::apply(x.duplicate(), g.duplicate()),
                Expr::compose(vec![p.duplicate(), q.duplicate()]),
            ),
            Expr::apply(
                Expr::apply(Expr::apply(x.duplicate(), g.duplicate()), p.duplicate()),
                q.duplicate(),
            ),
            Expr::apply(
                x.duplicate(),
                Expr::compose(vec![
                    Expr::compose(vec![g.duplicate(), p.duplicate()]),
                    q.duplicate(),
                ]),
            ),
        ];
        let lookup = apply(
            |e| eq_term_modulo_ty_slots(e, &x),
            skip(|e| eq_term_modulo_ty_slots(e, &g), rest),
        );
        for expr in &forms {
            assert_eq!(lookup(expr).unwrap(), [&p, &q]);
        }
    }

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
            let is_r = |e: &Expr| eq_term_modulo_ty_slots(e, &r);
            assert_eq!(apply(is_r, prefix(&[&f, &g], rest))(&expr).unwrap(), [&h]);
            assert!(apply(is_r, prefix(&[&g, &f], rest))(&expr).is_none());
            assert!(apply(|_| false, rest)(&expr).is_none());
        }
    }

    #[test]
    fn a_computed_function_stays_one_step() {
        let function = Expr::apply(Expr::var("y"), Expr::var("f"));
        let call = Expr::apply(Expr::var("x"), function.duplicate());
        assert_eq!(apply(|_| true, rest)(&call).unwrap(), [&function]);
    }
}
