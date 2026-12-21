//! Local reductions of a maintenance term, so that the term a write carries holds no test whose
//! answer the derivation already knows.
//!
//! The derivation builds each change from its children's changes, so a change that is known to be
//! present is still an `Option` that a later rule matches on, and a group position that is the
//! written entry's key is still compared with that key. Each rule here replaces a node by one that
//! evaluates to the same value in every environment:
//!
//! - `match (let 𝑥 = 𝑏 in 𝑠) {…}` is `let 𝑥 = 𝑏 in match 𝑠 {…}`. Binders are fresh, so no
//!   branch reads `𝑥`.
//! - `match some(𝑣) { some(𝑝) → 𝑡; none → 𝑢 }` is `let 𝑝 = 𝑣 in 𝑡`, and `match none {…}` is `𝑢`.
//! - `match { 𝑐 → 𝑜₁; true → 𝑜₂ } {…}`, whose arms are constructors or conditionals, is
//!   `{ 𝑐 → match 𝑜₁ {…}; true → match 𝑜₂ {…} }`, when each outer arm that more than one inner
//!   arm selects is small enough to copy.
//! - A conditional drops an arm whose guard is `false`, and stops at an arm whose guard is
//!   `true`; one whose first arm's guard is `true` is that arm's body. A guard is `true` inside an
//!   arm whose guard it repeats.
//! - `𝑎 == 𝑏` is `true` where both sides name one value: the same variable, or the same field of
//!   one, through the `let`s that alias them.
//! - `𝑎 + 0`, `0 + 𝑎` and `𝑎 - 0` are `𝑎`.
//! - `(); 𝑡` is `𝑡`, and `(𝑠; ()); 𝑡` is `𝑠; 𝑡`.
//!
//! A rule keeps a `let` rather than substituting its definiens, because a cell mention's
//! footprint names an entry's key by its binder.

use std::collections::HashMap;

use crate::ccl::expr::Branch;
use crate::ccl::ops::{ArithmeticKind, BinOpKind, CompareKind};
use crate::ccl::{Duplicate, Expr, Lit, Name, TypedExprNode};

/// The largest outer arm, in nodes, that case-of-case copies into each inner arm.
const COPIED_ARM_NODES: usize = 12;

/// `e` with the rules of the module applied bottom-up.
pub(super) fn tidy(e: Expr) -> Expr {
    go(e, &mut HashMap::new())
}

thread_local! {
    /// The guards that hold where the walk stands: those of the conditional arms around it.
    static FACTS: std::cell::RefCell<Vec<Expr>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn reads_a_cell(e: &Expr) -> bool {
    matches!(e.node, TypedExprNode::Var(_)) && e.ty.history_parts().is_some()
        || e.any_child(reads_a_cell)
}

/// Whether `guard` is a guard of an arm around the walk's position.
fn known(guard: &Expr) -> bool {
    FACTS.with(|f| {
        f.borrow()
            .iter()
            .any(|g| crate::ccl::ty::eq_term_modulo_ty_slots(g, guard))
    })
}

/// `aliases` maps each `let` binder in scope whose definiens is a path to that path, resolved.
fn go(e: Expr, aliases: &mut HashMap<Name, Expr>) -> Expr {
    if let TypedExprNode::Let { binding, .. } = &e.node {
        let name = binding.name.clone();
        let mut e = e;
        let TypedExprNode::Let {
            bound_expr, body, ..
        } = &mut e.node
        else {
            unreachable!("matched a `let`")
        };
        take(bound_expr, |b| go(b, aliases));
        let alias = path(bound_expr).then(|| resolve(bound_expr, aliases));
        let shadowed = match alias {
            Some(a) => aliases.insert(name.clone(), a),
            None => aliases.remove(&name),
        };
        take(body, |b| go(b, aliases));
        match shadowed {
            Some(a) => aliases.insert(name.clone(), a),
            None => aliases.remove(&name),
        };
        return dead_or_trivial_let(e.absorbing_children_capabilities(), &name);
    }
    let mut e = e;
    if let TypedExprNode::Case {
        scrutinee: None,
        branches,
        ..
    } = &mut e.node
    {
        // An arm's body runs where its guard holds.
        for b in branches.iter_mut() {
            let guard = std::mem::replace(&mut b.guard, Expr::lit(Lit::Unit));
            let guard = go(guard, aliases);
            let guard = if known(&guard) {
                crate::ccl::typed::bool(true)
            } else {
                guard
            };
            let body = std::mem::replace(&mut b.body, Expr::lit(Lit::Unit));
            // A guard that reads a cell may not hold after a write in the arm.
            let fact = !reads_a_cell(&guard);
            if fact {
                FACTS.with(|f| f.borrow_mut().push(guard.duplicate()));
            }
            b.body = go(body, aliases);
            if fact {
                FACTS.with(|f| f.borrow_mut().pop());
            }
            b.guard = guard;
        }
        return rewrite(e.absorbing_children_capabilities(), aliases);
    }
    e.map_children(|c| go(c, aliases));
    // `(); 𝑡` is `𝑡`.
    if let TypedExprNode::ExprStmt { expr, .. } = &e.node
        && matches!(expr.node, TypedExprNode::Lit(Lit::Unit))
    {
        let TypedExprNode::ExprStmt { body, .. } = e.node else {
            unreachable!("matched a statement")
        };
        return *body;
    }
    // `(let 𝑥 = 𝑏 in 𝑠); 𝑡` is `let 𝑥 = 𝑏 in (𝑠; 𝑡)` where `𝑡` does not read `𝑥`, so a
    // chain of statements stays one chain that ends in `()`.
    if let TypedExprNode::ExprStmt { expr, body } = &e.node
        && let TypedExprNode::Let { binding, .. } = &expr.node
        && !crate::ccl::ccl_utils::free_names(body).contains(&binding.name)
    {
        let TypedExprNode::ExprStmt { expr, body } = e.node else {
            unreachable!("matched a statement")
        };
        let TypedExprNode::Let {
            binding,
            bound_expr,
            body: inner,
        } = expr.node
        else {
            unreachable!("matched a let")
        };
        let rest = go(crate::ccl::typed::then(*inner, *body), aliases);
        return Expr::let_in(binding, *bound_expr, rest).absorbing_children_capabilities();
    }
    // `(𝑠; ()); 𝑡` is `𝑠; 𝑡`: a statement's value is discarded.
    if let TypedExprNode::ExprStmt { expr, .. } = &e.node
        && let TypedExprNode::ExprStmt { body: inner, .. } = &expr.node
        && matches!(inner.node, TypedExprNode::Lit(Lit::Unit))
    {
        let TypedExprNode::ExprStmt { expr, body } = e.node else {
            unreachable!("matched a statement")
        };
        let TypedExprNode::ExprStmt { expr: first, .. } = expr.node else {
            unreachable!("matched a statement")
        };
        return go(crate::ccl::typed::then(*first, *body), aliases);
    }
    rewrite(e.absorbing_children_capabilities(), aliases)
}

fn take(slot: &mut Box<Expr>, f: impl FnOnce(Expr) -> Expr) {
    let placeholder = Expr::lit(Lit::Unit);
    let old = std::mem::replace(slot.as_mut(), placeholder);
    **slot = f(old);
}

/// `let 𝑥 = 𝑏 in 𝑡` as `𝑡` where `𝑡` does not read `𝑥` and `𝑏` is a path or a literal, and as `𝑏`
/// where `𝑡` is `𝑥`.
fn dead_or_trivial_let(e: Expr, name: &Name) -> Expr {
    let TypedExprNode::Let {
        bound_expr, body, ..
    } = &e.node
    else {
        unreachable!("a `let`")
    };
    let pure = path(bound_expr) || matches!(bound_expr.node, TypedExprNode::Lit(_));
    if matches!(&body.node, TypedExprNode::Var(n) if n == name) {
        let ty = e.ty.clone();
        let TypedExprNode::Let { bound_expr, .. } = e.node else {
            unreachable!("a `let`")
        };
        return bound_expr.with_ty(ty);
    }
    if pure && !crate::ccl::ccl_utils::free_names(body).contains(name) {
        let TypedExprNode::Let { body, .. } = e.node else {
            unreachable!("a `let`")
        };
        return *body;
    }
    e
}

/// One rule at the root of `e`, whose children are already reduced.
fn rewrite(e: Expr, aliases: &mut HashMap<Name, Expr>) -> Expr {
    match &e.node {
        TypedExprNode::Case {
            scrutinee: Some(s), ..
        } => match &s.node {
            TypedExprNode::Let { .. } => float_scrutinee_let(e, aliases),
            TypedExprNode::NominalCtor { .. } => known_constructor(e, aliases),
            TypedExprNode::Case {
                scrutinee: None,
                branches,
                ..
            } if branches.iter().all(|b| {
                matches!(
                    b.body.node,
                    TypedExprNode::NominalCtor { .. }
                        | TypedExprNode::Case {
                            scrutinee: None,
                            ..
                        }
                )
            }) && outer_arms_small(&e) =>
            {
                case_of_case(e, aliases)
            }
            _ => e,
        },
        TypedExprNode::Case {
            scrutinee: None, ..
        } => constant_guards(e),
        TypedExprNode::BinOp {
            op: BinOpKind::Compare(CompareKind::Equals),
            left,
            right,
            ..
        } if path(left)
            && path(right)
            && crate::ccl::ty::eq_term_modulo_ty_slots(
                &resolve(left, aliases),
                &resolve(right, aliases),
            ) =>
        {
            crate::ccl::typed::bool(true)
        }
        TypedExprNode::BinOp {
            op: BinOpKind::Arithmetic(kind),
            left,
            right,
            ..
        } => match (kind, is_zero(left), is_zero(right)) {
            (ArithmeticKind::Add | ArithmeticKind::Sub, _, true) => keep_type(e, |n| n.0),
            (ArithmeticKind::Add, true, false) => keep_type(e, |n| n.1),
            // `𝑎 + (0 - 𝑏)` is `𝑎 - 𝑏`.
            (ArithmeticKind::Add, false, false)
                if matches!(&right.node, TypedExprNode::BinOp {
                    op: BinOpKind::Arithmetic(ArithmeticKind::Sub),
                    left: zero,
                    ..
                } if is_zero(zero)) =>
            {
                // An operand may be a read of a mutable variable, whose type is its history, so
                // the difference keeps the sum's type.
                let ty = e.ty.clone();
                let TypedExprNode::BinOp { left, right, .. } = e.node else {
                    unreachable!("a binary operation")
                };
                let TypedExprNode::BinOp { right: negated, .. } = right.node else {
                    unreachable!("a subtraction")
                };
                Expr::binop(*left, BinOpKind::Arithmetic(ArithmeticKind::Sub), *negated)
                    .with_ty(ty)
                    .absorbing_children_capabilities()
            }
            _ => e,
        },
        _ => e,
    }
}

/// The operand `pick` chooses of the binary operation `e`, at `e`'s type.
fn keep_type(e: Expr, pick: impl FnOnce((Expr, Expr)) -> Expr) -> Expr {
    let ty = e.ty.clone();
    let TypedExprNode::BinOp { left, right, .. } = e.node else {
        unreachable!("a binary operation")
    };
    pick((*left, *right)).with_ty(ty)
}

fn is_zero(e: &Expr) -> bool {
    matches!(&e.node, TypedExprNode::Lit(Lit::Int(n)) if *n == crate::int::Int::from(0))
}

/// A variable, or a field or component of a path.
fn path(e: &Expr) -> bool {
    match &e.node {
        TypedExprNode::Var(_) => true,
        TypedExprNode::Apply { function, argument } => {
            matches!(function.node, TypedExprNode::Proj(_)) && path(argument)
        }
        _ => false,
    }
}

/// The path `e` with each aliased variable replaced by the path it names.
fn resolve(e: &Expr, aliases: &HashMap<Name, Expr>) -> Expr {
    match &e.node {
        TypedExprNode::Var(n) => aliases
            .get(n)
            .map_or_else(|| e.duplicate(), Expr::duplicate),
        TypedExprNode::Apply { function, argument } => {
            Expr::apply(resolve(argument, aliases), (**function).duplicate()).with_ty(e.ty.clone())
        }
        _ => e.duplicate(),
    }
}

/// `match (let 𝑥 = 𝑏 in 𝑠) {…}` as `let 𝑥 = 𝑏 in match 𝑠 {…}`.
fn float_scrutinee_let(e: Expr, aliases: &mut HashMap<Name, Expr>) -> Expr {
    let ty = e.ty.clone();
    let TypedExprNode::Case {
        scrutinee: Some(s),
        branches,
        refuted,
    } = e.node
    else {
        unreachable!("a match")
    };
    let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = s.node
    else {
        unreachable!("a `let` scrutinee")
    };
    let inner = Expr::new(TypedExprNode::Case {
        scrutinee: Some(body),
        branches,
        refuted,
    })
    .with_ty(ty.clone())
    .absorbing_children_capabilities();
    let name = binding.name.clone();
    let alias = path(&bound_expr).then(|| resolve(&bound_expr, aliases));
    let shadowed = match alias {
        Some(a) => aliases.insert(name.clone(), a),
        None => aliases.remove(&name),
    };
    let inner = rewrite(inner, aliases);
    match shadowed {
        Some(a) => aliases.insert(name, a),
        None => aliases.remove(&name),
    };
    Expr::new(TypedExprNode::Let {
        binding,
        bound_expr,
        body: Box::new(inner),
    })
    .with_ty(ty)
    .absorbing_children_capabilities()
}

/// The arm of `e`, a match, that its constructor scrutinee selects.
fn known_constructor(e: Expr, aliases: &mut HashMap<Name, Expr>) -> Expr {
    let TypedExprNode::Case {
        scrutinee: Some(s),
        branches,
        ..
    } = e.node
    else {
        unreachable!("a match")
    };
    let TypedExprNode::NominalCtor { ctor, payload, .. } = s.node else {
        unreachable!("a constructor scrutinee")
    };
    let Some(branch) = branches.into_iter().find(|b| {
        b.pattern.as_ref().is_some_and(|p| {
            matches!(&p.head, crate::ccl::expr::PatternHead::Constructor { ctor: c, .. } if *c == ctor)
        })
    }) else {
        unreachable!("an `Option` match has an arm for each constructor")
    };
    let Some(pattern) = branch.pattern else {
        unreachable!("found by its pattern")
    };
    if !matches!(branch.guard.node, TypedExprNode::Lit(Lit::Bool(true))) {
        unreachable!("a maintenance match has no guards")
    }
    let body = branch.body;
    let ty = body.ty.clone();
    let name = pattern.binding.name.clone();
    if !crate::ccl::ccl_utils::free_names(&body).contains(&name) {
        return body;
    }
    let alias = path(&payload).then(|| resolve(&payload, aliases));
    let shadowed = match alias {
        Some(a) => aliases.insert(name.clone(), a),
        None => aliases.remove(&name),
    };
    // The arm's body was reduced before the binder was known as an alias.
    let body = go(body, aliases);
    match shadowed {
        Some(a) => aliases.insert(name, a),
        None => aliases.remove(&name),
    };
    Expr::new(TypedExprNode::Let {
        binding: pattern.binding,
        bound_expr: payload,
        body: Box::new(body),
    })
    .with_ty(ty)
    .absorbing_children_capabilities()
}

/// Whether case-of-case copies no large arm: each outer arm is small, or at most one inner arm
/// selects it.
fn outer_arms_small(e: &Expr) -> bool {
    let TypedExprNode::Case {
        scrutinee: Some(s),
        branches,
        ..
    } = &e.node
    else {
        return false;
    };
    let TypedExprNode::Case {
        branches: inner, ..
    } = &s.node
    else {
        return false;
    };
    branches.iter().all(|b| {
        let selected = inner
            .iter()
            .filter(|i| match (&i.body.node, &b.pattern) {
                (TypedExprNode::NominalCtor { ctor, .. }, Some(p)) => matches!(
                    &p.head,
                    crate::ccl::expr::PatternHead::Constructor { ctor: c, .. } if c == ctor
                ),
                _ => true,
            })
            .count();
        selected <= 1 || nodes(&b.body) <= COPIED_ARM_NODES
    })
}

fn nodes(e: &Expr) -> usize {
    let mut n = 1;
    e.walk_children(|c| n += nodes(c));
    n
}

/// `match { 𝑐ᵢ → 𝑜ᵢ } {…}` as `{ 𝑐ᵢ → match 𝑜ᵢ {…} }`, each copy of the outer arms freshened.
fn case_of_case(e: Expr, aliases: &mut HashMap<Name, Expr>) -> Expr {
    let ty = e.ty.clone();
    let TypedExprNode::Case {
        scrutinee: Some(s),
        branches: outer,
        refuted,
    } = e.node
    else {
        unreachable!("a match")
    };
    let TypedExprNode::Case {
        branches: inner, ..
    } = s.node
    else {
        unreachable!("a conditional scrutinee")
    };
    let branches = inner
        .into_iter()
        .map(|b| {
            let arms = outer.iter().map(Duplicate::duplicate).collect();
            let mut matched = Expr::new(TypedExprNode::Case {
                scrutinee: Some(Box::new(b.body)),
                branches: arms,
                refuted: refuted.clone(),
            })
            .with_ty(ty.clone())
            .absorbing_children_capabilities();
            crate::ccl::scope::freshen_bound_names(&mut matched, crate::ccl::Ids::Fresh);
            Branch {
                pattern: None,
                guard: b.guard,
                body: rewrite(matched, aliases),
            }
        })
        .collect();
    constant_guards(
        Expr::new(TypedExprNode::Case {
            scrutinee: None,
            branches,
            refuted: Default::default(),
        })
        .with_ty(ty)
        .absorbing_children_capabilities(),
    )
}

/// A conditional without the arms no evaluation reaches.
fn constant_guards(e: Expr) -> Expr {
    let ty = e.ty.clone();
    let TypedExprNode::Case {
        scrutinee: None,
        branches,
        refuted,
    } = e.node
    else {
        unreachable!("a conditional")
    };
    let mut kept = Vec::new();
    for b in branches {
        match &b.guard.node {
            TypedExprNode::Lit(Lit::Bool(false)) => {}
            TypedExprNode::Lit(Lit::Bool(true)) => {
                kept.push(b);
                break;
            }
            _ => kept.push(b),
        }
    }
    if matches!(kept.first(), Some(b) if matches!(b.guard.node, TypedExprNode::Lit(Lit::Bool(true))))
    {
        let first = kept.swap_remove(0);
        return first.body;
    }
    Expr::new(TypedExprNode::Case {
        scrutinee: None,
        branches: kept,
        refuted,
    })
    .with_ty(ty)
    .absorbing_children_capabilities()
}
