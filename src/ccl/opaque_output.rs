//! Binding a lambda's result under a [`BarrierHole`](crate::ccl::Type::BarrierHole)
//! annotation when the body binds an opaque variable.
//!
//! [`run`] is the phase, between [`crate::ccl::comprehension`] and
//! [`crate::ccl::infer::infer`]. It rewrites each `λ x → body` whose body binds
//! an [opaque](crate::ccl::BindingTransparency::Opaque) variable to
//!
//! ```text
//! λ x → let __output : ⟨barrier⟩ = body in __output
//! ```
//!
//! The annotation is a `Type::BarrierHole` per lambda, which names the opaque binders the body
//! binds. An opaque binder withholds its definiens, so a type leaving its scope cannot read the
//! binder back as anything else. Inference mints a barrier variable for the annotation
//! ([`crate::ccl::InferVar::barrier`]), the slot at which the body's type leaves the scope of
//! every opaque binder inside it.
//!
//! A `with begin():` block in value position is wrapped the same way, `begin { let __output :
//! ⟨barrier⟩ = body in __output }`. The block's value leaves the transaction, and every read
//! binder its body binds is the transaction's own, so a type naming one does not reach the
//! binding the block's value lands in. A block in statement position ends in `unit`
//! ([`ends_in_unit`]) and has no value to wrap.
//!
//! A lambda is left alone in two cases:
//!
//! - **Its body is an annotated `let` whose continuation is its own binder and
//!   whose annotation is concrete**, `let 𝑦 : 𝑇 = body in 𝑦` where `𝑇` holds no
//!   position left to inference: a `=> 𝑇` output annotation's lowering, found
//!   behind the temporaries [`crate::ccl::anf`] peels ahead of it
//!   ([`annotated_result`]). `𝑇` states the whole type the result is read at.
//!   An annotation holding a `_` leaves part of that type to inference, which
//!   can read an opaque binder into it, so the lambda is wrapped around the
//!   annotated `let`. An annotated
//!   `let` with any other continuation annotates only its definiens, so the
//!   lambda is wrapped.
//! - **Its body binds no opaque variable.** The search stops at a nested lambda,
//!   whose own opaque binders this pass hides behind that lambda's own
//!   `__output`.

use crate::ccl::Annotation;
use crate::ccl::Occurrence;
use std::rc::Rc;

use crate::ccl::{
    BindingTransparency, Expr, Name, Type, TypedBinding, TypedExprNode,
    provenance::{self, Nature},
};

/// Wrap every lambda body that binds an opaque variable. See the module docs.
pub fn run(expr: Expr) -> Expr {
    rewrite(expr)
}

fn rewrite(mut expr: Expr) -> Expr {
    expr.map_children(rewrite);
    let node = expr.node_id();
    // A valued block's value leaves the transaction, and every read binder in its body is the
    // transaction's own. Recorded on the block, as the lambda's binding is on the lambda.
    if let TypedExprNode::Begin { body, .. } = &mut expr.node
        && !ends_in_unit(body)
    {
        let mut opaque = Vec::new();
        opaque_binders(body, &mut opaque);
        if !opaque.is_empty() {
            let _g = provenance::enter(node, "opaque_output.bind_block", Nature::Machinery);
            **body = wrap(std::mem::take(body), opaque.into());
        }
    }
    if let TypedExprNode::Lambda { body, .. } = &mut expr.node {
        adopt_lowered_result(body);
    }
    if let TypedExprNode::Lambda { body, .. } = &mut expr.node
        && !has_concrete_result_annotation(body)
    {
        let mut opaque = Vec::new();
        opaque_binders(body, &mut opaque);
        if !opaque.is_empty() {
            // Recorded on the lambda, so a diagnostic blamed on the binding this mints
            // points at the function rather than at the program.
            let _g = provenance::enter(node, "opaque_output.bind", Nature::Machinery);
            **body = wrap(std::mem::take(body), opaque.into());
        }
    }
    expr
}

/// Rename the binder a `=> 𝑇` annotation's lowering binds the result under,
/// [`OUTPUT_BINDER`](crate::ccl::lower::OUTPUT_BINDER), to [`Name::output`], so a lambda's
/// result is read through one binder whichever bound it, and [`output_body`] reads both.
fn adopt_lowered_result(body: &mut Expr) {
    let Some(body) = annotated_result_mut(body) else {
        return;
    };
    let TypedExprNode::Let {
        binding,
        body: tail,
        ..
    } = &mut body.node
    else {
        unreachable!("an annotated result is a `let`")
    };
    if !matches!(&binding.name, Name::Unique { base, .. } if base == crate::ccl::lower::OUTPUT_BINDER)
    {
        return;
    }
    let output = Name::output();
    binding.name = output.clone();
    let TypedExprNode::Var(read) = &mut tail.node else {
        unreachable!("an annotated result's continuation reads its binder")
    };
    *read = output;
}

/// The `let 𝑦 : 𝑇 = body in 𝑦` with a user annotation `𝑇` that `expr` ends in
/// after a run of [ANF temporaries](Name::is_anf_temp), or `None` when `expr`
/// has no such shape.
///
/// A `=> 𝑇` output annotation lowers to this `let` as the outermost term of a
/// lambda body, and [`crate::ccl::anf`] peels the temporaries its definiens
/// hoists onto the spine ahead of it. `𝑇` was written before those temporaries
/// existed, so it names none of them, and the lambda's result is read at `𝑇`
/// with or without them in scope.
pub fn annotated_result(mut expr: &Expr) -> Option<&Expr> {
    loop {
        match &expr.node {
            TypedExprNode::Let { binding, body, .. } if binding.name.is_anf_temp() => expr = body,
            TypedExprNode::Let { binding, body, .. }
                if binding.user_annotation.is_some()
                    && matches!(&body.node, TypedExprNode::Var(n) if *n == binding.name) =>
            {
                return Some(expr);
            }
            _ => return None,
        }
    }
}

/// [`annotated_result`] by mutable reference.
pub fn annotated_result_mut(expr: &mut Expr) -> Option<&mut Expr> {
    let mut expr = expr;
    while let TypedExprNode::Let { binding, .. } = &expr.node
        && binding.name.is_anf_temp()
    {
        let TypedExprNode::Let { body, .. } = &mut expr.node else {
            unreachable!("matched immediately above")
        };
        expr = body;
    }
    annotated_result(expr).is_some().then_some(expr)
}

/// Whether `expr` ends in an annotated result ([`annotated_result`]).
pub fn is_annotated_result(expr: &Expr) -> bool {
    annotated_result(expr).is_some()
}

/// Give a checked written result a compiler output name.
/// Written annotations first enforce their value-read semantics during inference; later
/// effect normalization can peel either wrapper through `output_body`.
pub(super) fn canonicalize_written_result(expr: &mut Expr) {
    let Some(expr) = annotated_result_mut(expr) else {
        return;
    };
    let TypedExprNode::Let { binding, body, .. } = &mut expr.node else {
        unreachable!("an annotated result is a let");
    };
    if matches!(&binding.name, Name::Unique { base, .. } if base == crate::ccl::lower::OUTPUT_BINDER)
    {
        let output = Name::written_output();
        crate::ccl::subst::Subst::rename(binding.name.clone(), output.clone()).rewrite_expr(body);
        binding.name = output;
    }
}

/// Whether `expr` ends in an annotated result ([`annotated_result`]) whose
/// annotation holds no position left to inference.
fn has_concrete_result_annotation(expr: &Expr) -> bool {
    match annotated_result(expr).map(|e| &e.node) {
        Some(TypedExprNode::Let { binding, .. }) => {
            binding.annotation_ty().is_some_and(is_concrete)
        }
        _ => false,
    }
}

/// Whether `ty` holds no position inference fills: no `_`, inference variable,
/// or barrier variable at any depth. A refinement's base is searched and its
/// predicate is not: the predicate's own type slots are not part of `ty`.
fn is_concrete(ty: &Type) -> bool {
    !ty.holds_type(&|t| {
        matches!(
            t,
            Type::Hole
                | Type::SharedHole(_)
                | Type::BoundedHole(_)
                | Type::Infer(_)
                | Type::BarrierHole(_)
        )
    })
}

/// Whether a `with begin():` block's body ends in the `unit` lowering gives a block in
/// statement position, rather than in a value.
pub(crate) fn ends_in_unit(body: &Expr) -> bool {
    match &body.node {
        TypedExprNode::ExprStmt { body, .. } | TypedExprNode::Let { body, .. } => {
            ends_in_unit(body)
        }
        node => matches!(node, TypedExprNode::Lit(crate::ccl::Lit::Unit)),
    }
}

/// Push onto `out` each opaque variable `expr` binds outside every lambda nested in it.
fn opaque_binders(expr: &Expr, out: &mut Vec<Name>) {
    match &expr.node {
        TypedExprNode::Lambda { .. } => {}
        TypedExprNode::Let { binding, .. }
            if binding.transparency == BindingTransparency::Opaque =>
        {
            out.push(binding.name.clone());
            expr.walk_children(|child| opaque_binders(child, out));
        }
        _ => expr.walk_children(|child| opaque_binders(child, out)),
    }
}

/// The `body` of `let __output : 𝑇 = body in __output`, or `None` when `expr`
/// is not that binding.
///
/// The binding denotes `body`, so replacing it by `body` preserves the value. A
/// pass that reads statements off a spine does so where it needs `body`'s
/// statements on that spine. Inlining carries the binding to the call site with
/// the lambda body it wraps, where it stands as a statement, a `let`'s
/// definiens, or a loop body's terminal.
pub fn output_body(expr: &Expr) -> Option<&Expr> {
    match &expr.node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } if binding.name.is_output()
            && matches!(&body.node, TypedExprNode::Var(n) if *n == binding.name) =>
        {
            Some(bound_expr)
        }
        _ => None,
    }
}

/// [`output_body`] by value: `body` for `let __output : 𝑇 = body in __output`,
/// `expr` itself otherwise.
pub fn peel(expr: Expr) -> Expr {
    if output_body(&expr).is_none() {
        return expr;
    }
    let TypedExprNode::Let { bound_expr, .. } = expr.node else {
        unreachable!("output_body matched a Let")
    };
    *bound_expr
}

/// `let __output : ⟨barrier variable⟩ = body in __output`, where the barrier variable
/// sits outside the binders `opaque`.
fn wrap(body: Expr, opaque: Rc<[Name]>) -> Expr {
    let output = Name::output();
    // Minted without bounds: normalizing the annotation replaces it with a fresh
    // barrier variable, which gathers the bounds during inference.
    let barrier = Type::BarrierHole(opaque);
    let binding = TypedBinding::new_annotated(
        output.clone(),
        Occurrence::mint(),
        Annotation::new(barrier, Occurrence::mint()),
    );
    Expr::let_in(binding, body, Expr::var(output))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::Duplicate;
    use crate::ccl::{BaseType, Lit};

    fn opaque_let(name: &Name, body: Expr) -> Expr {
        let mut binding = TypedBinding::new_unannotated(name.clone(), Occurrence::mint());
        binding.transparency = BindingTransparency::Opaque;
        Expr::let_in(binding, Expr::lit(Lit::int(1)), body)
    }

    fn lambda(body: Expr) -> Expr {
        Expr::lambda(Name::fresh("x"), Occurrence::mint(), Type::Hole, body)
    }

    /// The lambda's body, which must be a `Lambda`.
    fn body_of(expr: &Expr) -> &Expr {
        let TypedExprNode::Lambda { body, .. } = &expr.node else {
            panic!("expected a lambda, got {}", expr.node.kind_name());
        };
        body
    }

    /// Whether `expr` is `let __output : ⟨barrier variable⟩ = _ in __output`.
    fn is_output_wrap(expr: &Expr) -> bool {
        let TypedExprNode::Let {
            binding,
            body: tail,
            ..
        } = &expr.node
        else {
            return false;
        };
        matches!(binding.annotation_ty(), Some(Type::BarrierHole(_)))
            && matches!(&tail.node, TypedExprNode::Var(n) if *n == binding.name)
            && matches!(
                &binding.name,
                Name::Synthetic {
                    kind: crate::ccl::names::SyntheticKind::Output,
                    ..
                }
            )
    }

    #[test]
    fn a_body_binding_an_opaque_variable_is_wrapped() {
        let r = Name::fresh("r");
        let out = run(lambda(opaque_let(&r, Expr::var(r.clone()))));
        assert!(is_output_wrap(body_of(&out)));
    }

    #[test]
    fn a_body_binding_no_opaque_variable_is_left_alone() {
        let y = Name::fresh("y");
        let body = Expr::let_in(
            TypedBinding::new_unannotated(y.clone(), Occurrence::mint()),
            Expr::lit(Lit::int(1)),
            Expr::var(y),
        );
        let out = run(lambda(body));
        assert!(!is_output_wrap(body_of(&out)));
    }

    #[test]
    fn an_annotated_let_body_is_left_alone() {
        let y = Name::fresh("y");
        let r = Name::fresh("r");
        let body = Expr::let_in(
            TypedBinding::new_annotated(
                y.clone(),
                Occurrence::mint(),
                Annotation::new(Type::Base(BaseType::Int), Occurrence::mint()),
            ),
            opaque_let(&r, Expr::var(r.clone())),
            Expr::var(y),
        );
        let out = run(lambda(body));
        let TypedExprNode::Let { binding, .. } = &body_of(&out).node else {
            panic!("the body stays a let");
        };
        assert_eq!(
            binding.user_annotation,
            Some(Annotation::new(
                Type::Base(BaseType::Int),
                Occurrence::mint()
            ))
        );
    }

    /// `λ x → let y : (Int, _) = (let r ^= 1 in r) in y`: the `_` is left to
    /// inference, so the annotation does not state the whole result type and
    /// the lambda is wrapped around the annotated `let`.
    #[test]
    fn an_annotated_let_body_holding_a_hole_is_wrapped() {
        let y = Name::fresh("y");
        let r = Name::fresh("r");
        let annotation = Type::Tuple(vec![Type::Base(BaseType::Int), Type::Hole]);
        let body = Expr::let_in(
            TypedBinding::new_annotated(
                y.clone(),
                Occurrence::mint(),
                Annotation::new(annotation.clone(), Occurrence::mint()),
            ),
            opaque_let(&r, Expr::var(r.clone())),
            Expr::var(y),
        );
        let out = run(lambda(body));
        let wrapped = body_of(&out);
        assert!(is_output_wrap(wrapped));
        let inner = output_body(wrapped).expect("the wrap binds __output");
        let TypedExprNode::Let { binding, .. } = &inner.node else {
            panic!("the annotated let stays inside the wrap");
        };
        assert_eq!(
            binding.user_annotation,
            Some(Annotation::new(annotation, Occurrence::mint()))
        );
    }

    /// `λ x → let y : Int = 1 in (let r ^= 1 in r)`: the annotation covers only
    /// `y`'s definiens, and the opaque `r` is bound in the continuation.
    #[test]
    fn an_annotated_let_with_an_opaque_continuation_is_wrapped() {
        let y = Name::fresh("y");
        let r = Name::fresh("r");
        let body = Expr::let_in(
            TypedBinding::new_annotated(
                y,
                Occurrence::mint(),
                Annotation::new(Type::Base(BaseType::Int), Occurrence::mint()),
            ),
            Expr::lit(Lit::int(1)),
            opaque_let(&r, Expr::var(r.clone())),
        );
        let out = run(lambda(body));
        assert!(is_output_wrap(body_of(&out)));
    }

    /// The inner lambda binds the opaque variable, so it is wrapped and the
    /// outer one, whose own body binds none, is not.
    #[test]
    fn the_search_stops_at_a_nested_lambda() {
        let r = Name::fresh("r");
        let out = run(lambda(lambda(opaque_let(&r, Expr::var(r.clone())))));
        let inner = body_of(&out);
        assert!(!is_output_wrap(inner));
        assert!(is_output_wrap(body_of(inner)));
    }

    #[test]
    fn each_wrap_names_its_own_opaque_binders() {
        let (r, s) = (Name::fresh("r"), Name::fresh("s"));
        let out = run(Expr::tuple(vec![
            lambda(opaque_let(&r, Expr::var(r.clone()))),
            lambda(opaque_let(&s, Expr::var(s.clone()))),
        ]));
        let TypedExprNode::Tuple(items) = &out.node else {
            panic!("the root stays a tuple");
        };
        let barrier = |e: &Expr| match &body_of(e).node {
            TypedExprNode::Let { binding, .. } => binding.user_annotation.duplicate(),
            _ => None,
        };
        assert_ne!(barrier(&items[0]), barrier(&items[1]));
    }
}
