//! A single pre-lambda-elim inlining pass that substitutes `Let`-bound
//! **compute functions** at their call sites.
//!
//! # [`inline_compute_lambdas`] — inlines `Let` bindings that are not collections
//!
//! Runs **before** [`crate::ccl::lambda_elim`]. A compute function has no data behind
//! it: nothing to share, and inlining is how it reaches its call sites to be
//! specialized and beta-reduced there. A **collection** is left bound, because
//! the binding *is* the data and op-conversion compiles it once behind a `Memo`
//! that every use branches off. [`should_inline`] is the whole rule, and it is
//! the [`FunKind`](crate::ccl::ty::FunKind).
//!
//! What that covers, by shape rather than by rule:
//!
//! - **Scalar UDFs**: `Fun(D, C)` over any scalar domain. Syntactic multi-arg
//!   lambdas (`\x, y -> …`) are uncurried at lowering to `Tuple([…]) → T`, so
//!   they are the same case.
//! - **List-producing UDFs**: `Fun(Fun(_, _), _)` — generator functions and
//!   list-returning `def`s lowered to `λ user_arg → λ __iter_record → body`.
//!   A function *of* a collection is still a compute function.
//!
//! After substituting the bound lambda at each call site, the resulting
//! `Apply(arg, Lambda(x, body))` nodes are beta-reduced so that downstream
//! passes (lambda-elim, operator conversion) see fully-reduced expressions.
//! Multi-arg uncurried call sites leave behind `Apply(Tuple, Proj(Index(i)))`
//! references; those are folded by [`crate::ccl::simplify`]'s
//! `try_literal_tuple_projection` rule, not here.
//!
//! # Why a single pre-lambda-elim pass works for both
//!
//! Lambda-elim recurses into `Apply` nodes, so an `Apply(arg, Lambda)` produced
//! by inlining a scalar UDF before lambda-elim is handled correctly — the
//! `Lambda` inside the `Apply` gets converted to a combinator by lambda-elim as
//! usual.  Both scalar and list-producing UDFs benefit from the same
//! per-call-site beta-reduction performed here, making a separate post-elim
//! pass unnecessary.
//!
//! # Limitations
//!
//! - **Recursive UDFs** are not supported (already noted in operator conversion).
//! - **Body duplication**: if a scalar UDF is called N times, its body appears N
//!   times in the operator graph. Acceptable for now; caching is only needed for
//!   collections, which are not inlined.
//!
//! # Alias inlining
//!
//! In addition to UDF inlining, this pass eliminates `Let` bindings
//! whose right-hand side is a plain `Var` (`let y = x in body` →
//! `body[y → x]`).  Running this before [`crate::ccl::lambda_elim`]
//! prevents the let-in-lambda rule from hoisting such bindings into
//! `const(x)` wrappers, which would otherwise require special
//! recognition downstream.
//!
//! # Products holding functions and feeds
//!
//! A tuple or record literal holding a function or a feed's read is split into one binding per
//! component when every use projects it. Each computed component stays bound once, and a feed's
//! read reaches its declaration, whose channel delivers the feed's final value. A read keeps the
//! feed's place type on its `Var`, since a read is typed where it is used, so the component's
//! type says what it holds. A projection directly on such a literal folds to the selected
//! component (`src/ccl/design/optimization.md`, "Functions held in products").
//!
//! This pass runs **before** [`crate::ccl::channelize`] (so the unified
//! letrec phase can route an in-loop feed against inlined writers, and a
//! defer-mediating UDF reaches its call site before channelize routes it), so it
//! *does* see [`Defer`]/[`Feed`]/[`Define`] nodes and `Type::History` (feed) domains.
//! Beta-reduction goes through the defer-aware [`crate::ccl::subst::Subst`]
//! engine, whose `Feed`/`Define` arms rename a fed-to place correctly when a
//! defer-mediating UDF is inlined (`g(mydefer)` for `def g(out): out << e`
//! renames `out` → `mydefer`). Generators are defer-returning (their body ends
//! in the yield-defer), so inlining preserves their output.
//!
//! [`Defer`]: crate::ccl::TypedExprNode::Defer
//! [`Feed`]: crate::ccl::TypedExprNode::Feed
//! [`Define`]: crate::ccl::TypedExprNode::Define

mod record_view;

use crate::ccl::infer::solver::Closed;
use crate::ccl::infer::solver::Solver;
use crate::ccl::place::{Place, PlaceRoot};
use crate::ccl::{
    BindingTransparency, Expr, FunKind, HistoryKind, Lit, Name, ProjKey, Refinement, Type,
    TypedBinding, TypedExprNode,
    ccl_utils::{
        PredMemo, count_free, discharge_transparent_lets, free_names, free_names_in_value, is_free,
        refresh_let_binder, spelled_in_a_type, walk_held_terms_mut,
    },
    lambda_elim::substitute,
    provenance,
    site::Site,
};

use crate::ccl::Duplicate;
use crate::ccl::infer::solver::smt::{BinderScope, ScopeEnv, guard_facts, smt_sub};
use std::collections::{HashMap, HashSet};

// ---------------------------------------------------------------------------
// Public entry points
// ---------------------------------------------------------------------------

/// Inline `Let`-bound compute functions and beta-reduce their call sites.
///
/// Runs **before** [`crate::ccl::lambda_elim`].  Walks the expression tree and
/// substitutes each matching UDF at every free occurrence of its binding name
/// in the body, beta-reducing at each call site, then drops the `Let` wrapper.
///
/// Inlines any binding that is a compute function (see [`should_inline`]): scalar
/// UDFs, list-producing UDFs, and curried functions all qualify. A collection is
/// left intact.
///
/// Literal product projections fold here when the product holds a function or a feed's read
/// ([`fold_product_projection`]); `crate::ccl::simplify` folds ordinary data tuples.
pub fn inline_compute_lambdas(expr: Expr) -> Expr {
    let mut expr = inline_impl(expr, &mut BinderScope::default());
    reduce_parameter_list_calls_in_types(&mut expr, &PredMemo::new());
    let expr = crate::ccl::observe_world::eliminate(expr);
    inline_list_element_reads(expr, &PredMemo::new()).0
}

/// Beta-reduce each call of a lambda of a parameter list in the predicates `expr`'s types
/// quote, as [`inline_impl`] does in the tree: a compiler instance's function called in a
/// comprehension's filter stands there (`InstanceBody::build`), and past inlining a lambda
/// binds one parameter.
fn reduce_parameter_list_calls_in_types(expr: &mut Expr, memo: &PredMemo) {
    fn reduce(expr: Expr) -> Expr {
        let mut expr = expr;
        expr.map_children(reduce);
        if calls_a_parameter_list(&expr) {
            return reduce(beta_reduce_folded_call(expr, &mut BinderScope::default()));
        }
        expr
    }
    fn holds(expr: &Expr) -> bool {
        calls_a_parameter_list(expr) || expr.any_child(holds)
    }
    expr.walk_type_slots_mut(|ty| {
        walk_held_terms_mut(ty, memo, &(), &mut |pred, _| {
            if !holds(pred) {
                return false;
            }
            let old = std::mem::replace(pred, Expr::lit(Lit::Unit));
            *pred = reduce(old);
            true
        });
    });
    expr.walk_children_mut(|child| reduce_parameter_list_calls_in_types(child, memo));
}

/// Refuse a parameter-list lambda that has no resolved call to eliminate it.
pub(crate) fn check_parameter_lists_eliminated(
    expr: &Expr,
) -> Result<(), provenance::Located<String>> {
    fn in_type(ty: &Type, seen: &mut HashSet<usize>) -> Option<provenance::NodeId> {
        let mut found = None;
        ty.walk_held_terms(&mut |term| {
            if found.is_none() && seen.insert(std::rc::Rc::as_ptr(term) as usize) {
                found = find(term, seen);
            }
        });
        found
    }

    fn find(expr: &Expr, seen: &mut HashSet<usize>) -> Option<provenance::NodeId> {
        if let TypedExprNode::Lambda { params, .. } = &expr.node
            && params.len() != 1
        {
            return Some(expr.node_id());
        }
        let mut found = None;
        expr.walk_children(|child| {
            if found.is_none() {
                found = find(child, seen);
            }
        });
        expr.walk_type_slots(|ty| {
            if found.is_none() {
                found = in_type(ty, seen);
            }
        });
        found
    }
    match find(expr, &mut HashSet::new()) {
        Some(id) => Err(provenance::Located::new(
            "a function with a parameter list must be called so its parameters can be resolved"
                .to_string(),
            id,
        )),
        None => Ok(()),
    }
}

/// Refuse a call whose function the inliner could not resolve, pointing at the call.
///
/// After [`inline_compute_lambdas`], a call to a compute function has a lambda, a projection
/// or a builtin as its function. Any other function was chosen from run-time data: a conditional
/// over functions, as `pick(c)(5)` leaves when `pick` returns `inc if c else dbl`, a field of a
/// product chosen that way, or an element of a collection of functions. Such a value has no
/// tile, so a call to it would otherwise fail at operator conversion with no position
/// (`src/ccl/design/optimization.md`, "Functions held in products").
pub(crate) fn check_calls_resolved(expr: &Expr) -> Result<(), provenance::Located<String>> {
    if let TypedExprNode::Apply { function, .. } = &expr.node
        && should_inline(function.ty.peel_refinements())
        && !matches!(
            function.node,
            TypedExprNode::Lambda { .. } | TypedExprNode::Proj(_) | TypedExprNode::Builtin(_)
        )
    {
        return Err(provenance::Located::new(
            "the function this call reaches depends on run-time data, and every call must \
             resolve to one function at compile time"
                .to_string(),
            expr.node_id(),
        ));
    }
    let mut result = Ok(());
    expr.walk_children(|child| {
        if result.is_ok() {
            result = check_calls_resolved(child);
        }
    });
    result
}

/// Returns `true` when a `Let` binding of type `bound_ty` should be inlined.
///
/// A **compute function** is inlined: a scalar UDF, a list-producing UDF, a curried
/// function. There is no data behind it, so there is nothing to share, and
/// inlining is how it reaches its call sites to be specialized there.
///
/// A **collection** is not. The binding is the data, so op-conversion compiles
/// it once behind a `Memo` and hands every use a `FanOut` slot; inlining it
/// would rebuild the whole collection per use. That is the entire rule, and
/// [`FunKind`](crate::ccl::ty::FunKind) is exactly the distinction — see
/// `src/ccl/design/type-inference.md`, "4.6 Data vs compute functions".
///
/// Keeping a collection bound preserves sharing between its uses. Substituting
/// it can enable fusion with a consumer, but also duplicates its expression at
/// each use. This pass has no cost model to choose between those tradeoffs; see
/// `src/ccl/design/optimization.md`, "Collection sharing".
fn should_inline(bound_ty: &Type) -> bool {
    match bound_ty.peel_refinements() {
        Type::Fun { fun_kind, .. } => !matches!(fun_kind, FunKind::Data(..)),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Functions held in products
// ---------------------------------------------------------------------------

/// Whether `ty` contains a compute function or a feed's read that must be resolved before
/// operator conversion or channelization (`src/ccl/design/optimization.md`,
/// "Functions held in products").
fn holds_function_or_feed(ty: &Type) -> bool {
    match ty {
        Type::Tuple(elts) => elts.iter().any(holds_function_or_feed),
        Type::Record(fields) => fields.iter().any(|(_, t)| holds_function_or_feed(t)),
        Type::Refinement(base, _) => holds_function_or_feed(base),
        Type::History {
            history_kind: HistoryKind::Append,
            ..
        } => true,
        ty => should_inline(ty),
    }
}

/// The components of a tuple or record literal, keyed by the projection that reads
/// each; `None` for any other node.
fn product_components(expr: &Expr) -> Option<Vec<(ProjKey, &Expr)>> {
    match &expr.node {
        TypedExprNode::Tuple(elts) => Some(
            elts.iter()
                .enumerate()
                .map(|(i, e)| (ProjKey::Index(i), e))
                .collect(),
        ),
        TypedExprNode::Record(fields) => Some(
            fields
                .iter()
                .map(|entry| (ProjKey::Field(entry.label.clone()), &entry.value))
                .collect(),
        ),
        _ => None,
    }
}

/// Whether a tuple or record literal holds a function or a feed's read, at the types its
/// component values carry.
fn product_holds_function_or_feed(expr: &Expr) -> bool {
    product_components(expr).is_some_and(|components| {
        components
            .iter()
            .any(|(_, e)| holds_function_or_feed(&e.ty) || product_holds_function_or_feed(e))
    })
}

/// Take `expr` apart into its components, in order.
///
/// Callers have established with [`product_components`] that `expr` is a tuple or
/// record literal.
fn into_product_components(expr: Expr) -> Vec<(ProjKey, Expr)> {
    match expr.node {
        TypedExprNode::Tuple(elts) => elts
            .into_iter()
            .enumerate()
            .map(|(i, e)| (ProjKey::Index(i), e))
            .collect(),
        TypedExprNode::Record(fields) => fields
            .into_iter()
            .map(|entry| (ProjKey::Field(entry.label), entry.value))
            .collect(),
        other => unreachable!("into_product_components: not a product literal: {other:?}"),
    }
}

/// The value a chain of bindings returns. Inspect it here, and keep the
/// bindings around the use with `with_floating_lets` when rewriting it.
fn under_lets(mut value: &Expr) -> &Expr {
    while let TypedExprNode::Let { body, .. } = &value.node {
        value = body;
    }
    value
}

/// `(𝑎₀, …, 𝑎ₙ).𝑖 ⟹ 𝑎ᵢ`, and the same for a record literal's field, where the literal
/// holds a function or a feed's read.
///
/// A literal is folded whichever component the projection reads. Folding only the
/// components that hold a compute function would leave `(f=𝑔, k=1).k` with the function
/// `𝑔` still inside it. A literal holding only data is left for `simplify`'s
/// `try_literal_tuple_projection`, which folds it after lambda elimination.
///
/// The fold mints nothing: the component keeps its own id, and the `Apply`, the
/// `Proj`, and the other components die.
fn fold_product_projection(expr: Expr) -> Expr {
    let TypedExprNode::Apply { argument, function } = &expr.node else {
        return expr;
    };
    let TypedExprNode::Proj(key) = &function.node else {
        return expr;
    };
    let literal = under_lets(argument);
    if !product_holds_function_or_feed(literal) || literal.product_component(key).is_none() {
        return expr;
    }
    let TypedExprNode::Apply { argument, function } = expr.node else {
        unreachable!()
    };
    let TypedExprNode::Proj(key) = function.node else {
        unreachable!()
    };
    with_floating_lets(*argument, |product| {
        let mut component = into_product_components(product)
            .into_iter()
            .find_map(|(k, e)| (k == key).then_some(e))
            .expect("the projected component was found above");
        // A projection called as a function stands at the call's site: the copy of the function
        // that lands here is the one that call runs.
        if let Some(call) = &expr.site {
            reached_through(&mut component, call);
        }
        component
    })
}

/// Whether `expr` is a projection, `𝑝 ▷ .𝑘`.
fn is_projection(expr: &Expr) -> bool {
    matches!(&expr.node, TypedExprNode::Apply { function, .. }
        if matches!(function.node, TypedExprNode::Proj(_)))
}

/// Whether the callee returns a lambda, possibly under bindings from a split product.
fn calls_a_lambda(expr: &Expr) -> bool {
    matches!(&expr.node, TypedExprNode::Apply { function, .. }
        if matches!(under_lets(function).node, TypedExprNode::Lambda { .. }))
}

/// Whether `expr` calls a lambda of a parameter list other than one long, `args(𝑎, 𝑏) ▷
/// (λ (𝑥, 𝑦) → body)`.
fn calls_a_parameter_list(expr: &Expr) -> bool {
    matches!(&expr.node, TypedExprNode::Apply { function, .. }
        if matches!(&function.node, TypedExprNode::Lambda { params, .. } if params.len() != 1))
}

/// Beta-reduce `𝑎 ▷ (λ 𝑥 → body)` where the lambda reached call position by
/// [`fold_product_projection`]: the callee was a projection of a product that held
/// it, as in `use(\x -> x + 1, 1)` once `use`'s body reads its parameters.
///
/// The caller recognizes a projection or a compute function under bindings
/// before inlining children, so a bare lambda written in call position stays put.
/// The inliner leaves the latter for `lambda_elim`, whose comprehension and scalar
/// shapes depend on it (`src/ccl/design/optimization.md`, "Substitution and
/// beta-reduction"). The caller has also checked [`calls_a_lambda`].
fn beta_reduce_folded_call(expr: Expr, scope: &mut BinderScope) -> Expr {
    let node_id = expr.node_id();
    let own = expr.own_capabilities.clone();
    let TypedExprNode::Apply { function, argument } = expr.node else {
        unreachable!("beta_reduce_folded_call: not a call")
    };
    // A projection can leave bindings around the selected function. They
    // still run once, before the call, even when the result is a constant.
    with_floating_lets(*function, |callee| {
        let TypedExprNode::Lambda { params, body } = callee.node else {
            unreachable!("beta_reduce_folded_call: the callee is not a lambda")
        };
        let reduced = beta_reduce(
            node_id,
            params,
            *body,
            *argument,
            "a lambda held in a product",
            scope,
        );
        record_view::at_type(reduced, &expr.ty).doing_of_its_own(&own)
    })
}

/// Whether every free occurrence of `name` in `expr` is the argument of a
/// projection, `name ▷ .𝑘`, in the main tree.
///
/// A projection is the one use [`split_product_let`] can rewrite. [`count_free`]
/// also counts occurrences inside type slots, so an occurrence in a refinement
/// predicate makes the counts differ and the product stays bound.
fn only_projected(name: &Name, expr: &Expr) -> bool {
    fn projections(name: &Name, expr: &Expr) -> usize {
        match &expr.node {
            TypedExprNode::Apply { argument, function }
                if matches!(&argument.node, TypedExprNode::Var(n) if n == name)
                    && matches!(function.node, TypedExprNode::Proj(_)) =>
            {
                1
            }
            _ => {
                let mut n = 0;
                expr.walk_children(|c| n += projections(name, c));
                n
            }
        }
    }
    count_free(name, expr) == projections(name, expr)
}

/// `let 𝑟 = (𝑘₀=𝑎₀, …) in body ⟹ let 𝑐₀ = 𝑎₀ in … body[𝑟.𝑘ᵢ ↦ 𝑐ᵢ]`, for a product that
/// holds a function or a feed's read and is used only through projections ([`only_projected`]).
///
/// Each component is then a binding of its own type: a function inlines to its
/// calls, and a collection stays bound once, so no component is recomputed per
/// use. Each component binding carries `binding`'s transparency, being the one
/// binding split by component. Called under the `inline.split` recording on the
/// `Let` it replaces. Each rewritten projection opens its own recording, so the
/// `Var` that replaces it is attributed to that use rather than to the binding.
fn split_product_let(binding: &TypedBinding, product: Expr, body: Expr) -> Expr {
    let name = &binding.name;
    fn replace(expr: Expr, name: &Name, binders: &[(ProjKey, Name)]) -> Expr {
        let target = match &expr.node {
            TypedExprNode::Apply { argument, function } => match (&argument.node, &function.node) {
                (TypedExprNode::Var(n), TypedExprNode::Proj(key)) if n == name => binders
                    .iter()
                    .find_map(|(k, binder)| (k == key).then(|| binder.clone())),
                _ => None,
            },
            _ => None,
        };
        if let Some(binder) = target {
            let _g = provenance::enter(
                expr.node_id(),
                "inline.split",
                provenance::Nature::Machinery,
            );
            let mut var = Expr::var(binder).with_ty(expr.ty);
            var.user_annotation = expr.user_annotation;
            // A projection called as a function stands at the call's site, which the
            // component's copy at this use is reached through.
            var.site = expr.site;
            return var;
        }
        let mut expr = expr;
        expr.map_children(|c| replace(c, name, binders));
        expr
    }

    let components = into_product_components(product);
    let binders: Vec<(ProjKey, Name)> = components
        .iter()
        .map(|(k, _)| (k.clone(), Name::component()))
        .collect();
    let body = replace(body, name, &binders);
    components
        .into_iter()
        .zip(binders)
        .rev()
        .fold(body, |body, ((key, component), (_, binder))| {
            // A component's binder stands for no name the source writes.
            let component_binding = TypedBinding {
                parameter_mode: Default::default(),
                name: binder,
                occurrence: crate::ccl::Occurrence::mint(),
                // Retained components inherit the view at the use. Surplus components
                // still run in order at their own types, even when no use reads them.
                ty: binding
                    .ty
                    .product_field(&key)
                    .map_or(&component.ty, |(_, ty)| ty)
                    .clone(),
                user_annotation: None,
                transparency: binding.transparency,
                site: None,
            };
            Expr::let_in(component_binding, component, body)
        })
}

// ---------------------------------------------------------------------------
// Alias and defer helpers
// ---------------------------------------------------------------------------

/// Returns `true` if `name` is bound (shadowed) anywhere inside `expr` — by a
/// `Let` binder or a `Lambda` parameter.
///
/// Used to guard alias inlining: substituting `y → x` in a body that rebinds
/// `x` via an inner `let x = …` or `λ x → …` would cause the substituted `x`
/// references to be captured by the shadowing binding, producing incorrect
/// semantics.
fn is_let_bound(name: &Name, expr: &Expr) -> bool {
    match &expr.node {
        // A Let whose binding matches `name` is a definitive bind site.
        TypedExprNode::Let { binding, .. } if &binding.name == name => true,
        // A Lambda param shadows `name` inside the body — treat it as a binding
        // site so we don't substitute through it.
        TypedExprNode::Lambda { params, .. } if params.iter().any(|p| &p.name == name) => true,
        // A LetRec with any group binder matching `name` is a definitive
        // bind site (the group scopes every binding body and the letrec body).
        TypedExprNode::LetRec { bindings, .. } if bindings.iter().any(|(b, _)| &b.name == name) => {
            true
        }
        // A For whose target matches `name` shadows it inside the body.
        TypedExprNode::For { target, .. } if &target.name == name => true,
        TypedExprNode::Error => crate::unexpected_error_node!(),
        // A `Case` branch's structural pattern binds its payload name,
        // shadowing `name` inside that branch's guard/body; `any_child`
        // can't see binding names, so check explicitly. (Guard-only
        // branches have `pattern: None` and never shadow.)
        TypedExprNode::Case {
            scrutinee,
            branches,
            ..
        } => {
            scrutinee.as_ref().is_some_and(|s| is_let_bound(name, s))
                || branches.iter().any(|b| {
                    if b.pattern.as_ref().is_some_and(|p| &p.binding.name == name) {
                        false
                    } else {
                        is_let_bound(name, &b.guard) || is_let_bound(name, &b.body)
                    }
                })
        }
        _ => expr.any_child(|e| is_let_bound(name, e)),
    }
}

/// Returns `true` if `name` may be written anywhere inside `expr`. A write
/// advances the variable's history, so an alias `let y = x` may not be
/// substituted past one (the read would move to the wrong position) — the
/// mutation-era complement to [`is_let_bound`]'s lexical-rebind check.
///
/// Two mentions may be a write, the same two that end a read segment
/// (`crate::ccl::mut_read`, "What ends a segment"):
///
/// Direct writes, exclusive borrows, and latent write capabilities on calls all prevent
/// substitution. A captured callback's body need not appear at the call: its capabilities
/// identify the places it may write. Any such access anywhere in the body blocks the
/// substitution, including a borrowed parameter whose callee only reads it.
fn is_mut_written(name: &Name, expr: &Expr) -> bool {
    use crate::ccl::capabilities::{Capability, Effect};
    if expr.capabilities.set().items().any(|c| {
        c.may_include(
            &mut Closed::default(),
            &Capability::Causes(Effect::Write(name.clone().into())),
        ) || c.may_include(
            &mut Closed::default(),
            &Capability::Causes(Effect::WriteCell(name.clone().into())),
        )
    }) {
        return true;
    }
    match &expr.node {
        TypedExprNode::MutWrite {
            place:
                Place {
                    root: PlaceRoot::Binding(target),
                    ..
                },
            ..
        } if target == name => true,
        TypedExprNode::Borrow(place) => {
            place.binding() == Some(name)
                && expr.ty.as_place().is_some_and(|ty| ty.kind.is_exclusive())
        }
        _ => expr.any_child(|e| is_mut_written(name, e)),
    }
}

/// Whether `definiens` writes a mutable variable it does not declare itself, by its
/// capabilities. A write stands on the statement spine, where A-normalization put the call
/// that makes it; moved into its use, into an operand or a declaration's value, it is off
/// the spine, where `mut_elim` reads no write (`crate::ccl::mut_elim`, `flatten_spine`).
fn writes_a_variable_bound_outside(definiens: &Expr) -> bool {
    crate::ccl::mut_elim::causes_past(definiens, |e| match e {
        crate::ccl::capabilities::Effect::Write(x) => x.binding(),
        _ => None,
    })
}

/// Whether evaluating `definiens` runs a transaction: a `with begin():` block, or a call of a
/// function ending in one. `transact_phase` strips a block where a binding or a statement holds
/// it; moved into its use, such as a feed's value, the block stands where it strips none
/// (`src/ccl/design/mutability.md`, "A block in value position").
fn runs_a_transaction(definiens: &Expr) -> bool {
    definiens
        .capabilities
        .set()
        .causes
        .iter()
        .any(|c| matches!(c, crate::ccl::capabilities::Effect::RunTransaction))
}

/// A read moved past a write reports the variable's value at the wrong position:
/// in `x := 1; a = x; x += 4; [a, 2]` the element is `1`, the value when `a` was
/// bound, not `5`. This asks [`is_mut_written`]'s question over every name the
/// moved expression reads, where the alias rewrite asks it about the one name it
/// renames. Conservative in the same way: a write anywhere in `body` blocks the
/// move, even where every element position precedes it.
fn reads_a_variable_written_in(definiens: &Expr, body: &Expr) -> bool {
    free_names_in_value(definiens)
        .iter()
        .any(|name| is_mut_written(name, body))
        || {
            use crate::ccl::capabilities::{Capability, Effect};
            let body = body.capabilities.set();
            definiens.capabilities.set().requires.iter().any(|r| {
                r.footprint().is_some_and(|region| {
                    region.binding().is_none()
                        && body.may_include(&Capability::Causes(Effect::WriteCell(region.clone())))
                })
            })
        }
}

/// Whether `definiens` writes a variable `body` reads or writes, by their capabilities: moved
/// to its use in `body`, the write would follow what `body` does first, as `t = take(1)`
/// followed by a read of what `take` writes would read the value from before the call. A top
/// or a clause variable of either's clauses may name any variable. Conservative as
/// [`reads_a_variable_written_in`] is: a read anywhere in `body` blocks the move.
fn writes_what_the_body_touches(definiens: &Expr, body: &Expr) -> bool {
    use crate::ccl::capabilities::{Capability, Effect, Family};
    let writes = definiens.capabilities.set();
    let written: Vec<&crate::ccl::place::Footprint> = writes
        .causes
        .iter()
        .filter_map(|e| match e {
            Effect::Write(x) | Effect::WriteCell(x) => Some(x),
            _ => None,
        })
        .collect();
    let writes_any = writes.params.iter().any(|p| p.of_causes)
        || writes.tops.iter().any(|t| {
            [Family::Write, Family::WriteCell]
                .into_iter()
                .any(|f| t.overlaps(&Capability::Every(f.top())))
        });
    if written.is_empty() && !writes_any {
        return false;
    }
    body.capabilities.set().items().any(|item| match &item {
        Capability::Every(_) | Capability::Param(_) => true,
        item => {
            item.footprint()
                .is_some_and(|p| writes_any || written.iter().any(|w| w.root_overlaps(p)))
                || item
                    .variable()
                    .is_some_and(|x| writes_any || written.iter().any(|w| w.binding() == Some(x)))
        }
    })
}

/// Whether `e` does something besides computing its value: it causes something, a commit, a
/// write, a feed or a raise, or it declares a channel, which is one channel wherever it is read
/// and no capability states. A copy of `e` does it once more, so `x = with begin(): …` read at
/// two elements of `[x, x]` would commit twice.
fn does_something(e: &Expr) -> bool {
    !e.capabilities.set().causes_nothing() || crate::ccl::channelize::holds_defer(e)
}

/// Move every `Let`-bound definiens read in a list element into that element,
/// everywhere in `expr` — its term tree and the refinement predicates riding its
/// type slots alike. Reports whether anything moved. A definiens that does
/// something besides computing its value stays ([`does_something`]): each copy
/// would do it again. Once a definiens moves, every type in its binder's scope
/// states the definiens in the binder's place ([`discharge_in_types`]), or, for a
/// definiens a type may not state, drops what it stated of the binder
/// ([`forget_in_types`]).
///
/// A list literal's elements are a value position. Op-conversion compiles the
/// whole literal to one table read at graph-build time, so an element is
/// sequenced against nothing and a binding read anywhere inside one can be moved
/// into it. The moved element need not be a constant: op-conversion accepts only
/// constant formers in the position, and a non-constant one reaches that rejection
/// spelled as the computation it is rather than as the binder that held it.
/// [`flatten_anf_bindings`] first substitutes away the bindings A-normalization
/// left inside what moves, so a nested constant arrives as the value former it
/// denotes rather than as a `Let` chain building one.
///
/// A predicate carries its own copy of the `Let` chain it describes, so the
/// rewrite reaches both copies or neither. A comprehension's source rides the
/// cast-target refinement as well as the term, and rewriting one alone leaves the
/// node's type describing a collection its value no longer is, which the
/// `post-inline` check reports as a domain mismatch. Descending into a predicate
/// with this same function is what keeps the two in step: the predicate's copy
/// binds the name rather than reading it, so [`is_free`] cannot see it and the
/// one-name mirror in [`inline_in_type_predicates`] skips it.
///
/// This runs as a second walk rather than an arm of [`inline_impl`] for that
/// reason — the predicate copy needs the whole rewrite, not a substitution of one
/// name.
fn inline_list_element_reads(mut expr: Expr, memo: &PredMemo) -> (Expr, bool) {
    let mut moved = false;

    expr.walk_type_slots_mut(|ty| {
        walk_held_terms_mut(ty, memo, &(), &mut |pred, memo| {
            let old = std::mem::replace(pred, Expr::lit(Lit::Unit));
            let (rewritten, pred_moved) = inline_list_element_reads(old, memo);
            *pred = rewritten;
            moved |= pred_moved;
            // An unchanged predicate is reported as such, so it keeps its origin
            // `Rc` and stays pointer-shared with its occurrences on other nodes
            // rather than being reallocated at each one this walk passes.
            pred_moved
        });
    });

    expr.map_children(|child| {
        let (child, child_moved) = inline_list_element_reads(child, memo);
        moved |= child_moved;
        child
    });

    let Expr {
        node,
        ty,
        user_annotation,
        capabilities,
        own_capabilities,
        node_id,
        site,
    } = expr;
    let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = node
    else {
        return (
            Expr {
                node,
                ty,
                user_annotation,
                capabilities,
                own_capabilities,
                node_id,
                site,
            }
            .absorbing_children_capabilities(),
            moved,
        );
    };

    // A binder some type spells is left alone, for [`inline_impl`]'s reason: a
    // type lifted past an opaque binder keeps the binder rather than its
    // definiens, so moving the definiens out would leave those types naming a
    // value no longer bound there.
    let spelled = binding.transparency == BindingTransparency::Opaque
        && (crate::ccl::subst::type_free_vars(&ty).contains(&binding.name)
            || spelled_in_a_type(&body, &binding.name));

    let (body, here) = if spelled
        || reads_a_variable_written_in(&bound_expr, &body)
        || does_something(&bound_expr)
    {
        (*body, false)
    } else {
        let _g = provenance::enter(
            node_id,
            "inline.list_element",
            provenance::Nature::Machinery,
        );
        // A memo of its own, scoped to this `[name ↦ definiens]` move rather
        // than to the pass: the walk above has already visited these predicates
        // under `memo` and recorded them unchanged, and a hit there is served
        // without running the rewrite at all.
        // A type's copy of a list follows a list that moves, and with none to move the types
        // stay as they are ([`move_into_list_elements`]).
        let types = a_list_element_reads(&binding.name, &body);
        let definiens = flatten_anf_bindings(bound_expr.as_ref().clone_preserving_ids());
        let mut body = *body;
        if types && !crate::ccl::infer::solver::smt::type_may_state(&definiens) {
            forget_in_types(&mut body, &binding.name);
        }
        let (mut body, here) =
            move_into_list_elements(body, &binding.name, &bound_expr, &PredMemo::new(), types);
        if here {
            discharge_in_types(&mut body, &binding.name, &definiens);
        }
        (body, here)
    };

    // Drop the `Let` only when this rewrite moved the definiens and left no reader
    // behind: it now stands at each element position, so the binding would compile
    // a copy nothing reads. `here` is what makes this a relocation rather than
    // dead-binding elimination — a binding no one reads and nothing moved still
    // holds the only copy of its definiens, and dropping it would discard that
    // expression along with whatever it does.
    if here && !is_free(&binding.name, &body) {
        return (body, true);
    }
    (
        Expr {
            node: TypedExprNode::Let {
                binding,
                bound_expr,
                body: Box::new(body),
            },
            ty,
            user_annotation,
            capabilities,
            own_capabilities,
            node_id,
            site,
        }
        .absorbing_children_capabilities(),
        moved || here,
    )
}

/// Discharge `name` by `definiens` in every type `expr` holds, its binders' types included.
///
/// [`inline_list_element_reads`] puts a binder's definiens at the list elements that read the
/// binder, so an element's type states the definiens where it stated the binder. The check after
/// inlining relates the definiens to the binder only where the refinement encoding reads the
/// definiens (`src/ccl/design/type-inference.md`, "The scope a query runs in"), and a `box` is
/// outside that fragment. Without the discharge, `[Option::some(box([1]))]` has an element
/// stating `box([1])` in a list whose element type states the binder. The binder is
/// transparent, and a type leaving its scope takes the same discharge. Of a definiens a type
/// may not state, the types state nothing by now ([`forget_in_types`]).
fn discharge_in_types(expr: &mut Expr, name: &Name, definiens: &Expr) {
    let env = HashMap::from([(name.clone(), definiens.clone_preserving_ids())]);
    fn go(expr: &mut Expr, env: &HashMap<Name, Expr>) {
        expr.walk_type_slots_mut(|ty| {
            *ty = crate::ccl::subst::Subst::discharge_env_in_type(&mut Closed::default(), ty, env);
        });
        expr.walk_binders_mut(|b| crate::ccl::subst::Subst::discharge_env_in_binder(b, env));
        expr.walk_children_mut(|child| go(child, env));
    }
    go(expr, &env);
}

/// Drop each refinement of a value that reads `name` outside a list literal from every type
/// `expr` holds, its binders' types and the terms its types hold included
/// ([`without_value_refinements_naming`]).
///
/// [`inline_list_element_reads`] runs this before it moves a definiens a type may not state
/// ([`type_may_state`]), such as the aggregate of `[Option::some(sum([1, 2]))]`, into the
/// elements that read its binder. The check after inlining derives each element's type again
/// from the definiens it finds there, and states nothing of a definiens a type may not state
/// ([`ctor_refinements`], [`arm_facts`]), so the types inference recorded must state nothing of
/// it either. A type's copy of the list is a term the type holds, and loses the same refinements.
/// A refinement that reads `name` only inside a list stays, such as a key's membership
/// `_ in [𝑡]`: [`move_into_list_elements`] moves the definiens into a type's copy of the list as
/// it moves it into the list, so the type and the term still agree.
///
/// [`type_may_state`]: crate::ccl::infer::solver::smt::type_may_state
/// [`ctor_refinements`]: crate::ccl::nominal::ctor_refinements
/// [`arm_facts`]: crate::ccl::nominal::arm_facts
fn forget_in_types(expr: &mut Expr, name: &Name) {
    let forget = |ty: &mut Type| {
        *ty = without_value_refinements_naming(ty, name);
        walk_held_terms_mut(ty, &PredMemo::new(), &(), &mut |held, _| {
            if !is_free(name, held) {
                return false;
            }
            forget_in_types(held, name);
            true
        });
    };
    expr.walk_type_slots_mut(forget);
    expr.walk_binders_mut(|b| {
        forget(&mut b.ty);
        if let Some(annotation) = &mut b.user_annotation {
            forget(&mut annotation.ty);
        }
    });
    expr.walk_children_mut(|child| forget_in_types(child, name));
}

/// `ty` without each refinement of a value that reads `name` outside a list literal
/// ([`read_outside_a_list`]): what `ty` states of every value `name` might take. A refinement of
/// a collection's domain is kept, for the discharge to state the definiens in, since a
/// collection with fewer keys is no supertype of one with more. A computation's parameter is a
/// value, and its refinements go.
fn without_value_refinements_naming(ty: &Type, name: &Name) -> Type {
    match ty {
        Type::Refinement(base, refinements) => {
            let kept: Vec<Refinement> = refinements
                .iter()
                .filter(|r| !read_outside_a_list(name, &r.predicate))
                .cloned()
                .collect();
            Type::refined(
                without_value_refinements_naming(base, name),
                kept.into_iter().collect(),
            )
        }
        Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            capabilities,
        } => Type::Fun {
            binder: binder.clone(),
            fun_kind: fun_kind.clone(),
            domain: if matches!(fun_kind, FunKind::Compute) {
                Box::new(without_value_refinements_naming(domain, name))
            } else {
                domain.clone()
            },
            codomain: Box::new(without_value_refinements_naming(codomain, name)),
            capabilities: capabilities.clone(),
        },
        _ => {
            let mut ty = ty.clone();
            ty.walk_children_mut(|child| *child = without_value_refinements_naming(child, name));
            ty
        }
    }
}

/// Whether `e` reads `name` at a position other than inside a list literal's elements. A read
/// inside the types `e`'s nodes carry does not count: [`forget_in_types`] reaches those types
/// through the terms a type holds.
fn read_outside_a_list(name: &Name, e: &Expr) -> bool {
    match &e.node {
        TypedExprNode::List(_) => false,
        TypedExprNode::Var(read) if read == name => true,
        _ => {
            let mut found = false;
            e.walk_children(|c| found = found || read_outside_a_list(name, c));
            found
        }
    }
}

/// Replace every read of `name` inside a list element of `body` with `definiens`,
/// reporting whether any did.
///
/// A read anywhere inside the element moves, not only an element that is the read:
/// A-normalization names a former's components on the statement spine, so
/// `[(a: 1 + 2)]` arrives as `let __anf = 1 + 2 in [(a: __anf)]`.
///
/// An occurrence in any other position is left alone, so a binding read both in a
/// list and elsewhere keeps its `Let` and gains a copy at the element. A binding
/// read at several element positions is copied to each, duplicating the definiens
/// — the trade [`inline_and_beta_reduce`] makes for a UDF body.
///
/// Each replacement takes the occurrence's own `NodeId` and freshens its interior
/// ([`Expr::copied_at`]), the move the substitution engine's compound arm makes for
/// the same reason: the copy denotes what the occurrence denoted, so N reads give
/// N distinct roots rather than N aliases of one (`src/ccl/design/provenance.md`,
/// "Duplication"). Each copy is flattened where it lands
/// ([`flatten_anf_bindings`]).
///
/// With `types`, a predicate's copy of the list is rewritten too, by recursing into it with
/// this same function. Where the `Let` sits inside the comprehension the copy
/// carries its own `Let` and [`inline_list_element_reads`]'s recursion reaches
/// it; where the `Let` sits outside, the copy holds a free read of `name` and
/// only this walk reaches that. Rewriting one side alone leaves the node's type
/// describing a collection its value no longer is, which op-conversion rejects
/// at whichever side still names the binder.
///
/// The caller passes `types` only where a value list moves ([`a_list_element_reads`]). A type
/// can read `name` in a list no value spells that way: a dependent application's codomain
/// reads its argument at the parameter, `[{ 𝑦 > 1 → … }]` in the function read
/// `[{ __anf > 1 → … }]` in the application's type. That copy follows no list that moves, and
/// rewriting it alone leaves the type disagreeing with the one the application's parts derive.
///
/// Shadowing needs no tracking: uniquify gives every binder its own identity, so
/// `name` is not re-bound under the `Let` that binds it. [`inline_and_beta_reduce`]
/// rests on the same property.
fn move_into_list_elements(
    mut body: Expr,
    name: &Name,
    definiens: &Expr,
    memo: &PredMemo,
    types: bool,
) -> (Expr, bool) {
    let mut moved = false;
    if let TypedExprNode::List(elts) = &mut body.node {
        for elt in elts.iter_mut() {
            if matches!(&elt.node, TypedExprNode::Var(read) if read == name) {
                *elt = flatten_anf_bindings(
                    definiens.copied_at(elt.node_id(), crate::ccl::Ids::Fresh),
                );
                moved = true;
            } else if is_free(name, elt) {
                let read = std::mem::replace(elt, Expr::lit(Lit::Unit));
                *elt = flatten_anf_bindings(substitute(read, name, definiens));
                moved = true;
            }
        }
    }
    if types {
        body.walk_type_slots_mut(|ty| {
            walk_held_terms_mut(ty, memo, &(), &mut |pred, memo| {
                // A predicate the binder does not occur in is reported unchanged, so
                // it keeps its origin `Rc` and stays pointer-shared with its
                // occurrences on other nodes rather than being reallocated at each.
                if !is_free(name, pred) {
                    return false;
                }
                let old = std::mem::replace(pred, Expr::lit(Lit::Unit));
                let (rewritten, pred_moved) =
                    move_into_list_elements(old, name, definiens, memo, true);
                *pred = rewritten;
                moved |= pred_moved;
                pred_moved
            });
        });
    }
    body.map_children(|child| {
        let (child, child_moved) = move_into_list_elements(child, name, definiens, memo, types);
        moved |= child_moved;
        child
    });
    // An element now holds the definiens, and does what it does.
    (body.absorbing_children_capabilities(), moved)
}

/// Whether a list literal in `e`'s value, outside its types, has an element reading `name`: one
/// [`move_into_list_elements`] moves `name`'s definiens into.
fn a_list_element_reads(name: &Name, e: &Expr) -> bool {
    if let TypedExprNode::List(elts) = &e.node
        && elts.iter().any(|elt| is_free(name, elt))
    {
        return true;
    }
    let mut found = false;
    e.walk_children(|c| found = found || a_list_element_reads(name, c));
    found
}

/// Substitute an A-normalization temp into its one use, so an element holds the
/// value former it denotes rather than a `Let` chain building one. Bottom-up, so a
/// chain collapses from the inside out.
///
/// A-normalization names every compound sub-value, a variant payload included, so
/// ``[`a(`b(4))]`` reaches this pass as ``let __anf = `b(4) in `a(__anf)`` once
/// [`move_into_list_elements`] has placed the binding at the element.
/// Op-conversion evaluates an element at graph-build time and reads only the
/// constant formers (`operator_conversion`'s `expr_to_value`), which a binding
/// between the element and its constructor is not.
///
/// The position is one bound on the rewrite — the caller applies it to what it
/// moves, so a binding anywhere else keeps its `Let` — and four conditions are
/// the rest:
///
/// - **An A-normalization temp binder** ([`Name::is_anf_temp`]). A binding a
///   consumer recognizes — a source, a recurrence carrier — is recognized by its
///   binding, and substituting one away strands that consumer.
/// - **One occurrence**, counting a refinement predicate's as well
///   ([`count_free`]), which makes the rewrite a move rather than a copy.
/// - **No read of a variable the body writes** ([`reads_a_variable_written_in`]),
///   for its reason: the definiens moves past whatever the body writes.
/// - **No write of a variable the definiens does not declare**
///   ([`writes_a_variable_bound_outside`]): moved into the element, the write is off the
///   statement spine.
///
/// An element that is a computation rather than a constant is left standing as
/// the computation it is, which is what op-conversion reports.
fn flatten_anf_bindings(mut elt: Expr) -> Expr {
    elt.map_children(flatten_anf_bindings);
    let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &elt.node
    else {
        return elt;
    };
    if !binding.name.is_anf_temp()
        || count_free(&binding.name, body) != 1
        || reads_a_variable_written_in(bound_expr, body)
        || writes_a_variable_bound_outside(bound_expr)
    {
        return elt;
    }
    let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = elt.node
    else {
        unreachable!("matched above");
    };
    substitute(*body, &binding.name, &bound_expr)
}

// ---------------------------------------------------------------------------
// Tree walk
// ---------------------------------------------------------------------------

/// Replace the single `Var(name)` occurrence in `body`'s **term** with
/// `definiens`, verbatim — ids and all.
///
/// The caller has established that `name` occurs exactly once. The second
/// result is the definiens, handed back when that occurrence is not in the
/// term — which leaves it inside a refinement predicate, an `Rc` this walk does
/// not rebuild.
fn move_single_occurrence(mut body: Expr, name: &Name, definiens: Expr) -> (Expr, Option<Expr>) {
    if matches!(&body.node, TypedExprNode::Var(n) if n == name) {
        return (definiens, None);
    }
    let mut carried = Some(definiens);
    body.map_children(|child| match carried.take() {
        Some(d) => {
            let (child, unplaced) = move_single_occurrence(child, name, d);
            carried = unplaced;
            child
        }
        None => child,
    });
    (body, carried)
}

/// Does `name`'s occurrence sit directly as an element of a value former — a
/// `Tuple`, `Record` or `List`?
///
/// The one position the rewrite above leaves alone. A former's elements are
/// read by position downstream: the diff pairs a tuple's elements against the
/// other version's to localize an edit to the elements that moved
/// (`crate::ccl::diff`), and a named element is what makes that pairing a
/// `Var`-to-`Var` correspondence rather than a whole-recurrence rewrite.
///
/// The one consumer this exception serves is that pairing, which couples this
/// pass to `diff`'s notion of a site. `diff`'s
/// `a_swapped_pair_of_registers_is_not_a_shared_root` pins the shape from the
/// other side; a change to either belongs with a change to the other.
fn stands_in_a_value_former(name: &Name, body: &Expr) -> bool {
    let holds = |elts: &[Expr]| {
        elts.iter()
            .any(|e| matches!(&e.node, TypedExprNode::Var(n) if n == name))
    };
    let here = match &body.node {
        TypedExprNode::Tuple(elts) | TypedExprNode::List(elts) => holds(elts),
        TypedExprNode::Record(fields) => fields
            .iter()
            .any(|entry| matches!(&entry.value.node, TypedExprNode::Var(n) if n == name)),
        _ => false,
    };
    here || body.any_child(|c| stands_in_a_value_former(name, c))
}

/// Does `e` build a product — a tuple or a record — once its own
/// A-normalization bindings are flattened away?
///
/// ANF names each element as well as the former, so a call's tupled argument
/// list arrives as a chain: `let __anf = ["p", "q"] in (__anf, "x")`. The
/// chain is what [`flatten_anf_bindings`] collapses; this is the test for
/// whether collapsing it yields a former worth substituting.
fn anf_chain_builds_a_product(e: &Expr) -> bool {
    match &e.node {
        TypedExprNode::Tuple(_) | TypedExprNode::Record(_) | TypedExprNode::List(_) => true,
        TypedExprNode::Let { binding, body, .. } => {
            binding.name.is_anf_temp() && anf_chain_builds_a_product(body)
        }
        _ => false,
    }
}

/// Recursively inline `Let` bindings that pass [`should_inline`], beta-reducing
/// each call site as the substitution produces it.
///
/// Also applies alias inlining (eliminates `let y = x` via α-renaming)
/// before the UDF-inlining check.  Running it before
/// [`crate::ccl::lambda_elim`] prevents the let-in-lambda rewrite from
/// wrapping aliases in `const(…)`.
///
/// This pass runs **before** [`crate::ccl::channelize`] (see the module
/// docs), so it *does* encounter `Defer`/`Feed`/`Define` nodes; beta-reduction
/// routes them through the defer-aware [`crate::ccl::subst::Subst`] engine,
/// which renames a fed-to place when a defer-mediating UDF is inlined. The
/// defer-returning lift itself lives in `channelize::lift_defer`.
fn inline_impl(expr: Expr, scope: &mut BinderScope) -> Expr {
    crate::util::ensure_sufficient_stack(|| inline_node(expr, scope))
}

fn inline_children(
    expr: &mut Expr,
    scope: &mut BinderScope,
    mut visit: impl FnMut(Expr, &mut BinderScope) -> Expr,
) {
    if let TypedExprNode::Apply { function, argument } = &mut expr.node
        && let Some(fact) =
            crate::ccl::infer::solver::smt::application_argument_fact(function, argument)
    {
        **function = scope.assuming(vec![fact], |scope| {
            visit(std::mem::take(function.as_mut()), scope)
        });
        **argument = visit(std::mem::take(argument.as_mut()), scope);
    } else {
        expr.map_children(|child| visit(child, scope));
    }
}

fn inline_node(expr: Expr, scope: &mut BinderScope) -> Expr {
    // Carry `node_id` through every rebuild: reconstructing a node with
    // inlined children is a Preserve (the same node, same identity), so the
    // input id must flow onto the rebuilt `Expr` rather than being re-minted.
    let Expr {
        node,
        mut ty,
        user_annotation,
        capabilities,
        own_capabilities,
        node_id,
        site,
    } = expr;

    let new_node = match node {
        // Each arm is walked under its facts about the value it matched, which a call's
        // discharge inside the arm reads (`src/ccl/design/type-inference.md`, "Arm facts").
        TypedExprNode::Case {
            scrutinee,
            branches,
            refuted,
        } => {
            let scrutinee = scrutinee.map(|s| Box::new(inline_impl(*s, scope)));
            let facts = match scrutinee.as_deref() {
                Some(s) => {
                    crate::ccl::nominal::typed_case_facts(&mut Closed::default(), s, &branches)
                }
                None => std::iter::repeat_with(Vec::new)
                    .take(branches.len())
                    .collect(),
            };
            let branches = branches
                .into_iter()
                .zip(facts)
                .map(|(b, facts)| {
                    scope.assuming(facts, |scope| {
                        under_pattern(scope, b.pattern, |pattern, scope| {
                            let guard = inline_impl(b.guard, scope);
                            let body = scope
                                .assuming(guard_facts(&mut Closed::default(), &guard), |scope| {
                                    inline_impl(b.body, scope)
                                });
                            crate::ccl::Branch {
                                pattern,
                                guard,
                                body,
                            }
                        })
                    })
                })
                .collect();
            TypedExprNode::Case {
                scrutinee,
                branches,
                refuted,
            }
        }
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            if binding.parameter_mode == crate::ccl::place::ParameterMode::Borrow
                && binding.ty.is_place()
            {
                let body = substitute_one(*body, binding, *bound_expr, scope);
                return inline_impl(body, scope);
            }
            let mut bound_expr = inline_impl(*bound_expr, scope);
            let body = scope.under_let(&binding, &bound_expr, |scope| inline_impl(*body, scope));

            // Alias: `let y = x` is pure α-renaming — substitute y → x in body
            // and drop the Let.  This must run before lambda_elim so that the
            // let-in-lambda rule never wraps such aliases in `const(x)`.
            //
            // Guard: only safe when `x` is not *re-defined* inside body. Two
            // ways it can be: a lexical rebind (`let x = …` / `λ x → …`), which
            // would capture the substituted references under the shadow; or a
            // mutable write (`x += …`, a `MutWrite`), which advances `x`'s history
            // so a read at the binding site and a read after the write are
            // different values. Substituting past a write moves the read to the
            // wrong position — e.g. `x := 1; y: int = x; x += 4; y` must be `1`
            // (the value when `y` is bound), not `5` (the post-write value). A
            // mutable write is a `MutWrite`, not a `let`, so `is_let_bound` alone
            // misses it (writes stopped being `let` shadows in mutability v2).
            //
            // A binder some type spells is never dropped, by either rewrite
            // below, in two cases. A type lifted past an opaque binder keeps the
            // binder rather than its definiens (`crate::ccl::BindingTransparency`),
            // so collapsing the binding would leave those types naming a binder
            // the tree no longer holds. And a binder bound to a mutable variable's
            // read — `k = acc`, whose definiens carries the `Mut` place type — would put
            // the variable into the types inside its scope, which no type may name
            // (`src/ccl/design/mutability.md`, "A read is named while inference
            // runs"). Any other transparent binder's definiens is what inference
            // discharged into every type lifted out of its scope, so substituting
            // it into the types inside is the same discharge.
            let binder_spelled_in_a_type = (binding.transparency == BindingTransparency::Opaque
                || bound_expr.ty.mut_value_type().is_some())
                && (crate::ccl::subst::type_free_vars(&ty).contains(&binding.name)
                    || spelled_in_a_type(&body, &binding.name));

            // A product holding a function or a feed's read is bound one component at a time,
            // so each component inlines, aliases its channel, or stays shared on its own type.
            //
            // `inline.anf_product` below rewrites the same `let 𝑝 = (…) in … 𝑝.𝑘 …`
            // shape by copying the former into each use instead. The two differ in
            // whose binding it is. An A-normalization temp names a former only so
            // inference meets atomic operands, so substituting the former back undoes
            // exactly that, and it serves a use of the whole product too. A binding
            // the program wrote, `r = (f=inc, k=10)`, states sharing: copying its
            // former would recompute every component at every use, so it is split
            // into one binding per component instead, which needs every use to be a
            // projection. Asked first, so a temp holding a function is split as well
            // when every use projects it.
            // A previous split can leave a discarded sibling's binding around
            // the literal. Keep it outside the split, still evaluated once.
            if !binder_spelled_in_a_type
                && product_holds_function_or_feed(under_lets(&bound_expr))
                && only_projected(&binding.name, &body)
            {
                let split = {
                    let _g =
                        provenance::enter(node_id, "inline.split", provenance::Nature::Machinery);
                    with_floating_lets(bound_expr, |product| {
                        split_product_let(&binding, product, body)
                    })
                };
                return inline_impl(split, scope);
            }

            // Split literal products before a view can hide their functions or feeds.
            let projected = record_view::project(&mut bound_expr, &binding.ty);
            // A returned product is used whole here, but its caller may project
            // it. Expose the initializer after narrowing, including any lets
            // that evaluate discarded fields, so the caller can split it.
            if !binder_spelled_in_a_type
                && matches!(&body.node, TypedExprNode::Var(name) if name == &binding.name)
                && matches!(
                    binding.ty.peel_refinements(),
                    Type::Record(_) | Type::Tuple(_)
                )
                && holds_function_or_feed(&binding.ty)
            {
                return if projected {
                    inline_impl(bound_expr, scope)
                } else {
                    bound_expr
                };
            }
            if projected {
                // A result refinement may quote this binding's definition.
                // Close it over the projected term just as a new let would.
                ty = crate::ccl::ccl_utils::closed_let_type(
                    &mut Closed::default(),
                    &binding,
                    &bound_expr,
                    body.ty.clone(),
                );
            }
            if !binder_spelled_in_a_type
                && let TypedExprNode::Var(repl_name) = &bound_expr.node
                && !is_let_bound(repl_name, &body)
                && !is_mut_written(repl_name, &body)
            {
                // Alias collapse: the `Let` and its `Var` bound-expr die, the
                // body is promoted. Nothing is minted, so the recording exists
                // only to own the substitution's copies.
                // Substitution can expose a literal product behind an alias; normalize
                // the resulting body so its projections receive the same rewrites.
                let _g = provenance::enter(node_id, "inline.alias", provenance::Nature::Machinery);
                if binding.ty.fun_kind() == Some(&FunKind::Compute) {
                    return inline_impl(
                        substitute_function(body, &binding.name, &bound_expr),
                        scope,
                    );
                }
                if binding.ty == bound_expr.ty {
                    // A place's row type can mention a binder inside the continuation.
                    // Renaming keeps each use's type instead of copying that type under
                    // the binder it describes.
                    let mut body = body;
                    crate::ccl::subst::Subst::rename(binding.name, repl_name.clone())
                        .rewrite_expr(&mut body);
                    return inline_impl(body, scope);
                }
                return inline_impl(substitute(body, &binding.name, &bound_expr), scope);
            }

            // **An A-normalization temp naming a closed atom** is an alias as well. The pass
            // never names an atom, so one standing here was a call inference reduced to its
            // argument: a loop source's `elements` over a structural collection, which
            // coalescing removes, or an `unbox` of a plain collection.
            if !binder_spelled_in_a_type
                && binding.name.is_anf_temp()
                && matches!(
                    bound_expr.node,
                    TypedExprNode::Source(..) | TypedExprNode::Lit(_) | TypedExprNode::LoadFrom(_)
                )
            {
                let _g = provenance::enter(node_id, "inline.alias", provenance::Nature::Machinery);
                return inline_impl(substitute(body, &binding.name, &bound_expr), scope);
            }

            // **An A-normalization temp read once.** The temp exists to give
            // inference an atomic operand, and a binding read once is no
            // sharing. Two later passes read the binding as one:
            // op-conversion compiles every binding as a memo its readers fan
            // out of, so `1 + 2 + 3` keeps a `FanOut` for a value nothing
            // shares; and `lambda_elim`'s let-in-lambda rule lifts the definiens
            // as a `const` at the *name*, turning `box(𝑐) ▷ const` into
            // `𝑐 ▷ const ≫ box` — a `box` composed as a morphism, which
            // op-conversion has no arm for.
            //
            // The conditions are [`flatten_anf_bindings`]': an `AnfTemp`
            // binder, one occurrence (a refinement predicate's counted), and no
            // read of a variable the body writes; no write of a variable the body
            // reads or writes ([`writes_what_the_body_touches`]); no write of a
            // variable the definiens does not declare ([`writes_a_variable_bound_outside`]);
            // and no transaction ([`runs_a_transaction`]).
            if !binder_spelled_in_a_type
                && binding.name.is_anf_temp()
                && count_free(&binding.name, &body) == 1
                && !reads_a_variable_written_in(&bound_expr, &body)
                && !writes_what_the_body_touches(&bound_expr, &body)
                && !writes_a_variable_bound_outside(&bound_expr)
                && !runs_a_transaction(&bound_expr)
                && !stands_in_a_value_former(&binding.name, &body)
                && !may_raise(&bound_expr)
                && !effect_past_a_raise(&bound_expr, &body)
            {
                let _g =
                    provenance::enter(node_id, "inline.anf_temp", provenance::Nature::Machinery);
                // Moved, not substituted: the definiens keeps its own ids, so
                // the node a source span indexes is still there afterwards.
                // `Subst`'s discharge re-roots the replacement at the
                // occurrence and freshens its interior, which is right for a
                // *copy* (one template, several use sites) and wrong for the
                // single occurrence this rewrite is guarded on.
                let (body, unplaced) = move_single_occurrence(body, &binding.name, bound_expr);
                // A definiens handed back is one whose only occurrence sits
                // inside a refinement predicate, an `Rc` no term walk rebuilds.
                // Leave the binding standing.
                return match unplaced {
                    None => inline_impl(body, scope),
                    Some(bound_expr) => Expr {
                        node_id,
                        site,
                        node: TypedExprNode::Let {
                            binding,
                            bound_expr: Box::new(bound_expr),
                            body: Box::new(body),
                        },
                        ty,
                        user_annotation,
                        capabilities,
                        own_capabilities,
                    },
                };
            }

            // **An A-normalization temp naming a product former.** ANF names
            // every compound sub-expression so inference meets only atomic
            // operands, and a call's tupled argument list is one of them:
            // `f(xs, 10)` reaches this pass as `let __anf = (xs, 10) in …
            // __anf.0 … __anf.1 …`. Op-conversion reads a projection's operand
            // structurally — it compiles `(xs, 10) ▷ .0` to `xs` and has no arm
            // for a `Var` standing where the tuple does — so the binding has to
            // go before it gets there. Substituting restores exactly the shape
            // beta-reduction produced before the temp stood between the
            // projection and the former it projects.
            //
            // Bounded to an A-normalization temp binder and a product
            // former: a binding a consumer recognizes is recognized *by* its
            // binding, and a collection former's binding is what planning hangs
            // an iteration marker on.
            //
            // The read-once rule above moves its definiens; this one copies,
            // because each projection needs the former standing under it, so a
            // temp several projections read is substituted at every one. A
            // copy duplicates whatever its definiens does, and
            // `anf_chain_builds_a_product` admits a chain whose definientia are
            // not pure, so the same guards the read-once rule carries apply
            // here.
            if !binder_spelled_in_a_type
                && binding.name.is_anf_temp()
                && anf_chain_builds_a_product(&bound_expr)
                && !reads_a_variable_written_in(&bound_expr, &body)
                && !writes_what_the_body_touches(&bound_expr, &body)
                && !writes_a_variable_bound_outside(&bound_expr)
                && !may_raise(&bound_expr)
                && !effect_past_a_raise(&bound_expr, &body)
            {
                let _g =
                    provenance::enter(node_id, "inline.anf_product", provenance::Nature::Machinery);
                // Flattened first: the chain's own bindings would otherwise ride
                // the substitution and land between the projection and the
                // former again, one level in.
                let former = flatten_anf_bindings(bound_expr);
                return inline_impl(substitute(body, &binding.name, &former), scope);
            }

            if !binder_spelled_in_a_type && should_inline(&bound_expr.ty) {
                // Substitute the bound Lambda at every free occurrence of the
                // binding name in the body, beta-reducing at each call site.
                //
                // Safety: substitution is not capture-avoiding, but this is
                // safe here because lowering assigns unique binding names per
                // scope — no free variable in `bound_expr` can shadow a binder
                // introduced in `body`.
                //
                // Re-run inline_impl after beta-reduction so that newly created
                // Let bindings (e.g. `let y = (let x = Defer in …) in …` after
                // expanding a defer-returning UDF) are eligible for the alias
                // and lift rewrites on the second pass.
                let _g = provenance::enter(node_id, "inline.udf", provenance::Nature::Expansion);
                let reduced = inline_and_beta_reduce(
                    body,
                    &binding.name,
                    &bound_expr,
                    scope,
                    // One memo for the whole `[name ↦ lambda]` rewrite, so a
                    // predicate rebuilt at one node is re-pointed at (not
                    // re-derived for) its occurrences on every other node this
                    // sweep touches. Scoped to *this* rewrite, not the `inline`
                    // pass: a different binder's rewrite maps the same origin
                    // `Rc` to a different result.
                    &PredMemo::new(),
                );
                return inline_impl(reduced, scope);
            }

            TypedExprNode::Let {
                binding,
                bound_expr: Box::new(bound_expr),
                body: Box::new(body),
            }
        }

        // ANF defer-returning Compose source: when the first element of a Compose
        // (i.e. the for-loop iteration source) is itself a defer-returning
        // expression, wrap it in a fresh `let __for_src_N = source` binding so
        // that `lift_defer` can physically rename the feed place its inner `Defer` declares,
        // preventing two same-named `__result` defers from coexisting in
        // `channelize`. Re-running `inline_impl` on the wrapping `Let`
        // triggers the defer lift on the new binding.
        TypedExprNode::Compose(terms) => TypedExprNode::Compose(
            terms
                .into_iter()
                .map(|term| inline_impl(term, scope))
                .collect(),
        ),

        TypedExprNode::For {
            position,
            target,
            iter,
            body,
        } => {
            let iter = Box::new(inline_impl(*iter, scope));
            let body = Box::new(scope.under(&target.name, target.ty.clone(), |scope| {
                inline_impl(*body, scope)
            }));
            TypedExprNode::For {
                position,
                target,
                iter,
                body,
            }
        }
        TypedExprNode::Lambda { params, body } => {
            let body = scope.under_params(&params, |scope| inline_impl(*body, scope));
            TypedExprNode::Lambda {
                params,
                body: Box::new(body),
            }
        }
        TypedExprNode::Try { body, handlers } => TypedExprNode::Try {
            body: Box::new(inline_impl(*body, scope)),
            handlers: handlers
                .into_iter()
                .map(|h| under_handler(scope, h, inline_impl))
                .collect(),
        },

        TypedExprNode::Error => crate::unexpected_error_node!(),

        // All remaining variants: pure structural recursion, carrying the input
        // id (a Preserve).  Atoms have no children, so this is a no-op for them.
        node => {
            // A field may still name a function when its projection folds.
            // Substitution on a later pass then exposes the lambda under the
            // bindings that came with that field. Leave bare unary lambdas
            // and collection applications for lambda elimination.
            let indirect_call = matches!(
                &node,
                TypedExprNode::Apply { function, .. } if is_projection(function)
                    || (matches!(function.node, TypedExprNode::Let { .. }) && should_inline(&function.ty))
            );
            let mut expr = Expr {
                node_id,
                site,
                node,
                ty,
                user_annotation,
                capabilities,
                own_capabilities,
            };
            inline_children(&mut expr, scope, inline_impl);
            record_view::project_components(&mut expr);
            let expr = expr.absorbing_children_capabilities();
            // A lambda of a parameter list called where it stands is a compiler instance's
            // function (`InstanceBody::build`); it is reduced at its call as a `def` is, since
            // past inlining a lambda binds one parameter.
            if (indirect_call && calls_a_lambda(&expr)) || calls_a_parameter_list(&expr) {
                return inline_impl(beta_reduce_folded_call(expr, scope), scope);
            }
            return fold_product_projection(expr);
        }
    };

    Expr {
        node_id,
        site,
        node: new_node,
        ty,
        user_annotation,
        capabilities,
        own_capabilities,
    }
    .absorbing_children_capabilities()
}

/// Whether evaluating `e` may raise an exception, so that a rewrite must neither drop it, copy
/// it, nor move it to where it would be evaluated under a condition or in another order
/// (`docs/chl-spec.md`, "Exceptions": an exception is raised whether its value is used or
/// not, and the first in written order escapes).
///
/// `e`'s capabilities answer: a lambda raises where it is applied, so its body's `Raise` is not
/// the lambda's, and a call holds what its function causes.
fn may_raise(e: &Expr) -> bool {
    e.capabilities.set().may_raise(&mut Closed::default())
}

/// Whether moving `definiens`, which causes something, to its use in `body` could carry its
/// effect past an exception `body` raises first: in `a = g(5, o); b = f(1); a + b`, `g`'s feed
/// stands where `f` raises, and moved to `a + b` it would not (`docs/chl-spec.md`,
/// "Exceptions": what runs before a raise takes effect). Conservative as
/// [`writes_what_the_body_touches`] is: a raise anywhere in `body` blocks the move.
fn effect_past_a_raise(definiens: &Expr, body: &Expr) -> bool {
    !definiens.capabilities.set().causes_nothing() && may_raise(body)
}

/// Whether beta reduction should bind `argument` rather than substitute it for `param` in
/// `body`: it is a computation, not a variable or a literal, and `body` reads `param` more
/// than once. A copy at each read computes it at each read, and copies compound across
/// nested inlined calls: a function reading its parameter twice, inlined `𝑛` deep on a
/// projection of its caller's parameter, computes `2ⁿ` paths from the outermost argument.
///
/// Two computations are still substituted. A product former's projections fold only when
/// the projection meets the former (`simplify::try_literal_tuple_projection`), and a
/// compute function is inlined at its uses ([`should_inline`]) rather than bound.
fn is_shared_computation(argument: &Expr, param: &Name, body: &Expr) -> bool {
    !matches!(argument.node, TypedExprNode::Var(_) | TypedExprNode::Lit(_))
        && !anf_chain_builds_a_product(argument)
        && !should_inline(&argument.ty)
        && count_free(param, body) > 1
}

/// `let 𝑥′ = argument in body[param := 𝑥′]`, for a fresh `𝑥′`: the parameter's binder is
/// copied with the lambda to every call site, so it cannot name a `let` at each.
fn bind_argument(mut param: TypedBinding, argument: Expr, body: Expr) -> Expr {
    let body = refresh_let_binder(&mut param, body);
    Expr::let_in(param, argument, body)
}

/// Extend every site in `e`, a copy of a function's body made for a call, with that call's
/// site ([`Site::through`]): a feed's, a call's, a reading's, and a loop's or a mutable
/// variable's binding's.
fn reached_through(e: &mut Expr, call: &Site) {
    if let Some(site) = &e.site {
        e.site = Some(site.through(call));
    }
    match &mut e.node {
        TypedExprNode::Feed {
            site: Some(site), ..
        } => *site = site.through(call),
        TypedExprNode::Reading(reading) => reading.through(call),
        TypedExprNode::For {
            target: binding, ..
        }
        | TypedExprNode::MutDecl { binding, .. } => {
            if let Some(site) = &binding.site {
                binding.site = Some(site.through(call));
            }
        }
        _ => {}
    }
    e.walk_children_mut(|child| reached_through(child, call));
}

/// `f` under the payload binder of a `match` arm's `pattern`, bound at its type.
fn under_pattern<R>(
    scope: &mut BinderScope,
    pattern: Option<crate::ccl::Pattern>,
    f: impl FnOnce(Option<crate::ccl::Pattern>, &mut BinderScope) -> R,
) -> R {
    match pattern {
        Some(pattern) => {
            let (name, ty) = (pattern.binding.name.clone(), pattern.binding.ty.clone());
            scope.under(&name, ty, |scope| f(Some(pattern), scope))
        }
        None => f(None, scope),
    }
}

/// `handler` with its body rewritten by `f` under the caught value's binder, bound at the type
/// the clause catches.
fn under_handler(
    scope: &mut BinderScope,
    handler: crate::ccl::Handler,
    f: impl FnOnce(Expr, &mut BinderScope) -> Expr,
) -> crate::ccl::Handler {
    let crate::ccl::Handler {
        catches,
        binding,
        body,
    } = handler;
    let body = scope.under(&binding.name, binding.ty.clone(), |scope| f(body, scope));
    crate::ccl::Handler {
        catches,
        binding,
        body,
    }
}

/// Substitute `lambda` at every free occurrence of `name` in `expr`, and
/// beta-reduce at each call-site Apply chain — i.e. where `Var(name)` sits in
/// the function position of an `Apply(arg, …)` (optionally nested for curried
/// calls).
///
/// Only Apply chains that actually terminate in `Var(name)` participate in
/// beta-reduction. Unrelated `Apply(arg, Lambda)` patterns elsewhere in the
/// tree are left intact so lambda-elim + simplify still produce the structure
/// they expect for list comprehensions, scalar BinOps, etc.
///
/// An immediately-applied anonymous lambda (`Apply(arg, Lambda(x, body))` not
/// gated on a `Var(name)`) falls outside this scope and survives into
/// `lambda_elim`, whose rules read its shape — a group-by's partition is
/// recognized as a lambda of its own.
///
/// TODO: reducing the rest is equationally sound, but it perturbs CCC simplify's
/// input shape for list comprehensions, scalar UDFs, and BinOp paths in ways that
/// need test-suite triage first.
fn inline_and_beta_reduce(
    expr: Expr,
    name: &Name,
    lambda: &Expr,
    scope: &mut BinderScope,
    memo: &PredMemo,
) -> Expr {
    // Direct occurrence: replace the variable with the Lambda value — a UDF used
    // as an unapplied value, or the function side of a call about to
    // beta-reduce.
    if let TypedExprNode::Var(ref n) = expr.node
        && n == name
    {
        // A call copies the body: the readings and sites in the copy are reached through it
        // (`docs/chl-spec.md`, "Inputs from outside the program"; `crate::ccl::site`). A use
        // that is not a call, such as a function passed as an argument, names no call site,
        // and the sites in its copy are reached where it is called.
        let mut copy = lambda.duplicate();
        crate::ccl::scope::freshen_bound_names(&mut copy, crate::ccl::Ids::Fresh);
        if let Some(call) = &expr.site {
            reached_through(&mut copy, call);
        }
        return copy;
    }

    // Substitute inside refinement predicates riding **every** type slot this
    // node carries — its `ty`, its annotation, a `Cast`'s `target`, and each
    // binder's declared type. A predicate is an expression tree the
    // children-walk below never reaches (e.g. a list-comprehension filter
    // `f(x)` lives only in the cast-target refinement, which is also where
    // `lambda_elim` and operator conversion read it from), so a UDF use inside
    // one would survive as a dangling `Var` once the enclosing `Let` is
    // dropped — and enumerating the slots by hand here is how one gets missed.
    // A binder's own type is in the enclosing scope (a binder does not bind in
    // its own type), so the shadowing checks further down do not apply to it.
    let mut expr = expr;
    expr.walk_type_slots_mut(|ty| inline_in_type_predicates(ty, name, lambda, scope, memo));

    // Apply chain ending in `Var(name)` — beta-reduce after recursively
    // substituting the argument and collapsing the function side.
    if let TypedExprNode::Apply { function, .. } = &expr.node
        && is_name_in_function_position(function, name)
    {
        let Expr {
            node,
            ty,
            user_annotation,
            capabilities,
            own_capabilities,
            node_id,
            site,
        } = expr;
        let (function, argument) = match node {
            TypedExprNode::Apply { function, argument } => (function, argument),
            _ => unreachable!(),
        };
        let argument = inline_and_beta_reduce(*argument, name, lambda, scope, memo);
        let function = inline_and_beta_reduce(*function, name, lambda, scope, memo);
        match function.node {
            TypedExprNode::Lambda { params, body } => {
                let reduced = beta_reduce(node_id, params, *body, argument, name, scope);
                return record_view::at_type(reduced, &ty).doing_of_its_own(&own_capabilities);
            }
            // Not a Lambda (e.g. the bound expression is Var("id") rather
            // than a literal lambda) — skip beta-reduction and reconstruct
            // the Apply (a Preserve: same node, substituted children) with its
            // input id carried through.
            _ => {
                return Expr {
                    node_id,
                    site,
                    node: TypedExprNode::Apply {
                        function: Box::new(function),
                        argument: Box::new(argument),
                    },
                    ty,
                    user_annotation,
                    capabilities,
                    own_capabilities,
                };
            }
        }
    }

    // Not a call site of `name`: recurse into sub-expressions. Each recursion
    // carries the same (name, lambda) so that deeper call sites still
    // beta-reduce. This mirrors [`crate::ccl::lambda_elim::substitute`] but
    // preserves the specialised Apply-chain detection above. Rebuilding a node
    // with substituted children is a Preserve, so its input id is carried.
    let Expr {
        node,
        ty,
        user_annotation,
        capabilities,
        own_capabilities,
        node_id,
        site,
    } = expr;
    let new_node = match node {
        // Each arm is walked under its facts about the value it matched, which a call's
        // discharge inside the arm reads (`src/ccl/design/type-inference.md`, "Arm facts").
        TypedExprNode::Case {
            scrutinee,
            branches,
            refuted,
        } => {
            let scrutinee =
                scrutinee.map(|s| Box::new(inline_and_beta_reduce(*s, name, lambda, scope, memo)));
            let facts = match scrutinee.as_deref() {
                Some(s) => {
                    crate::ccl::nominal::typed_case_facts(&mut Closed::default(), s, &branches)
                }
                None => std::iter::repeat_with(Vec::new)
                    .take(branches.len())
                    .collect(),
            };
            let branches = branches
                .into_iter()
                .zip(facts)
                .map(|(b, facts)| {
                    scope.assuming(facts, |scope| {
                        under_pattern(scope, b.pattern, |pattern, scope| {
                            let guard = inline_and_beta_reduce(b.guard, name, lambda, scope, memo);
                            let body = scope
                                .assuming(guard_facts(&mut Closed::default(), &guard), |scope| {
                                    inline_and_beta_reduce(b.body, name, lambda, scope, memo)
                                });
                            crate::ccl::Branch {
                                pattern,
                                guard,
                                body,
                            }
                        })
                    })
                })
                .collect();
            TypedExprNode::Case {
                scrutinee,
                branches,
                refuted,
            }
        }
        TypedExprNode::Lambda { params, body } => {
            if params.iter().any(|p| &p.name == name) {
                // shadowed — stop substituting inside
                TypedExprNode::Lambda { params, body }
            } else {
                let body = scope.under_params(&params, |scope| {
                    inline_and_beta_reduce(*body, name, lambda, scope, memo)
                });
                TypedExprNode::Lambda {
                    params,
                    body: Box::new(body),
                }
            }
        }

        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            let new_bound = inline_and_beta_reduce(*bound_expr, name, lambda, scope, memo);
            let new_body = if &binding.name == name {
                *body
            } else {
                scope.under_let(&binding, &new_bound, |scope| {
                    inline_and_beta_reduce(*body, name, lambda, scope, memo)
                })
            };
            TypedExprNode::Let {
                binding,
                bound_expr: Box::new(new_bound),
                body: Box::new(new_body),
            }
        }

        // LetRec group binders shadow `name` across every binding body AND
        // the letrec body (mutual recursion), so a matching binder stops the
        // substitution for the whole group.
        TypedExprNode::LetRec { bindings, body } => {
            if bindings.iter().any(|(b, _)| &b.name == name) {
                TypedExprNode::LetRec { bindings, body }
            } else {
                TypedExprNode::LetRec {
                    bindings: bindings
                        .into_iter()
                        .map(|(b, def)| (b, inline_and_beta_reduce(def, name, lambda, scope, memo)))
                        .collect(),
                    body: Box::new(inline_and_beta_reduce(*body, name, lambda, scope, memo)),
                }
            }
        }

        TypedExprNode::Try { body, handlers } => TypedExprNode::Try {
            body: Box::new(inline_and_beta_reduce(*body, name, lambda, scope, memo)),
            handlers: handlers
                .into_iter()
                .map(|h| {
                    under_handler(scope, h, |body, scope| {
                        inline_and_beta_reduce(body, name, lambda, scope, memo)
                    })
                })
                .collect(),
        },

        TypedExprNode::Error => crate::unexpected_error_node!(),

        // The loop's binders shadow `name` inside the body only; the source
        // still substitutes.
        TypedExprNode::For {
            position,
            target,
            iter,
            body,
        } => {
            let iter = Box::new(inline_and_beta_reduce(*iter, name, lambda, scope, memo));
            let body = if &target.name == name || &*position == name {
                body
            } else {
                Box::new(scope.under(&target.name, target.ty.clone(), |scope| {
                    inline_and_beta_reduce(*body, name, lambda, scope, memo)
                }))
            };
            TypedExprNode::For {
                position,
                target,
                iter,
                body,
            }
        }

        // All remaining variants: pure structural recursion.  Atoms have
        // no children, so this is a no-op for them.  (`MutWrite` lands here:
        // its `name` references a value binding, never an inlinable lambda
        // `let`, so only its `value` child needs the walk.)
        node => {
            let mut expr = Expr {
                node_id,
                site,
                node,
                ty,
                user_annotation,
                capabilities,
                own_capabilities,
            };
            inline_children(&mut expr, scope, |child, scope| {
                inline_and_beta_reduce(child, name, lambda, scope, memo)
            });
            return expr.absorbing_children_capabilities();
        }
    };

    Expr {
        node_id,
        site,
        node: new_node,
        ty,
        user_annotation,
        capabilities,
        own_capabilities,
    }
    .absorbing_children_capabilities()
}

/// Beta-reduce `argument ▷ (λ params → body)`, the `Apply` numbered `node_id`: one parameter
/// takes the argument, several take its components, and none takes the unit.
/// `callee` names the function the lambda came from, for the assertion message.
fn beta_reduce(
    node_id: provenance::NodeId,
    params: Vec<TypedBinding>,
    body: Expr,
    argument: Expr,
    callee: impl std::fmt::Display,
    scope: &mut BinderScope,
) -> Expr {
    // A domain refinement on this outer lambda encodes a precondition
    // `P(arg)` that beta reduction must not lose. Such refinements ride
    // the param's *type* (a `Type::Refinement` introduced by `cast`, or
    // the singleton a literal carries), copied into `param.ty` by
    // coalesce's `refresh_lambda_param_slot`.
    //
    // Substitution **discharges** the precondition when the argument's
    // own type already entails it: `P` then holds of the term replacing
    // the binder, so dropping it from a type that no longer has a binder
    // to describe loses nothing. That is the ordinary case for a literal
    // argument — `{Int | __elem == 5}` is entailed by `5`'s own type,
    // trivially.
    //
    // What is *not* safe is a precondition the argument does not
    // establish; that needs a principled lift (a `restrict(pred)` guard
    // around the substituted body) rather than a silent drop. A hard
    // assert, not `debug_assert`: this reads a live post-inference data
    // path, and a release build proceeding past it would miscompile to
    // wrong results rather than fail.
    //
    // Beta reduction, recorded against the `Apply` node it
    // collapses. It needs no `RecordingGuard::also_consumes`: the
    // `Apply` and the `Lambda` both vanish, and neither has to be
    // named, because the boundary difference reports both. The
    // promoted `body` keeps its own id and is its own self-edge, and
    // the substituted argument's copies arrive through `on_copy` as
    // copies of the argument's own interior, which is what they are.
    let _g = provenance::enter(node_id, "inline.beta", provenance::Nature::Expansion);
    // Several parameters take the argument's components, `argument.𝑗`, and a later one's type
    // reads the earlier ones at theirs.
    for (i, param) in params.iter().enumerate() {
        if param.ty.refinements().is_empty() {
            continue;
        }
        let (arg, param_ty) = match params.len() {
            1 => (argument.clone_preserving_ids(), param.ty.clone()),
            _ => {
                // The call built its argument list, so each argument is in hand.
                let passed =
                    crate::ccl::ccl_utils::predicate_term(&mut Closed::default(), &argument);
                let TypedExprNode::Tuple(built) = &passed.node else {
                    unreachable!(
                        "a call of a lambda of {} parameters passes the list of its arguments",
                        params.len()
                    )
                };
                let part = |j: usize| built[j].clone_preserving_ids();
                let earlier: HashMap<Name, Expr> = params[..i]
                    .iter()
                    .enumerate()
                    .map(|(j, p)| (p.name.clone(), part(j)))
                    .collect();
                (
                    part(i),
                    crate::ccl::subst::Subst::discharge_env_in_type(
                        &mut Closed::default(),
                        &param.ty,
                        &earlier,
                    ),
                )
            }
        };
        let arg_ty = &arg.ty;
        assert!(
            refinement_discharged_by(&arg, &param_ty, &*scope),
            "inline: outer lambda for `{callee}` has parameter type {param_ty} which the \
             argument type {arg_ty} does not entail; beta reduction would silently drop \
             the precondition. This needs a `restrict` lift, not a substitution.",
        );
    }
    substitute_floating_lets(body, params, argument, scope)
}

/// `body` with each `let` binding a name in `names` renamed fresh, so a term reading those
/// names can be substituted into it without capture.
fn refresh_lets_binding(mut body: Expr, names: &std::collections::BTreeSet<Name>) -> Expr {
    if names.is_empty() {
        return body;
    }
    if let TypedExprNode::Let {
        binding,
        bound_expr,
        body: let_body,
    } = &mut body.node
    {
        **bound_expr = refresh_lets_binding(std::mem::take(bound_expr.as_mut()), names);
        let mut inner = refresh_lets_binding(std::mem::take(let_body.as_mut()), names);
        if names.contains(&binding.name) {
            inner = refresh_let_binder(binding, inner);
        }
        **let_body = inner;
        return body;
    }
    body.map_children(|child| refresh_lets_binding(child, names));
    body
}

/// `body[params := argument]`, with the `Let` chain wrapping `argument` floated out around
/// the result: `(let 𝑥 = 𝑒 in 𝑣) ▷ (λ param → body)` reduces to `let 𝑥 = 𝑒 in
/// body[param := 𝑣]`. Several parameters take the arguments of the list `𝑣` the call built, each
/// substituted as one parameter is. No parameters take the unit, which an argument that is not
/// the literal unit computes in a binding of its own.
///
/// A-normalization names each compound component of a multi-arg call's argument tuple,
/// so the tuple arrives as `let __anf = 𝑒 in (𝑎, __anf)`. Substituted whole, every read of
/// the parameter would be a projection of the `let`, which `simplify`'s literal-tuple
/// projection does not fold. A function component would then stay inside a value tuple, and
/// op-conversion compiles it as a tuple element with no input. Floating the chain leaves
/// each component bare, and binds `𝑒` once rather than once per read.
///
/// Each floated binder is renamed fresh, because `body` may bind the same name: a
/// specialization clone copies its definition's binders, so a clone's argument and the body
/// of another clone of the same definition it calls spell one `__anf`. Floated under its own
/// name, the binder's reads in the argument would be captured by the body's. For the same
/// reason a `let` in `body` binding a name the argument reads from outside it, a binder of the
/// calling clone, is renamed fresh before the argument is substituted under it
/// ([`refresh_lets_binding`]).
fn substitute_floating_lets(
    body: Expr,
    params: Vec<TypedBinding>,
    argument: Expr,
    scope: &mut BinderScope,
) -> Expr {
    with_floating_lets(argument, |value| {
        let body = refresh_lets_binding(body, &free_names(&value));
        match params.len() {
            0 if matches!(value.node, TypedExprNode::Lit(Lit::Unit)) => body,
            0 => {
                let mut unit = TypedBinding::new_unannotated(
                    Name::fresh("__unit"),
                    crate::ccl::Occurrence::mint(),
                );
                unit.ty = value.ty.clone();
                Expr::let_in(unit, value, body)
            }
            1 => {
                let param = params.into_iter().next().expect("one parameter");
                substitute_one(body, param, value, scope)
            }
            // A call passes a parameter list its arguments, the list built where the call stands
            // (`docs/chl-spec.md`, "Parameter lists"): no tuple value spreads over one.
            n => match value.node {
                TypedExprNode::Tuple(parts) if parts.len() == n => params
                    .into_iter()
                    .zip(parts)
                    .fold(body, |body, (param, part)| {
                        substitute_one(body, param, part, scope)
                    }),
                other => unreachable!(
                    "a call of a lambda of {n} parameters passes the list of its arguments, got {}",
                    other.kind_name()
                ),
            },
        }
    })
}

/// Expose the value under a let chain without copying its producers or
/// capturing names in the continuation where the value will be used.
fn with_floating_lets(argument: Expr, use_value: impl FnOnce(Expr) -> Expr) -> Expr {
    let mut lets = Vec::new();
    let mut value = argument;
    while let Expr {
        node_id,
        node:
            TypedExprNode::Let {
                mut binding,
                bound_expr,
                body: let_body,
            },
        ..
    } = value
    {
        value = refresh_let_binder(&mut binding, *let_body);
        lets.push((node_id, binding, *bound_expr));
    }
    let reduced = use_value(value);
    lets.into_iter()
        .rev()
        .fold(reduced, |body, (node_id, binding, bound_expr)| {
            Expr::let_in_preserving(node_id, binding, bound_expr, body)
        })
}

/// Rewrite `await_final(p)` where `p` stands for the projected loan `place`, which substitution
/// has replaced by a read of the path from the root: the final value of the root, then the
/// path (`await_final(r.a)` is `await_final(r).a`). A read of the path is a value, and
/// `await_final` takes the place.
fn await_final_of_the_root(expr: &mut Expr, place: &Place) {
    expr.walk_children_mut(|child| await_final_of_the_root(child, place));
    let TypedExprNode::Apply { argument, function } = &expr.node else {
        return;
    };
    if !matches!(
        function.node,
        TypedExprNode::Builtin(crate::ccl::Builtin::AwaitFinal)
    ) {
        return;
    }
    // The argument is the path's read: one application per step, down to the root. Its index
    // terms are the substituted copies, reused for the read after `await_final`.
    let mut read = &**argument;
    let mut keys: Vec<&Expr> = Vec::new();
    for step in place.path.iter().rev() {
        let TypedExprNode::Apply { argument, function } = &read.node else {
            return;
        };
        read = match step {
            crate::ccl::place::Projection::Index(_) => {
                keys.push(argument);
                function
            }
            crate::ccl::place::Projection::Field { .. } => argument,
        };
    }
    let Some(root) = place.binding() else {
        return;
    };
    if !matches!(&read.node, TypedExprNode::Var(name) if name == root) {
        return;
    }
    let Some(root_ty) = place.root_ty.as_deref() else {
        return;
    };
    let value_ty = root_ty.read_value_type().clone();
    let awaited = Expr::builtin(crate::ccl::Builtin::AwaitFinal)
        .with_ty(Type::fun(root_ty.clone(), value_ty.clone()));
    let finished = Expr::apply(Expr::var(root).with_ty(root_ty.clone()), awaited).with_ty(value_ty);
    let mut keys = keys.into_iter().rev().map(Expr::clone_preserving_ids);
    *expr = place.read_path(finished, |_| keys.next().expect("one key per index"));
}

/// `body[param := value]`: bound to it where `value` is a computation `body` reads more than
/// once, or a collection former that a type in `body` names, and substituted otherwise.
///
/// A function a parameter takes is inlined at each of its uses as a let-bound function is, and
/// beta-reduced where a use is a call ([`inline_and_beta_reduce`]): a call through the
/// parameter reaches the function's body as a call of its own, its readings and sites reached
/// through that call (`docs/chl-spec.md`, "Inputs from outside the program"). A collection
/// former that a type names stays bound, as a let-bound one does ([`should_inline`]). Such a
/// type states an expression that reads the parameter, and a type may not state a former, a
/// lambda (`smt::type_may_state`), so substituting it would leave the type stating what a type
/// may not. A post-inline check that derives the type again over the substituted former would
/// then derive less than inference recorded.
fn substitute_one(body: Expr, param: TypedBinding, value: Expr, scope: &mut BinderScope) -> Expr {
    // A borrowed place is what the parameter names in the body: its writes and feeds land on
    // the place the caller lent. Inlining consumes the borrow.
    let value = match value.node {
        TypedExprNode::Borrow(place) if place.is_whole() && place.binding().is_some() => {
            place.read_term(&value.ty, crate::ccl::Ids::Kept)
        }
        TypedExprNode::Borrow(_) => {
            let TypedExprNode::Borrow(place) = &value.node else {
                unreachable!("matched a borrow")
            };
            let mut reduced = substitute(body, &param.name, &value);
            await_final_of_the_root(&mut reduced, place);
            return reduced;
        }
        node => Expr { node, ..value },
    };
    let is_lambda = matches!(value.node, TypedExprNode::Lambda { .. });
    if is_lambda && !should_inline(&value.ty) && spelled_in_a_type(&body, &param.name) {
        bind_argument(param, value, body)
    } else if is_lambda {
        inline_and_beta_reduce(body, &param.name, &value, scope, &PredMemo::new())
    } else if record_view::needs_view(&value.ty, &param.ty)
        || is_shared_computation(&value, &param.name, &body)
    {
        bind_argument(param, value, body)
    } else {
        substitute(body, &param.name, &value)
    }
}

/// Substitute the function `value` for `name` in `body`, where each use is a call of its own:
/// the readings and sites in each use's copy are reached through that use, as a named function's
/// are ([`reached_through`]; `docs/chl-spec.md`, "Inputs from outside the program"). A copy that
/// is a reference takes the use's site, so two calls through one alias of a writer are two
/// places that feed its channel.
///
/// Each use is first renamed apart, so that [`substitute`] places every copy and keeps its
/// capture avoidance. A mention in a type slot is not a use, and takes the plain copy.
fn substitute_function(body: Expr, name: &Name, value: &Expr) -> Expr {
    let mut uses = Vec::new();
    let mut body = body;
    rename_uses(&mut body, name, &mut uses);
    let body = uses.into_iter().fold(body, |body, (renamed, call)| {
        let mut copy = value.duplicate();
        crate::ccl::scope::freshen_bound_names(&mut copy, crate::ccl::Ids::Fresh);
        if let Some(call) = call {
            if matches!(copy.node, TypedExprNode::Var(_)) {
                copy.site = Some(call);
            } else {
                reached_through(&mut copy, &call);
            }
        }
        substitute(body, &renamed, &copy)
    });
    substitute(body, name, value)
}

/// Rename every free use of `name` in `e` to a name of its own, recording each with its call
/// site, where it is a call.
fn rename_uses(e: &mut Expr, name: &Name, uses: &mut Vec<(Name, Option<std::rc::Rc<Site>>)>) {
    let call = e.site.clone();
    match &mut e.node {
        TypedExprNode::Var(n) if n == name => {
            let renamed = Name::fresh_like(name);
            uses.push((renamed.clone(), call));
            *n = renamed;
        }
        TypedExprNode::Lambda { params, .. } if params.iter().any(|p| &p.name == name) => {}
        TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } if &binding.name == name => {
            rename_uses(bound_expr, name, uses);
        }
        _ => e.walk_children_mut(|child| rename_uses(child, name, uses)),
    }
}

/// Run [`inline_and_beta_reduce`] on every refinement predicate embedded in
/// `ty` that mentions the inlined binder, rebuilding each as a fresh immutable
/// `Rc`. `memo` spans the whole `[name ↦ lambda]` sweep, so every occurrence
/// sharing one predicate term — across nodes, not just within one type — is
/// re-pointed at the same rebuilt term and the rewrite is observed uniformly.
///
/// This stays a pass-level walk rather than a `Subst` call because inlining
/// inside a predicate must also *beta-reduce* the call sites it creates —
/// substitution proper is the engine's job and runs inside
/// [`inline_and_beta_reduce`] via `lambda_elim::substitute`.
/// **Why `C = ()` is honest here** even though the rewrite is scope-sensitive (see
/// [`PredMemo`]'s note on what `C` is). `[name ↦ lambda]` must not fire under a
/// binder that shadows `name`, and unlike `subst` — which descends into such a
/// scope with a *restricted* substitution, and so carries that substitution as its
/// `C` — [`inline_and_beta_reduce`] does not descend at all: every binder arm that
/// matches `name` returns its node with the body untouched. An occurrence inside a
/// shadowed scope is therefore never *visited*, so there is nothing for the memo to
/// serve it. This claim depends on that skipping: an arm rewritten to
/// descend-with-a-guard would need the rewrite's scope in `C`, exactly as `subst`
/// carries its `Subst`.
fn inline_in_type_predicates(
    ty: &mut Type,
    name: &Name,
    lambda: &Expr,
    scope: &mut BinderScope,
    memo: &PredMemo,
) {
    walk_held_terms_mut(ty, memo, &(), &mut |pred, memo| {
        // A predicate the inlined binder does not occur in is reported
        // *unchanged*, so it keeps its origin `Rc` and stays pointer-shared with
        // its occurrences on other nodes rather than being reallocated at each
        // one the sweep walks past.
        if !is_free(name, pred) {
            return false;
        }
        let old = std::mem::replace(pred, Expr::lit(Lit::Unit));
        *pred = inline_and_beta_reduce(old, name, lambda, scope, memo);
        true
    });
}

/// Returns `true` when `expr` has `Var(name)` in the function position of its
/// Apply chain — i.e. `Var(name)`, or `Apply(_, …Apply(_, Var(name))…)`.
/// Used by [`inline_and_beta_reduce`] to decide whether an enclosing `Apply`
/// should beta-reduce after the inner substitution collapses a Lambda.
fn is_name_in_function_position(expr: &Expr, name: &Name) -> bool {
    match &expr.node {
        TypedExprNode::Var(n) => n == name,
        TypedExprNode::Apply { function, .. } => is_name_in_function_position(function, name),
        _ => false,
    }
}

/// Whether every refinement the parameter demands is already carried by the
/// argument — so substituting the argument for the binder **discharges** the
/// precondition rather than dropping it.
///
/// Structural entailment first, by the type-blind predicate relation
/// ([`eq_term_modulo_ty_slots`](crate::ccl::eq_term_modulo_ty_slots), via `Refinement`'s
/// `PartialEq`), because the case that must succeed — an argument whose type carries
/// the very refinement the parameter acquired *from* it — is an equality and the two
/// copies legitimately differ in inference metadata. A demand the argument entails
/// without matching it — `Int@6` against `{Int | __elem == 1 + 5}` — goes to the
/// same semantic fallback the deficit rule uses during inference ([`smt_sub`]), under
/// the binders in scope at the call ([`BinderScope`]). An argument A-normalization named reads
/// a binder (`__anf ^+ 2`, where `__anf = 1 ^+ 3`), and only the scope says what it is.
///
/// Both sides have their transparent `let` bindings discharged first
/// ([`discharge_transparent_lets`]), for the reason the deficit rule does it: a
/// definiens this pass substitutes into a predicate carries A-normalization's
/// bindings while the copy it already collapsed does not, and neither the
/// structural relation nor the encoder's fragment reads the two as one predicate.
///
/// Anything subtler than both is exactly what should trip the assert and get a real
/// `restrict` lift.
fn refinement_discharged_by(argument: &Expr, param_ty: &Type, scope: &dyn ScopeEnv) -> bool {
    let arg_ty = &argument.ty;
    if param_ty.refinements().is_empty() {
        return true;
    }
    let demanded: Vec<Refinement> = param_ty
        .refinements()
        .iter()
        .map(discharge_transparent_lets)
        .collect();
    // A mutable variable mention in a value position is a *read*, so what the argument denotes is
    // the value the mutable variable holds and the refinements it supplies are the ones on that
    // value type. The two sides are otherwise recorded at different levels: the deref
    // decides what the operand was *constrained* against, so the parameter holds the
    // value type, while the argument node keeps its `Mut` stamp — the place type has to
    // survive on the bare `Var` for the phase to find the read. Comparing the stamp
    // against the parameter would ask a place type to entail a fact about a value. See
    // `src/ccl/design/mutability.md`, "`Mut` is a CCL type".
    let mut supplied: Vec<Refinement> = arg_ty
        .refinements()
        .iter()
        .map(discharge_transparent_lets)
        .collect();
    if let Some(value) = arg_ty.mut_value_type() {
        supplied.extend(value.refinements().iter().map(discharge_transparent_lets));
    }

    if demanded.iter().all(|d| supplied.contains(d)) {
        return true;
    }
    // An argument that is a term is the value it computes, as inference's check of the call
    // read it (`src/ccl/design/type-inference.md`, "A check reads a term as its value"). That
    // links the argument to what the scope states of the paths it reads: `o` inside
    // `case Option::some(v):` of a `match o`.
    //
    // The base the query runs over is the argument's value, so the `Mut` stamp comes
    // off here for the reason it does above.
    let mut solver = Solver::new();
    let value = arg_ty.mut_value_type().unwrap_or(arg_ty);
    let read = crate::ccl::infer::solver::smt::equal_to_term(
        &mut solver,
        argument,
        value,
        param_ty,
        crate::ccl::infer::solver::smt::Mint::Throwaway,
    );
    supplied.extend(
        read.refinements()
            .iter()
            .filter(|r| !value.refinements().contains(r))
            .map(discharge_transparent_lets),
    );
    let base = read.peel_refinements();
    if supplied
        .iter()
        .any(|r| crate::ccl::nominal::membership_judgment(r).is_some())
    {
        use crate::ccl::infer::solver::constrain::{ConstrainCache, constrain_subtype_in};
        let lhs = Type::refined(base.clone(), supplied.iter().cloned().collect());
        let rhs = Type::refined(base.clone(), demanded.iter().cloned().collect());
        if constrain_subtype_in(&mut solver, &lhs, &rhs, &mut ConstrainCache::new(), scope).is_ok()
        {
            return true;
        }
    }
    // A predicate the encoder cannot read, or a query the solver leaves undecided, leaves
    // the demand undischarged, and the caller's assert reports it.
    smt_sub(&mut solver, base, &supplied, &demanded, scope).proven()
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::Occurrence;

    /// `actual` is `expected` up to the names of the binders it introduces, at the same type:
    /// inlining copies a function at each use under fresh binder names
    /// (`src/ccl/design/type-inference.md`, "Every binder is bound in one place").
    #[track_caller]
    fn assert_alpha_eq(actual: &TypedExpr, expected: &TypedExpr, what: &str) {
        assert!(
            crate::ccl::ty::eq_term_modulo_ty_slots(actual, expected) && actual.ty == expected.ty,
            "{what}\n  actual:   {}\n  expected: {}",
            crate::ccl::symbolic::symbolic_typed(actual),
            crate::ccl::symbolic::symbolic_typed(expected),
        );
    }
    use crate::ccl::ty::FunKind;
    use crate::ccl::{ArithmeticKind, BaseType, BinOpKind, Lit, Type, TypedExpr, TypedExprNode};

    #[test]
    fn unresolved_parameter_lists_are_refused_in_values_and_quoted_terms() {
        let lambda = || {
            Expr::lambda_of(
                vec![
                    TypedBinding::new_unannotated("a", Occurrence::mint()),
                    TypedBinding::new_unannotated("b", Occurrence::mint()),
                ],
                Expr::var("a"),
            )
        };
        let value = Expr::tuple(vec![lambda(), Expr::lit(Lit::Unit)]);
        assert!(check_parameter_lists_eliminated(&value).is_err());
        let quoted = Expr::lit(Lit::Unit).with_ty(Type::refined_one(
            Type::Base(BaseType::Unit),
            Refinement::born(std::rc::Rc::new(lambda())),
        ));
        assert!(check_parameter_lists_eliminated(&quoted).is_err());
        let single = Expr::lambda("a", Occurrence::mint(), Type::Hole, Expr::var("a"));
        assert!(check_parameter_lists_eliminated(&single).is_ok());
    }

    // -----------------------------------------------------------------------
    // should_inline predicate
    // -----------------------------------------------------------------------

    #[test]
    fn should_inline_scalar_to_scalar() {
        let ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        assert!(should_inline(&ty));
    }

    #[test]
    fn should_inline_curried_fun() {
        // Int → (Int → Int): a compute function, so inlined. Beta-reduction at
        // concrete call sites eliminates the nested lambda before any `curry`
        // combinator is produced.
        let ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain: Box::new(Type::Fun {
                binder: crate::ccl::FunBinder::None,
                fun_kind: FunKind::Compute,
                domain: Box::new(Type::Base(BaseType::Int)),
                codomain: Box::new(Type::Base(BaseType::Int)),
                capabilities: crate::ccl::capabilities::Capabilities::none(),
            }),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        assert!(should_inline(&ty));
    }

    #[test]
    fn should_inline_refined_fun_codomain() {
        // Int → Refinement(Int → Int, pred): a compute function, so inlined —
        // the refined codomain makes no difference.
        use crate::ccl::Refinement;
        use std::rc::Rc;
        let pred = Rc::new(TypedExpr::lit(Lit::Bool(true)));
        let refinement = Refinement::born(pred);
        let inner_fun = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        let ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(Type::Base(BaseType::Int)),
            codomain: Box::new(Type::refined_one(inner_fun, refinement)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        assert!(should_inline(&ty));
    }

    /// A **collection** is not inlined — it is the data, so it is bound once and
    /// shared. The domain is deliberately the same `0..3` a list has: what
    /// decides this is the kind, not the shape of the domain.
    #[test]
    fn should_not_inline_a_collection() {
        let ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Data(None),
            domain: Box::new(Type::UIntRange(3)),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        assert!(!should_inline(&ty));
    }

    /// The same domain at the **compute** kind is inlined. A `Compute` function
    /// over `0..3` is a function that happens to accept those inputs, not a
    /// collection of them, and there is nothing behind it to share.
    #[test]
    fn should_inline_a_compute_function_over_an_enumerable_domain() {
        let ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(Type::UIntRange(3)),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        assert!(should_inline(&ty));
    }

    #[test]
    fn should_inline_tuple_domain() {
        // (Int, Int) → Int: an uncurried multi-arg compute function, so inlined.
        let ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(Type::Tuple(vec![
                Type::Base(BaseType::Int),
                Type::Base(BaseType::Int),
            ])),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        assert!(should_inline(&ty));
    }

    #[test]
    fn should_inline_mixed_tuple_domain() {
        // (UIntRange(3), Int) → Int: a compute function over a tuple, so inlined — the
        // enumerable first component makes no difference.
        let ty = Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(Type::Tuple(vec![
                Type::UIntRange(3),
                Type::Base(BaseType::Int),
            ])),
            codomain: Box::new(Type::Base(BaseType::Int)),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        assert!(should_inline(&ty));
    }

    #[test]
    fn should_inline_base_type_not_fun() {
        // Not a function type — should not inline.
        assert!(!should_inline(&Type::Base(BaseType::Int)));
    }

    #[test]
    fn should_inline_list_to_list_udf() {
        // Fun(Fun(UIntRange, Int), Fun(UIntRange, Int)): list-producing UDF, should inline.
        let int = Type::Base(BaseType::Int);
        let list = fn_ty(Type::UIntRange(3), int.clone());
        assert!(should_inline(&fn_ty(list.clone(), list)));
    }

    #[test]
    fn should_inline_tuple_arg_list_udf() {
        // Fun(Tuple(List, Int), List): uncurried multi-arg list UDF, should inline.
        let int = Type::Base(BaseType::Int);
        let list = fn_ty(Type::UIntRange(3), int.clone());
        let domain = Type::Tuple(vec![list.clone(), int]);
        assert!(should_inline(&fn_ty(domain, list)));
    }

    #[test]
    fn should_inline_list_to_scalar_udf() {
        // Fun(Fun(UIntRange, Int), Int): takes a list, returns a scalar (e.g. a
        // user-defined sum/fold). A function *of* a collection is still a
        // compute function, so it is inlined like any other.
        let int = Type::Base(BaseType::Int);
        let list = fn_ty(Type::UIntRange(3), int.clone());
        assert!(should_inline(&fn_ty(list, int)));
    }

    // -----------------------------------------------------------------------
    // run pass structural transforms
    // -----------------------------------------------------------------------

    /// Build a scalar `Let` binding: `let x: Int = 2 in BinOp(Var(x), Add, Lit(1))`.
    fn scalar_let() -> Expr {
        let int = Type::Base(BaseType::Int);
        let bound = TypedExpr::lit(Lit::int(2)).with_ty(int.clone());
        let body = TypedExpr::new(TypedExprNode::BinOp {
            left: Box::new(TypedExpr::var("x").with_ty(int.clone())),
            op: BinOpKind::Arithmetic(ArithmeticKind::Add),
            right: Box::new(TypedExpr::lit(Lit::int(1)).with_ty(int.clone())),
            obligation: Default::default(),
        })
        .with_ty(int.clone());
        TypedExpr::let_bind("x", Occurrence::mint(), bound, body)
    }

    #[test]
    fn scalar_let_unchanged() {
        let expr = scalar_let();
        let result = inline_compute_lambdas(expr.duplicate());
        assert_eq!(result, expr);
    }

    #[test]
    fn collection_let_alias_is_inlined() {
        // let f: UIntRange(3) → Int = id in f
        // Even though it is a collection (so should_inline returns false), the bound
        // expression is a plain Var — alias inlining eliminates the let unconditionally.
        let domain = Type::UIntRange(3);
        let codomain = Type::Base(BaseType::Int);
        let fun_ty = Type::fun(domain.clone(), codomain.clone());
        let id_expr = TypedExpr::var("id").with_ty(fun_ty.clone());
        let body = TypedExpr::var("f").with_ty(fun_ty.clone());
        let expr = TypedExpr::let_bind("f", Occurrence::mint(), id_expr.duplicate(), body);
        let result = inline_compute_lambdas(expr);
        // Alias `f → id` is substituted; result is just `id`.
        assert_eq!(result, id_expr);
    }

    #[test]
    fn curried_let_is_inlined() {
        // let f: Int → (Int → Int) = curry_add in f
        // A compute function, so the curried Let IS inlined.
        // After inline_compute_lambdas: the Let is dropped and the result is Var("curry_add").
        let int = Type::Base(BaseType::Int);
        let curried_ty = Type::fun(int.clone(), Type::fun(int.clone(), int.clone()));
        let curry_expr = TypedExpr::var("curry_add").with_ty(curried_ty.clone());
        let body = TypedExpr::var("f").with_ty(curried_ty.clone());
        let expr = TypedExpr::let_bind("f", Occurrence::mint(), curry_expr.duplicate(), body);
        let result = inline_compute_lambdas(expr);
        assert_eq!(result, curry_expr);
    }

    #[test]
    fn scalar_function_let_is_inlined() {
        // let f: Int → Int = id in Apply(Lit(3), Var(f))
        // After inlining: Apply(Lit(3), id)
        let int = Type::Base(BaseType::Int);
        let fun_ty = Type::fun(int.clone(), int.clone());
        let id_expr = TypedExpr::var("id").with_ty(fun_ty.clone());
        let apply = TypedExpr::new(TypedExprNode::Apply {
            argument: Box::new(TypedExpr::lit(Lit::int(3)).with_ty(int.clone())),
            function: Box::new(TypedExpr::var("f").with_ty(fun_ty.clone())),
        })
        .with_ty(int.clone());
        let expr = TypedExpr::let_bind("f", Occurrence::mint(), id_expr.duplicate(), apply);

        let result = inline_compute_lambdas(expr);

        // The Let wrapper should be gone; Var(f) replaced by id_expr.
        // Note: id_expr is Var("id"), not a Lambda, so Apply(Lit(3), id_expr)
        // is not beta-reduced (no Lambda to reduce into).
        let expected = TypedExpr::new(TypedExprNode::Apply {
            argument: Box::new(TypedExpr::lit(Lit::int(3)).with_ty(int.clone())),
            function: Box::new(id_expr),
        })
        .with_ty(int.clone());
        assert_eq!(result, expected);
    }

    #[test]
    fn multi_use_inlining_substitutes_all_occurrences() {
        // let f: Int → Int = id in Tuple([Apply(3, f), Apply(4, f)])
        // After inlining: Tuple([Apply(3, id), Apply(4, id)])
        let int = Type::Base(BaseType::Int);
        let fun_ty = Type::fun(int.clone(), int.clone());
        let id_expr = TypedExpr::var("id").with_ty(fun_ty.clone());

        let call3 = TypedExpr::new(TypedExprNode::Apply {
            argument: Box::new(TypedExpr::lit(Lit::int(3)).with_ty(int.clone())),
            function: Box::new(TypedExpr::var("f").with_ty(fun_ty.clone())),
        })
        .with_ty(int.clone());
        let call4 = TypedExpr::new(TypedExprNode::Apply {
            argument: Box::new(TypedExpr::lit(Lit::int(4)).with_ty(int.clone())),
            function: Box::new(TypedExpr::var("f").with_ty(fun_ty.clone())),
        })
        .with_ty(int.clone());
        let body = TypedExpr::tuple(vec![call3, call4])
            .with_ty(Type::Tuple(vec![int.clone(), int.clone()]));
        let expr = TypedExpr::let_bind("f", Occurrence::mint(), id_expr.duplicate(), body);

        let result = inline_compute_lambdas(expr);

        let expected_call3 = TypedExpr::new(TypedExprNode::Apply {
            argument: Box::new(TypedExpr::lit(Lit::int(3)).with_ty(int.clone())),
            function: Box::new(id_expr.duplicate()),
        })
        .with_ty(int.clone());
        let expected_call4 = TypedExpr::new(TypedExprNode::Apply {
            argument: Box::new(TypedExpr::lit(Lit::int(4)).with_ty(int.clone())),
            function: Box::new(id_expr),
        })
        .with_ty(int.clone());
        let expected = TypedExpr::tuple(vec![expected_call3, expected_call4])
            .with_ty(Type::Tuple(vec![int.clone(), int.clone()]));
        assert_eq!(result, expected);
    }

    /// A computed argument a function reads twice is bound once, not copied to each read:
    /// copies compound across nested inlined calls (`is_shared_computation`).
    #[test]
    fn an_argument_read_twice_is_bound_once() {
        // let f = λ x → x + x in (f(a + 1), f(a))
        let int = Type::Base(BaseType::Int);
        let fun_ty = Type::fun(int.clone(), int.clone());
        let read = |n: &str| TypedExpr::var(n).with_ty(int.clone());
        let add = |l: TypedExpr, r: TypedExpr| {
            TypedExpr::binop(l, BinOpKind::Arithmetic(ArithmeticKind::Add), r).with_ty(int.clone())
        };
        let f = TypedExpr::lambda(
            "x",
            Occurrence::mint(),
            int.clone(),
            add(read("x"), read("x")),
        )
        .with_ty(fun_ty.clone());
        let call = |argument: TypedExpr| {
            TypedExpr::new(TypedExprNode::Apply {
                argument: Box::new(argument),
                function: Box::new(TypedExpr::var("f").with_ty(fun_ty.clone())),
            })
            .with_ty(int.clone())
        };
        let computed = add(read("a"), TypedExpr::lit(Lit::int(1)).with_ty(int.clone()));
        let body = TypedExpr::tuple(vec![call(computed.duplicate()), call(read("a"))])
            .with_ty(Type::Tuple(vec![int.clone(), int.clone()]));

        let result = inline_compute_lambdas(TypedExpr::let_bind("f", Occurrence::mint(), f, body));

        let TypedExprNode::Tuple(calls) = &result.node else {
            panic!("expected the tuple of the two calls, got {result:?}");
        };
        let TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } = &calls[0].node
        else {
            panic!("the computed argument is bound, got {:?}", calls[0]);
        };
        assert_eq!(**bound_expr, computed);
        assert_eq!(
            **body,
            add(
                read_name(&binding.name, &int),
                read_name(&binding.name, &int)
            )
        );
        assert_eq!(
            calls[1],
            add(read("a"), read("a")),
            "a variable is substituted"
        );
    }

    fn read_name(name: &Name, ty: &Type) -> TypedExpr {
        TypedExpr::var(name.clone()).with_ty(ty.clone())
    }

    #[test]
    fn unused_function_let_is_dropped() {
        // let f: Int → Int = id in Lit(42)
        // After inlining (f is never used): Lit(42)
        let int = Type::Base(BaseType::Int);
        let fun_ty = Type::fun(int.clone(), int.clone());
        let id_expr = TypedExpr::var("id").with_ty(fun_ty);
        let body = TypedExpr::lit(Lit::int(42)).with_ty(int.clone());
        let expr = TypedExpr::let_bind("f", Occurrence::mint(), id_expr, body);

        let result = inline_compute_lambdas(expr);
        let expected = TypedExpr::lit(Lit::int(42)).with_ty(int);
        assert_eq!(result, expected);
    }

    #[test]
    fn nested_inlining_both_lets_inlined() {
        // let f: Int → Int = id in let g: Int → Int = id in Apply(Apply(3, g), f)
        // After inlining both: Apply(Apply(3, id), id)
        let int = Type::Base(BaseType::Int);
        let fun_ty = Type::fun(int.clone(), int.clone());
        let id_f = TypedExpr::var("id").with_ty(fun_ty.clone());
        let id_g = TypedExpr::var("id").with_ty(fun_ty.clone());

        let inner_apply = TypedExpr::new(TypedExprNode::Apply {
            argument: Box::new(TypedExpr::lit(Lit::int(3)).with_ty(int.clone())),
            function: Box::new(TypedExpr::var("g").with_ty(fun_ty.clone())),
        })
        .with_ty(int.clone());
        let outer_apply = TypedExpr::new(TypedExprNode::Apply {
            argument: Box::new(inner_apply),
            function: Box::new(TypedExpr::var("f").with_ty(fun_ty.clone())),
        })
        .with_ty(int.clone());

        let inner_let = TypedExpr::let_bind("g", Occurrence::mint(), id_g.duplicate(), outer_apply);
        let expr = TypedExpr::let_bind("f", Occurrence::mint(), id_f.duplicate(), inner_let);

        let result = inline_compute_lambdas(expr);

        // Both f and g should be substituted with id.
        let expected_inner = TypedExpr::new(TypedExprNode::Apply {
            argument: Box::new(TypedExpr::lit(Lit::int(3)).with_ty(int.clone())),
            function: Box::new(id_g),
        })
        .with_ty(int.clone());
        let expected = TypedExpr::new(TypedExprNode::Apply {
            argument: Box::new(expected_inner),
            function: Box::new(id_f),
        })
        .with_ty(int.clone());
        assert_eq!(result, expected);
    }

    // -----------------------------------------------------------------------
    // Helper used in the remaining tests
    // -----------------------------------------------------------------------

    /// `Fun(domain, codomain)` shorthand for the tests below.
    fn fn_ty(domain: Type, codomain: Type) -> Type {
        Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(domain),
            codomain: Box::new(codomain),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        }
    }

    // is_name_in_function_position — call-site detector
    // -----------------------------------------------------------------------

    #[test]
    fn name_in_function_position_bare_var() {
        let expr = TypedExpr::var("f");
        assert!(is_name_in_function_position(&expr, &Name::raw("f")));
        assert!(!is_name_in_function_position(&expr, &Name::raw("g")));
    }

    #[test]
    fn name_in_function_position_apply_chain() {
        // `Apply(arg2, Apply(arg1, Var("f")))` — curried call of `f`.
        let int = Type::Base(BaseType::Int);
        let inner = TypedExpr::apply(
            TypedExpr::lit(Lit::int(1)).with_ty(int.clone()),
            TypedExpr::var("f"),
        );
        let outer = TypedExpr::apply(TypedExpr::lit(Lit::int(2)).with_ty(int), inner);
        assert!(is_name_in_function_position(&outer, &Name::raw("f")));
        assert!(!is_name_in_function_position(&outer, &Name::raw("g")));
    }

    #[test]
    fn name_in_function_position_in_argument_only() {
        // `Apply(Var("f"), Var("g"))` — `f` sits in the *argument* slot, not
        // function. Should not count as `f` in function position.
        let expr = TypedExpr::apply(TypedExpr::var("f"), TypedExpr::var("g"));
        assert!(is_name_in_function_position(&expr, &Name::raw("g")));
        assert!(!is_name_in_function_position(&expr, &Name::raw("f")));
    }

    #[test]
    fn name_in_function_position_non_apply_non_var() {
        // Lambda/Lit/etc. never put Var(name) in function position by themselves.
        assert!(!is_name_in_function_position(
            &TypedExpr::lit(Lit::int(1)),
            &Name::raw("f")
        ));
    }

    // inline_and_beta_reduce — targeted behaviour
    // -----------------------------------------------------------------------

    #[test]
    fn inline_and_beta_reduce_bare_var_replaced_with_lambda() {
        // `Var("f")` in a non-call position is substituted literally (the
        // Lambda value), no beta reduction.
        let int = Type::Base(BaseType::Int);
        let lambda = TypedExpr::lambda(
            "x",
            Occurrence::mint(),
            int.clone(),
            TypedExpr::var("x").with_ty(int.clone()),
        )
        .with_ty(fn_ty(int.clone(), int.clone()));
        let body = TypedExpr::var("f").with_ty(fn_ty(int.clone(), int));
        let result = inline_and_beta_reduce(
            body,
            &Name::raw("f"),
            &lambda,
            &mut BinderScope::default(),
            &PredMemo::new(),
        );
        assert_alpha_eq(&result, &lambda, "the use is the lambda");
    }

    #[test]
    fn inline_and_beta_reduce_single_arg_call() {
        // `Apply(lit(3), Var("f"))` with `f = λ x → x` beta-reduces to `3`.
        let int = Type::Base(BaseType::Int);
        let lambda = TypedExpr::lambda(
            "x",
            Occurrence::mint(),
            int.clone(),
            TypedExpr::var("x").with_ty(int.clone()),
        )
        .with_ty(fn_ty(int.clone(), int.clone()));
        let arg = TypedExpr::lit(Lit::int(3)).with_ty(int.clone());
        let call = TypedExpr::apply(
            arg.duplicate(),
            TypedExpr::var("f").with_ty(lambda.ty.clone()),
        )
        .with_ty(int);
        let result = inline_and_beta_reduce(
            call,
            &Name::raw("f"),
            &lambda,
            &mut BinderScope::default(),
            &PredMemo::new(),
        );
        assert_eq!(result, arg);
    }

    #[test]
    fn inline_and_beta_reduce_curried_call() {
        // `Apply(lit(2), Apply(lit(1), Var("f")))` with `f = λ a → λ b → a`
        // reduces to `1` (first argument wins). Mirrors the multi-arg
        // curried UDF call site.
        let int = Type::Base(BaseType::Int);
        let inner = TypedExpr::lambda(
            "b",
            Occurrence::mint(),
            int.clone(),
            TypedExpr::var("a").with_ty(int.clone()),
        )
        .with_ty(fn_ty(int.clone(), int.clone()));
        let lambda = TypedExpr::lambda("a", Occurrence::mint(), int.clone(), inner)
            .with_ty(fn_ty(int.clone(), fn_ty(int.clone(), int.clone())));
        let call = TypedExpr::apply(
            TypedExpr::lit(Lit::int(2)).with_ty(int.clone()),
            TypedExpr::apply(
                TypedExpr::lit(Lit::int(1)).with_ty(int.clone()),
                TypedExpr::var("f").with_ty(lambda.ty.clone()),
            )
            .with_ty(fn_ty(int.clone(), int.clone())),
        )
        .with_ty(int.clone());
        let result = inline_and_beta_reduce(
            call,
            &Name::raw("f"),
            &lambda,
            &mut BinderScope::default(),
            &PredMemo::new(),
        );
        assert_eq!(result, TypedExpr::lit(Lit::int(1)).with_ty(int));
    }

    #[test]
    fn inline_and_beta_reduce_shadowing_guard() {
        // `Lambda("f", Var("f"))` — the inner `f` is shadowed by the lambda
        // param, so substitution must not replace it. The input binding of
        // `f` to the lambda we pass in is irrelevant here.
        let int = Type::Base(BaseType::Int);
        let shadowed = TypedExpr::lambda(
            "f",
            Occurrence::mint(),
            int.clone(),
            TypedExpr::var("f").with_ty(int.clone()),
        )
        .with_ty(fn_ty(int.clone(), int.clone()));
        // Some arbitrary lambda we'd otherwise inline if `f` weren't shadowed.
        let replacement = TypedExpr::lambda(
            "x",
            Occurrence::mint(),
            int.clone(),
            TypedExpr::lit(Lit::int(42)).with_ty(int.clone()),
        )
        .with_ty(fn_ty(int.clone(), int));
        let result = inline_and_beta_reduce(
            shadowed.duplicate(),
            &Name::raw("f"),
            &replacement,
            &mut BinderScope::default(),
            &PredMemo::new(),
        );
        assert_eq!(result, shadowed);
    }

    // Refined outer parameter — discharged by the argument's own type
    // -----------------------------------------------------------------------

    /// A literal's singleton (`5 : {Int | __elem == 5}`) reaches the outer
    /// lambda's `param.ty` through coalesce's `refresh_lambda_param_slot`, so
    /// the refined-parameter branch of [`inline_and_beta_reduce`] — and its hard
    /// `assert!` — is live on an ordinary UDF call path rather than dead. The
    /// argument's own type *is* the demanded refinement, so the precondition is
    /// discharged and substitution proceeds.
    ///
    /// Shape mirrors a list-returning UDF over a scalar parameter,
    /// `def rep(k): for x in [1, 2, 3]: yield k` called as `rep(5)`: the outer
    /// `λ k` takes the argument's singleton as its domain, and beta-reduction
    /// leaves the inner iteration lambda with `5` substituted for `k`.
    #[test]
    fn refined_outer_param_discharged_by_literal_argument() {
        let int = Type::Base(BaseType::Int);
        let singleton = crate::ccl::infer::lit_singleton(&Lit::int(5));
        let range = Type::UIntRange(3);
        let list = fn_ty(range.clone(), int.clone());
        let udf_ty = fn_ty(singleton.clone(), list.clone());

        // λ k : {Int | __elem == 5} → λ __iter_record : 0..3 → k
        let inner = TypedExpr::lambda(
            "__iter_record",
            Occurrence::mint(),
            range.clone(),
            TypedExpr::var("k").with_ty(int.clone()),
        )
        .with_ty(list.clone());
        let outer = TypedExpr::lambda("k", Occurrence::mint(), singleton.clone(), inner)
            .with_ty(udf_ty.clone());

        // 5 ▷ rep, with the argument carrying its singleton.
        let arg = TypedExpr::lit(Lit::int(5)).with_ty(singleton);
        let call = TypedExpr::apply(arg.duplicate(), TypedExpr::var("rep").with_ty(udf_ty))
            .with_ty(list.clone());
        let expr = TypedExpr::let_bind("rep", Occurrence::mint(), outer, call);

        let result = inline_compute_lambdas(expr);

        let expected =
            TypedExpr::lambda("__iter_record", Occurrence::mint(), range, arg).with_ty(list);
        assert_alpha_eq(&result, &expected, "the inlined body");
    }

    /// A **mutable variable** argument in a value position: the demanded refinement rides the
    /// value the mutable variable holds, not the place type stamped on the `Var`.
    ///
    /// `def id(v): v` called as `x := 5; id(x)` is the surface shape. The read derefs
    /// the *constraint*, so the parameter acquires the dereferenced
    /// `{Int | __elem == 5}`, while the argument node keeps `Mut({Int | __elem == 5}, D)`
    /// — the place type has to survive on the bare `Var` for the phase to find the read. The
    /// two sides therefore sit at different levels, and only reading through the place
    /// compares them at the same one.
    #[test]
    fn refined_outer_param_discharged_by_mut_var_argument() {
        let int = Type::Base(BaseType::Int);
        let singleton = crate::ccl::infer::lit_singleton(&Lit::int(5));
        let place_ty = Type::mutable(Type::default_txn_for_tests(), singleton.clone());
        let udf_ty = fn_ty(singleton.clone(), int.clone());

        let lambda = TypedExpr::lambda(
            "v",
            Occurrence::mint(),
            singleton,
            TypedExpr::var("v").with_ty(int.clone()),
        )
        .with_ty(udf_ty.clone());
        let arg = TypedExpr::var("x").with_ty(place_ty);
        let call =
            TypedExpr::apply(arg.duplicate(), TypedExpr::var("id").with_ty(udf_ty)).with_ty(int);
        let expr = TypedExpr::let_bind("id", Occurrence::mint(), lambda, call);

        assert_eq!(inline_compute_lambdas(expr), arg);
    }

    /// Reading through the place does not weaken the guard: a mutable variable whose *value*
    /// carries a different refinement than the parameter demands still asserts.
    #[test]
    #[should_panic(expected = "does not entail")]
    fn mut_var_argument_with_other_refinement_still_asserts() {
        let int = Type::Base(BaseType::Int);
        let demanded = crate::ccl::infer::lit_singleton(&Lit::int(5));
        let place_ty = Type::mutable(
            Type::default_txn_for_tests(),
            crate::ccl::infer::lit_singleton(&Lit::int(7)),
        );
        let udf_ty = fn_ty(demanded.clone(), int.clone());

        let lambda = TypedExpr::lambda(
            "v",
            Occurrence::mint(),
            demanded,
            TypedExpr::var("v").with_ty(int.clone()),
        )
        .with_ty(udf_ty.clone());
        let call = TypedExpr::apply(
            TypedExpr::var("x").with_ty(place_ty),
            TypedExpr::var("id").with_ty(udf_ty),
        )
        .with_ty(int);

        let _ = inline_compute_lambdas(TypedExpr::let_bind("id", Occurrence::mint(), lambda, call));
    }

    /// The complement: a parameter refinement the argument does *not* carry is a
    /// precondition beta-reduction would silently drop, so the assert fires
    /// rather than substituting. Pins the guard that keeps
    /// [`refinement_discharged_by`] from being weakened to "any refined param is
    /// fine" — the shape this arrives in is a monomorphization key that cannot tell
    /// two call sites' refinements apart, which lets one literal's singleton reach
    /// the param slot of a call made at another (see `src/ccl/design/type-inference.md`,
    /// "Keying a specialization").
    #[test]
    #[should_panic(expected = "does not entail")]
    fn refined_outer_param_not_entailed_by_argument_asserts() {
        let int = Type::Base(BaseType::Int);
        let demanded = crate::ccl::infer::lit_singleton(&Lit::int(5));
        let supplied = crate::ccl::infer::lit_singleton(&Lit::int(7));
        let udf_ty = fn_ty(demanded.clone(), int.clone());

        let lambda = TypedExpr::lambda(
            "k",
            Occurrence::mint(),
            demanded,
            TypedExpr::var("k").with_ty(int.clone()),
        )
        .with_ty(udf_ty.clone());
        let arg = TypedExpr::lit(Lit::int(7)).with_ty(supplied);
        let call = TypedExpr::apply(arg, TypedExpr::var("f").with_ty(udf_ty)).with_ty(int.clone());
        let expr = TypedExpr::let_bind("f", Occurrence::mint(), lambda, call);

        let _ = inline_compute_lambdas(expr);
    }

    // inline_compute_lambdas — end-to-end pass behaviour
    // -----------------------------------------------------------------------

    #[test]
    fn inline_compute_lambdas_inlines_scalar_let() {
        // Scalar UDF: `let f: Int → Int = id in Var("f")`.
        // After inline_compute_lambdas: the Let is dropped and the result is Var("id").
        let int = Type::Base(BaseType::Int);
        let ident = TypedExpr::var("id").with_ty(fn_ty(int.clone(), int.clone()));
        let body = TypedExpr::var("f").with_ty(fn_ty(int.clone(), int.clone()));
        let expr = TypedExpr::let_bind("f", Occurrence::mint(), ident.duplicate(), body);
        let result = inline_compute_lambdas(expr);
        assert_eq!(result, ident);
    }

    #[test]
    fn inline_compute_lambdas_inlines_user_curried_let() {
        // `let f: Int → (Int → Int) = g in f` — user-curried scalar.
        // A compute function, so `should_inline` returns true and
        // the Let IS inlined. After inline_compute_lambdas: the result is Var("g").
        let int = Type::Base(BaseType::Int);
        let curried = fn_ty(int.clone(), fn_ty(int.clone(), int.clone()));
        let ident = TypedExpr::var("g").with_ty(curried.clone());
        let body = TypedExpr::var("f").with_ty(curried);
        let expr = TypedExpr::let_bind("f", Occurrence::mint(), ident.duplicate(), body);
        let result = inline_compute_lambdas(expr);
        assert_eq!(result, ident);
    }

    #[test]
    fn inline_compute_lambdas_inlines_and_beta_reduces_list_udf() {
        // Mirror the simplest generator-function lowering:
        //   let doubles = λ xs → λ __iter_record → __iter_record ▷ xs ▷ (λ x → x)
        //   in [1, 2, 3] ▷ doubles
        // After inline_compute_lambdas: the outer `λ xs` is substituted and beta-reduced,
        // leaving `λ __iter_record → __iter_record ▷ [1, 2, 3] ▷ (λ x → x)`.
        let int = Type::Base(BaseType::Int);
        let range = Type::UIntRange(3);
        // The list, and the `λ __iter_record` that denotes it, are **collections**
        // (`⤇`); the UDF around them is a compute function taking one to another.
        let list = Type::data_fun(range.clone(), int.clone());
        let udf_ty = fn_ty(list.clone(), list.clone());

        let inner_lambda_body = TypedExpr::apply(
            TypedExpr::apply(
                TypedExpr::var("__iter_record").with_ty(range.clone()),
                TypedExpr::var("xs").with_ty(list.clone()),
            )
            .with_ty(int.clone()),
            TypedExpr::lambda(
                "x",
                Occurrence::mint(),
                int.clone(),
                TypedExpr::var("x").with_ty(int.clone()),
            )
            .with_ty(fn_ty(int.clone(), int.clone())),
        )
        .with_ty(int.clone());
        let inner_lambda = TypedExpr::lambda(
            "__iter_record",
            Occurrence::mint(),
            range.clone(),
            inner_lambda_body.duplicate(),
        )
        .with_ty(list.clone());
        let outer_lambda = TypedExpr::lambda("xs", Occurrence::mint(), list.clone(), inner_lambda)
            .with_ty(udf_ty.clone());

        let list_literal = TypedExpr::new(TypedExprNode::List(vec![
            TypedExpr::lit(Lit::int(1)).with_ty(int.clone()),
            TypedExpr::lit(Lit::int(2)).with_ty(int.clone()),
            TypedExpr::lit(Lit::int(3)).with_ty(int.clone()),
        ]))
        .with_ty(list.clone());
        let call = TypedExpr::apply(
            list_literal.duplicate(),
            TypedExpr::var("doubles").with_ty(udf_ty.clone()),
        )
        .with_ty(list.clone());
        let expr = TypedExpr::let_bind("doubles", Occurrence::mint(), outer_lambda, call);

        let result = inline_compute_lambdas(expr);

        // Expected: the top-level node is the inner Lambda (no more Let, no
        // more outer `λ xs`), with `xs` substituted by the concrete list.
        let expected_body = TypedExpr::apply(
            TypedExpr::apply(
                TypedExpr::var("__iter_record").with_ty(range.clone()),
                list_literal,
            )
            .with_ty(int.clone()),
            TypedExpr::lambda(
                "x",
                Occurrence::mint(),
                int.clone(),
                TypedExpr::var("x").with_ty(int.clone()),
            )
            .with_ty(fn_ty(int.clone(), int.clone())),
        )
        .with_ty(int);
        let expected = TypedExpr::lambda("__iter_record", Occurrence::mint(), range, expected_body)
            .with_ty(list);
        assert_alpha_eq(&result, &expected, "the inlined body");
    }

    #[test]
    fn inline_compute_lambdas_substitutes_arg_pair_into_multi_arg_body() {
        // Mirror the uncurried multi-arg shape:
        //   let f = λ __arg_pair → λ __iter_record → … __arg_pair.0 …
        //   in ([1, 2, 3], 10) ▷ f
        // After inline_compute_lambdas: the outer `λ __arg_pair` is
        // beta-reduced, leaving `Tuple([1,2,3], 10).0` in the body. The
        // literal-tuple-projection fold lives in `crate::ccl::simplify` and
        // is *not* applied here — this test asserts only the substitution +
        // outer-lambda beta-reduction behaviour.
        let int = Type::Base(BaseType::Int);
        let range = Type::UIntRange(3);
        let list = Type::data_fun(range.clone(), int.clone());
        let arg_pair_ty = Type::Tuple(vec![list.clone(), int.clone()]);
        let udf_ty = fn_ty(arg_pair_ty.clone(), list.clone());

        // body: λ __iter_record → __iter_record ▷ __arg_pair.0 ▷ (λ x → x)
        let proj0 = TypedExpr::new(TypedExprNode::Proj(ProjKey::Index(0)))
            .with_ty(fn_ty(arg_pair_ty.clone(), list.clone()));
        let pair_proj = TypedExpr::apply(
            TypedExpr::var("__arg_pair").with_ty(arg_pair_ty.clone()),
            proj0.duplicate(),
        )
        .with_ty(list.clone());
        let inner_body = TypedExpr::apply(
            TypedExpr::apply(
                TypedExpr::var("__iter_record").with_ty(range.clone()),
                pair_proj,
            )
            .with_ty(int.clone()),
            TypedExpr::lambda(
                "x",
                Occurrence::mint(),
                int.clone(),
                TypedExpr::var("x").with_ty(int.clone()),
            )
            .with_ty(fn_ty(int.clone(), int.clone())),
        )
        .with_ty(int.clone());
        let inner_lambda = TypedExpr::lambda(
            "__iter_record",
            Occurrence::mint(),
            range.clone(),
            inner_body,
        )
        .with_ty(list.clone());
        let outer_lambda = TypedExpr::lambda(
            "__arg_pair",
            Occurrence::mint(),
            arg_pair_ty.clone(),
            inner_lambda,
        )
        .with_ty(udf_ty.clone());

        let list_literal = TypedExpr::new(TypedExprNode::List(vec![
            TypedExpr::lit(Lit::int(1)).with_ty(int.clone()),
            TypedExpr::lit(Lit::int(2)).with_ty(int.clone()),
            TypedExpr::lit(Lit::int(3)).with_ty(int.clone()),
        ]))
        .with_ty(list.clone());
        let arg = TypedExpr::tuple(vec![
            list_literal.duplicate(),
            TypedExpr::lit(Lit::int(10)).with_ty(int.clone()),
        ])
        .with_ty(arg_pair_ty.clone());
        let call = TypedExpr::apply(arg.duplicate(), TypedExpr::var("f").with_ty(udf_ty))
            .with_ty(list.clone());
        let expr = TypedExpr::let_bind("f", Occurrence::mint(), outer_lambda, call);

        let result = inline_compute_lambdas(expr);

        // Expected: outer Let / outer `λ __arg_pair` are gone; a projection of
        // `__arg_pair` reads the tuple literal's component, so the list literal now
        // sits inside the body verbatim.
        let expected_body = TypedExpr::apply(
            TypedExpr::apply(
                TypedExpr::var("__iter_record").with_ty(range.clone()),
                list_literal,
            )
            .with_ty(int.clone()),
            TypedExpr::lambda(
                "x",
                Occurrence::mint(),
                int.clone(),
                TypedExpr::var("x").with_ty(int.clone()),
            )
            .with_ty(fn_ty(int.clone(), int.clone())),
        )
        .with_ty(int);
        let expected = TypedExpr::lambda("__iter_record", Occurrence::mint(), range, expected_body)
            .with_ty(list);
        assert_alpha_eq(&result, &expected, "the inlined body");
    }

    #[test]
    fn inline_compute_lambdas_beta_reduces_scalar_lambda_call() {
        // let f: Int → Int = λ x → Lit(42) in Apply(Lit(3), Var("f"))
        // After inline_compute_lambdas: Lit(42) (the constant lambda is beta-reduced,
        // discarding the argument Lit(3)).
        let int = Type::Base(BaseType::Int);
        let lambda = TypedExpr::lambda(
            "x",
            Occurrence::mint(),
            int.clone(),
            TypedExpr::lit(Lit::int(42)).with_ty(int.clone()),
        )
        .with_ty(fn_ty(int.clone(), int.clone()));
        let call = TypedExpr::apply(
            TypedExpr::lit(Lit::int(3)).with_ty(int.clone()),
            TypedExpr::var("f").with_ty(fn_ty(int.clone(), int.clone())),
        )
        .with_ty(int.clone());
        let expr = TypedExpr::let_bind("f", Occurrence::mint(), lambda, call);

        let result = inline_compute_lambdas(expr);
        let expected = TypedExpr::lit(Lit::int(42)).with_ty(int);
        assert_eq!(result, expected);
    }

    #[test]
    fn inline_compute_lambdas_substitutes_pair_into_multi_arg_scalar_body() {
        // let add: Tuple(Int, Int) → Int = λ __pair → __pair.0 + __pair.1
        // in add(Tuple(Lit(1), Lit(2)))
        //
        // After inline_compute_lambdas: the body becomes
        //   Tuple(1, 2).0 + Tuple(1, 2).1
        // — the literal-tuple projections survive here and are folded later
        // by `crate::ccl::simplify::try_literal_tuple_projection`.
        use crate::ccl::{ArithmeticKind, BinOpKind};
        let int = Type::Base(BaseType::Int);
        let pair_ty = Type::Tuple(vec![int.clone(), int.clone()]);
        let udf_ty = fn_ty(pair_ty.clone(), int.clone());

        // __pair.0: Apply(argument: Var("__pair"), function: Proj(0))
        let proj0 = TypedExpr::new(TypedExprNode::Proj(ProjKey::Index(0)))
            .with_ty(fn_ty(pair_ty.clone(), int.clone()));
        let pair_proj0 = TypedExpr::new(TypedExprNode::Apply {
            argument: Box::new(TypedExpr::var("__pair").with_ty(pair_ty.clone())),
            function: Box::new(proj0.duplicate()),
        })
        .with_ty(int.clone());

        // __pair.1: Apply(argument: Var("__pair"), function: Proj(1))
        let proj1 = TypedExpr::new(TypedExprNode::Proj(ProjKey::Index(1)))
            .with_ty(fn_ty(pair_ty.clone(), int.clone()));
        let pair_proj1 = TypedExpr::new(TypedExprNode::Apply {
            argument: Box::new(TypedExpr::var("__pair").with_ty(pair_ty.clone())),
            function: Box::new(proj1.duplicate()),
        })
        .with_ty(int.clone());

        // body: __pair.0 + __pair.1
        let body = TypedExpr::new(TypedExprNode::BinOp {
            left: Box::new(pair_proj0),
            op: BinOpKind::Arithmetic(ArithmeticKind::Add),
            right: Box::new(pair_proj1),
            obligation: Default::default(),
        })
        .with_ty(int.clone());

        // λ __pair → body
        let lambda = TypedExpr::lambda("__pair", Occurrence::mint(), pair_ty.clone(), body)
            .with_ty(udf_ty.clone());

        // arg: Tuple(Lit(1), Lit(2))
        let lit1 = TypedExpr::lit(Lit::int(1)).with_ty(int.clone());
        let lit2 = TypedExpr::lit(Lit::int(2)).with_ty(int.clone());
        let arg =
            TypedExpr::tuple(vec![lit1.duplicate(), lit2.duplicate()]).with_ty(pair_ty.clone());

        // call: Apply(argument: arg, function: Var("add"))
        let call = TypedExpr::new(TypedExprNode::Apply {
            argument: Box::new(arg.duplicate()),
            function: Box::new(TypedExpr::var("add").with_ty(udf_ty)),
        })
        .with_ty(int.clone());

        let expr = TypedExpr::let_bind("add", Occurrence::mint(), lambda, call);
        let result = inline_compute_lambdas(expr);

        // Expected: 1 + 2 — a projection of the tuple the parameter takes reads its
        // component.
        let expected = TypedExpr::new(TypedExprNode::BinOp {
            left: Box::new(lit1),
            op: BinOpKind::Arithmetic(ArithmeticKind::Add),
            right: Box::new(lit2),
            obligation: Default::default(),
        })
        .with_ty(int);
        assert_eq!(result, expected);
    }

    /// A floated binder is renamed, so the callee's binder of the same name does not capture
    /// its reads: a specialization clone's argument and another clone's body spell one name
    /// (`beta_reduce`).
    #[test]
    fn a_floated_binder_is_not_captured_by_the_body_s_binder_of_its_name() {
        // let add = λ p → let a = 1 in p.0 + a in add(let a = 2 in (a, 3))
        use crate::ccl::{ArithmeticKind, BinOpKind};
        let int = Type::Base(BaseType::Int);
        let pair_ty = Type::Tuple(vec![int.clone(), int.clone()]);
        let udf_ty = fn_ty(pair_ty.clone(), int.clone());
        let lit = |n: i64| TypedExpr::lit(Lit::int(n)).with_ty(int.clone());
        let first = |pair: TypedExpr| {
            TypedExpr::new(TypedExprNode::Apply {
                argument: Box::new(pair),
                function: Box::new(
                    TypedExpr::new(TypedExprNode::Proj(ProjKey::Index(0)))
                        .with_ty(fn_ty(pair_ty.clone(), int.clone())),
                ),
            })
            .with_ty(int.clone())
        };
        let sum = TypedExpr::binop(
            first(TypedExpr::var("p").with_ty(pair_ty.clone())),
            BinOpKind::Arithmetic(ArithmeticKind::Add),
            TypedExpr::var("a").with_ty(int.clone()),
        )
        .with_ty(int.clone());
        let lambda = TypedExpr::lambda(
            "p",
            Occurrence::mint(),
            pair_ty.clone(),
            TypedExpr::let_bind("a", Occurrence::mint(), lit(1), sum),
        )
        .with_ty(udf_ty.clone());
        let argument = TypedExpr::let_bind(
            "a",
            Occurrence::mint(),
            lit(2),
            TypedExpr::tuple(vec![TypedExpr::var("a").with_ty(int.clone()), lit(3)])
                .with_ty(pair_ty.clone()),
        );
        let call = TypedExpr::new(TypedExprNode::Apply {
            argument: Box::new(argument),
            function: Box::new(TypedExpr::var("add").with_ty(udf_ty)),
        })
        .with_ty(int.clone());

        let result =
            inline_compute_lambdas(TypedExpr::let_bind("add", Occurrence::mint(), lambda, call));

        let TypedExprNode::Let {
            binding: floated,
            body: callee,
            ..
        } = &result.node
        else {
            panic!("the argument's binding is floated out around the call, got {result:?}");
        };
        let TypedExprNode::Let {
            binding: own,
            body: inner,
            ..
        } = &callee.node
        else {
            panic!("the callee's own binding stays, got {callee:?}");
        };
        let expected = TypedExpr::binop(
            TypedExpr::var(floated.name.clone()).with_ty(int.clone()),
            BinOpKind::Arithmetic(ArithmeticKind::Add),
            TypedExpr::var(own.name.clone()).with_ty(int.clone()),
        )
        .with_ty(int);
        assert_alpha_eq(
            inner,
            &expected,
            "the component reads the floated binder, not the callee's",
        );
    }
}
