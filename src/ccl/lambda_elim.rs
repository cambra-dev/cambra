//! Lambda elimination pass for CCL.
//!
//! Rewrites all [`TypedExprNode::Lambda`] nodes in a CCL expression into a point-free
//! composition of primitive combinators, following the Cartesian Closed Category
//! (CCC) structure described in `docs/operational-semantics/lowering.md`.
//!
//! # Entry point
//!
//! [`run`] eliminates all lambdas and then simplifies to a fixed point.
//!
//! # Outside-in ordering
//!
//! Lambda elimination is applied **outside-in**: the outermost lambda is
//! handled before inner ones. This ordering is mandatory — an inner lambda
//! that captures a free variable of an outer lambda must be combined with it
//! via the nested-lambda rule. Eliminating inside-out would
//! treat a captured variable as a constant, which is incorrect.
//!
//! # Primitive combinators
//!
//! The output uses [`TypedExprNode::Builtin`] for primitive functions and
//! [`TypedExprNode::Proj`] for tuple/record projections:
//!
//! | Symbol | AST shape | Meaning |
//! |--------|-----------|---------|
//! | `id` | `Builtin(Id)` | identity morphism |
//! | `.0`, `.1`, … | `Proj(Index(n))` | tuple projection |
//! | `.field` | `Proj(Field(s))` | record field projection |
//! | `f ≫ g` | `Compose([f, g])` | left-to-right composition |
//! | `⟨f, g⟩` | `Apply(Tuple([f, g]), Builtin(Zip))` | product/fanout |
//! | `curry(f)` | `Apply(f, Builtin(Curry))` | curry |
//! | `const(c)` | `Apply(c, Builtin(Const))` | constant lift |
//! | `restrict` | `Builtin(Restrict)` | domain restriction |
//! | `apply` | `Builtin(Apply)` | function application as morphism |
//! | `map` | `Builtin(Map)` | post-composition |
//! | `sum`, `max` | `Builtin(Sum)`, `Builtin(Max)` | fold/reduce |
//! | `converse` | `Builtin(Converse)` | grouping by key |
//! | `uncurry(n)` | `Builtin(Uncurry(n))` | uncurry |
//! | `compose` | `Builtin(Compose)` | composition as first-class morphism |
//! | `add`/`sub`/… (and compares / logic) | `Builtin(BinOp(op))` for `op: BinOpKind` | binary scalar ops |
//! | `neg`, `not_fn` | `Builtin(Neg)`, `Builtin(NotFn)` | unary scalar ops |

use crate::ccl::Occurrence;
use crate::ccl::RecordEntry;
use crate::ccl::infer::solver::Closed;
use crate::ccl::subst::Subst;
use std::collections::BTreeSet;
use std::rc::Rc;

use crate::ccl::Duplicate;
use crate::ccl::ccl_utils::{
    apply_primitive, cast_target_refinement, flatten_trailing_value_case, is_free, refine_with,
    strip_refinements, synthesize_arm_predicate, typed_compose,
};
use crate::ccl::provenance;
use crate::ccl::simplify::simplify;
use crate::ccl::ty::FunKind;
use crate::ccl::{
    BaseType, BindingTransparency, Branch, Builtin, FieldKey, Lit, Name, Refinement, RefinementSet,
};
use crate::ccl::{Expr, Type, TypedExpr, TypedExprNode, symbolic::symbolic};

// ---------------------------------------------------------------------------
// Error type
// ---------------------------------------------------------------------------

/// A list literal in `e` with an element that reads `binder`: the read ([`first_read_of`]) and
/// the list, first in a pre-order walk.
fn list_element_reading(
    binder: &Name,
    e: &Expr,
) -> Option<(provenance::NodeId, provenance::NodeId)> {
    if let TypedExprNode::List(elements) = &e.node
        && let Some(read) = elements.iter().find_map(|x| first_read_of(binder, x))
    {
        return Some((read, e.node_id()));
    }
    let mut found = None;
    e.walk_children(|c| {
        if found.is_none() {
            found = list_element_reading(binder, c);
        }
    });
    found
}

/// The node of `e` that reads `param` first in a pre-order walk: a projection off it where
/// there is one, which is the occurrence a substituted read was built at, or the variable
/// itself.
fn first_read_of(param: &Name, e: &Expr) -> Option<provenance::NodeId> {
    let reads_param = |e: &Expr| matches!(&e.node, TypedExprNode::Var(n) if n == param);
    if let TypedExprNode::Apply { argument, function } = &e.node
        && reads_param(argument)
        && matches!(function.node, TypedExprNode::Proj(_))
    {
        return Some(e.node_id());
    }
    if reads_param(e) {
        return Some(e.node_id());
    }
    let mut found = None;
    e.walk_children(|c| {
        if found.is_none() {
            found = first_read_of(param, c);
        }
    });
    found
}

/// Errors that can occur during lambda elimination.
#[derive(Debug, Clone, PartialEq)]
pub enum LambdaElimError {
    /// A node kind inside a lambda body is not handled by the elimination rules.
    Unsupported(String),
    /// A list literal inside a lambda body has an element that reads the lambda's binder.
    /// A list literal's elements are constants (`docs/chl-spec.md`, "3.11 List, tuple, record
    /// literals"), and this one varies with the binder. `read` is the node that reads it and
    /// `list` the list literal, which `compile_program` resolves to the source span the
    /// refusal points at: the read's where lowering made it, and the list's otherwise.
    VaryingListElement {
        binder: Name,
        read: provenance::NodeId,
        list: provenance::NodeId,
    },
}

impl std::fmt::Display for LambdaElimError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unsupported(msg) => write!(f, "lambda elimination: unsupported: {msg}"),
            // A binder lowering minted (a loop body's accumulator record, a transaction's
            // snapshot) is no name a program wrote, so the refusal names only the user's own.
            // Its span still points at the read.
            Self::VaryingListElement { binder, .. } if binder.to_string().starts_with("__") => {
                write!(f, "a list element must be a constant, but this one varies")
            }
            Self::VaryingListElement { binder, .. } => write!(
                f,
                "a list element must be a constant, but this one varies with `{binder}`"
            ),
        }
    }
}

// ---------------------------------------------------------------------------
// Public entry point
// ---------------------------------------------------------------------------

/// Eliminate all [`TypedExprNode::Lambda`] nodes and simplify the result to a fixed point.
///
/// The input must be a well-formed, fully type-inferred CCL expression
/// (as produced by [`crate::ccl::infer::infer`]).
///
/// Returns `Ok(point_free_expr)` where the result contains no `Lambda` nodes.
pub fn run(expr: Expr) -> Result<Expr, LambdaElimError> {
    // Elimination builds a type per node, each closing or opening the binders it crosses,
    // so one memo serves every conversion of a shared predicate.
    crate::ccl::subst::with_conversion_memo(|| run_memoized(expr))
}

fn run_memoized(mut expr: Expr) -> Result<Expr, LambdaElimError> {
    compose_sum_generators(&mut expr);
    let mut ctx = ElimContext::over(&expr);
    let point_free = elim_lambdas(&mut ctx, expr)?;
    // Per design §6.3, lambda elimination **does not descend into refinement
    // predicates** — they stay as bare boolean expressions (over the implicit
    // `REFINEMENT_BINDER`) in their type slots. Compiling them is deferred to
    // planning, which wraps each in `λ 𝑒 → …`, `𝑒` fresh, and runs the full lambda-elim
    // → simplify (→ planning) sub-pipeline when a refined type is iterated
    // (`planning::compile_refinement_predicates`).
    let mut simplified = simplify(point_free);
    refuse_escaped_pair_witness(&simplified)?;
    // Elimination and simplification rebuild node types from surrounding term
    // structure; restore each `Cast`'s canonical split (`target` = born
    // refinements, `expr.ty` = value-refinements ∪ born on the rebuilt view) so the
    // post-pass typecheck's reconstruction matches the recorded type without
    // making the cast's refinements route-dependent.
    crate::ccl::ccl_utils::canonicalize_cast_types(&mut Closed::default(), &mut simplified);
    Ok(simplified)
}

/// Rewrite every generator over a sum, `λ k : σ → (k ▷ 𝑆) ▷ 𝑓` with `k` free in neither `𝑆`
/// nor `𝑓`, to `𝑆 ≫ 𝑓` (`src/ccl/design/optimization.md`, "A generator over a sum composes
/// with its source"). A generator whose key ranges over its source's own domain, where a
/// refinement reading a binding outside it narrows that domain, as a group's, composes the
/// same way.
///
/// Bottom-up, so a generator nested in another's element function is composed first.
///
/// A filtered generator is the lambda under a `Cast` whose refinement reads the key. One over
/// its source's own domain splits into the filtered source and the element function
/// ([`split_filtered_generator`]). The cast-wrapped arm of elimination compiles every other
/// filtered generator.
fn compose_sum_generators(expr: &mut Expr) {
    compose_generators_under(expr, &mut Scope::default());
}

/// The binders around a node that [`compose_sum_generators`] reaches.
#[derive(Default)]
struct Scope {
    /// The parameters of the enclosing lambdas, innermost last.
    lambdas: Vec<Name>,
    /// Every name in scope that is not a constant of the program: a lambda's parameter, a
    /// `match` arm's payload, which elimination makes a lambda's parameter, a `letrec` name, and
    /// a `let` under a lambda or one whose value reads a local name. A name not among them is
    /// bound by a `let` outside every lambda whose value reads only constants.
    local: Vec<Name>,
}

/// [`compose_sum_generators`] in `scope`.
fn compose_generators_under(expr: &mut Expr, scope: &mut Scope) {
    // A cast's lambda is walked through its children, so the cast binds its parameters.
    let lambda_params: Vec<Name> = match &expr.node {
        TypedExprNode::Lambda { params, .. } => params.iter().map(|p| p.name.clone()).collect(),
        TypedExprNode::Cast { value, .. } => match &value.node {
            TypedExprNode::Lambda { params, .. } => params.iter().map(|p| p.name.clone()).collect(),
            _ => Vec::new(),
        },
        _ => Vec::new(),
    };
    let (lambdas, local) = (scope.lambdas.len(), scope.local.len());
    scope.lambdas.extend(lambda_params.iter().cloned());
    // A cast's lambda is never visited as a node, so its parameters are added here; a
    // lambda's own are added again by `walk_bound_names`, which is harmless.
    scope.local.extend(lambda_params);
    // A `let` outside every lambda whose value reads no local name binds a constant of the
    // program. A `let` in a `match` arm that reads the arm's payload does not.
    let constant_let = scope.lambdas.is_empty()
        && match &expr.node {
            TypedExprNode::Let { bound_expr, .. } => crate::ccl::ccl_utils::free_names(bound_expr)
                .iter()
                .all(|name| !scope.local.contains(name)),
            _ => false,
        };
    if !constant_let {
        expr.walk_bound_names(|name| scope.local.push(name.clone()));
    }
    if let TypedExprNode::Cast { value, .. } = &mut expr.node
        && matches!(value.node, TypedExprNode::Lambda { .. })
    {
        value.walk_children_mut(|child| compose_generators_under(child, scope));
        scope.lambdas.truncate(lambdas);
        scope.local.truncate(local);
        split_filtered_generator(expr, scope);
        return;
    }
    expr.walk_children_mut(|child| compose_generators_under(child, scope));
    scope.lambdas.truncate(lambdas);
    scope.local.truncate(local);
    let TypedExprNode::Lambda { params, body } = &expr.node else {
        return;
    };
    let param = crate::ccl::one_param(params);
    // The key ranges over a witness only in a lambda that is itself a collection over one: a
    // sum's own, or the one an unboxed source projects (`σ₁(𝑐)`).
    let over_a_witness = matches!(
        param.ty.peel_refinements(),
        Type::WitnessRef(_) | Type::WitnessProjection(_)
    );
    let Some((source, _)) = indexed_source(param, body) else {
        return;
    };
    if !over_a_witness && !over_its_source(param, source) {
        return;
    }
    let _g = provenance::enter(
        expr.node_id(),
        "lambda_elim.compose_sum_generator",
        provenance::Nature::Machinery,
    );
    let TypedExprNode::Lambda { body, .. } = std::mem::replace(expr, Expr::lit(Lit::Unit)).node
    else {
        unreachable!("matched as a lambda above")
    };
    let TypedExprNode::Apply {
        argument: indexed,
        function: element,
    } = body.node
    else {
        unreachable!("matched as an application above")
    };
    let TypedExprNode::Apply {
        function: source, ..
    } = indexed.node
    else {
        unreachable!("matched as an application above")
    };
    // `typed_compose` takes the chain's kind from its head, so the composite is the
    // source's own sum with the element function's codomain.
    *expr = typed_compose(vec![*source, *element]);
}

/// Split a filtered generator over its source's own domain into the filtered source and the
/// element function:
/// `cast(λ k → (k ▷ 𝑆) ▷ 𝑓, {𝐷 | 𝑝} ⤇ 𝑉)  ⟹  cast(λ k → k ▷ 𝑆, {𝐷 | 𝑝} ⤇ 𝑊) ≫ 𝑓`, where `𝑊`
/// is `𝑆`'s value type (`src/ccl/design/optimization.md`, "A filtered generator over a group
/// composes with the group"). `scope` holds the binders around the generator.
///
/// The split applies where `𝑆` reads the parameter of the innermost enclosing lambda, and the
/// filter reads `𝑆` only at its own element, with a filter function that reads no name besides
/// the program's constants ([`Scope::local`]). Then elimination leaves the filtered source a read
/// of `𝑆` followed by `id ▷ map`, whose codomain carries the filter, and `simplify` composes it
/// with `𝑓` as it does `𝑆`. Each other generator is left whole:
/// - A filter reading a name that is not a constant would make the filtered source read the
///   enclosing value, a correlated site of its own. A filter reading `𝑆` other than at its own
///   element, as `x >= max(g)`, aggregates the whole source, which planning does not materialize
///   per value.
/// - A source bound outside the innermost lambda is paired with that lambda's parameter, so its
///   filtered source would be a correlated site too.
/// - An element reading no local name besides `𝑆`'s has no value for a strength to pair.
///   Planning compiles that generator as a per-group filter
///   (`src/ccl/planning/per_group_filter.rs`).
fn split_filtered_generator(expr: &mut Expr, scope: &Scope) {
    let TypedExprNode::Cast { value, target } = &expr.node else {
        return;
    };
    let TypedExprNode::Lambda { params, body } = &value.node else {
        return;
    };
    let param = crate::ccl::one_param(params);
    let Some((source, element)) = indexed_source(param, body) else {
        return;
    };
    if !over_its_source(param, source) {
        return;
    }
    let source_reads = crate::ccl::ccl_utils::free_names(source);
    let reads_the_innermost_binder = scope
        .lambdas
        .last()
        .is_some_and(|name| source_reads.contains(name));
    // Each refinement filters the source's value at its own element, and its filter function
    // reads no name besides the program's constants ([`Scope::local`]).
    let filter_reads_only_its_element = cast_target_refinement(target).is_some_and(|refinements| {
        refinements.iter().all(|r| {
            element_filter(&r.predicate, source).is_some_and(|filter| {
                crate::ccl::ccl_utils::free_names(filter)
                    .iter()
                    .all(|name| !scope.local.contains(name))
            })
        })
    });
    let element_reads_beyond_the_source = crate::ccl::ccl_utils::free_names(element)
        .iter()
        .any(|name| scope.local.contains(name) && !source_reads.contains(name));
    if !reads_the_innermost_binder
        || !filter_reads_only_its_element
        || !element_reads_beyond_the_source
    {
        return;
    }
    let TypedExprNode::Apply {
        argument: indexed, ..
    } = &body.node
    else {
        unreachable!("an indexed source is an application")
    };
    let held = indexed.ty.clone();
    debug_assert!(
        !crate::ccl::subst::type_free_vars(&held).contains(&param.name),
        "a source read at its own domain holds values whose type does not name the key: {held}"
    );
    let (Some(narrowed), Some(domain)) = (target.domain(), value.ty.domain()) else {
        return;
    };
    let lambda_ty = Type::fun_like(&value.ty, domain, held.clone());
    let target_ty = Type::fun_like(target, narrowed.clone(), held.clone());
    let cast_ty = Type::fun_like(&expr.ty, expr.ty.domain().unwrap_or(narrowed), held);
    let _g = provenance::enter(
        expr.node_id(),
        "lambda_elim.split_filtered_generator",
        provenance::Nature::Machinery,
    );
    let TypedExprNode::Cast { value, .. } = std::mem::take(expr).node else {
        unreachable!("matched as a cast above")
    };
    let TypedExprNode::Lambda { params, body } = value.node else {
        unreachable!("matched as a lambda above")
    };
    let TypedExprNode::Apply {
        argument: indexed,
        function: element,
    } = body.node
    else {
        unreachable!("matched as an application above")
    };
    let lambda = Expr::new(TypedExprNode::Lambda {
        params,
        body: indexed,
    })
    .with_ty(lambda_ty);
    let filtered = Expr::cast(lambda, target_ty).with_ty(cast_ty);
    *expr = typed_compose(vec![filtered, *element]);
}

/// The filter function `𝑞` of a filtered generator's refinement `__elem ▷ 𝑆 ▷ 𝑞`: `source` read
/// at the refinement's own element, then `𝑞`. `None` for any other predicate. A predicate that
/// reads the source any other way, as `max(g)` in `x >= max(g)`, aggregates the whole source, and
/// a filter of that kind is not one planning materializes per value.
fn element_filter<'a>(predicate: &'a Expr, source: &Expr) -> Option<&'a Expr> {
    let TypedExprNode::Apply {
        argument: indexed,
        function: filter,
    } = &predicate.node
    else {
        return None;
    };
    let TypedExprNode::Apply {
        argument: element,
        function: read,
    } = &indexed.node
    else {
        return None;
    };
    (matches!(&element.node, TypedExprNode::Var(name) if name.is_elem()) && same_read(read, source))
        .then_some(filter)
}

/// Whether `a` and `b` read the same collection: one variable, through the same fields, either
/// one possibly `unbox`ed.
fn same_read(a: &Expr, b: &Expr) -> bool {
    fn unboxed(e: &Expr) -> Option<&Expr> {
        match &e.node {
            TypedExprNode::Apply { argument, function }
                if crate::ccl::ccl_utils::is_builtin(function, Builtin::Unbox) =>
            {
                Some(argument.as_ref())
            }
            _ => None,
        }
    }
    if let Some(inner) = unboxed(a) {
        return same_read(inner, b);
    }
    if let Some(inner) = unboxed(b) {
        return same_read(a, inner);
    }
    match (&a.node, &b.node) {
        (TypedExprNode::Var(x), TypedExprNode::Var(y)) => x == y,
        (
            TypedExprNode::Apply {
                argument: a_arg,
                function: a_fn,
            },
            TypedExprNode::Apply {
                argument: b_arg,
                function: b_fn,
            },
        ) => match (&a_fn.node, &b_fn.node) {
            (TypedExprNode::Proj(x), TypedExprNode::Proj(y)) => x == y && same_read(a_arg, b_arg),
            _ => false,
        },
        _ => false,
    }
}

/// The source `𝑆` and the element function `𝑓` of a generator's body `(k ▷ 𝑆) ▷ 𝑓`, where `k`
/// is the generator's key and is free in neither `𝑆` nor `𝑓`.
fn indexed_source<'a>(
    param: &crate::ccl::expr::TypedBinding,
    body: &'a Expr,
) -> Option<(&'a Expr, &'a Expr)> {
    let TypedExprNode::Apply {
        argument: indexed,
        function: element,
    } = &body.node
    else {
        return None;
    };
    let TypedExprNode::Apply {
        argument: key,
        function: source,
    } = &indexed.node
    else {
        return None;
    };
    (matches!(&key.node, TypedExprNode::Var(k) if *k == param.name)
        && !is_free(&param.name, source)
        && !is_free(&param.name, element))
    .then_some((source, element))
}

/// Whether a generator's key `param` ranges over `source`'s own domain, a domain that a
/// refinement reading a binding outside it narrows, with `source` read rather than built.
///
/// A key over its source's own domain ranges over exactly the keys the source holds, so reading
/// the source at it is reading the source's values. The domain must be refined by a binding
/// outside the refinement, as a group's is by the group's key. Where a closed filter refines the
/// domain, the generator keeps the iterate-and-restrict site that elimination compiles.
///
/// The source must be read, not built: a variable or a field of one, as `g` or `r.a`. A source
/// the term builds, as a filtered comprehension reading the enclosing value, is a correlated site
/// planning compiles, and `simplify` leaves the composite it would make alone
/// (`simplify::a_generator_source`).
fn over_its_source(param: &crate::ccl::expr::TypedBinding, source: &Expr) -> bool {
    crate::ccl::ccl_utils::refinement_reads_its_scope(&param.ty)
        && source.ty.domain().is_some_and(|domain| domain == param.ty)
        && reads_a_collection(source)
}

/// Whether `source` reads a collection rather than building one: a variable, or a field of
/// one, `𝑟.𝑎`.
fn reads_a_collection(source: &Expr) -> bool {
    match &source.node {
        TypedExprNode::Var(_) => true,
        TypedExprNode::Apply { argument, function } => {
            matches!(function.node, TypedExprNode::Proj(_)) && reads_a_collection(argument)
        }
        _ => false,
    }
}

/// Refuse a `curry` whose pair still names a sum's witness once simplification has run
/// (`src/ccl/design/optimization.md`, "A pair naming a sum's witness is refused").
fn refuse_escaped_pair_witness(expr: &Expr) -> Result<(), LambdaElimError> {
    if let TypedExprNode::Apply { function, argument } = &expr.node
        && matches!(function.node, TypedExprNode::Builtin(Builtin::Curry))
        && !crate::ccl::ty::free_witness_refs(&argument.ty, &[]).is_empty()
    {
        return Err(LambdaElimError::Unsupported(format!(
            "a comprehension over a collection whose domain is a sum's witness reads its \
             enclosing scope, and pairing the enclosing value with the key needs a type that \
             binds the witness over the pair, which `{}` does not",
            argument.ty
        )));
    }
    let mut result = Ok(());
    expr.walk_children(|child| {
        if result.is_ok() {
            result = refuse_escaped_pair_witness(child);
        }
    });
    result
}

// ---------------------------------------------------------------------------
// Elimination context
// ---------------------------------------------------------------------------

/// Mutable state threaded through lambda elimination: the memo that lets a filter lifted
/// onto a pair be rebuilt once per shared predicate. The nested-lambda rule's `__pair`
/// binder needs no state, being minted from [`Name::pair`] with a fresh uid.
struct ElimContext {
    /// The rebuilds of filters lifted onto a pair, keyed by the pair's parameter and its
    /// bare product: one memo for the pass, so the occurrences of one filter that shared an
    /// `Rc` share its rebuild ([`crate::ccl::ccl_utils::PredMemo`]).
    pair_lifts: crate::ccl::ccl_utils::PredMemo<(Name, Type)>,
    /// What each binder's scope in the eliminated term reads, from one walk before elimination
    /// (`src/ccl/design/optimization.md`, "A closure captures what it reads").
    scopes: crate::ccl::free_names::ScopeReads,
}

impl ElimContext {
    /// A context with no scope's reads recorded: every capture is found by a walk.
    fn new() -> Self {
        Self {
            pair_lifts: crate::ccl::ccl_utils::PredMemo::new(),
            scopes: crate::ccl::free_names::ScopeReads::none(),
        }
    }

    /// A context for eliminating `expr`'s lambdas, with what each of its scopes reads.
    fn over(expr: &Expr) -> Self {
        Self {
            scopes: crate::ccl::free_names::ScopeReads::of(
                expr,
                crate::ccl::free_names::EVERY_READ,
            ),
            ..Self::new()
        }
    }

    /// The names `env` holds that `body`, the scope `binder` binds over, reads in its term or
    /// its types: [`Env::read_by`], answered from the recorded scopes where they hold `binder`.
    fn read_by(&self, env: &Env, binder: &Name, body: &Expr) -> BTreeSet<Name> {
        let Some(reads) = self.scopes.of_binder(binder) else {
            return env.read_by(body);
        };
        let held: BTreeSet<Name> = env
            .names()
            .filter(|n| reads.contains(*n))
            .cloned()
            .collect();
        debug_assert_eq!(
            held,
            env.read_by(body),
            "elimination reaches the scope of `{binder}` as the walk before it recorded it"
        );
        held
    }

    /// Whether `body`, the scope `binder` binds over, reads a name `env` holds, in its term or
    /// its types: [`Env::reads`], answered from the recorded scopes where they hold `binder`.
    fn reads(&self, env: &Env, binder: &Name, body: &Expr) -> bool {
        let Some(reads) = self.scopes.of_binder(binder) else {
            return env.reads(body);
        };
        let read = env.names().any(|n| reads.contains(n));
        debug_assert_eq!(
            read,
            env.reads(body),
            "elimination reaches the scope of `{binder}` as the walk before it recorded it"
        );
        read
    }

    /// A fresh `__pair` binder for the nested-lambda rule.
    fn fresh_pair_name(&mut self) -> Name {
        Name::pair()
    }
}

// ---------------------------------------------------------------------------
// The environment
// ---------------------------------------------------------------------------

/// A name in scope and the morphisms of the input that read it
/// (`src/ccl/design/optimization.md`, "Elimination against an environment").
struct Entry {
    name: Name,
    /// The read, first step first: projections, then the morphism a `let` bound or a
    /// history. Empty for the outermost lambda's parameter, which is the input itself.
    steps: Vec<Expr>,
    /// Whether the last step applies a history. A closure captures a history by the input
    /// before that step (`src/ccl/design/optimization.md`, "A closure captures what it
    /// reads").
    history: bool,
}

/// What a term is translated against: an input, and the names in scope with the morphisms of
/// that input that read them (`src/ccl/design/optimization.md`, "Elimination against an
/// environment").
#[derive(Clone)]
struct Env {
    /// The input's binder: the outermost lambda's parameter, or a fresh `__pair` inside a
    /// closure.
    binder: Name,
    /// The input's type.
    input: Type,
    /// The names in scope, in the order they were bound.
    entries: Vec<Rc<Entry>>,
    /// Each name's position in `entries`.
    index: std::collections::HashMap<Name, usize>,
}

impl Env {
    /// The environment of an outermost lambda's body: its parameter, read as the whole input.
    fn of_parameter(param: &Name, param_ty: &Type) -> Self {
        let mut env = Env {
            binder: param.clone(),
            input: param_ty.clone(),
            entries: Vec::new(),
            index: Default::default(),
        };
        env.push(Entry {
            name: param.clone(),
            steps: Vec::new(),
            history: false,
        });
        env
    }

    fn push(&mut self, entry: Entry) {
        self.index.insert(entry.name.clone(), self.entries.len());
        self.entries.push(Rc::new(entry));
    }

    /// This environment with only the names of `names`.
    fn restricted(&self, names: &BTreeSet<Name>) -> Self {
        let mut env = Env {
            binder: self.binder.clone(),
            input: self.input.clone(),
            entries: Vec::with_capacity(names.len()),
            index: Default::default(),
        };
        for e in self.entries.iter().filter(|e| names.contains(&e.name)) {
            env.index.insert(e.name.clone(), env.entries.len());
            env.entries.push(Rc::clone(e));
        }
        env
    }

    /// The names of `names` this environment holds.
    fn held(&self, names: impl IntoIterator<Item = Name>) -> BTreeSet<Name> {
        names.into_iter().filter(|n| self.holds(n)).collect()
    }

    /// This environment with `entry` added.
    fn with(&self, entry: Entry) -> Self {
        let mut env = self.clone();
        env.push(entry);
        env
    }

    fn holds(&self, name: &Name) -> bool {
        self.index.contains_key(name)
    }

    fn names(&self) -> impl Iterator<Item = &Name> {
        self.entries.iter().map(|e| &e.name)
    }

    fn entry(&self, name: &Name) -> &Entry {
        &self.entries[self.index[name]]
    }

    /// Whether `e` reads a name this environment holds, in its term or its types.
    fn reads(&self, e: &Expr) -> bool {
        crate::ccl::free_names::reads_any(self.names(), e, crate::ccl::free_names::EVERY_READ)
    }

    /// The names this environment holds that `e` reads, in its term or its types.
    fn read_by(&self, e: &Expr) -> BTreeSet<Name> {
        crate::ccl::free_names::among(self.names(), e, crate::ccl::free_names::EVERY_READ)
    }

    /// Whether `e`'s term reads a name this environment holds.
    fn reads_in_value(&self, e: &Expr) -> bool {
        crate::ccl::free_names::reads_any(self.names(), e, crate::ccl::free_names::VALUE_READS)
    }

    /// Whether `ty` reads a name this environment holds.
    fn reads_in_type(&self, ty: &Type) -> bool {
        crate::ccl::free_names::names_in_type(ty)
            .iter()
            .any(|n| self.holds(n))
    }

    /// The point-free read of `name`, a morphism of the input.
    fn read(&self, name: &Name) -> Expr {
        let steps: Vec<Expr> = self.entry(name).steps.iter().map(Expr::duplicate).collect();
        match steps.len() {
            0 => id().with_ty(Type::fun(self.input.clone(), self.input.clone())),
            1 => steps.into_iter().next().expect("one step"),
            _ => typed_compose(steps),
        }
    }

    /// `name`'s read applied to `base`, a term standing for the input.
    fn read_at(&self, base: &Expr, name: &Name) -> Expr {
        self.entry(name)
            .steps
            .iter()
            .fold(base.duplicate(), |at, step| {
                apply_step(at, step.duplicate())
            })
    }

    /// Each name of `names` this environment holds, read at `base`. Leaves out the binder read
    /// at the binder itself.
    fn reads_at(
        &self,
        base: &Expr,
        names: BTreeSet<Name>,
    ) -> std::collections::HashMap<Name, Expr> {
        let at_binder = matches!(&base.node, TypedExprNode::Var(b) if *b == self.binder);
        names
            .into_iter()
            .filter(|n| self.holds(n))
            .filter(|n| !(at_binder && *n == self.binder && self.entry(n).steps.is_empty()))
            .map(|n| {
                let read = self.read_at(base, &n);
                (n, read)
            })
            .collect()
    }

    /// The input as a term: its binder.
    fn binder_term(&self) -> Expr {
        Expr::var(&self.binder).with_ty(self.input.clone())
    }

    /// `ty` with each name this environment holds read at the input
    /// (`src/ccl/design/optimization.md`, "Types read the input").
    fn ty(&self, ty: &Type) -> Type {
        self.ty_at(&self.binder_term(), ty)
    }

    /// `ty` with each name this environment holds read at `base`.
    fn ty_at(&self, base: &Expr, ty: &Type) -> Type {
        let reads = self.reads_at(base, crate::ccl::free_names::names_in_type(ty));
        if reads.is_empty() {
            return ty.clone();
        }
        Subst::discharging(&reads, crate::ccl::Ids::Fresh).apply_type(ty)
    }

    /// A copy of the predicate term `e` with each name this environment holds read at `base`.
    fn predicate_at(&self, base: &Expr, e: &Expr) -> Expr {
        let reads = self.reads_at(base, crate::ccl::ccl_utils::free_names(e));
        if reads.is_empty() {
            return e.duplicate();
        }
        Subst::discharging(&reads, crate::ccl::Ids::Fresh).apply_expr(e)
    }

    /// `e` with each name this environment holds read at the input, in its term and its
    /// types.
    fn rewritten(&self, e: Expr) -> Expr {
        let reads = self.reads_at(&self.binder_term(), crate::ccl::ccl_utils::free_names(&e));
        if reads.is_empty() {
            return e;
        }
        Subst::discharge_env_in_place_in(&mut Closed::default(), e, &reads, crate::ccl::Ids::Fresh)
    }

    /// The type of a morphism of the input to values of `ty`.
    fn morphism_ty(&self, ty: &Type, fun_kind: &FunKind) -> Type {
        Type::fun_over(
            self.binder.clone(),
            self.input.clone(),
            self.ty(ty),
            fun_kind.clone(),
        )
    }
}

impl Env {
    /// The environment of a closure's body over `pair`, the pair of this environment's input and
    /// the closure's parameter `y`: each name read through `.0`, and `y` as `.1`.
    fn closure(&self, pair: &Name, pair_ty: &Type, y: &Name) -> Env {
        let first = projection_step(pair_ty, 0);
        let mut env = Env {
            binder: pair.clone(),
            input: pair_ty.clone(),
            entries: Vec::with_capacity(self.entries.len() + 1),
            index: Default::default(),
        };
        for e in &self.entries {
            let steps = std::iter::once(first.duplicate())
                .chain(e.steps.iter().map(Expr::duplicate))
                .collect();
            env.push(Entry {
                name: e.name.clone(),
                steps,
                history: e.history,
            });
        }
        env.push(Entry {
            name: y.clone(),
            steps: vec![projection_step(pair_ty, 1)],
            history: false,
        });
        env
    }
}

/// What a closure reads of the environment around it: an environment whose input holds the
/// captured values, and the morphism `𝑠` of the enclosing input that selects them, `None`
/// where they are the whole input (`src/ccl/design/optimization.md`, "A closure captures what
/// it reads").
struct Captured {
    env: Env,
    selection: Option<Expr>,
}

impl Captured {
    /// The whole input of `env`.
    fn whole(env: &Env) -> Self {
        Captured {
            env: env.clone(),
            selection: None,
        }
    }

    /// What a closure reading `reads` captures of `env`: the value of each name it reads, in
    /// the order `env` bound them, and for a history the input the history is a function of
    /// (`src/ccl/design/optimization.md`, "A closure captures what it reads"). A value whose
    /// read extends another captured value's is read through that value instead of captured
    /// beside it, so a closure that reads the input itself captures the whole input. `binder`
    /// names the captured values.
    ///
    /// Where one captured value's type reads the input, it would need the values it reads
    /// beside it, so the closure takes the whole input with the names it reads.
    fn of(env: &Env, reads: &BTreeSet<Name>, binder: Name, fun_kind: &FunKind) -> Self {
        let captured: Vec<&Rc<Entry>> = env
            .entries
            .iter()
            .filter(|e| reads.contains(&e.name))
            .collect();
        // Each capture's value: the read, less a history's own step.
        let base = |e: &Entry| -> Vec<Expr> {
            let n = e.steps.len() - usize::from(e.history);
            e.steps[..n].iter().map(Expr::duplicate).collect()
        };
        let key = |steps: &[Expr]| -> Vec<String> { steps.iter().map(symbolic).collect() };
        let values_of: Vec<(Vec<String>, Vec<Expr>)> = captured
            .iter()
            .map(|e| {
                let steps = base(e);
                (key(&steps), steps)
            })
            .collect();
        // The captured values: each value no other one is a prefix of, in the order `env`
        // bound them. A value that extends one of them is read through it.
        let mut bases: Vec<(Vec<String>, Vec<Expr>)> = Vec::new();
        for (k, steps) in &values_of {
            let extends_another = values_of
                .iter()
                .any(|(other, _)| other.len() < k.len() && k.starts_with(other));
            if !extends_another && !bases.iter().any(|(b, _)| b == k) {
                bases.push((k.clone(), steps.iter().map(Expr::duplicate).collect()));
            }
        }
        // Each capture's slot, and the steps that read it from there.
        let reads_from: Vec<(usize, Vec<Expr>)> = values_of
            .into_iter()
            .map(|(k, steps)| {
                let slot = bases
                    .iter()
                    .position(|(b, _)| k.starts_with(b))
                    .expect("every captured value extends a base");
                let rest = steps.into_iter().skip(bases[slot].0.len()).collect();
                (slot, rest)
            })
            .collect();
        let reads_of: Vec<Expr> = bases
            .into_iter()
            .map(|(_, steps)| match steps.len() {
                0 => id().with_ty(Type::fun(env.input.clone(), env.input.clone())),
                1 => steps.into_iter().next().expect("one step"),
                _ => typed_compose(steps),
            })
            .collect();
        let whole = || Captured::whole(&env.restricted(reads));
        if reads_of
            .iter()
            .any(|r| crate::ccl::subst::is_dependent(&r.ty))
        {
            return whole();
        }
        if selects_whole_input(&reads_of, &env.input) {
            return whole();
        }
        let values: Vec<Type> = reads_of
            .iter()
            .map(|r| r.ty.codomain().unwrap_or(Type::Hole))
            .collect();
        let input = match values.as_slice() {
            [only] => only.clone(),
            _ => Type::Tuple(values.clone()),
        };
        let mut captures = Env {
            binder,
            input: input.clone(),
            entries: Vec::with_capacity(captured.len()),
            index: Default::default(),
        };
        for (e, (slot, rest)) in captured.iter().zip(reads_from) {
            let mut steps = match values.len() {
                1 => Vec::new(),
                _ => vec![projection_step(&input, slot)],
            };
            steps.extend(rest);
            if e.history {
                steps.push(e.steps.last().expect("a history's read").duplicate());
            }
            captures.push(Entry {
                name: e.name.clone(),
                steps,
                history: e.history,
            });
        }
        let selection = match reads_of.len() {
            1 => reads_of.into_iter().next().expect("one read"),
            _ => zip_of(reads_of, fun_kind),
        };
        Captured {
            env: captures,
            selection: Some(selection),
        }
    }

    /// What a closure reading `reads` captures of `env` to pair with a value of type `bound`:
    /// [`Self::of`], or the whole input where `bound` reads a name `env` holds. The pair is
    /// then a dependent tuple, which only the zip `⟨id, 𝑚⟩` states where the closure is
    /// applied: a zip of a selection beside the value states no dependency
    /// (`src/ccl/design/optimization.md`, "Binding a value beside the input").
    fn beside(
        env: &Env,
        reads: &BTreeSet<Name>,
        bound: &Type,
        binder: Name,
        fun_kind: &FunKind,
    ) -> Self {
        if env.reads_in_type(bound) {
            return Captured::whole(&env.restricted(reads));
        }
        Captured::of(env, reads, binder, fun_kind)
    }

    /// `𝑠 ≫ curry(𝑔)`, typed `result_ty`, for a closure of type `closure_ty`.
    fn curried(self, g: Expr, closure_ty: &Type, fun_kind: &FunKind, result_ty: Type) -> Expr {
        match self.selection {
            None => curry_at(g, result_ty),
            Some(s) => {
                let curried = curry_at(g, self.env.morphism_ty(closure_ty, fun_kind));
                typed_compose(vec![s, curried]).with_ty(result_ty)
            }
        }
    }
}

/// Whether `reads`, zipped, is the identity on `input`: `id` alone, or each component of a
/// product in order.
fn selects_whole_input(reads: &[Expr], input: &Type) -> bool {
    if let [only] = reads
        && matches!(only.node, TypedExprNode::Builtin(Builtin::Id))
    {
        return true;
    }
    let arity = match input.peel_refinements() {
        Type::Tuple(ts) => ts.len(),
        Type::DepTuple(cs) => cs.len(),
        _ => return false,
    };
    reads.len() == arity
        && reads.iter().enumerate().all(
            |(i, r)| matches!(&r.node, TypedExprNode::Proj(crate::ccl::ops::ProjKey::Index(j)) if *j == i),
        )
}

/// `at ▷ step`, typed by `step`'s codomain at `at`.
fn apply_step(at: Expr, step: Expr) -> Expr {
    let ty = match step.ty.peel_refinements() {
        Type::Fun {
            binder, codomain, ..
        } => crate::ccl::subst::discharge_at_binder(binder, &at, codomain),
        _ => Type::Hole,
    };
    Expr::apply(at, step).with_ty(ty)
}

/// The projection `.index` out of `ty`, typed by [`Type::projection_type`].
fn projection_step(ty: &Type, index: usize) -> Expr {
    let projection_ty = ty
        .projection_type(index)
        .unwrap_or_else(|| panic!("a projection names a component of {ty}"));
    Expr::proj_index(index).with_ty(projection_ty)
}

// ---------------------------------------------------------------------------
// Primitive combinator constructors
// ---------------------------------------------------------------------------

/// Build [`Builtin::Id`]: the identity morphism.
pub(crate) fn id() -> Expr {
    Expr::builtin(Builtin::Id)
}

/// Build `f ≫ g`: left-to-right function composition.
pub(crate) fn compose(f: Expr, g: Expr) -> Expr {
    Expr::compose(vec![f, g])
}

/// The type of an operation applied to `operands` with result type `result`, stated over
/// the operation's own input (`src/ccl/design/type-inference.md`, "A chain names each
/// position").
///
/// `result` was written over the operand terms, `{Int | __elem == 𝑙 + 𝑟}` say. The
/// operation's input `𝑞` is the operands, so each occurrence of an operand term reads as
/// `𝑞`'s component, `(𝑞 : (Int, Int)) ⇒ {Int | __elem == 𝑞.0 + 𝑞.1}`: wherever the
/// operation runs, the component and the operand are one value. A single operand is `𝑞`
/// itself. A result that reads no operand is the plain function from the operands' type.
fn operation_type(operands: &[&Expr], input: &Type, result: &Type) -> Type {
    let q = Name::fresh("__args");
    let at = |i: usize, ty: &Type| -> Expr {
        let whole = Expr::var(&q).with_ty(input.clone());
        if operands.len() == 1 {
            return whole;
        }
        Expr::apply(
            whole,
            Expr::proj_index(i).with_ty(Type::fun(input.clone(), ty.clone())),
        )
        .with_ty(ty.clone())
    };
    fn abstract_operands(
        e: &mut Expr,
        operands: &[&Expr],
        at: &dyn Fn(usize, &Type) -> Expr,
        memo: &crate::ccl::ccl_utils::PredMemo<()>,
    ) -> bool {
        // A projection's domain distinguishes it from the same index at another product.
        fn projections<'a>(expr: &'a Expr, out: &mut Vec<&'a Type>) {
            if matches!(expr.node, TypedExprNode::Proj(_)) {
                out.push(&expr.ty);
            }
            expr.walk_children(|child| projections(child, out));
        }
        if let Some(i) = operands.iter().position(|o| {
            if !crate::ccl::eq_term_modulo_ty_slots(o, e) {
                return false;
            }
            let (mut left, mut right) = (Vec::new(), Vec::new());
            projections(o, &mut left);
            projections(e, &mut right);
            left.iter()
                .zip(&right)
                .all(|(a, b)| a.domain() == b.domain())
        }) {
            *e = at(i, &e.ty);
            return true;
        }
        let mut changed = false;
        // A quoted computation can read an operand in a cast's target or another type slot.
        e.walk_type_slots_mut(|ty| {
            changed |=
                crate::ccl::ccl_utils::walk_held_terms_mut(ty, memo, &(), &mut |pred, memo| {
                    abstract_operands(pred, operands, at, memo)
                });
        });
        e.walk_children_mut(|c| changed |= abstract_operands(c, operands, at, memo));
        changed
    }
    let mut stated = result.clone();
    let changed = crate::ccl::ccl_utils::walk_held_terms_mut(
        &mut stated,
        &crate::ccl::ccl_utils::PredMemo::default(),
        &(),
        &mut |pred, memo| abstract_operands(pred, operands, &at, memo),
    );
    if changed {
        Type::pi(q, input.clone(), stated)
    } else {
        Type::compute_fun_or_hole(input, result)
    }
}

/// Build a [`TypedExprNode::Tuple`] whose type is inferred from its elements.
///
/// Sets the node's type to the product of the element types, using
/// [`Type::Hole`] for any element whose type is not yet known. Via
/// [`Type::tuple`], so a zero-element tuple takes the one empty-product type
/// (`Unit`) rather than minting a second one.
pub(crate) fn typed_tuple(elts: Vec<Expr>) -> Expr {
    let ty = Type::tuple(elts.iter().map(|e| e.ty.clone()).collect());
    Expr::tuple(elts).with_ty(ty)
}

/// Build `⟨f, g⟩`: the product/fanout `zip(f, g)` using the [`Builtin::Zip`]
/// combinator.
///
/// Represented as `Apply { argument: Tuple([f, g]), function: Builtin(Zip) }`,
/// i.e. `(f, g) ▷ zip`.  Annotates all nodes with concrete types when available.
pub(crate) fn zip_pair(f: Expr, g: Expr, fun_kind: &FunKind) -> Expr {
    let result_ty = zip_pair_ty(&f, &g, fun_kind);
    let inner_tuple = typed_tuple(vec![f, g]);
    let zip_fn_ty = Type::compute_fun_or_hole(&inner_tuple.ty, &result_ty);
    let zip_var = Expr::builtin(Builtin::Zip).with_ty(zip_fn_ty);
    Expr::apply(inner_tuple, zip_var).with_ty(result_ty)
}

/// `(𝑓₀, …, 𝑓ₙ) ▷ zip` at `fun_kind`: [`zip_pair`] for two arms, which also types a dependent
/// pair; otherwise over the arms' shared domain, to the tuple of their codomains, under the
/// first binder an arm names.
pub(crate) fn zip_of(arms: Vec<Expr>, fun_kind: &FunKind) -> Expr {
    if arms.len() == 2 {
        let [f, g] = <[Expr; 2]>::try_from(arms).expect("two zip arms");
        return zip_pair(f, g, fun_kind);
    }
    let ty = arms
        .iter()
        .map(|a| match a.ty.peel_refinements() {
            Type::Fun {
                binder,
                domain,
                codomain,
                ..
            } => Some((
                binder.whole().cloned(),
                (**domain).clone(),
                (**codomain).clone(),
            )),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()
        .and_then(|typed| {
            let domain = typed.first()?.1.clone();
            let name = typed.iter().find_map(|(n, _, _)| n.clone());
            let codomain = Type::Tuple(typed.into_iter().map(|(_, _, c)| c).collect());
            Some(match name {
                Some(n) => Type::pi_kinded(n, domain, codomain, fun_kind.clone()),
                None => Type::Fun {
                    binder: crate::ccl::FunBinder::None,
                    fun_kind: fun_kind.clone(),
                    domain: Box::new(domain),
                    codomain: Box::new(codomain),
                    capabilities: crate::ccl::capabilities::Capabilities::none(),
                },
            })
        })
        .unwrap_or(Type::Hole);
    let tuple = typed_tuple(arms);
    let zip = Expr::builtin(Builtin::Zip).with_ty(Type::compute_fun_or_hole(&tuple.ty, &ty));
    Expr::apply(tuple, zip).with_ty(ty)
}

/// Build `f ▷ strength_over`: each input beside each value of the collection `f` gives for it,
/// under that value's key ([`Builtin::StrengthOver`]).
///
/// Represented as `Apply { argument: f, function: Builtin(StrengthOver) }`. The result takes
/// `f`'s binder and the caller's `fun_kind`, as [`zip_pair`] does, and holds `f`'s collection
/// over the same keys with `(𝑥, 𝑣)` for each value `𝑣`. Where `f` is not a function to a
/// collection the type is [`Type::Hole`].
pub(crate) fn strength_over(f: Expr, fun_kind: &FunKind) -> Expr {
    let result_ty = strength_over_ty(&f, None, fun_kind);
    let strength_ty = Type::compute_fun_or_hole(&f.ty, &result_ty);
    let strength = Expr::builtin(Builtin::StrengthOver).with_ty(strength_ty);
    Expr::apply(f, strength).with_ty(result_ty)
}

/// Build `(f, p) ▷ strength_over` ([`Builtin::StrengthOver`]): each input's `p`-part beside each
/// value of the collection `f` gives for it, under that value's key. The result's type is
/// [`strength_over`]'s with `p`'s codomain paired in place of the input.
pub(crate) fn strength_over_part(f: Expr, p: Expr, fun_kind: &FunKind) -> Expr {
    debug_assert_eq!(
        f.ty.domain(),
        p.ty.domain(),
        "a strength's part reads the input its collection does"
    );
    let paired =
        p.ty.codomain()
            .expect("the part a strength pairs is a function");
    let result_ty = strength_over_ty(&f, Some(paired), fun_kind);
    let operands_ty = Type::Tuple(vec![f.ty.clone(), p.ty.clone()]);
    let operands = Expr::tuple(vec![f, p]).with_ty(operands_ty);
    let strength_ty = Type::fun(operands.ty.clone(), result_ty.clone());
    let strength = Expr::builtin(Builtin::StrengthOver).with_ty(strength_ty);
    Expr::apply(operands, strength).with_ty(result_ty)
}

/// The type of [`strength_over`]: `f`'s function type with the collection its codomain names
/// replaced by the same collection holding `(𝑃, 𝑣)` for each value `𝑣`, where `𝑃` is `paired`,
/// or `f`'s domain `𝐴` without one.
fn strength_over_ty(f: &Expr, paired: Option<Type>, fun_kind: &FunKind) -> Type {
    let Type::Fun {
        binder,
        domain,
        codomain,
        ..
    } = f.ty.peel_refinements()
    else {
        return Type::Hole;
    };
    let (Some(keys), Some(values)) = (codomain.domain(), codomain.codomain()) else {
        return Type::Hole;
    };
    let paired = paired.unwrap_or_else(|| (**domain).clone());
    let strengthened = Type::fun_like(codomain, keys.clone(), Type::Tuple(vec![paired, values]));
    Type::Fun {
        binder: binder.clone(),
        fun_kind: fun_kind.clone(),
        domain: domain.clone(),
        codomain: Box::new(strengthened),
        capabilities: crate::ccl::capabilities::Capabilities::none(),
    }
}

/// The components of a pairing `⟨𝑓₀, 𝑓₁, …⟩ ▷ zip : (𝑎 : 𝐴) ⇒ 𝑇` as terms in its input's
/// binder: `𝑎 ▷ 𝑓ₖ`, or `𝑎` for an `id` component. `None` for any other term, and for a
/// pairing whose type names no binder for its input, which leaves nothing to state the
/// components in.
pub(crate) fn pairing_components(element: &Expr) -> Option<Vec<Expr>> {
    let Type::Fun {
        binder: crate::ccl::FunBinder::Whole(a),
        domain,
        ..
    } = element.ty.peel_refinements()
    else {
        return None;
    };
    let TypedExprNode::Apply { argument, function } = &element.node else {
        return None;
    };
    if !matches!(function.node, TypedExprNode::Builtin(Builtin::Zip)) {
        return None;
    }
    let TypedExprNode::Tuple(fs) = &argument.node else {
        return None;
    };
    let _g = provenance::enter(
        element.node_id(),
        "pairing.components",
        provenance::Nature::Machinery,
    );
    let input = Expr::var(a).with_ty((**domain).clone());
    Some(
        fs.iter()
            .map(|f| crate::ccl::ccl_utils::read_at(&mut Closed::default(), &input, f))
            .collect(),
    )
}

/// Build `curry(f)`: `f ▷ curry` = `Apply { argument: f, function: Builtin(Curry) }`.
///
/// Annotates the curry built-in with its type when `f` has a concrete function type.
/// Build `curry(f)`: `f ▷ curry` = `Apply { argument: f, function: Builtin(Curry) }`,
/// at a **declared** result type — what the curried form denotes, carried across
/// from the nested lambda it replaces.
///
/// Currying is denotation-preserving, so `curry(λ (x, y) → body)` is the same
/// `𝐴 ⇒ (𝐵 ⇒ 𝐶)` the nested `λ x → λ y → body` was, kinds included. Deriving the
/// two function types from `f`'s tuple domain instead would rebuild both bare: the
/// *inner* one is a group of a partition — a collection — and reading it as a
/// compute function strands the per-group aggregate that consumes it.
pub(crate) fn curry_at(f: Expr, curry_result: Type) -> Expr {
    let curry_fn_ty = Type::compute_fun_or_hole(&f.ty, &curry_result);
    let curry_var = Expr::builtin(Builtin::Curry).with_ty(curry_fn_ty);
    Expr::apply(f, curry_var).with_ty(curry_result)
}

/// Build `const(c)`: `c ▷ const` = `Apply { argument: c, function: Builtin(Const) }`.
///
/// Leaves the const built-in untyped; use the typed inline form in `elim_lambda`
/// when the result type (param domain) is known.
pub fn const_(c: Expr) -> Expr {
    Expr::apply(c, Expr::builtin(Builtin::Const))
}

// ---------------------------------------------------------------------------
// Substitution
// ---------------------------------------------------------------------------

/// Replace every free occurrence of `Var(name)` in `expr` with `replacement`.
///
/// A thin wrapper over the uniform engine's in-place mode
/// ([`Subst::discharge_in_place`]): one traversal over terms
/// *and* type slots, each predicate rebuilt as a fresh `Rc` with the engine's
/// memo re-pointing occurrences that shared one term so the rewrite is observed
/// uniformly, `Compose` types recomputed from the rewritten elements. Shadowing
/// stops the descent exactly as before (an inlined copy of a lambda can rebind
/// the same `Name`, so the discipline is still load-bearing); capture is
/// impossible under the Barendregt convention and the engine asserts it.
pub(crate) fn substitute(expr: Expr, name: &Name, replacement: &Expr) -> Expr {
    let mut expr = expr;
    Subst::discharge_in_place_in(&mut Closed::default(), &mut expr, name, replacement);
    expr
}

// ---------------------------------------------------------------------------
// Zip typing
// ---------------------------------------------------------------------------

/// Compute the type of `zip(f, g): A → (B, C)` from `f: A → B` and `g: A → C`.
///
/// Returns [`Type::Hole`] unless both arguments are functions, looking through refinements
/// ([`Type::peel_refinements`]); inference fills in the gap in that case. The pair's own type
/// carries no refinement: it is rebuilt from the operands' domain and codomains.
///
/// The domain is `f`'s, but the **kind is declared** rather than read off `f`: a zip of
/// morphism columns denotes what the lambda being eliminated denotes, and its first column
/// is routinely `id`, the unit of composition, which is a collection in no chain it heads
/// (`⟨id, xs ▷ const⟩ ≫ apply` is `xs`). Reading the kind off `id` is what flattens a
/// collection's columns to compute functions, exactly as it does at a compose head
/// ([`crate::ccl::simplify`]'s pairwise rewrite takes the chain's kind there for the same
/// reason). Every caller has the kind it is building at: an elimination arm has the
/// lambda's, a rewrite has the chain's.
///
/// **The binder, by contrast, is read off the operands.** A function type names a binder
/// exactly when its codomain references one, which is the rule [`elim_lambda_impl`] builds
/// its result type by, and the pair's codomain is the tuple of its operands'. Both operands
/// are morphisms over the one domain the pair shares, so either may be the dependent one: a
/// binder the second alone names still has a reference in the pair's codomain and so still
/// has to ride it. A caller holds a name and not that dependence, so declaring the binder
/// the way `fun_kind` is declared would make a Pi of every pair an elimination builds,
/// including the `⟨id, scrut ≫ variant_project(cᵢ)⟩` the outer-binder `Case` arm mints
/// from [`Type::fun`]. Where both operands name a binder, the names may differ: a chain
/// typed by [`crate::ccl::ccl_utils::chain_type`] binds a fresh position. Each codomain reads
/// its binder by index rather than by name, so the pair binds both under the first name.
///
/// Reading the binder off the first operand alone leaves an unnamed function whose codomain
/// references a binder, and [`crate::ccl::subst::open_codomain`] then has no binder to open
/// that reference at: it debug-asserts on the shape one line later in the `Apply` arm, and
/// returns the codomain unresolved where assertions are compiled out. A correlated filter
/// beside a correlated body produces that shape; the `debug_assert!` below rejects it where
/// the type is built rather than where it is read.
pub(crate) fn zip_pair_ty(f: &Expr, g: &Expr, fun_kind: &FunKind) -> Type {
    // A refinement on an operand states a fact about that operand, not about the pair.
    match (f.ty.peel_refinements(), g.ty.peel_refinements()) {
        (
            Type::Fun {
                binder,
                domain: a,
                codomain: b,
                ..
            },
            Type::Fun {
                binder: g_name,
                codomain: c,
                ..
            },
        ) => {
            // An eliminated lambda binds one parameter, so its type binds the input whole.
            let (name, g_name) = (&binder.whole().cloned(), &g_name.whole().cloned());
            // Each codomain reads its own binder by index, so two operands naming different
            // binders bind the one domain under two spellings, and the pair takes either.
            debug_assert!(
                [(name, b), (g_name, c)].iter().all(|(n, cod)| n
                    .as_ref()
                    .is_none_or(|n| !crate::ccl::subst::type_free_vars(cod).contains(n))),
                "a codomain closed over its binder also names it: {name:?} in {b}, {g_name:?} \
                 in {c}",
            );
            // **`⟨id, 𝑔⟩` with `𝑔` reading its input is a dependent pair.** Its first
            // component is the input, so `𝑔`'s codomain reads the first component:
            // `𝐴 ⇒ (𝑥 : 𝐴) × 𝐶(𝑥)`, the type of the pair a lambda over it is eliminated at
            // (`src/ccl/design/type-inference.md`, "4.8 Dependent tuples"). The first component
            // takes the domain `𝐴` rather than `id`'s codomain, which can read `id`'s own
            // binder: the function built here binds none, so that reference would dangle. A
            // lookup into a group-by at a per-row key builds this pair over a key and its group.
            if crate::ccl::ccl_utils::is_builtin(f, Builtin::Id)
                && let Some(x) = g_name
                && crate::ccl::subst::references_enclosing_function(c)
            {
                let second = crate::ccl::subst::open_codomain(&g.ty, c);
                return Type::Fun {
                    binder: crate::ccl::FunBinder::None,
                    fun_kind: fun_kind.clone(),
                    domain: a.clone(),
                    codomain: Box::new(Type::dep_tuple(vec![
                        (Some(x.clone()), *a.clone()),
                        (None, second),
                    ])),
                    capabilities: crate::ccl::capabilities::Capabilities::none(),
                };
            }
            let codomain = Type::Tuple(vec![*b.clone(), *c.clone()]);
            debug_assert!(
                name.is_some()
                    || g_name.is_some()
                    || !crate::ccl::subst::references_enclosing_function(&codomain),
                "a pair with no binder carries a codomain referencing one: the index has no \
                 binder to open at, so nothing downstream can resolve it",
            );
            match name.as_ref().or(g_name.as_ref()) {
                Some(n) => Type::pi_kinded(n.clone(), *a.clone(), codomain, fun_kind.clone()),
                None => Type::Fun {
                    binder: crate::ccl::FunBinder::None,
                    fun_kind: fun_kind.clone(),
                    domain: a.clone(),
                    codomain: Box::new(codomain),
                    capabilities: crate::ccl::capabilities::Capabilities::none(),
                },
            }
        }
        _ => Type::Hole,
    }
}

// ---------------------------------------------------------------------------
// Filter-pattern helpers
// ---------------------------------------------------------------------------

/// Return `true` if `body` is a two-branch Case matching the filter pattern:
/// `{ [guard → action, true → unit] }`.
///
/// Used by [`elim_lambdas_impl`] to detect `Compose([src, Lambda(x, filter_body)])`
/// and lower it to a restricted source composition instead of a plain lambda elimination.
///
/// **Shape constraint**: the body must be exactly a `Case` at the top level.
/// If the loop body has leading `Let` bindings (`let y = f(x) in Case { … }`),
/// the Case is nested under a `Let` and this function returns `false`, so the
/// loop compiles via the general path (correct but no `Restrict` operator).
/// A follow-up could peel leading `Let` nodes before the pattern check.
fn is_filter_case_body(body: &Expr) -> bool {
    if let TypedExprNode::Case {
        scrutinee: None,
        branches,
        ..
    } = &body.node
    {
        branches.len() == 2
            && branches.iter().all(|b| b.pattern.is_none())
            && matches!(&branches[1].guard.node, TypedExprNode::Lit(Lit::Bool(true)))
            && matches!(&branches[1].body.node, TypedExprNode::Lit(Lit::Unit))
    } else {
        false
    }
}

/// Extract `(guard, action)` from a two-branch filter-pattern Case body.
///
/// Panics if `body` is not a filter-pattern Case; call [`is_filter_case_body`] first.
fn extract_filter_case(body: Expr) -> (Expr, Expr) {
    if let TypedExprNode::Case { mut branches, .. } = body.node {
        let first = branches.remove(0);
        (first.guard, first.body)
    } else {
        panic!("extract_filter_case: expected a filter-pattern Case body")
    }
}

// ---------------------------------------------------------------------------
// Value-selecting Case compilation (the scalar C-form)
// ---------------------------------------------------------------------------

/// Returns `true` if `ty` (peeling outer refinements) is a *collection* — a
/// data/compute function or a conditional-collection Σ. A value-selecting `Case`
/// whose arms are collections takes the data-typed gate fan-out; a `Case`
/// returning a scalar / compute value takes the C-form below.
fn is_collection_result(ty: &Type) -> bool {
    matches!(ty.peel_refinements(), Type::Fun { .. })
}

/// Compile a guard-based **value-selecting** `Case` (a ternary or `if`/`elif`/
/// `else` that returns a scalar / compute value) to the **C-form**: a union of
/// gated one-shot lifts over the `UIntRange(1)` driver, extracted by
/// `final_or_default`.
///
/// ```text
/// Case{scrutinee: None, [g₀ → e₀; …; gₙ → eₙ]}   (gₙ is the exhaustive trailing `true`)
///   ⟹  (⧺ᵢ const(eᵢ) : {UIntRange(1) | π̂ᵢ} ⤇ V,  eₙ) ▷ final_or_default
/// ```
///
/// where `π̂ᵢ = gᵢ ∧ ¬⋁ⱼ<ᵢ gⱼ` ([`synthesize_arm_predicate`]). Each arm is a
/// constant lift of its value over a one-position driver whose domain is
/// *refined by the arm's first-match gate*. The gate is **constant in the
/// driver element** (see `src/interpreter/design-operators.md`): it does not
/// vary with the driver position, so the whole one-element domain survives (gate
/// holds) or is emptied (gate fails). The partition is exhaustive (the trailing
/// `true` guard), so exactly one arm survives and the union has one element;
/// `final_or_default`'s default `eₙ` is a type anchor for the empty case that
/// cannot occur. The outer type is the `Case`'s own value type `V`, unchanged,
/// so lambda_elim's type-preservation assertion holds.
fn build_value_case_cform(
    ctx: &mut ElimContext,
    branches: Vec<Branch>,
    result_ty: Type,
) -> Result<Expr, LambdaElimError> {
    // Exhaustiveness invariant: a value-selecting `Case` must be total (a
    // trailing `true` guard). `default_body` below becomes `final_or_default`'s
    // default, and the whole first-match/`final_or_default` argument is sound only
    // if the last arm is that unconditional fallback — a non-exhaustive `Case`
    // reaching here would silently return the last arm's value with its gate
    // false (an empty union → the wrong default). Lowering always appends the
    // `true` complement (a ternary's `else`); assert it at this boundary.
    debug_assert!(
        branches
            .last()
            .is_some_and(|b| matches!(&b.guard.node, TypedExprNode::Lit(Lit::Bool(true)))),
        "value-selecting Case must be exhaustive (trailing `true` guard)"
    );
    let bool_ty = Type::Base(BaseType::Bool);
    let driver_dom = Type::UIntRange(1);

    let mut prior_guards: Vec<Expr> = Vec::new();
    let mut arms: Vec<Expr> = Vec::new();
    let mut arm_domains: Vec<Type> = Vec::new();
    let mut default_body: Option<Expr> = None;

    // `final_or_default`'s default is the *last* branch's body, the one branch
    // whose body reaches the output twice; the rest move whole into their arms.
    let last = branches.len().saturating_sub(1);
    for (i, b) in branches.into_iter().enumerate() {
        let guard = elim_lambdas(ctx, b.guard)?;
        let body = elim_lambdas(ctx, b.body)?;
        // First-match gate π̂ᵢ, lifted to a constant-in-element predicate
        // `const(π̂ᵢ) : UIntRange(1) ⇒ Bool` over the driver. `synthesize_arm_predicate`
        // combines the (already point-free) guards with raw `and`/`not` nodes, so
        // eliminate once more to desugar those into applied-combinator form.
        let gate_value = elim_lambdas(ctx, synthesize_arm_predicate(&guard, &prior_guards))?;
        prior_guards.push(guard);
        let gate_fn = apply_primitive(
            gate_value,
            Builtin::Const,
            Type::fun(driver_dom.clone(), bool_ty.clone()),
        );
        // {UIntRange(1) | π̂ᵢ} — the gated one-shot driver domain. A trivially-true
        // gate (a leading `if True`) leaves the driver unrefined (always fires).
        let refined_dom = refine_with(driver_dom.clone(), &gate_fn);
        arm_domains.push(refined_dom.clone());
        if i == last {
            default_body = Some(body.duplicate());
        }
        // const(eᵢ) : {UIntRange(1) | π̂ᵢ} ⤇ V — lift the value over the gated driver.
        let arm = apply_primitive(
            body,
            Builtin::Const,
            Type::data_fun(refined_dom, result_ty.clone()),
        );
        arms.push(arm);
    }

    // A one-branch value `Case` denotes just that branch's value.
    let default_body = default_body.expect("value-selecting Case has at least one branch");
    if arms.len() == 1 {
        return Ok(default_body);
    }

    // Union domain = Variant({Index(i): {UIntRange(1)|π̂ᵢ}}) — the same tagged
    // union `emit_copair` produces, so op-conversion's `UnionOperator`
    // dispatches to the surviving arm.
    let union_dom = Type::variant(
        arm_domains
            .into_iter()
            .enumerate()
            .map(|(i, d)| (FieldKey::Index(i), d))
            .collect(),
    );
    let union_ty = Type::data_fun(union_dom, result_ty.clone());
    let union = Expr::copair(arms).with_ty(union_ty.clone());

    // (union, eₙ) ▷ final_or_default : V
    let tuple_ty = Type::Tuple(vec![union_ty, result_ty.clone()]);
    let arg = Expr::tuple(vec![union, default_body]).with_ty(tuple_ty);
    Ok(apply_primitive(arg, Builtin::FinalOrDefault, result_ty))
}

/// Compose one `Case` arm, declaring **both ends from the chain itself** rather
/// than from the enclosing `Case`.
///
/// A `Compose`'s type has to *equal* the composition of its elements, so taking
/// either end from the `Case` claims something the elements do not provide. Each
/// end has its own way of diverging:
///
/// - the **codomain**, because an arm's result can sit strictly below the arms'
///   join — `case a(v): v` over a scrutinee pinned to `` `a(1) `` yields the
///   singleton `{Int | __elem == 1}` where the join with a sibling `Int` arm is
///   plain `Int`. The widening belongs on the enclosing merge node, which is a
///   single node and so may record a supertype.
/// - the **domain**, because it is not the lambda's parameter type: when the
///   scrutinee *is* the parameter, the chain head is the projection, whose domain
///   is the arms' tag set ([`arms_variant`]).
///
/// The `Case`'s types serve only as fallbacks for a chain end that declares none.
fn arm_compose(
    chain: Vec<Expr>,
    fallback_dom: Type,
    joined_cod: &Type,
    fun_kind: &FunKind,
) -> Expr {
    let dom = chain
        .first()
        .and_then(|e| e.ty.domain())
        .unwrap_or(fallback_dom);
    let cod = chain
        .last()
        .and_then(|e| e.ty.codomain())
        .unwrap_or_else(|| joined_cod.clone());
    // The arms are columns of the *one* function being eliminated — their join
    // lands back on its domain — so each carries that function's kind rather than
    // asserting a collection. Stamping `Data` here contradicts the `const` that
    // lifts the same value, which is built from the eliminated lambda's kind.
    typed_compose(chain).with_ty(Type::Fun {
        binder: crate::ccl::FunBinder::None,
        fun_kind: fun_kind.clone(),
        domain: Box::new(dom),
        codomain: Box::new(cod),
        capabilities: crate::ccl::capabilities::Capabilities::none(),
    })
}

/// The variant the arms of a scrutinee-`Case` *consume*: every branch tag mapped to
/// that branch's payload-binder type.
///
/// This — not the scrutinee's own type — is the domain of each
/// `variant_project(cᵢ)`. A projection's declared domain must contain the tag it
/// projects, and the scrutinee's type need not: it is a width-*subtype* of the arms'
/// tag set, so it legitimately lacks tags some arm handles. Typing the projection
/// against the scrutinee then yields incoherent nodes like
/// ``variant_project(`b) : {`a{T}} ⇒ U`` — asking a variant with no `` `b `` arm for
/// its `` `b ``. Deriving the domain from the arms makes "contains the projected tag" true
/// by construction, and adjacency still holds, because `scrut_ty <: arms_variant` is
/// exactly what inference required (`emit_case`'s `require_sub`).
///
/// A nominal scrutinee's arms name constructors of its type, so the projections consume
/// that type, which the scrutinee already is (`src/ccl/design/nominal-types.md`, "After
/// inference"). Only its own refinement is peeled: one inside a type argument is what the
/// arms' binders read.
fn arms_variant(branches: &[Branch], scrut_ty: &Type) -> Type {
    if let nominal @ Type::Nominal(..) = scrut_ty.peel_refinements() {
        return nominal.clone();
    }
    let scrut_head = strip_refinements(scrut_ty);
    let mut tags: Vec<(FieldKey, Type)> = branches
        .iter()
        .filter_map(|b| b.pattern.as_ref())
        .map(|p| (FieldKey::Name(p.tag()), p.binding.ty.clone()))
        .collect();
    // Join in the scrutinee's own tags. Without a default arm this adds nothing —
    // the scrutinee's tags are a subset of the arms' (`emit_case`'s `require_sub`).
    // *With* one, the scrutinee may carry tags no arm names, and the projections
    // still have to accept it, so what they consume is the join of the arms' demand
    // and the scrutinee's type — exactly what the open variable `emit_case` relates
    // them both to coalesces to.
    if let Type::Variant(scrut_tags, _) = scrut_head {
        for (k, t) in scrut_tags {
            if !tags.iter().any(|(existing, _)| *existing == k) {
                tags.push((k, t));
            }
        }
    }
    tags.sort_by(|(a, _), (b, _)| a.cmp(b));
    Type::variant(tags)
}

/// Compile a **scalar** scrutinee-`Case` (`match` in value position, no enclosing
/// lambda) to the C-form: gated one-shot lifts, unioned, then collapsed.
///
/// The same shape [`build_value_case_cform`] produces for a guard-`Case`, with the
/// boolean gate replaced by the tag projection:
///
/// ```text
/// guard:  ⧺ᵢ ( iterate ▷ restrict(π̂ᵢ)            ≫ const(eᵢ) ) ▷ final_or_default(…, eₙ)
/// tag:    ⧺ᵢ ( iterate ▷ const(𝑠) ≫ variant_project(cᵢ) ≫ eᵢ ) ▷ final_or_default
/// ```
///
/// Three things follow from lifting onto the synthetic one-shot driver rather than
/// applying the arms to the scrutinee:
///
/// - **The scrutinee enters by `const`**, exactly as the guard form's arm *values*
///   do. Planning prepends an `iterate` to the union (it is an iteration source),
///   and that `iterate` takes no input — which is why the earlier eta-expansion
///   `𝑠 ▷ (λ __scrut → match __scrut { … })` could not work: it made the union's
///   domain the scrutinee's, so the scrutinee had to be *fed* to the `iterate`.
///   With several tagged arms, a scrutinee that is not a variable is bound to one
///   first, `let 𝑠 = scrut in …`, so the arms read one computation of it.
/// - **No first-match predicate is synthesised.** Disjointness is structural here:
///   `variant_project(cᵢ)` is empty on any position not carrying `cᵢ`, so the arms
///   partition the driver without a gate. (Once an arm may carry *both* a tag and a
///   guard, the gate returns — but complemented only against prior arms sharing its
///   tag, not all prior arms.)
/// - **The collapse needs no default.** The arms cover every tag the scrutinee can
///   carry, so exactly one position survives and `final_or_default` is applied to
///   the bare stream. The guard form's default is its trailing `true` arm's value;
///   a tag partition has no such arm, and inventing a value would mean silently
///   returning it if this totality argument were ever wrong.
fn build_scrutinee_case_cform(
    ctx: &mut ElimContext,
    scrut: Expr,
    branches: Vec<Branch>,
    result_ty: Type,
) -> Result<Expr, LambdaElimError> {
    let mut scrut = elim_lambdas(ctx, scrut)?;
    let scrut_ty = scrut.ty.clone();
    let driver_dom = Type::UIntRange(1);

    // A trailing tag-less branch is the **default arm**. It needs no tag-complement
    // predicate: it fires exactly when no tagged arm matched, which is precisely the
    // empty-stream case `final_or_default` already handles — so it becomes that
    // operator's default rather than an arm of the union.
    let mut branches = branches;
    let default_arm = match branches.last() {
        Some(b) if b.pattern.is_none() => branches.pop().map(|b| b.body),
        _ => None,
    };
    // Every tagged arm reads the scrutinee, which is computed once: with several, a scrutinee
    // that is not a variable is bound to one, `let 𝑠 = scrut in …`, as in a lambda's scrutinee
    // `Case` ([`elim_lambda`]).
    let shared = (branches.len() > 1 && !matches!(scrut.node, TypedExprNode::Var(_))).then(|| {
        let s = Name::scrutinee();
        let read = Expr::var(&s).with_ty(scrut_ty.clone());
        (s, std::mem::replace(&mut scrut, read))
    });
    // const(𝑠) : UIntRange(1) ⤇ Union — the scrutinee as a one-element stream, so
    // every arm reads it by composition instead of being applied to it.
    let scrut_stream = apply_primitive(
        scrut,
        Builtin::Const,
        Type::data_fun(driver_dom.clone(), scrut_ty.clone()),
    );
    // What the arms consume: the projections' shared domain.
    let consumed = arms_variant(&branches, &scrut_ty);
    let mut arms: Vec<Expr> = Vec::with_capacity(branches.len());
    for br in branches {
        debug_assert!(
            matches!(&br.guard.node, TypedExprNode::Lit(Lit::Bool(true))),
            "scrutinee-Case branch carries a non-trivial guard; tag dispatch does \
             not thread guards yet"
        );
        let pat = br
            .pattern
            .expect("guarded: scrutinee-Case branches all bind a pattern");
        let payload_ty = pat.binding.ty.clone();
        let vp = Expr::builtin(Builtin::VariantProject(FieldKey::Name(pat.tag())))
            .with_ty(Type::fun(consumed.clone(), payload_ty.clone()));
        // eᵢ as a point-free morphism `Pᵢ ⇒ Vᵢ`, reading the projected payload.
        // `elim_lambda` abstracts the binder and leaves the walk to its caller.
        // An arm not mentioning its payload binder takes a `const` rule, which
        // lifts the body whole, and operator conversion refuses a `BinOp` or a
        // nested `Lambda` inside a lifted value.
        let arm_fn = elim_lambda(ctx, &pat.binding.name, &payload_ty, br.body)?;
        let arm_fn = elim_lambdas(ctx, arm_fn)?;
        arms.push(arm_compose(
            vec![scrut_stream.duplicate(), vp, arm_fn],
            driver_dom.clone(),
            &result_ty,
            // A value-position scrutinee case reads a one-element *stream* driver
            // (`scrut_stream`), so these arms really are collections.
            &FunKind::Data(None),
        ));
    }

    // The arms' static domains are identical (the driver); they are disjoint at
    // *runtime* by tag, exactly as the in-lambda fan-out's arms are disjoint by
    // first-match despite sharing one static domain.
    let union_dom = Type::variant(
        (0..arms.len())
            .map(|i| (FieldKey::Index(i), driver_dom.clone()))
            .collect(),
    );
    // A single arm needs no union: it already *is* the whole partition. Iteration
    // does not come from the union either way — `final_or_default`'s stream argument
    // is itself an iteration site, so planning materializes the driver there.
    let union_ty = Type::data_fun(union_dom, result_ty.clone());
    let stream = match arms.len() {
        0 => unreachable!("a scrutinee-Case has at least one branch"),
        1 => arms.pop().expect("len == 1"),
        _ => Expr::copair(arms).with_ty(union_ty),
    };
    let value = match default_arm {
        // `(union, e_default) ▷ final_or_default` — the tuple form, exactly as the
        // guard C-form uses for its trailing `true` arm.
        Some(body) => {
            let default = elim_lambdas(ctx, body)?;
            let stream_ty = stream.ty.clone();
            let tuple_ty = Type::Tuple(vec![stream_ty, result_ty.clone()]);
            let arg = Expr::tuple(vec![stream, default]).with_ty(tuple_ty);
            apply_primitive(arg, Builtin::FinalOrDefault, result_ty.clone())
        }
        // No default arm: the tagged arms cover every tag the scrutinee can carry,
        // so the union is never empty and the bare-stream form applies.
        None => apply_primitive(stream, Builtin::FinalOrDefault, result_ty.clone()),
    };
    Ok(match shared {
        Some((s, scrut)) => Expr::let_bind(s, Occurrence::mint(), scrut, value).with_ty(result_ty),
        None => value,
    })
}

// ---------------------------------------------------------------------------
// Core: elim_lambda
// ---------------------------------------------------------------------------

/// Eliminate `param` from `body`: translate `body` against the environment that holds only
/// `param` ([`Env::of_parameter`]), eliminating along the way every nested lambda that reads a
/// name the environment holds. A nested lambda that reads none stays a lambda, under `const`.
///
/// `param_ty` is the type of the lambda parameter being eliminated. It is used
/// to set [`TypedExpr::ty`] on every new expression created, so that the
/// post-elimination type-inference pass has concrete type anchors to work from.
///
/// **Precondition**: `body` must not itself be the lambda being eliminated —
/// i.e. this function is called on the body of a `Lambda { param, body, .. }`.
///
/// The function this builds is a **morphism** out of `param`, and it carries the
/// [`FunKind`] of the lambda being eliminated. Elimination is denotation-
/// preserving, so the point-free form of a collection is that same collection;
/// and every sub-morphism the recursion produces abstracts the *same* binder over
/// the *same* domain, so each is a column of that one collection and shares its
/// kind. Letting a rebuild flatten them to `Compute` is what would make a
/// comprehension's own sub-morphisms read as compute functions.
///
/// `Compute` is therefore the default only at an entry point with no enclosing
/// function to inherit from — the kind of a bare `λ`.
fn elim_lambda(
    ctx: &mut ElimContext,
    param: &Name,
    param_ty: &Type,
    body: Expr,
) -> Result<Expr, LambdaElimError> {
    elim_lambda_kinded(ctx, param, param_ty, body, FunKind::Compute)
}

/// [`elim_lambda`] at a declared [`FunKind`] — see its note on why the default
/// is `Compute` and when it is not right.
fn elim_lambda_kinded(
    ctx: &mut ElimContext,
    param: &Name,
    param_ty: &Type,
    body: Expr,
    fun_kind: FunKind,
) -> Result<Expr, LambdaElimError> {
    elim_in(ctx, &Env::of_parameter(param, param_ty), body, fun_kind)
}

/// Translate `body` against `env`, to a morphism of its input of kind `fun_kind`.
fn elim_in(
    ctx: &mut ElimContext,
    env: &Env,
    body: Expr,
    fun_kind: FunKind,
) -> Result<Expr, LambdaElimError> {
    crate::util::ensure_sufficient_stack(|| elim_lambda_impl(ctx, env, body, fun_kind))
}

/// Whether a value of type `ty` holds a collection whose domain reads a name `env` holds. A
/// refinement on a collection's domain decides which entries the collection has, a
/// comprehension's filter or a group-by key's membership say, so a body of that type varies
/// with the name and is not constant in it (`src/ccl/design/type-inference.md`, "A refinement
/// on a collection's domain is data").
///
/// The walk reaches every collection the value holds: the rows of a collection, the
/// components of a tuple, record or variant, and a history's function. A compute function's
/// type does not say whether a collection in its result is one it builds, so the walk stops
/// there and [`builds_domain_reading`] reads its term. A refinement on a value is a fact about
/// it, so its predicate is not read. A binder of `ty` that shadows a name `env` holds ends the
/// walk below it. A group-by family stays Pi-constant because a group's domain reads the
/// group's key, a binder of the type, rather than a name `env` holds.
fn reads_in_collection_domain(env: &Env, ty: &Type) -> bool {
    match ty {
        Type::Refinement(inner, _) | Type::BoundedHole(inner) => {
            reads_in_collection_domain(env, inner)
        }
        Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            ..
        } => {
            let data = match fun_kind {
                FunKind::Data(..) => true,
                FunKind::Compute => false,
                FunKind::Var(v) => v.resolved().is_data(),
            };
            data && (env.reads_in_type(domain)
                || (!env.names().any(|n| binder.binds(n))
                    && reads_in_collection_domain(env, codomain)))
        }
        Type::Tuple(ts) | Type::OpenTuple(ts) => {
            ts.iter().any(|t| reads_in_collection_domain(env, t))
        }
        Type::DepTuple(components) => {
            for (name, t) in components {
                if reads_in_collection_domain(env, t) {
                    return true;
                }
                if name.as_ref().is_some_and(|n| env.holds(n)) {
                    return false;
                }
            }
            false
        }
        Type::Record(fields) => fields
            .iter()
            .any(|(_, t)| reads_in_collection_domain(env, t)),
        Type::Variant(arms, _) => arms
            .iter()
            .any(|(_, t)| reads_in_collection_domain(env, t)),
        Type::History { function, .. } => reads_in_collection_domain(env, function),
        Type::Nominal(_, args) => args.iter().any(|t| reads_in_collection_domain(env, t)),
        // A family's body is a type per value of its binders, read as a codomain is.
        Type::Family { binders, body } => {
            !binders
                .iter()
                .any(|(n, _)| n.as_ref().is_some_and(|n| env.holds(n)))
                && reads_in_collection_domain(env, body)
        }
        Type::Split { input, output } => {
            reads_in_collection_domain(env, input) || reads_in_collection_domain(env, output)
        }
        Type::Base(_)
        | Type::UIntRange(_)
        | Type::Hole
        | Type::SharedHole(_)
        | Type::Infer(_)
        | Type::DataSource(_)
        | Type::Undetermined(_)
        | Type::ChanDom(..)
        | Type::Txn(_)
        | Type::WitnessRef(_)
        // A key type, not a collection: a domain it stands in is read through
        // `type_free_vars` in the `Fun` arm above.
        | Type::WitnessProjection(_)
        | Type::Param(_)
        | Type::BarrierHole(_)
        | Type::FamilyApp(_)
        | Type::Poly(_) => false,
    }
}

/// Whether `expr` builds a collection whose domain reads a name `env` holds: a cast strictly
/// inside it whose target narrows by the name, or a data lambda whose binder's type does. These
/// are where a term defines a collection's domain, so a body holding one varies with the name
/// whatever its own type says (`src/ccl/design/type-inference.md`, "A refinement on a collection's domain is
/// data"). A compute function that builds such a collection is one: its type cannot tell the
/// collection from one it takes as its argument and returns, but its term can. A filter's cast
/// is a refined lambda here once an enclosing elimination has rewritten it
/// (`refine_filtering_casts`), which is why a binder counts as well as a cast.
///
/// A comprehension's binder ranges over the keys of the source it iterates, so the refinements
/// that source's domain carries are restated rather than built ([`source_refinements`]); only
/// the ones beyond them, its own filters, count. A compute lambda's binder type is what it
/// takes, so it does not count, and neither does a cast that is `expr` itself, which is a
/// lambda's result and has its own arm. A predicate reads a name where its terms do: the types
/// its subterms carry restate the domain they range over.
fn builds_domain_reading(env: &Env, expr: &Expr) -> bool {
    // The refinements on `domain` that narrow by a name `env` holds, less those `restated`
    // carries.
    fn narrows_by(env: &Env, domain: &Type, restated: &[Refinement]) -> bool {
        let Type::Refinement(_, refinements) = domain else {
            return false;
        };
        refinements
            .iter()
            .any(|r| env.reads_in_value(&r.predicate) && !restated.contains(r))
    }
    fn inside(env: &Env, e: &Expr) -> bool {
        let here = match &e.node {
            TypedExprNode::Cast { target, .. } => {
                target.domain().is_some_and(|d| narrows_by(env, &d, &[]))
            }
            TypedExprNode::Lambda { params, body } => {
                let binding = crate::ccl::one_param(params);
                matches!(
                    e.ty.peel_refinements(),
                    Type::Fun {
                        fun_kind: FunKind::Data(..),
                        ..
                    }
                ) && narrows_by(env, &binding.ty, &source_refinements(&binding.name, body))
            }
            _ => false,
        };
        here || e.any_child(|c| inside(env, c))
    }
    expr.any_child(|c| inside(env, c))
}

/// The refinements on the domains of the collections `body` reads at `binder`: the sources a
/// comprehension over `binder` iterates, `binder ▷ source`.
fn source_refinements(binder: &Name, body: &Expr) -> Vec<Refinement> {
    fn go(binder: &Name, e: &Expr, out: &mut Vec<Refinement>) {
        if let TypedExprNode::Apply { argument, function } = &e.node
            && matches!(&argument.node, TypedExprNode::Var(n) if n == binder)
            && let Some(Type::Refinement(_, refinements)) = function.ty.domain()
        {
            out.extend(refinements.iter().cloned());
        }
        e.walk_children(|c| go(binder, c, out));
    }
    let mut out = Vec::new();
    go(binder, body, &mut out);
    out
}

/// Rewrite each cast-wrapped lambda under `expr` whose narrowing reads a name `env` holds to
/// the refined lambda it denotes ([`refined_lambda`]). Answers whether any was rewritten.
///
/// A cast that is a lambda's whole body stays: it is that lambda's result, a dependent
/// collection the cast arm eliminates when it reaches the lambda, and `groupby`'s partition
/// `λ __gb_k → cast(…)` is that shape.
fn refine_filtering_casts(env: &Env, expr: &mut Expr) -> bool {
    let mut rewrote = false;
    if let TypedExprNode::Cast { value, target } = &expr.node
        && matches!(value.node, TypedExprNode::Lambda { .. })
        && cast_target_refinement(target)
            .is_some_and(|set| set.iter().any(|r| env.reads(&r.predicate)))
    {
        // The cast arm records the same rewrite under the body it abstracts; this one names
        // the cast it replaces.
        let _g = provenance::enter(
            expr.node_id(),
            "lambda_elim.abstract",
            provenance::Nature::Machinery,
        );
        let cast = std::mem::take(expr);
        let TypedExprNode::Cast { value, target } = cast.node else {
            unreachable!("matched a Cast above")
        };
        *expr = refined_lambda(*value, &target, cast.ty);
        rewrote = true;
    }
    if let TypedExprNode::Lambda { body, .. } = &mut expr.node
        && matches!(&body.node, TypedExprNode::Cast { value, .. }
            if matches!(value.node, TypedExprNode::Lambda { .. }))
    {
        body.walk_children_mut(|child| rewrote |= refine_filtering_casts(env, child));
        return rewrote;
    }
    expr.walk_children_mut(|child| rewrote |= refine_filtering_casts(env, child));
    rewrote
}

/// A component of `pair`, with a dependent projection where its type reads the earlier component.
fn pair_projection(pair: &Name, pair_ty: &Type, index: usize) -> Expr {
    let at = |name: &Name| {
        pair_ty
            .component_type(index, |earlier, ty| {
                debug_assert_eq!(earlier, 0, "a pair has only one earlier component");
                Expr::apply(
                    Expr::var(name).with_ty(pair_ty.clone()),
                    Expr::proj_index(earlier).with_ty(Type::fun(pair_ty.clone(), ty.clone())),
                )
                .with_ty(ty.clone())
            })
            .expect("a pair projection names one of its two components")
    };
    let own = Name::fresh("__pair");
    let projection_ty = Type::fun_over(own.clone(), pair_ty.clone(), at(&own), FunKind::Compute);
    Expr::apply(
        Expr::var(pair).with_ty(pair_ty.clone()),
        Expr::proj_index(index).with_ty(projection_ty),
    )
    .with_ty(at(pair))
}

/// `λ 𝑦 → 𝑦 ▷ 𝑣`, the collection `𝑣` as the lambda reading it at each element.
fn eta_expanded(v: Expr) -> Expr {
    let _g = provenance::enter(
        v.node_id(),
        "lambda_elim.eta_expand_family",
        provenance::Nature::Machinery,
    );
    let domain = v.ty.domain().unwrap_or(Type::Hole);
    let codomain = v.ty.codomain().unwrap_or(Type::Hole);
    let fun_kind = v.ty.fun_kind().cloned().unwrap_or(FunKind::Data(None));
    let y = Name::fresh("__elem_at");
    let source_binder = match v.ty.peel_refinements() {
        Type::Fun { binder, .. } => binder.clone(),
        _ => crate::ccl::FunBinder::None,
    };
    let codomain = crate::ccl::subst::codomain_renamed(
        &mut Closed::default(),
        &source_binder,
        &domain,
        &y,
        &codomain,
    );
    let body = Expr::apply(Expr::var(&y).with_ty(domain.clone()), v).with_ty(codomain.clone());
    let mut binding =
        crate::ccl::expr::TypedBinding::new_unannotated(y.clone(), Occurrence::mint());
    binding.ty = domain.clone();
    Expr::new(TypedExprNode::Lambda {
        params: vec![binding],
        body: Box::new(body),
    })
    .with_ty(Type::fun_over(y, domain, codomain, fun_kind))
}

/// The lambda a cast-wrapped lambda denotes: `cast(λ 𝑦 : {𝐷 | 𝑟} → body, {𝐷 | 𝑝} ⤇ 𝑉)` is
/// `λ 𝑦 : {𝐷 | 𝑟, 𝑝} → body`, typed `ty`. A cast narrows the domain its lambda binds, so the
/// narrowing is a filter on the elements the lambda takes.
fn refined_lambda(value: Expr, target: &Type, ty: Type) -> Expr {
    let id = value.node_id();
    let TypedExpr {
        node:
            TypedExprNode::Lambda {
                params: inner_params,
                body: inner_body,
            },
        ..
    } = value
    else {
        unreachable!(
            "a cast-wrapped lambda's value is a Lambda, got {}",
            symbolic(&value)
        )
    };
    let inner_binding = crate::ccl::into_one_param(inner_params);
    // The cast **adds** its refinements to the ones the binder already carries rather than
    // replacing them: a refinement set is a conjunction, and the partition's domain
    // refinement and the filter's both hold of the elements that survive. The cast target
    // names only the narrowing it imposes, so the binder is the union.
    let binder_ty = match target.domain() {
        Some(narrowing) => {
            debug_assert_eq!(
                narrowing.peel_refinements(),
                inner_binding.ty.peel_refinements(),
                "a cast narrows the domain the lambda already binds, so the two refine one base",
            );
            Type::refined(
                inner_binding.ty.clone(),
                narrowing.refinements().iter().cloned().collect(),
            )
        }
        None => inner_binding.ty.clone(),
    };
    // The cast is gone and the lambda stays, under its own id.
    Expr::preserve(
        id,
        TypedExprNode::Lambda {
            params: vec![crate::ccl::expr::TypedBinding {
                ty: binder_ty,
                ..inner_binding
            }],
            body: inner_body,
        },
    )
    .with_ty(ty)
}

fn elim_lambda_impl(
    ctx: &mut ElimContext,
    env: &Env,
    body: Expr,
    fun_kind: FunKind,
) -> Result<Expr, LambdaElimError> {
    log::trace!(
        "elim_lambda: eliminating over {}: {}",
        env.binder,
        symbolic(&body)
    );
    // Names the lambda **body**, not the enclosing `Lambda`: one call per body
    // node, each replacing that node with its own scaffolding — naming the
    // `Lambda` would collapse a whole body onto one parent. The four desugaring
    // arms re-enter on an applied form they just minted, so the inner call names
    // a node this one minted and the fold reaches the original in two hops.
    let _g = provenance::enter(
        body.node_id(),
        "lambda_elim.abstract",
        provenance::Nature::Machinery,
    );
    // The input's binder and type: every morphism this call builds is one of the input.
    let (param, param_ty) = (&env.binder, &env.input);
    // `body_ty` is the body's type as written, reading the names `env` holds: a node an arm
    // rebuilds and translates again keeps it. The morphism's own type reads the input in
    // their place (`src/ccl/design/optimization.md`, "Types read the input"), and binds it as
    // a Pi where it does: the binder that bound the names is gone, so without the Pi the
    // occurrences dangle and the checker's α-alignment has nothing to bind them against.
    let body_ty = body.ty.clone();
    let in_body_type =
        crate::ccl::subst::references_enclosing_function(&body_ty) || env.reads_in_type(&body_ty);
    let result_ty = if param_ty.is_unresolved() || body_ty.is_unresolved() {
        Type::Hole
    } else {
        env.morphism_ty(&body_ty, &fun_kind)
    };
    assert_ne!(Type::Hole, result_ty);

    // Constant: a body that reads no name `env` holds  ⟹  const(e)
    // Checked before pattern-matching because a nested lambda that reads none of them
    // is constant too. A reading under a loop's `λ 𝑟` names `𝑟` in its position operand
    // (`src/ccl/observe_world.rs`), so it is never constant in a loop's position.
    if !env.reads(&body) {
        // const: T → (A → T) where T = body.ty and result_ty = A → T
        let const_fn_ty = Type::compute_fun_or_hole(&body.ty, &result_ty);
        let const_var = Expr::builtin(Builtin::Const).with_ty(const_fn_ty);
        let result = Expr::apply(body, const_var).with_ty(result_ty);
        return Ok(result);
    }

    let body_is_cast_lambda = matches!(
        &body.node,
        TypedExprNode::Cast { value, .. } if matches!(value.node, TypedExprNode::Lambda { .. })
    );
    let in_value = env.reads_in_value(&body);

    // Filtering cast: a body that reads `env`'s names in the narrowing of a cast-wrapped
    // lambda inside it but not in its value. The narrowing is a filter on the elements that
    // lambda takes, so those names decide which elements the body reads, and no Pi binder
    // reaches them: a Pi binds only what the body's type names, and the cast sits under a
    // node whose type does not. That holds whether or not the body's type also reads them.
    // Each such cast becomes the refined lambda it denotes, and the nested-lambda rule lifts
    // that binder's refinement onto the pair.
    let mut body = body;
    if !in_value && !body_is_cast_lambda && refine_filtering_casts(env, &mut body) {
        return elim_in(ctx, env, body, fun_kind);
    }

    // Pi-const: a body whose type reads `env`'s names and whose value does not  ⟹  const(e)
    // : (x: param_ty) ⇒ e.ty. The value is a `const`, and the binder rides the type as a Pi
    // binder. After the pairing rule rewrites a captured partition predicate onto a pair
    // domain, the residual `λ __pair → <point-free value>` has its binder free only in that
    // refinement. The body's types read the input as the morphism's does.
    //
    // A refinement in `e`'s type is a fact about a value, which a Pi binder can carry, except
    // on the domain of a collection `e` holds, where it decides which entries the collection
    // has: there the name is data, and `e` is not constant in it
    // ([`reads_in_collection_domain`]). A filter on a comprehension's elements is such a
    // refinement, which the nested-lambda rule lifts onto the pair. A cast-wrapped lambda has
    // its own arm, which also point-frees the cast's inner lambda.
    if !body_is_cast_lambda
        && !in_value
        && in_body_type
        && !reads_in_collection_domain(env, &body.ty)
        && !builds_domain_reading(env, &body)
    {
        let body = env.rewritten(body);
        let result_pi = Type::pi_kinded(param, param_ty.clone(), body.ty.clone(), fun_kind.clone());
        let const_fn =
            Expr::builtin(Builtin::Const).with_ty(Type::fun(body.ty.clone(), result_pi.clone()));
        let result = Expr::apply(body, const_fn).with_ty(result_pi);
        return Ok(result);
    }

    let body_id = body.node_id();
    // Read before the body is taken apart: the nested-lambda rule lifts an inner binder's
    // filter only off a collection's domain.
    let body_is_data = body.ty.fun_kind().is_some_and(|k| k.resolved().is_data());
    let TypedExpr {
        node: body_node, ..
    } = body;
    match body_node {
        // A name `env` holds: its read, a morphism of the input typed as this body's morphism.
        // A read that is a `let`'s variable keeps the type its binding states.
        TypedExprNode::Var(ref name) if env.holds(name) => {
            let read = env.read(name);
            Ok(if matches!(read.node, TypedExprNode::Var(_)) {
                read
            } else {
                read.with_ty(result_ty)
            })
        }

        // Nested lambda: a closure  ⟹  𝑠 ≫ curry(𝑔), with `𝑔` over the pair of its captures
        // and its own parameter (`src/ccl/design/optimization.md`, "A closure captures what
        // it reads").
        TypedExprNode::Lambda {
            params: y_params,
            body: inner_body,
        } => {
            let y_binding = crate::ccl::into_one_param(y_params);
            let y = y_binding.name;
            let y_ty = y_binding.ty.clone();

            let pair = ctx.fresh_pair_name();
            // **A filter on the inner binder becomes a refinement on the pair.** `y_ty`
            // may be refined, and its predicate may read a name `env` holds — an inner
            // comprehension filtered over the outer binder. Left on the second
            // component, that predicate would name it, and its only remaining
            // spelling is a projection out of `pair`; a `Type::Fun`'s binder scopes over
            // its codomain, so a domain mentioning `pair` names what nothing binds.
            //
            // The same set is a refinement on the product, where the refinement's own
            // `__elem` binds both halves: `{(𝐶, 𝐾) | 𝑝(__elem.1, __elem.0)}` rather than
            // `(𝐶, {𝐾 | 𝑝(__elem, 𝑐)})`, where `𝑐 : 𝐶` is what the closure captures. Written
            // that way nothing is free, and the predicate is the closed value function a
            // compiled refinement has to be.
            // It also puts the refinement where `planning::iterate` looks: on the
            // domain, which is the one place `Type::refinements` reads.
            // **A membership refinement stays; a filter lifts.** A keyed collection's domain
            // carries `collection_contains` to say the binder is a present key, and the lookup
            // in the body reads it off the binder's own type, so it stays where that lookup
            // reads it. A filter the program wrote is one nothing has applied yet, so it lifts
            // onto the pair, where planning applies it.
            //
            // **A filter reading only the element stays on the component as well.**
            // Lifting is what makes a predicate reading a held name closed; a predicate that
            // reads only `__elem` is already closed on the component, and the body's uses
            // of `y` need it there. The inner comprehension's source is the filtered
            // collection, typed `{𝐾 | 𝑝} ⤇ 𝑉`, and the body applies it to `y`: strip `𝑝`
            // from `y_ty` and that application has a bare `𝐾` where a `{𝐾 | 𝑝}` is
            // required. The pair's copy is what planning applies, as a `filter_values`
            // (`emit_pair_filter` in `src/ccl/planning/correlated.rs`), and nothing applies a
            // component refinement. So the two copies serve different readers: the
            // component states what `y` is, the pair states what to narrow.
            //
            // **A compute function's refinement is its argument's type, not a filter.** On a
            // collection's domain a refinement says which entries the collection has, which a
            // filter decides. On a compute function's parameter it is what each argument
            // already is (`λ len : Int@10 → …` over `[10]`'s values), so the pair's second
            // component carries it and nothing lifts.
            //
            // **A filter reading a held name stays where the pair is otherwise not dependent.**
            // The component is then `{𝐾 | 𝑝(𝑐, ·)}`, a type chosen by the first component's
            // value, so the pair is the dependent tuple `(𝑐 : 𝐶) × {𝐾 | 𝑝(𝑐, ·)}` and
            // `.1` out of it carries the filter its readers need. Nothing lifts: planning
            // applies it from the component (`emit_pair_filter` in
            // `src/ccl/planning/correlated.rs`).
            let refinements = y_ty.refinements().to_vec();
            let membership_dependent = refinements
                .iter()
                .any(|r| r.is_collection_membership() && env.reads_in_value(&r.predicate));
            let filter_dependent = !membership_dependent
                && refinements
                    .iter()
                    .any(|r| !r.is_collection_membership() && env.reads_in_value(&r.predicate));
            let lifting: Vec<Refinement> = if filter_dependent || !body_is_data {
                Vec::new()
            } else {
                refinements
                    .iter()
                    .filter(|r| !r.is_collection_membership())
                    .cloned()
                    .collect()
            };
            let staying: RefinementSet = refinements
                .iter()
                .filter(|r| {
                    filter_dependent
                        || r.is_collection_membership()
                        || !env.reads_in_value(&r.predicate)
                })
                .cloned()
                .collect();
            let y_ty = Type::refined(y_ty.peel_refinements().clone(), staying);
            let mut reads = ctx.read_by(env, &y, &inner_body);
            reads.extend(
                env.held(
                    crate::ccl::free_names::names_in_type(&y_binding.ty)
                        .into_iter()
                        .chain(crate::ccl::free_names::names_in_type(&body_ty)),
                ),
            );
            let captured = Captured::beside(env, &reads, &y_ty, ctx.fresh_pair_name(), &fun_kind);
            // A `y_ty` naming the inner lambda's witness escapes the Σ binding it here.
            // [`compose_sum_generators`] keeps a generator over a sum from reaching this rule,
            // and [`refuse_escaped_pair_witness`] refuses any other `curry` that keeps one.
            //
            // **A `y_ty` still reading a held name makes the pair a dependent tuple.** What
            // stays on it is a membership refinement, which says which keys exist for the
            // captured values, so the second component's type is chosen by the first's value
            // (`src/ccl/design/type-inference.md`, "Where a dependent tuple is born").
            let bare_pair = Type::dep_tuple(vec![
                (
                    Some(captured.env.binder.clone()),
                    captured.env.input.clone(),
                ),
                (Some(y.clone()), captured.env.ty(&y_ty)),
            ]);
            let pair_ty = {
                let onto_pair = |predicate: &Rc<TypedExpr>| {
                    // Innermost first: the element read introduces `__elem`, and a read of
                    // a captured name must not then be rewritten as one of its occurrences.
                    // A nested refinement reading a captured name reads `__elem^1.0`
                    // (`src/ccl/design/type-inference.md`, "Lifting a filter onto the pair").
                    let on_element = Subst::discharge(
                        Name::elem(),
                        pair_projection(&Name::elem(), &bare_pair, 1),
                    )
                    .apply_expr(predicate);
                    captured
                        .env
                        .predicate_at(&pair_projection(&Name::elem(), &bare_pair, 0), &on_element)
                };
                let key = (captured.env.binder.clone(), bare_pair.clone());
                let lifted: RefinementSet = lifting
                    .into_iter()
                    .map(|mut r| {
                        ctx.pair_lifts.rebuild(&mut r, &key, |predicate| {
                            *predicate = onto_pair(&Rc::new(predicate.duplicate()));
                            true
                        });
                        r
                    })
                    .collect();
                Type::refined(bare_pair.clone(), lifted)
            };
            let inner = captured.env.closure(&pair, &pair_ty, &y);

            // The merged pair morphism is the uncurried form of the same nested
            // abstraction, so it carries the enclosing function's kind: currying a
            // collection does not make it a compute function.
            let inner_elim = elim_in(ctx, &inner, *inner_body, fun_kind.clone())?;
            Ok(captured.curried(inner_elim, &body_ty, &fun_kind, result_ty))
        }

        // Cast-wrapped lambda: `λ param → cast(λ y → body, {𝐷 | 𝑝} ⇒ 𝑉)` — the
        // group-by / for-filter shape lowering emits (see
        // [`crate::ccl::ccl_utils::make_cast`]), where the cast's refinement `𝑝`
        // may read a name `env` holds (correlated, the groupby shape) or only local
        // binders (uncorrelated, the for-filter shape).
        //
        // Both paths below give the result the Pi type `(param) ⇒ {D | p} ⇒ V`,
        // keeping the eliminated lambda's own kind: a group-by partition denotes a
        // collection, and `Type::pi` mints the compute kind, which would flatten
        // it. The binder must ride the type for the refinement's held names to stay
        // bound once the term binder is gone, and it is what planning's pointful
        // group-by recognizer reads the key off.
        //
        // The arm takes every cast whose target carries a refinement. A value that is not a
        // lambda is a collection the cast filters, eta-expanded into the lambda reading it at
        // each element: a closed one, read under the loop around it, or one read out of a
        // held name, a loop's source that is the outer element's row or group.
        TypedExprNode::Cast { value, target } if cast_target_refinement(&target).is_some() => {
            // A held name in the cast's **value** as well as its refinement: an inner
            // comprehension over the outer binder, `[s.amount for s in g if …]`.
            // The value varies with the name, so there is no `const` to lift. Move
            // the refinement onto the inner lambda's binder, since `cast(λ 𝑦 : {𝐷 | 𝑟}
            // → body, {𝐷 | 𝑝} ⤇ 𝑉)` and `λ 𝑦 : {𝐷 | 𝑟, 𝑝} → body` are the same
            // function, and hand the result to the nested-lambda rule, which carries
            // the binder's type into the curried morphism. The refinement ends up on
            // the inner collection's domain, under the Pi that binds the input, and
            // planning materializes it there as a per-group filter.
            //
            // Re-targeting the cast onto the eliminated morphism instead does not
            // typecheck: it narrows a data function's domain inside a codomain, and
            // a collection's domain is its data, so no subtyping edge admits that.
            //
            // **A key function reading a held name makes the partition a filter.** The
            // group-by planner buckets a partition `key(𝑒) == 𝑘` by a closed `key`; where
            // `key` itself reads a held name — a group-by under a loop whose key reads the
            // loop's binder — no one bucketing serves every value of it, and the refinement
            // is a filter on the inner binder that reads the outer one, which the
            // nested-lambda rule lifts onto the pair.
            //
            // **The partition is not constant in a held name** where only the refinement reads
            // it, the group-by shape: a collection's domain is its data, so each group is
            // a different collection, and the family is a function of the key
            // (`src/ccl/design/ir.md`, "Every stored type is well-scoped"). It takes the
            // path above too: the refinement moves onto the lambda's binder, and the
            // nested-lambda rule lifts it onto the pair of the key and the element, which
            // `curry` turns back into the family. A value that is not a lambda is the
            // lambda reading it at each element.
            let value = match value.node {
                TypedExprNode::Lambda { .. } => *value,
                _ => eta_expanded(*value),
            };
            let refined = refined_lambda(value, &target, body_ty.clone());
            elim_in(ctx, env, refined, fun_kind)
        }

        // Application: λ x → e ▷ f  ⟹  ⟨λx→e, λx→f⟩ ≫ apply
        TypedExprNode::Apply { argument, function } => {
            // **A result reading a name `env` holds** reads it through the operands, a dependent
            // application's codomain discharged at its argument: `apply`'s type states it over
            // the pair it is handed ([`operation_type`]), since the name binds nothing once
            // eliminated. A name no operand spells is read at the input, which the morphism's
            // binder binds. The copies are compared against and dropped.
            let operands = env.reads_in_type(&body_ty).then(|| {
                (
                    argument.clone_preserving_ids(),
                    function.clone_preserving_ids(),
                )
            });
            let elim_arg = elim_in(ctx, env, *argument, fun_kind.clone())?;
            let elim_fn = elim_in(ctx, env, *function, fun_kind.clone())?;
            let pair = zip_pair(elim_arg, elim_fn, &fun_kind);
            // apply: Tuple([B, B→C]) → C; its domain is the codomain of pair.
            // The transformer sits under the pair's binder, so its domain speaks
            // the opened form `body_ty` is already in.
            let apply_ty = match &pair.ty {
                Type::Fun { codomain: cod, .. } => {
                    let input = crate::ccl::subst::open_codomain(&pair.ty, cod);
                    match &operands {
                        Some((a, f)) => env.ty(&operation_type(&[a, f], &input, &body_ty)),
                        None => Type::compute_fun_or_hole(&input, &body_ty),
                    }
                }
                _ => Type::Hole,
            };
            let apply_var = Expr::builtin(Builtin::Apply).with_ty(apply_ty);
            Ok(compose(pair, apply_var).with_ty(result_ty))
        }

        // Compose in body: λ x → f ≫ g  ⟹  ⟨λx→f, λx→g⟩ ≫ compose
        //
        // For an n-ary Compose([f₀, f₁, …]), eliminate the lambda through each
        // element and re-build a pairwise chain: ⟨λx→f₀, λx→f₁⟩ ≫ compose ≫ …
        TypedExprNode::Compose(elts) => {
            // Whether every morphism before each one maps a position to itself, so that one's
            // input is the chain's ([`crate::ccl::ccl_utils::maps_each_position_to_itself`]).
            let through: Vec<bool> = elts
                .iter()
                .scan(true, |all, e| {
                    let before = *all;
                    *all &= crate::ccl::ccl_utils::maps_each_position_to_itself(e);
                    Some(before)
                })
                .collect();
            // A chain whose later morphism reads its input is restated over the morphisms
            // before it, which takes their terms: kept only where some morphism is dependent.
            let originals: Option<Vec<Expr>> = elts
                .iter()
                .any(|e| crate::ccl::subst::is_dependent(crate::ccl::generalize::opened(&e.ty)))
                .then(|| elts.iter().map(Expr::clone_preserving_ids).collect());
            let mut elim_elts = elts
                .into_iter()
                .map(|e| elim_in(ctx, env, e, fun_kind.clone()))
                .collect::<Result<Vec<_>, _>>()?;
            // Fold pairwise from the left: ⟨e0, e1⟩ ≫ compose, then compose
            // the result with e2, etc.
            let mut acc = elim_elts.remove(0);
            for (at, (next, through)) in elim_elts
                .into_iter()
                .zip(through.into_iter().skip(1))
                .enumerate()
            {
                let pair = zip_pair(acc, next, &fun_kind);
                // compose: Tuple([A→B, B→C]) → (A→C); domain = codomain of pair
                // The chain this step produces, `A → C`, types both the `compose`
                // built-in and the step's own result. Leaving the result untyped is
                // invisible while a chain of three or more is const-wrapped whole —
                // it is only decomposed element-wise when it mentions the parameter,
                // and the next `zip_pair` then has an untyped operand and cannot type
                // the `zip` it builds.
                let (compose_ty, step_ty) = match &pair.ty {
                    Type::Fun {
                        binder: pair_name,
                        domain: pair_domain,
                        codomain: cod,
                        ..
                    } => {
                        let pair_name = &pair_name.whole().cloned();
                        match cod.as_ref() {
                            Type::Tuple(elts) if elts.len() == 2 => {
                                match (&elts[0], &elts[1]) {
                                    (
                                        first @ Type::Fun { domain: a, .. },
                                        Type::Fun {
                                            binder: second_name,
                                            domain: _,
                                            codomain: c,
                                            ..
                                        },
                                    ) => {
                                        let second_name = second_name.whole();
                                        // `compose`'s codomain is the *chain it produces*,
                                        // `A → C`, and a chain's kind is its head's — the
                                        // rule `typed_compose` builds by. A bare function type
                                        // makes composing onto a collection yield a
                                        // compute function.
                                        let chain = Type::fun_like(first, *a.clone(), *c.clone());
                                        // A `C` that reads the second morphism's input reads the
                                        // chain's where everything before it maps a position to
                                        // itself, so the chain binds it there, as `chain_type_of`
                                        // does.
                                        // Otherwise it reads `𝑥 ▷ first`, restated over the
                                        // morphisms before it as a chain is (`chain_type_of`),
                                        // their terms reading the parameter, which the step binds.
                                        let reads_input =
                                            crate::ccl::subst::references_enclosing_function(c);
                                        let chain = match (&chain, second_name, &originals) {
                                            (
                                                Type::Fun {
                                                    binder: crate::ccl::FunBinder::None,
                                                    fun_kind,
                                                    ..
                                                },
                                                Some(y),
                                                _,
                                            ) if through && reads_input => Type::fun_over(
                                                y.clone(),
                                                *a.clone(),
                                                *c.clone(),
                                                fun_kind.clone(),
                                            ),
                                            (
                                                Type::Fun {
                                                    binder: crate::ccl::FunBinder::None,
                                                    ..
                                                },
                                                Some(_),
                                                Some(originals),
                                            ) if reads_input => {
                                                let restated = crate::ccl::ccl_utils::chain_type_of(
                                                    &mut Closed::default(),
                                                    &originals[..=at + 1],
                                                    chain.clone(),
                                                );
                                                match pair_name {
                                                    Some(p) if p != param => {
                                                        Subst::rename(param.clone(), p.clone())
                                                            .apply_type(&restated)
                                                    }
                                                    _ => restated,
                                                }
                                            }
                                            _ => chain,
                                        };
                                        // The step names the pair's binder exactly when the chain
                                        // references it — the rule every function type here is
                                        // built by ([`zip_pair_ty`]). The chain keeps the first
                                        // operand's domain and the second's codomain and drops
                                        // what joins them, so the pair naming a binder does not
                                        // settle it. Leaving the step unnamed where the chain does
                                        // reference one strands the reference: the next
                                        // `zip_pair_ty` has no binder to ride, and
                                        // `open_codomain` none to open at. A correlated filter
                                        // beside a correlated body is the shape that gets there.
                                        // The `compose` built-in sits **under** the pair's
                                        // binder, so its own type speaks the opened form — the
                                        // same rule the `Apply` arm above builds its transformer
                                        // by. Leaving it closed hands the chain a function whose
                                        // type carries an index no binder of its own accounts for.
                                        let under_binder = |t: &Type| {
                                            crate::ccl::subst::open_codomain(&pair.ty, t)
                                        };
                                        let compose_ty = Type::compute_fun_or_hole(
                                            &under_binder(cod),
                                            &under_binder(&chain),
                                        );
                                        // An unnamed pair the chain reads by index takes the
                                        // parameter's name, which a restated chain reads it by.
                                        let step = Type::fun_over(
                                            pair_name.clone().unwrap_or_else(|| param.clone()),
                                            *pair_domain.clone(),
                                            chain.clone(),
                                            fun_kind.clone(),
                                        );
                                        (compose_ty, step)
                                    }
                                    _ => (Type::Hole, Type::Hole),
                                }
                            }
                            _ => (Type::Hole, Type::Hole),
                        }
                    }
                    _ => (Type::Hole, Type::Hole),
                };
                let compose_var = Expr::builtin(Builtin::Compose).with_ty(compose_ty);
                acc = compose(pair, compose_var).with_ty(step_ty);
            }
            Ok(acc.with_ty(result_ty))
        }

        // BinOp — desugar to Apply + Tuple, then apply the application rule.
        // a op b  ≡  (a, b) ▷ op_fn
        //
        // The operator is the one its instance runs: inference made `String + String`
        // `Concat` when it chose the `Addable` row.
        TypedExprNode::BinOp {
            left, op, right, ..
        } => {
            let left = *left;
            let right = *right;
            let fn_ty = operation_type(
                &[&left, &right],
                &Type::tuple(vec![left.ty.clone(), right.ty.clone()]),
                &body_ty,
            );
            let tuple = typed_tuple(vec![left, right]);
            let fn_var = Expr::builtin(Builtin::BinOp(op)).with_ty(fn_ty);
            let desugared = Expr::apply(tuple, fn_var).with_ty(body_ty);
            // Desugaring rewrites the *same* lambda's body, so the type it ends up
            // with is still this lambda's — carry the kind rather than re-entering at
            // the compute-function default.
            elim_in(ctx, env, desugared, fun_kind)
        }

        // Copair inside a lambda body: lift via the
        // `Apply(Tuple(ops), Builtin::Copair)` point-free form.
        // This mirrors the BinOp rule — the tuple of operands gets zipped
        // through the lambda parameter and the binary `Copair`
        // builtin closes the loop.  At the top level (outside any
        // lambda being eliminated) the dedicated arm in [`elim_lambdas`]
        // keeps the N-ary value-form intact.
        TypedExprNode::Copair(ops) => {
            let tuple = typed_tuple(ops);
            let TypedExprNode::Tuple(operands) = &tuple.node else {
                unreachable!("built a tuple")
            };
            let fn_ty = operation_type(&operands.iter().collect::<Vec<_>>(), &tuple.ty, &body_ty);
            let fn_var = Expr::builtin(Builtin::Copair).with_ty(fn_ty);
            let desugared = Expr::apply(tuple, fn_var).with_ty(body_ty);
            // Desugaring rewrites the *same* lambda's body, so the type it ends up
            // with is still this lambda's — carry the kind rather than re-entering at
            // the compute-function default.
            elim_in(ctx, env, desugared, fun_kind)
        }

        // UnaryOp — desugar to Apply, then apply the application rule.
        TypedExprNode::UnaryOp(op, inner, _) => {
            let op_builtin = Builtin::for_unaryop(op);
            let inner = *inner;
            let fn_ty = operation_type(&[&inner], &inner.ty, &body_ty);
            let fn_var = Expr::builtin(op_builtin).with_ty(fn_ty);
            let desugared = Expr::apply(inner, fn_var).with_ty(body_ty);
            // Desugaring rewrites the *same* lambda's body, so the type it ends up
            // with is still this lambda's — carry the kind rather than re-entering at
            // the compute-function default.
            elim_in(ctx, env, desugared, fun_kind)
        }

        // Tuple: λ x → (e1, ..., en)  ⟹  zip(λx→e1, ..., λx→en)
        // In CCC, a tuple of morphisms is a product morphism ⟨f1, ..., fn⟩ = zip(f1, ..., fn).
        TypedExprNode::Tuple(elts) => {
            let elim_elts: Vec<Expr> = elts
                .into_iter()
                .map(|e| elim_in(ctx, env, e, fun_kind.clone()))
                .collect::<Result<_, _>>()?;
            let inner_tuple = typed_tuple(elim_elts);
            let zip_fn_ty = Type::compute_fun_or_hole(&inner_tuple.ty, &result_ty);
            let zip_var = Expr::builtin(Builtin::Zip).with_ty(zip_fn_ty);
            Ok(Expr::apply(inner_tuple, zip_var).with_ty(result_ty))
        }

        // Record: λ x → {f1: e1, ..., fn: en}  ⟹  zip({f1: λx→e1, ..., fn: λx→en})
        // Mirrors the Tuple rule: build an inner Record of morphisms, then apply Zip.
        // This keeps the same structural invariant: the Record node always has type
        // Record([..., Fun(D, Ti), ...]) and the Fun wrapper lives on the Apply/Zip node.
        TypedExprNode::Record(fields) => {
            let elim_fields: Vec<RecordEntry> = fields
                .into_iter()
                .map(|entry| {
                    elim_in(ctx, env, entry.value, fun_kind.clone())
                        .map(|value| RecordEntry { value, ..entry })
                })
                .collect::<Result<_, _>>()?;
            let inner_ty = Type::Record(
                elim_fields
                    .iter()
                    .map(|entry| (entry.label.clone(), entry.value.ty.clone()))
                    .collect(),
            );
            let inner_record = TypedExpr::new(TypedExprNode::Record(elim_fields)).with_ty(inner_ty);
            let zip_fn_ty = Type::compute_fun_or_hole(&inner_record.ty, &result_ty);
            let zip_var = Expr::builtin(Builtin::Zip).with_ty(zip_fn_ty);
            Ok(Expr::apply(inner_record, zip_var).with_ty(result_ty))
        }

        // **A collection bound from the parameter** is a value per argument, which the body
        // reads as data: `λ 𝑥 → let 𝑣 = 𝑑(𝑥) in 𝑏` is the application `𝑑(𝑥) ▷ (λ 𝑣 → 𝑏)`, and
        // the application and nested-lambda rules carry `𝑣` beside the argument. The rule below
        // would lift it to a function of the argument, read at each use by applying that
        // function to the argument, which a collection-valued function has no operator for.
        TypedExprNode::Let {
            binding,
            bound_expr: def,
            body: let_body,
        } if def.ty.is_collection() && env.reads(&def) => {
            let _g = provenance::enter(
                body_id,
                "lambda_elim.let_as_application",
                provenance::Nature::Machinery,
            );
            // The lambda's binder is the `let`'s, moved: it keeps the binder's occurrence.
            let lambda = Expr::lambda(
                &binding.name,
                binding.occurrence,
                binding.ty.clone(),
                *let_body,
            );
            let application = Expr::apply(*def, lambda).with_ty(body_ty.clone());
            elim_in(ctx, env, application, fun_kind)
        }

        // Let binding: `let v = def in body`  ⟹  `let v = def′ in body′`, where `body′` reads
        // `v` as the bound morphism (`src/ccl/design/optimization.md`, "`Let` inside a lambda").
        //
        // Op-conversion's `Let` arm handles the resulting let-in-Compose
        // shape generically by fanning the surrounding input out to both
        // `bound_expr` and `body`.  For 0/1-use `v` this materialises the
        // input twice instead of inlining — a runtime cost that we accept
        // for simplicity.  A future optimization could inline `def` directly
        // when `v` appears at most once in `body` and keep the lift only
        // when sharing actually matters.
        TypedExprNode::Let {
            binding,
            bound_expr: def,
            body: let_body,
        } => {
            // The rebuilt `let` replaces this one, so its binder keeps the occurrence.
            let crate::ccl::TypedBinding {
                name: v,
                occurrence: v_occurrence,
                ..
            } = binding;
            let new_def = elim_in(ctx, env, *def, fun_kind.clone())?;
            let inner = env.with(Entry {
                name: v.clone(),
                steps: vec![Expr::var(&v).with_ty(new_def.ty.clone())],
                history: false,
            });
            let new_body = elim_in(ctx, &inner, *let_body, fun_kind.clone())?;
            // The let's type is its own, lifted to a morphism of the input (`result_ty`): it
            // is what inference closed over `v`'s scope, an opaque output's barrier included.
            // Where that type still reads `v`, any refinement predicate mentioning `v` must
            // have it discharged to the bound expression (design §6.2 move-site rule) — the
            // same substitution inference's let-closing and `emit_let` apply, so the post-elim
            // check's reconstruction reconciles structurally. It is the eliminated body's
            // type that is discharged then, not `result_ty`: there `v` is still the scalar the
            // let bound, while `new_def` is a function of the input, so `v ↦ new_def` would
            // put an unapplied function where a value stood. The eliminated body reads `v` at
            // the input (`param ▷ v`), which the discharge turns into `param ▷ new_def`.
            let let_ty = if crate::ccl::ccl_utils::is_free_in_type(&v, &result_ty) {
                Subst::discharge(&v, new_def.clone_preserving_ids()).apply_type(&new_body.ty)
            } else {
                result_ty
            };
            Ok(Expr::let_bind(v, v_occurrence, new_def, new_body).with_ty(let_ty))
        }

        // A nested recurrence inside a writer body — an inner loop's history, bound
        // where the enclosing writer can read it.
        //
        // Each definition is a lambda over the inner position that also reads the
        // enclosing binder, so eliminating the enclosing parameter from it takes the
        // nested-`Lambda` arm above: the two binders merge into one pair morphism and
        // `curry_at` restores the function. The history therefore ends up a function of
        // the enclosing argument, and every reference to it becomes that function
        // applied — including the references inside the definitions, the group being
        // recursive, which is the one way this differs from `Let`.
        //
        // Each reference, inside the definitions and in the body, is typed from the
        // binding's own type `𝑇`, before elimination: `𝑃 ⇒ 𝑇`, or `(param : 𝑃) ⇒ 𝑇` where
        // the history's type depends on the enclosing parameter, a fed row filtered by the
        // enclosing loop's variable say. Applied at `param` itself, either is `𝑇`.
        //
        // A group of one binding its definition does not reference is a `let`, and is
        // eliminated as one: `channelize` binds every channel in a group, including the
        // channel a loop's iteration declares and fills, whose type can depend on the
        // enclosing parameter (`{Unit | __p.1 > 1} ⤇ Int`, a feed under a condition).
        TypedExprNode::LetRec { mut bindings, body }
            if bindings.len() == 1
                && !crate::ccl::ccl_utils::free_names(&bindings[0].1)
                    .contains(&bindings[0].0.name) =>
        {
            let (binding, def) = bindings.pop().expect("one binding");
            let as_let = TypedExpr {
                ty: body.ty.clone(),
                node: TypedExprNode::Let {
                    binding,
                    bound_expr: Box::new(def),
                    body,
                },
                user_annotation: None,
                capabilities: crate::ccl::capabilities::Capabilities::none(),
                own_capabilities: crate::ccl::capabilities::Capabilities::none(),
                node_id: body_id,
                site: None,
            };
            elim_in(ctx, env, as_let, fun_kind)
        }
        TypedExprNode::LetRec { bindings, body } => {
            // Each history is a function of the input, read by applying it there.
            let mut inner = env.clone();
            for (b, _) in &bindings {
                let hist_ty = if env.reads_in_type(&b.ty) {
                    Type::pi_kinded(param, param_ty.clone(), env.ty(&b.ty), fun_kind.clone())
                } else {
                    Type::fun(param_ty.clone(), b.ty.clone())
                };
                inner.push(Entry {
                    name: b.name.clone(),
                    steps: vec![Expr::var(&b.name).with_ty(hist_ty)],
                    history: true,
                });
            }
            let new_bindings = bindings
                .into_iter()
                .map(|(b, def)| {
                    let def = elim_in(ctx, &inner, def, fun_kind.clone())?;
                    // The rebuilt group replaces the one it is built from, so each
                    // binder keeps its occurrence, as each definition keeps its ids.
                    let binding = crate::ccl::TypedBinding {
                        parameter_mode: Default::default(),
                        name: b.name.clone(),
                        occurrence: Occurrence::preserve(b.occurrence.id()),
                        ty: def.ty.clone(),
                        user_annotation: b.user_annotation.duplicate(),
                        transparency: b.transparency,
                        site: b.site.clone(),
                    };
                    Ok((binding, def))
                })
                .collect::<Result<Vec<_>, LambdaElimError>>()?;
            let new_body = elim_in(ctx, &inner, *body, fun_kind.clone())?;
            let ty = new_body.ty.clone();
            let mut e = Expr::new(TypedExprNode::LetRec {
                bindings: new_bindings,
                body: Box::new(new_body),
            });
            e.ty = ty;
            Ok(e)
        }

        // List: a list literal's elements are constants (`docs/chl-spec.md`, "3.11 List,
        // tuple, record literals"), and a body that reaches this arm has one that reads a name
        // `env` holds. That is what varying means: a loop body, a comprehension, a `def` and a
        // `with` block are each a lambda here, and a mutable variable's read is a read of the
        // lambda's accumulator record, so the held names are the ones lowering resolved the
        // element's names to. An element also varies when a filter it applies reads a held
        // name, which the Filtering cast rule above has made a refined binder. A list that reads
        // no held name never gets here, because the Constant rule returns it whole.
        //
        // The Tuple rule would be ill-typed here, not merely unsupported. A list's elements are
        // rows of a collection rather than slots of a row, and `Zip` is the product fanout,
        // `zip : ((𝐴 ⇒ 𝐵), (𝐴 ⇒ 𝐶)) ⇒ (𝐴 ⇒ (𝐵, 𝐶))`. Every element would come back a
        // function, so the node would carry the lambda's type `𝑋 ⇒ ([0, 𝑛-1] ⤇ 𝑉)` where a
        // list node is typed `[0, 𝑛-1] ⤇ (𝑋 ⇒ 𝑉)`.
        TypedExprNode::List(elts) => {
            // A filter's read sits in a binder's type, where `first_read_of` does not look,
            // so the element that applies it stands for the read.
            let (binder, read) = elts
                .iter()
                .find_map(|e| {
                    env.names()
                        .find_map(|n| Some((n.clone(), first_read_of(n, e)?)))
                })
                .or_else(|| {
                    let e = elts.iter().find(|e| env.reads(e))?;
                    Some((param.clone(), e.node_id()))
                })
                .unwrap_or_else(|| {
                    unreachable!(
                        "a list that reads no name the environment holds is a constant body, \
                         which the Constant rule above has already returned"
                    )
                });
            Err(LambdaElimError::VaryingListElement {
                binder,
                read,
                list: body_id,
            })
        }

        // Desugar to input ▷ agg(kind), then elim_lambda the result
        TypedExprNode::Aggregate { input, kind } => {
            let agg_builtin = Builtin::for_aggregate(kind);
            let input = *input;
            let agg_ty = Type::compute_fun_or_hole(&input.ty, &body_ty);
            let agg_var = Expr::builtin(agg_builtin).with_ty(agg_ty);
            let desugared = Expr::apply(input, agg_var).with_ty(body_ty);
            // Desugaring rewrites the *same* lambda's body, so the type it ends up
            // with is still this lambda's — carry the kind rather than re-entering at
            // the compute-function default.
            elim_in(ctx, env, desugared, fun_kind)
        }

        // `Defer`, `Feed`, `Define`, and `ExprStmt` are eliminated by
        // `channelize`, which runs before lambda-elim; by the time
        // `lambda_elim` runs they cannot appear.
        TypedExprNode::Feed { .. }
        | TypedExprNode::Define { .. }
        | TypedExprNode::Defer
        | TypedExprNode::ExprStmt { .. } => {
            unreachable!(
                "Defer/Feed/Define/ExprStmt eliminated by channelize, which runs before lambda-elim"
            )
        }

        // `Transact` is born by recognition, which runs *after* this pass —
        // none can reach lambda elimination.
        TypedExprNode::Transact { .. } => {
            unreachable!("lambda_elim: Transact is born by recognition, after this pass")
        }

        // A value-selecting `Case` inside a bare lambda body (`λ x → Case{[gᵢ → eᵢ]}`),
        // where the gate `gᵢ(x)` varies with the element: a comprehension's conditional
        // element (`[a if g(x) else b for x in xs]`), a writer decision body
        // (`if 𝑝: a := … else: b := …`), a per-key carry-forward merge, an
        // `if/else`-both-write accumulator.
        //
        // It desugars to the same **union of domain-restricts** as every other
        // value-`Case` — `⧺ᵢ (filter_values(π̂ᵢ) ≫ eᵢ)` — but over the *lambda
        // parameter's* fed element stream rather than the `UIntRange(1)` C-form driver.
        // Each arm filters the fed stream to the sub-domain its first-match gate
        // `π̂ᵢ = gᵢ ∧ ¬⋁ⱼ<ᵢ gⱼ` admits (`filter_values` keeps the element value, unlike
        // the position-domain `Restrict`), then maps by `eᵢ`. So a **partial op**
        // (`//`, `%`) in `eᵢ` is evaluated only where its guard holds — never eagerly
        // at a rejected position. The partition is exhaustive (a trailing `true` arm —
        // the carry in a writer decision), so the arms reassemble the full
        // `param_ty ⇒ V` column by position (op-conversion fans the fed input to each
        // union operand).
        TypedExprNode::Case {
            scrutinee: None,
            branches,
            ..
        } if branches.iter().all(|b| b.pattern.is_none()) => {
            let mut prior_guards: Vec<Expr> = Vec::new();
            let mut arms: Vec<Expr> = Vec::with_capacity(branches.len());
            for br in branches {
                // First-match gate π̂ᵢ as a scalar bool in `param` (the nesting the
                // old `select` encoded, made explicit), eliminated to the
                // element-varying predicate morphism `param_ty ⇒ Bool`.
                let pi_hat = synthesize_arm_predicate(&br.guard, &prior_guards);
                prior_guards.push(br.guard);
                let gate_fn = elim_in(ctx, env, pi_hat, fun_kind.clone())?;
                let value_fn = elim_in(ctx, env, br.body, fun_kind.clone())?;
                // `filter_values(π̂ᵢ) ≫ eᵢ`: filter the fed element stream to the gate
                // (keeping the element value), then map by `eᵢ`. The filtered stream
                // is typed by the plain `param` domain, **not** a `{param | π̂ᵢ}`
                // refinement: the `filter_values` op *is* the runtime filter, and a
                // refinement type would make planning inject its own (value-dropping,
                // position-domain) `restrict` at this site. The arms' runtime domains
                // are disjoint by first-match, so the `UnionOperator` merges them
                // without overlap despite the identical static type.
                let filter = apply_primitive(
                    gate_fn,
                    Builtin::FilterValues,
                    Type::fun(param_ty.clone(), param_ty.clone()),
                );
                // `filter_values` maps each position to itself, so an arm whose value reads
                // `param` keeps `eᵢ`'s binder ([`crate::ccl::ccl_utils::chain_type_of`]). The
                // arm is stated as the eliminated lambda is, binder included: the value's type
                // is the whole `Case`'s, which can read `param` through another arm.
                arms.push(crate::ccl::ccl_utils::chain_typed(
                    vec![filter, value_fn],
                    result_ty.clone(),
                ));
            }
            match arms.len() {
                0 => unreachable!("a value-selecting Case has at least one branch"),
                1 => Ok(arms.pop().expect("len == 1")),
                // A **disjoint join**, not a copairing: these arms restrict the
                // *same* fed domain — by first-match, or by tag — so the result
                // lands back on it rather than on a coproduct of per-arm domains.
                // It is typed as the eliminated lambda, kind and binder alike, for the
                // same reason every other rebuild here is: the join is that lambda's
                // point-free form, not a new decision about what the value is. A value
                // whose type reads `param` keeps the binder over it.
                _ => Ok(Expr::disjoint_join(arms).with_ty(result_ty.clone())),
            }
        }

        // A **`VariantCtor` inside a lambda body** (``λ param → `cᵢ(eᵢ(param))``):
        // the point-free **constructor**, the dual of the scrutinee-`Case`'s
        // `variant_project(cᵢ)`. Elaborate to `eᵢ ≫ variant_wrap(cᵢ)` — a
        // composable morphism `param_ty ⇒ Union` that can sit as the RHS of a
        // `≫`, so the value-`Case`-in-lambda fan-out
        // `⧺ᵢ (filter_values(π̂ᵢ) ≫ eᵢ)` accepts a variant-valued arm (a conditional
        // write ``if p: x := 𝑣``, which holds ``{p → `fired(𝑣); true → `idle}``). A
        // `VariantCtor` whose payload reads no name `env` holds never reaches here
        // — the `const` arm above lifts the whole scalar variant value with
        // ``const(`cᵢ(…))``, which op-conversion broadcasts.
        //
        // A nominal constructor lowers the same way: its value is the union row of its
        // type's representation, tagged by the constructor's name.
        ctor @ (TypedExprNode::VariantCtor { .. } | TypedExprNode::NominalCtor { .. }) => {
            let (tag, payload) = match ctor {
                TypedExprNode::VariantCtor {
                    tag_occurrence: _,
                    tag,
                    payload,
                } => (tag, payload),
                TypedExprNode::NominalCtor {
                    decl,
                    ctor,
                    payload,
                } => (decl.tag(&ctor), payload),
                _ => unreachable!("matched as a constructor"),
            };
            // `variant_wrap` carries the tag itself, so there is nothing to resolve
            // here and nothing to fail: the node's type need not have been
            // width-subtyped up to its consumer's tag set for the injection to be
            // well-defined. (A position would have had to be resolved against that
            // full tag set — see `TagMap`, "Why keyed rather than positional".)
            debug_assert!(
                matches!(*strip_refinements(&body_ty).structure(), Type::Variant(..)),
                "a constructor's type is a variant or a nominal type, got {body_ty}"
            );
            let payload_ty = payload.ty.clone();
            // eᵢ  ⟹  point-free `param_ty ⇒ P_c`.
            let payload_pf = elim_in(ctx, env, *payload, fun_kind.clone())?;
            // variant_wrap(c) : P_c ⇒ Union (the tag injection).
            let vw = Expr::builtin(Builtin::VariantWrap(FieldKey::Name(tag.clone())))
                .with_ty(Type::fun(payload_ty, body_ty.clone()));
            Ok(typed_compose(vec![payload_pf, vw]).with_ty(result_ty))
        }

        // **A one-arm match whose arm reads a name `env` holds** takes the payload apart as a
        // `let` does, as a one-arm match in value position does: `λ 𝑥 → match 𝑠 { 𝑐(𝑤) → 𝑒 }`
        // is the application `(𝑠 ▷ variant_project(𝑐)) ▷ (λ 𝑤 → 𝑒)`, and the application and
        // nested-lambda rules carry `𝑤` beside the argument, as a dependent pair where the
        // payload's type reads a held name: a collection built under the lambda and taken out
        // of its constructor has keys chosen by that name.
        TypedExprNode::Case {
            scrutinee: Some(scrut),
            branches,
            ..
        } if branches.len() == 1
            && branches[0].pattern.is_some()
            && env.reads(&branches[0].body) =>
        {
            let _g = provenance::enter(
                body_id,
                "lambda_elim.one_arm_match_as_application",
                provenance::Nature::Machinery,
            );
            let consumed = arms_variant(&branches, &scrut.ty);
            let [br] = <[Branch; 1]>::try_from(branches).expect("guarded: one branch");
            debug_assert!(
                matches!(&br.guard.node, TypedExprNode::Lit(Lit::Bool(true))),
                "a scrutinee-Case branch carries the trivial guard"
            );
            let pat = br.pattern.expect("guarded: the branch binds a pattern");
            let payload_ty = pat.binding.ty.clone();
            let w = pat.binding.name.clone();
            let vp = Expr::builtin(Builtin::VariantProject(FieldKey::Name(pat.tag())))
                .with_ty(Type::fun(consumed, payload_ty.clone()));
            let payload = Expr::apply(*scrut, vp).with_ty(payload_ty.clone());
            let lambda = Expr::lambda(&w, pat.binding.occurrence, payload_ty, br.body);
            let application = Expr::apply(payload, lambda).with_ty(body_ty.clone());
            elim_in(ctx, env, application, fun_kind)
        }

        // A **scrutinee-`Case`** over a variant inside a lambda body
        // (`λ param → match scrut { cᵢ(wᵢ) → eᵢ }`): the point-free **union of
        // tag-restricts**. The branch tags *partition* the scrutinee's domain,
        // so elimination is the same fan-out the value-`Case` above emits —
        // keyed on **tag** rather than a boolean first-match gate:
        //
        //   ⧺ᵢ ( scrut ≫ variant_project(cᵢ) ≫ (λ wᵢ → eᵢ) )
        //
        // Every element of that chain is a **morphism out of `param_ty`**, so the
        // arm is a `≫`-composition and not an application: `scrut` is the
        // scrutinee *as a function of the binder* (`param_ty ⇒ scrut_ty`, the
        // result of eliminating it), `variant_project(cᵢ)` is `scrut_ty ⇒ Pᵢ`,
        // and the eliminated arm body is `Pᵢ ⇒ V`. With several arms, a scrutinee
        // other than the parameter or a variable is first bound to a variable the arms
        // read, `let 𝑠 = scrut in ⧺ᵢ (𝑠 ≫ variant_project(cᵢ) ≫ …)`, so it is computed once.
        //
        // Each arm narrows the fed scrutinee stream to tag `cᵢ`'s partition and
        // reads that arm's inner payload (`variant_project(cᵢ)` fuses
        // restrict+project — see the builtin docs), binds the payload
        // `wᵢ`, then maps `eᵢ`. The flat `UnionOperator` re-totals the disjoint
        // partitions; exhaustiveness (one arm per scrutinee tag, enforced by
        // inference's width-subtyping) makes the union total, so no
        // `final_or_default` scalar collapse is needed — this is the fan-out
        // shape, not the C-form.
        //
        // **Outer-binder arms.** When `eᵢ` reads a name `env` holds as well as its payload
        // (`eᵢ(param, wᵢ)` — e.g. a per-key view
        // `λ __c → match __c.write { fired(w) → (time: __c.time, value: w) }`
        // reading both the record's sibling field and the fired payload), the
        // arm zips the values it captures alongside the projected payload:
        //
        //   ⧺ᵢ ( ⟨𝑠, scrut ≫ variant_project(cᵢ)⟩ ≫ (λ (𝑐, wᵢ) → eᵢ) )
        //
        // `𝑠` selects the captured values `𝑐`, as it does for a closure
        // (`src/ccl/design/optimization.md`, "Binding a value beside the input"), and is `id`
        // when the arm captures the whole input. Both components of the pair are morphisms
        // **out of the input**, which is why `𝑠` sits beside the whole
        // `scrut ≫ variant_project(cᵢ)` chain rather than inside it: the left component
        // delivers what the arm reads off the input (`__c.time` above), and
        // `scrut ≫ ⟨𝑠, variant_project(cᵢ)⟩` would read it off the *scrutinee*
        // instead — a different, strictly narrower value whenever `scrut` is a
        // projection like `param.decision`. (`⟨f, g⟩` is the fan-out
        // itself: an `Apply` of `Builtin::Zip` to the tuple of the two
        // morphisms, which is a morphism, hence `≫` on either side of it.)
        //
        // `variant_project(cᵢ)` keeps the scrutinee's *real* domain keys (a union
        // *stream* carries them explicitly), so the captured values and the
        // tag-restricted payload co-iterate by key under the
        // `zip`/`Zip`, which inner-joins on the shared keys — the left component
        // need not be pre-restricted (the join drops the non-tag-`cᵢ` positions).
        // The arm body is translated against the pair, which holds the captured names under
        // `pair.0` and `wᵢ` at `pair.1`, as the nested-lambda rule's closure does.
        TypedExprNode::Case {
            scrutinee: Some(scrut),
            branches,
            refuted,
        } if branches.iter().all(|b| b.pattern.is_some()) => {
            let value_ty = env.ty(&body_ty);
            let scrut = *scrut;
            let scrut_ty = scrut.ty.clone();
            // The scrutinee's own tag set, which the exhaustiveness check below
            // reads: every tag the scrutinee can carry must be handled by some arm.
            // Nothing here resolves a tag to a position — `variant_project` names
            // its tag — so this is the only reason the concrete type is needed.
            let variants = match strip_refinements(&scrut_ty).structure().into_owned() {
                Type::Variant(v, _) => v,
                other => {
                    return Err(LambdaElimError::Unsupported(format!(
                        "scrutinee-Case over a non-variant type {other}"
                    )));
                }
            };
            // The scrutinee as a point-free morphism `param_ty ⇒ scrut_ty`. When
            // the scrutinee is the bound parameter itself it collapses to `id`,
            // which is dropped from the compose chain.
            // A scrutinee that is a variable reads a value already bound, which the arms can
            // read without computing it again: the parameter, a name a `let` bound, or one
            // bound outside the lambda.
            let reads_bound = matches!(scrut.node, TypedExprNode::Var(_));
            let mut scrut_pf = elim_in(ctx, env, scrut, fun_kind.clone())?;
            let scrut_is_id = matches!(&scrut_pf.node, TypedExprNode::Builtin(Builtin::Id));
            // The scrutinee is computed once, however many arms read it. A scrutinee that is
            // not already a bound value is bound to a variable the arms
            // read, `let 𝑠 = scrut in ⧺ᵢ (𝑠 ≫ variant_project(cᵢ) ≫ …)`, the point-free `let` the
            // `Let` rule above builds: conversion computes the bound operator once, and a scalar
            // program reads the variable as one value. One arm reads it once, so it needs none.
            let shared = (branches.len() > 1 && !reads_bound).then(|| {
                let s = Name::scrutinee();
                let read = Expr::var(&s).with_ty(scrut_pf.ty.clone());
                (s, std::mem::replace(&mut scrut_pf, read))
            });

            // What the arms consume: the projections' shared domain.
            let consumed = arms_variant(&branches, &scrut_ty);

            let mut arms: Vec<Expr> = Vec::with_capacity(branches.len());
            // Each branch's tag position, collected to check exhaustiveness and
            // one-arm-per-tag after the loop — load-bearing invariants inference's
            // stamping guarantees but that are not type-enforced at this boundary.
            let mut seen_tags: Vec<FieldKey> = Vec::with_capacity(branches.len());
            for br in branches {
                // A scrutinee-Case is a pattern match, not a guarded conditional:
                // its branches carry the trivial `true` guard. Variant elimination
                // dispatches on the tag and does not thread a secondary guard, so a
                // non-trivial one would be silently dropped.
                debug_assert!(
                    matches!(&br.guard.node, TypedExprNode::Lit(Lit::Bool(true))),
                    "scrutinee-Case branch carries a non-trivial guard; variant \
                     elimination dispatches on the tag and does not thread guards"
                );
                let pat = br
                    .pattern
                    .expect("guarded: scrutinee-Case branches all bind a pattern");
                // Projecting names the tag, so an arm the scrutinee's *type* does
                // not list needs no special handling: `variant_project` yields an
                // empty restriction for a tag the value never carries, which is
                // exactly what width subtyping means. Nothing to resolve, nothing
                // to reject.
                let tag_key = FieldKey::Name(pat.tag());
                seen_tags.push(tag_key.clone());
                let payload_ty = pat.binding.ty.clone();
                let payload_name = pat.binding.name.clone();
                // variant_project(cᵢ) : arms_variant ⇒ Pᵢ (the tag-restricting
                // projection). Its domain is the arms' tag set, not the scrutinee's
                // — see `arms_variant`.
                let vp = Expr::builtin(Builtin::VariantProject(tag_key))
                    .with_ty(Type::fun(env.ty(&consumed), env.ty(&payload_ty)));
                // Does `eᵢ` read a name the environment holds as well as its payload?
                let uses_outer = ctx.reads(env, &payload_name, &br.body);

                let arm = if !uses_outer {
                    // Payload-only: scrut ≫ variant_project(cᵢ) ≫ (λ wᵢ → eᵢ).
                    let arm_fn = elim_lambda(ctx, &payload_name, &env.ty(&payload_ty), br.body)?;
                    let mut chain: Vec<Expr> = Vec::with_capacity(3);
                    if !scrut_is_id {
                        chain.push(scrut_pf.duplicate());
                    }
                    chain.push(vp);
                    chain.push(arm_fn);
                    arm_compose(chain, param_ty.clone(), &value_ty, &fun_kind)
                } else {
                    // Outer-binder: zip the captured values alongside the projected
                    // payload, then feed the pair to `eᵢ`, translated over that pair
                    // (`src/ccl/design/optimization.md`, "Binding a value beside the
                    // input").
                    let mut reads = ctx.read_by(env, &payload_name, &br.body);
                    reads.extend(env.held(crate::ccl::free_names::names_in_type(&payload_ty)));
                    let captured = Captured::beside(
                        env,
                        &reads,
                        &payload_ty,
                        ctx.fresh_pair_name(),
                        &fun_kind,
                    );
                    let pair = ctx.fresh_pair_name();
                    // The payload's type may read the captured values, as the zip feeding the
                    // pair states it.
                    let pair_ty = Type::dep_tuple(vec![
                        (
                            Some(captured.env.binder.clone()),
                            captured.env.input.clone(),
                        ),
                        (Some(payload_name.clone()), captured.env.ty(&payload_ty)),
                    ]);
                    let inner = captured.env.closure(&pair, &pair_ty, &payload_name);
                    // λ (captures, wᵢ) → eᵢ  ⟹  point-free `(C, Pᵢ) ⇒ V`.
                    let arm_fn2 = elim_in(ctx, &inner, br.body, FunKind::Compute)?;
                    // Payload morphism `param_ty ⇒ Pᵢ` (scrut ≫ variant_project(cᵢ)).
                    let payload_pf = if scrut_is_id {
                        vp
                    } else {
                        typed_compose(vec![scrut_pf.duplicate(), vp])
                    };
                    // The captured values, `param_ty ⇒ C`; the zip's `Zip` restricts them to
                    // the tag-`cᵢ` keys by inner-join.
                    let outer_pf = captured.selection.unwrap_or_else(|| {
                        id().with_ty(Type::fun(param_ty.clone(), param_ty.clone()))
                    });
                    // ⟨𝑠, scrut ≫ variant_project(cᵢ)⟩ : param_ty ⇒ (C, Pᵢ).
                    let pair_stream = zip_pair(outer_pf, payload_pf, &fun_kind);
                    arm_compose(
                        vec![pair_stream, arm_fn2],
                        param_ty.clone(),
                        &value_ty,
                        &fun_kind,
                    )
                };
                arms.push(arm);
            }
            // Two invariants, and note they are now **directional** — which is the
            // point of keying arms by tag rather than by position.
            //
            // No duplicate tag: two arms projecting one tag would union two
            // partitions onto the same domain positions, a monotonic-merge
            // violation.
            debug_assert!(
                {
                    let mut s = seen_tags.clone();
                    s.sort();
                    s.dedup();
                    s.len() == seen_tags.len()
                },
                "scrutinee-Case has two branches for one tag"
            );
            // Exhaustive *over the scrutinee's* tags: every tag the scrutinee can
            // carry must be handled, or the union re-totals to a domain with gaps.
            // The converse is deliberately **not** required: arms for tags the
            // scrutinee cannot carry are dead, project empty, and contribute
            // nothing — so a `match` written for a wider type than the scrutinee
            // was inferred to have is fine, and needs no arms pruned away.
            //
            // A constructor an `unreachable` arm names has no branch, and inference kept its
            // tag in `refuted` by proving or requiring that the scrutinee never carries it
            // (`src/ccl/design/type-inference.md`, "Unreachable arms"). The arms then cover
            // every tag the scrutinee carries.
            debug_assert!(
                variants.iter().all(|(k, _)| {
                    seen_tags.contains(k)
                        || matches!(k, FieldKey::Name(tag) if refuted.tags.contains(tag))
                }),
                "scrutinee-Case is non-exhaustive: scrutinee tags {:?} are not all \
                 covered by arms {:?} or refuted by inference {:?}",
                variants.iter().map(|(k, _)| k).collect::<Vec<_>>(),
                seen_tags,
                refuted.tags
            );
            let cases = match arms.len() {
                0 => unreachable!("a scrutinee-Case has at least one branch"),
                1 => arms.pop().expect("len == 1"),
                // A **disjoint join**, not a copairing: these arms restrict the
                // *same* fed domain — by first-match, or by tag — so the result
                // lands back on it rather than on a coproduct of per-arm domains.
                // It is typed as the eliminated lambda, kind and binder alike, for the
                // same reason every other rebuild here is: the join is that lambda's
                // point-free form, not a new decision about what the value is. A value
                // whose type reads `param` keeps the binder over it.
                _ => Expr::disjoint_join(arms).with_ty(result_ty.clone()),
            };
            Ok(match shared {
                Some((s, scrut_pf)) => {
                    Expr::let_bind(s, Occurrence::mint(), scrut_pf, cases).with_ty(result_ty)
                }
                None => cases,
            })
        }

        // A scrutinee-`Case` with a **default arm** inside a lambda. The arm above
        // handles the all-tagged fan-out; a tag-less branch has no `variant_project`
        // to narrow with, so it would have to become a `final_or_default` default —
        // and there is no scalar collapse in the fan-out shape to hang one on. The
        // scalar C-form has that collapse and so supports the default arm there.
        //
        // Unreachable from source today: nothing puts a `match` inside a lambda that
        // survives to here — a UDF body is inlined at its call sites, a comprehension
        // element cannot hold a statement, and a for-loop body's `match` is a
        // statement-position tag-`Case` that
        // [`tag_case_to_guard_case`](crate::ccl::ccl_utils::tag_case_to_guard_case)
        // has already turned into guards. Named rather than left to the catch-all
        // below, so that whichever of those opens up first reports this instead of a
        // debug dump.
        TypedExprNode::Case {
            scrutinee: Some(_),
            branches,
            ..
        } if branches.iter().any(|b| b.pattern.is_none()) => Err(LambdaElimError::Unsupported(
            "a `match` with a `case _:` default arm inside a lambda body: the \
                 tag fan-out has no scalar collapse to carry the default"
                .to_string(),
        )),

        // Unsupported constructs.
        body => Err(LambdaElimError::Unsupported(format!(
            "unsupported body kind in lambda elimination for param '{param}' in body {body:?}"
        ))),
    }
}

// ---------------------------------------------------------------------------
// Top-level traversal
// ---------------------------------------------------------------------------

/// Traverse `expr` and eliminate all [`TypedExprNode::Lambda`] nodes, outside-in.
///
/// Applies [`elim_lambda`] to each lambda encountered.  After elimination
/// the result is recursed to handle any lambdas in sub-expressions.  Non-lambda
/// nodes are recursed into to reach nested lambdas.
fn elim_lambdas(ctx: &mut ElimContext, expr: Expr) -> Result<Expr, LambdaElimError> {
    crate::util::ensure_sufficient_stack(|| elim_lambdas_impl(ctx, expr))
}

fn elim_lambdas_impl(ctx: &mut ElimContext, expr: Expr) -> Result<Expr, LambdaElimError> {
    // A `Cast` records its function type twice, on the node and on `target`, and
    // `emit_cast` reads the kind off `target`. A rewrite that rebuilds a surviving cast
    // takes the target's answer for the node too (`ccl_utils::canonical_cast_ty`), so the
    // two agree by the time elimination sees one; a disagreement here means a rewrite wrote
    // one copy and not the other.
    #[cfg(debug_assertions)]
    if let TypedExprNode::Cast { target, .. } = &expr.node {
        debug_assert!(
            expr.ty.fun_kind() == target.fun_kind(),
            "a cast's node and target disagree on kind: {}",
            symbolic(&expr)
        );
    }
    log::trace!("elim_lambdas: eliminating {}", symbolic(&expr));
    // Names the node this call was handed. Every arm below rewrites it and every
    // node the pass touches passes through here exactly once, so each arm's
    // products — combinator scaffolding, the catch-all's structural rebuild —
    // take it as their parent with no arm knowing. Two arms open a second
    // recording on this same node: not a capture gap, but a recording carries one
    // label and one nature for its whole extent, and those two expand a construct
    // the user wrote.
    let node_id = expr.node_id();
    let _g = provenance::enter(
        node_id,
        "lambda_elim.point_free",
        provenance::Nature::Machinery,
    );
    let TypedExpr {
        node,
        ty,
        user_annotation,
        site,
        ..
    } = expr;
    // The node's own function type, read in every build: the `Lambda` arm carries its
    // kind into elimination (a lambda's point-free form denotes what the lambda
    // did) and re-closes a Σ over the result. The debug-build invariant asserts
    // below also compare against it.
    let original_ty = ty.clone();
    // Set by the `Let` arm when it re-ran the closing discharge: that arm is the
    // one place elimination is meant to change a node's type, because the type
    // holds a term the pass rewrote. Read only by the invariant assert below,
    // so it exists only where that assert does.
    //
    // It **disables** the invariant for that arm rather than restating it. The
    // strong form is to compare `original_ty` against the recorded discharge
    // re-applied — `[v ↦ elim(def)]` on the type the node arrived with, which is
    // what the arm computes — and it is not asserted because `original_ty` holds
    // the uneliminated `def` at an unknown depth inside a predicate, so recovering
    // the pre-image needs the same walk the arm performs and the assert would
    // compare the arm against itself.
    #[cfg(debug_assertions)]
    let mut reclosed_let_ty = false;
    let result = match node {
        // Lambda: eliminate then continue. (Domain refinements ride the type
        // lattice via `cast`; the cast-wrapped-lambda arm below handles the
        // dependent case.)
        TypedExprNode::Lambda { params, body } => {
            let param = crate::ccl::into_one_param(params);
            // Render the pre-elimination lambda only in debug builds — the string
            // feeds just the assert below. Built as a `throwaway` over an
            // id-preserving copy, so the render mints nothing: a node minted
            // here would advance the global id counter in debug builds alone, and
            // every id the rest of the compile mints would differ from the release
            // one for the same program.
            #[cfg(debug_assertions)]
            let original = symbolic(&Expr::throwaway(TypedExprNode::Lambda {
                params: vec![param.clone_preserving_ids()],
                body: Box::new(body.as_ref().clone_preserving_ids()),
            }));
            let mut result = elim_lambda_kinded(
                ctx,
                &param.name,
                &param.ty,
                *body,
                original_ty.fun_kind().cloned().unwrap_or(FunKind::Compute),
            )?;
            // **Bind the sum back over the eliminated morphism.** A Σ-typed lambda *is* a
            // collection over the witness; eliminating the lambda yields the sum's body — the
            // point-free construction builds a plain function, having nothing at hand that
            // says the morphism is a collection — and rebuilding against the original type
            // is what puts the binder back. Without it the morphism keeps a witness domain
            // with nothing binding it, which the free-witness check reports at the pass
            // boundary and the assert below reports here.
            result.ty = Type::sum_like(&mut Closed::default(), &original_ty, result.ty);
            // Compare modulo Pi binder *presence*: the point-free
            // construction keeps a dependent morphism's own binder (same
            // `Name`, uid-preserved) but rebuilds a built-in's own function type
            // with `name: None`; see `Type::without_pi_names`.
            #[cfg(debug_assertions)]
            assert!(
                original_ty.without_pi_names() == result.ty.without_pi_names(),
                "{}\nto\n{}\nwith {} vs {}",
                original,
                symbolic(&result),
                original_ty,
                result.ty
            );
            elim_lambdas(ctx, result)
        }

        // Filter pattern: Compose([..src.., Lambda(x, Case([guard→action, true→unit]))])
        // ⟹ src_restricted ≫ elim(x, action)
        //
        // Recognised here rather than inside the Lambda arm because the refinement
        // must be attached to the source (the preceding compose elements), which is
        // only visible at the Compose level.
        // TODO once refinements are properly propagated everywhere, we should be able to remove
        // this special case.
        //
        // Early return bypasses the original_ty == e.ty assertion because the
        // Refinement added to the domain is not present in the inferred compose type.
        TypedExprNode::Compose(mut terms)
            if terms.len() >= 2
                && matches!(
                    terms.last(),
                    Some(Expr {
                        node: TypedExprNode::Lambda { body, .. },
                        ..
                    }) if is_filter_case_body(body)
                ) =>
        {
            // The recording names the whole `Compose`: the source this arm emits
            // stands in for the composition *and* its trailing filter lambda. The
            // `Compose` is the outermost of the two. A comprehension's `if` clause
            // becoming a domain refinement is a `Nature::Expansion` of what the
            // user wrote.
            let _fg =
                provenance::enter(node_id, "lambda_elim.filter", provenance::Nature::Expansion);
            let lambda = terms.pop().unwrap();
            let (param, filter_body) = match lambda.node {
                TypedExprNode::Lambda { params, body } => {
                    (crate::ccl::into_one_param(params), *body)
                }
                _ => unreachable!(),
            };
            let (guard, true_body) = extract_filter_case(filter_body);
            let raw_target = if terms.len() == 1 {
                terms.remove(0)
            } else {
                Expr::compose(terms)
            };
            let target_elim = elim_lambdas(ctx, raw_target)?;
            let pred_elem = elim_lambda(ctx, &param.name, &param.ty, guard)?;
            let pred_elem = elim_lambdas(ctx, pred_elem)?;
            let pred_on_source = typed_compose(vec![target_elim.duplicate(), pred_elem]);
            let source_domain = target_elim.ty.domain().unwrap();
            let source_codomain = target_elim.ty.codomain().unwrap();
            let refinement = Refinement::born(Rc::new(pred_on_source));
            let refined_domain = Type::refined_one(source_domain, refinement);
            // A **domain-only** rewrite of the source, so it keeps the source's
            // own function type: `fun_like`, not a bare `Type::fun`, which would rebuild
            // a collection as a compute function (`src/ccl/design/type-inference.md`,
            // "4.6 Data vs compute functions").
            let refined_ty = Type::fun_like(&target_elim.ty, refined_domain, source_codomain);
            let refined_source = target_elim.with_ty(refined_ty);
            let body_elim = elim_lambda(ctx, &param.name, &param.ty, true_body)?;
            let result = typed_compose(vec![refined_source, elim_lambdas(ctx, body_elim)?]);
            return Ok(result);
        }

        // BinOp (non-Compose): desugar to function application form.
        // `a op b` ≡ `(a, b) ▷ op_fn` — mirrors what `elim_lambda` does for
        // the same pattern inside a lambda body, making the CCL uniform.
        TypedExprNode::BinOp {
            left, op, right, ..
        } => {
            let left_elim = elim_lambdas(ctx, *left)?;
            let right_elim = elim_lambdas(ctx, *right)?;
            let tuple_ty = Type::Tuple(vec![left_elim.ty.clone(), right_elim.ty.clone()]);
            let fn_ty = Type::compute_fun_or_hole(&tuple_ty, &ty);
            let tuple = Expr::tuple(vec![left_elim, right_elim]).with_ty(tuple_ty);
            let fn_var = Expr::builtin(Builtin::BinOp(op)).with_ty(fn_ty);
            let mut desugared = Expr::apply(tuple, fn_var);
            desugared.ty = ty;
            Ok(desugared)
        }

        // Copair at top level: an N-ary value-form node that
        // represents the eager merge of N collections.  Recurse into each
        // operand (each may itself contain lambdas to eliminate) and keep
        // the node — operator conversion compiles it directly to a
        // `UnionOperator`.  No need to lift through `Apply`/`Tuple`/`Builtin`
        // since there is no surrounding lambda parameter to thread through.
        TypedExprNode::Copair(ops) => {
            let elim_ops: Vec<Expr> = ops
                .into_iter()
                .map(|o| elim_lambdas(ctx, o))
                .collect::<Result<_, _>>()?;
            let mut result = Expr::copair(elim_ops);
            result.ty = ty;
            Ok(result)
        }

        // UnaryOp: desugar to function application form.
        // `op(x)` ≡ `x ▷ op_fn` — mirrors `elim_lambda`'s treatment.
        TypedExprNode::UnaryOp(op, inner, _) => {
            let op_builtin = Builtin::for_unaryop(op);
            let inner_elim = elim_lambdas(ctx, *inner)?;
            let fn_ty = Type::compute_fun_or_hole(&inner_elim.ty, &ty);
            let fn_var = Expr::builtin(op_builtin).with_ty(fn_ty);
            let mut desugared = Expr::apply(inner_elim, fn_var);
            desugared.ty = ty;
            Ok(desugared)
        }

        TypedExprNode::Aggregate { input, kind } => {
            let input2 = elim_lambdas(ctx, *input)?;
            let agg_builtin = Builtin::for_aggregate(kind);
            let agg_ty = Type::compute_fun_or_hole(&input2.ty, &ty);
            Ok(Expr::apply(input2, Expr::builtin(agg_builtin).with_ty(agg_ty)).with_ty(ty))
        }

        TypedExprNode::Error => crate::unexpected_error_node!(),

        // Value-selecting guard `Case`: the literal union-of-restricts. A
        // scalar / compute result takes the C-form (gated one-shot lifts +
        // `final_or_default`); a data-collection result takes the gate fan-out
        // (each whole arm restricted then unioned). A pattern-matching
        // `Case` (`scrutinee: Some`) is not handled here yet.
        TypedExprNode::Case {
            scrutinee: None,
            branches,
            refuted,
        } if branches.iter().all(|b| b.pattern.is_none()) => {
            // Names the `Case`: both builders' scaffolding — the C-form's gated
            // lifts and `final_or_default`, the fan-out's restricted arms — stands
            // in for this one node. Guards and bodies are walked by
            // `elim_lambdas`/`elim_lambda` and named on their own ids, so what
            // lands here is exactly the union scaffolding. `Nature::Expansion`:
            // the user's `if`/`elif`/`else` is being expanded, not plumbed.
            let _cg = provenance::enter(
                node_id,
                "lambda_elim.value_case",
                provenance::Nature::Expansion,
            );
            // Flatten `elif` chains to one partition first, so a nested
            // conditional collection collapses into a single N-choice fan-out.
            // A **collection**-result `Case` is left standing. Realizing it — gating
            // each arm by its first-match path condition and unioning — is a
            // logical-to-executable rewrite, which is `planning`'s job, not lambda
            // elimination's; and performing it here would type the result as a tagged union
            // while inference had given it a Σ, leaving this pass no longer
            // type-preserving and the two forms to be reconciled by a subtyping rule that
            // does not exist — relating a tagged union to a sum is introduction
            // (`src/ccl/design/type-inference.md`, "Only a term builds a sum").
            //
            // The scalar / compute C-form stays: it produces a *scalar*, so there is no
            // collection type to disagree about, and nothing downstream would know to
            // build it.
            if is_collection_result(&ty) {
                let mut expr = Expr::new(TypedExprNode::Case {
                    scrutinee: None,
                    branches,
                    refuted,
                })
                .with_ty(ty);
                expr.try_map_children(|child| elim_lambdas(ctx, child))?;
                return Ok(expr);
            }
            let branches = flatten_trailing_value_case(branches);
            let result = build_value_case_cform(ctx, branches, ty)?;
            Ok(result)
        }

        // **A one-arm match in value position is a `let`** of its payload:
        // `match 𝑠 { 𝑐(𝑤) → 𝑒 }` is `let 𝑤 = 𝑠 ▷ variant_project(𝑐) in 𝑒`. The one tag
        // is every tag the scrutinee carries, so the projection is total and there is
        // nothing to select between: no one-shot driver, no union, no collapse. That
        // also holds when `𝑒` is a collection, which the C-form below cannot collapse to.
        TypedExprNode::Case {
            scrutinee: Some(scrut),
            branches,
            ..
        } if branches.len() == 1 && branches[0].pattern.is_some() => {
            let _g = provenance::enter(
                node_id,
                "lambda_elim.one_arm_match_as_let",
                provenance::Nature::Machinery,
            );
            let consumed = arms_variant(&branches, &scrut.ty);
            let [br] = <[Branch; 1]>::try_from(branches).expect("guarded: one branch");
            debug_assert!(
                matches!(&br.guard.node, TypedExprNode::Lit(Lit::Bool(true))),
                "a scrutinee-Case branch carries the trivial guard"
            );
            let pat = br.pattern.expect("guarded: the branch binds a pattern");
            let payload_ty = pat.binding.ty.clone();
            let vp = Expr::builtin(Builtin::VariantProject(FieldKey::Name(pat.tag())))
                .with_ty(Type::fun(consumed, payload_ty.clone()));
            let payload = Expr::apply(*scrut, vp).with_ty(payload_ty);
            // An arm answering its payload is the projection itself.
            if matches!(&br.body.node, TypedExprNode::Var(v) if *v == pat.binding.name) {
                return elim_lambdas(ctx, payload);
            }
            let result = elim_lambdas(ctx, Expr::let_in(pat.binding, payload, br.body))?;
            // The `let` lifts its body's type past the binder by discharging it with
            // the projection, where the `Case` was typed with the binder discharged by
            // inference; the two name one value.
            #[cfg(debug_assertions)]
            {
                reclosed_let_ty = true;
            }
            Ok(result)
        }

        // A **scalar scrutinee-`Case`** — a `match` in value position with no
        // enclosing lambda. Compiles to the same C-form the scalar *guard*-`Case`
        // uses, with the boolean gate replaced by the tag projection.
        TypedExprNode::Case {
            scrutinee: Some(scrut),
            branches,
            refuted,
        } if branches
            .iter()
            .enumerate()
            .all(|(i, b)| b.pattern.is_some() || i + 1 == branches.len()) =>
        {
            // A collection-valued `match` selects by tag tests as an `if` selects by its
            // guards, and is left standing for planning to realize, as the guard `Case` above
            // is. The C-form collapses one row to a scalar, which a collection
            // standing under an enclosing loop's positions is not.
            if is_collection_result(&ty) {
                // An arm's payload binder is a `let` of the projection here, where the C-form
                // made it a lambda's parameter, so the List rule never sees a list literal
                // reading it: a list's elements are constants, and one reading the payload
                // varies with it.
                for branch in &branches {
                    if let Some(pattern) = &branch.pattern
                        && let Some((read, list)) =
                            list_element_reading(&pattern.binding.name, &branch.body)
                    {
                        return Err(LambdaElimError::VaryingListElement {
                            binder: pattern.binding.name.clone(),
                            read,
                            list,
                        });
                    }
                }
                let case = Expr::new(TypedExprNode::Case {
                    scrutinee: Some(scrut),
                    branches,
                    refuted,
                })
                .with_ty(ty);
                return elim_lambdas(
                    ctx,
                    crate::ccl::ccl_utils::value_tag_case_to_guard_case(case),
                );
            }
            let result = build_scrutinee_case_cform(ctx, *scrut, branches, ty)?;
            Ok(result)
        }

        // Control-flow constructs not yet supported.
        node @ TypedExprNode::Case { .. } => Err(LambdaElimError::Unsupported(format!(
            "unsupported node kind in lambda elimination: {node:?}"
        ))),

        // A `let`'s type is its body's, lifted past the binder by the closing
        // discharge `[v ↦ def]` (`src/ccl/design/type-inference.md`, "`let`
        // binders and scope exit"). Elimination rewrites `def`, so a type
        // embedding it is rebuilt from the eliminated definition: the recorded
        // type carries the term as it stood before this pass, and the post-pass
        // check reconstructs the node from the tree it is handed.
        // `elim_lambda_kinded`'s `Let` arm closes the same way; this is that
        // rule where no lambda encloses the binding.
        //
        // A binding whose body type does not name the binder keeps the recorded
        // type verbatim, so elimination changes a node's type only where the
        // term it holds changed.
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            let def = elim_lambdas(ctx, *bound_expr)?;
            let new_body = elim_lambdas(ctx, *body)?;
            // An opaque binder holds no term in the node's type, so elimination
            // leaves that type alone: its binder is still spelled by name, as
            // inference left it (`Typing::close_let_type`).
            let ty = if binding.transparency == BindingTransparency::Transparent
                && crate::ccl::subst::type_free_vars(&new_body.ty).contains(&binding.name)
            {
                #[cfg(debug_assertions)]
                {
                    reclosed_let_ty = true;
                }
                // `clone_preserving_ids` splices the *eliminated* definition into
                // the node's type, so this type holds a term that a
                // structurally-equal predicate elsewhere on the tree — one riding
                // a node the pass reached by another route — need not hold. That
                // is the sharing split `tests/it/predicate_sharing.rs` guards
                // against, and the discharge has to hold the eliminated term:
                // the post-pass check reconstructs this node from the tree it is
                // handed, which holds only that one. Whether the two ever diverge
                // in practice is open.
                Subst::discharge(binding.name.clone(), def.clone_preserving_ids())
                    .apply_type(&new_body.ty)
            } else {
                ty
            };
            let mut expr = Expr::new(TypedExprNode::Let {
                binding,
                bound_expr: Box::new(def),
                body: Box::new(new_body),
            })
            .with_ty(ty);
            expr.user_annotation = user_annotation;
            Ok(expr)
        }

        // Pure structural recursion: Apply, plain Compose, Tuple, Record,
        // List, ExprStmt, Feed, Define, and the atoms (no children to walk).
        node => {
            // TODO(preserve): a pure structural recursion rebuilds the same
            // logical node, so `Expr::preserve(node_id, node)` carrying the
            // input's id would serve as well as this mint. It would buy id
            // correspondence across the pass: a pre-elim id would still name the
            // same node afterwards.
            //
            // `planning/groupby` blocks it. That recognizer lifts a key function
            // out of a refinement predicate into the term tree, and relies on
            // `lambda_elim::run` re-minting every node so the lifted copy carries
            // no id that is still live elsewhere. Preserving ids here lands
            // duplicates at that lift, which
            // `groupby_recognition_lifts_the_key_without_aliasing` pins as a
            // property rather than as a mechanism. Settling mint-vs-preserve for
            // the catch-all arm wants its own change.
            //
            // Either way the mint is recorded: the traversal's recording is open
            // here, so the rebuilt node claims parentage at the node it replaced.
            // A preserve would add the id correspondence on top.
            let mut expr = Expr::new(node).with_ty(ty);
            expr.user_annotation = user_annotation;
            // A site rides the node it names, as a `@LoadFrom`'s does.
            expr.site = site;
            expr.try_map_children(|child| elim_lambdas(ctx, child))?;
            Ok(expr)
        }
    };
    #[cfg(debug_assertions)]
    if let Ok(e) = &result {
        assert!(
            reclosed_let_ty || original_ty.without_pi_names() == e.ty.without_pi_names(),
            "lambda elimination changed a node's type: {} vs {}",
            original_ty,
            e.ty
        );
    }
    result
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::{
        ArithmeticKind, BaseType, BinOpKind, BindingTransparency, CompareKind, Expr, Lit, Name,
        Refinement, RefinementSet, Type, symbolic::symbolic,
    };
    use test_log::test;

    // -----------------------------------------------------------------------
    // Helpers
    // -----------------------------------------------------------------------

    fn var(s: &str) -> Expr {
        Expr::var(s)
    }

    /// `(k: Int) ⇒ {Int | k}` — a morphism whose codomain references its own binder.
    fn dependent_morphism(binder: &Name) -> Type {
        let int = Type::Base(BaseType::Int);
        Type::pi_kinded(
            binder,
            int.clone(),
            Type::refined(
                int.clone(),
                RefinementSet::one(Refinement::born(Rc::new(
                    Expr::var(binder.clone()).with_ty(int),
                ))),
            ),
            FunKind::Compute,
        )
    }

    /// A nominal scrutinee's projections consume its type with only its own refinement
    /// peeled: a refinement inside a type argument is part of what the arms' binders read.
    #[test]
    fn a_nominal_scrutinee_keeps_its_arguments_refinements() {
        use crate::ccl::nominal::{NominalCtor, NominalDecl};
        use crate::ccl::ty::TypeParam;
        let span = chl_parser::ast::Span::new(chl_parser::FileId::ROOT, 0, 0);
        let t = TypeParam::declared("T");
        let decl = NominalDecl::declared("Box".into(), vec![Rc::clone(&t)], span, false);
        decl.define(vec![NominalCtor::unwritten(
            "boxed".into(),
            span,
            vec![(None, Type::Param(t))],
        )])
        .expect("`boxed` names `T`");
        let refine = |base: Type, by: &str| {
            let bool_ty = Type::Base(BaseType::Bool);
            Type::refined(
                base,
                RefinementSet::one(Refinement::born(Rc::new(var(by).with_ty(bool_ty)))),
            )
        };
        let argument = refine(Type::Base(BaseType::Int), "p");
        let boxed = Type::Nominal(decl, vec![argument]);
        assert_eq!(arms_variant(&[], &refine(boxed.clone(), "q")), boxed);
    }

    /// `Int ⇒ Int` — a morphism over the same domain, depending on nothing.
    fn plain_morphism() -> Expr {
        let int = Type::Base(BaseType::Int);
        var("f").with_ty(Type::fun(int.clone(), int))
    }

    /// A zip whose **second** operand is the dependent one keeps the binder.
    ///
    /// The pair's codomain holds both operands' codomains, so a reference the second
    /// carries is in the pair's codomain too, and an unnamed function whose codomain
    /// references a binder is what `subst::open_codomain` rejects — the `Apply` arm calls it
    /// on this very type one line after building it.
    #[test]
    fn a_zip_takes_its_binder_from_either_operand() {
        let binder = Name::raw("k");
        let f = plain_morphism();
        let g = var("g").with_ty(dependent_morphism(&binder));
        let paired = zip_pair_ty(&f, &g, &FunKind::Compute);
        assert!(
            matches!(&paired, Type::Fun { binder: crate::ccl::FunBinder::Whole(n), .. } if n == &binder),
            "the pair binds what its second operand names, got {paired}",
        );
        // The name is half the property. The index the second operand carries has to sit
        // at the depth the pair's own codomain puts it, so that it opens at the pair's
        // binder — which is what the `Apply` arm asks for one line after building this
        // type. The first assertion below keeps the fixture dependent, without which the
        // second holds vacuously.
        let Type::Fun { codomain, .. } = &paired else {
            unreachable!("matched a Fun above")
        };
        assert!(
            crate::ccl::subst::references_enclosing_function(codomain),
            "the fixture's second operand is the dependent one, got {codomain}",
        );
        let opened = crate::ccl::subst::open_codomain(&paired, codomain);
        assert!(
            !crate::ccl::subst::references_enclosing_function(&opened),
            "the pair's binder opens its second operand's reference, got {opened}",
        );
    }

    /// A **refined** function operand is still a function.
    ///
    /// `{(k: Int) ⇒ B | p}` pairs as `(k: Int) ⇒ (…, B)`: the pair reads the domain, the
    /// codomain and the binder through the refinement, as [`Type::fun_kind`] reads the kind.
    /// Reading the bare [`Type::Fun`] instead drops the pair to [`Type::Hole`], which is also
    /// what an operand of no known shape yields, so the loss is silent.
    #[test]
    fn a_zip_reads_through_a_refined_operand() {
        let binder = Name::raw("k");
        let refined = Type::refined_one(
            dependent_morphism(&binder),
            Refinement::born(Rc::new(
                Expr::lit(Lit::Bool(true)).with_ty(Type::Base(BaseType::Bool)),
            )),
        );
        let f = plain_morphism();
        let g = var("g").with_ty(refined);
        let paired = zip_pair_ty(&f, &g, &FunKind::Compute);
        assert!(
            matches!(&paired, Type::Fun { binder: crate::ccl::FunBinder::Whole(n), .. } if n == &binder),
            "a refined operand is still a function, so the pair binds what it names, \
             got {paired}",
        );
    }

    /// Eliminating a lambda preserves its [`FunKind`].
    ///
    /// The point-free form denotes what the lambda denoted, so a lambda that was
    /// a collection stays one. It is not automatic: elimination rebuilds the
    /// function type through constructors ([`Type::compute_fun_or_hole`], `Type::pi`)
    /// that mint `Compute`, and after elimination the domain no longer
    /// distinguishes the two — a collection's is its index set, a morphism's its
    /// element type, and both are just types.
    #[test]
    fn elim_lambda_preserves_the_fun_kind() {
        let int = Type::Base(BaseType::Int);
        let body = Expr::binop(
            var("x").with_ty(int.clone()),
            BinOpKind::Arithmetic(ArithmeticKind::Add),
            lit(1).with_ty(int.clone()),
        )
        .with_ty(int.clone());
        for fun_kind in [FunKind::Data(None), FunKind::Compute] {
            let lambda = Expr::lambda("x", Occurrence::mint(), int.clone(), body.duplicate())
                .with_ty(Type::Fun {
                    binder: crate::ccl::FunBinder::None,
                    fun_kind: fun_kind.clone(),
                    domain: Box::new(int.clone()),
                    codomain: Box::new(int.clone()),
                    capabilities: crate::ccl::capabilities::Capabilities::none(),
                });
            let out = run(lambda).expect("elimination succeeds");
            let Type::Fun { fun_kind: got, .. } = &out.ty else {
                panic!(
                    "eliminating a lambda yields a function type, got {}",
                    out.ty
                );
            };
            assert_eq!(
                format!("{got:?}"),
                format!("{fun_kind:?}"),
                "eliminating a {fun_kind:?} lambda gave {} — the rebuild flattened the fun_kind",
                out.ty
            );
        }
    }

    fn app(arg: Expr, func: Expr) -> Expr {
        Expr::apply(arg, func)
    }

    fn lit(n: i64) -> Expr {
        Expr::lit(Lit::int(n))
    }

    /// `Int` base type, used to give test expressions concrete types for the
    /// typechecker.
    fn int_ty() -> Type {
        Type::Base(BaseType::Int)
    }

    /// Build a `Fun(a, b)` type.
    fn fun_ty(a: Type, b: Type) -> Type {
        Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: FunKind::Compute,
            domain: Box::new(a),
            codomain: Box::new(b),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        }
    }

    /// `Bool` base type, for predicate bodies and other boolean-typed nodes.
    fn bool_ty() -> Type {
        Type::Base(BaseType::Bool)
    }

    #[test]
    fn operation_abstraction_matches_an_operand_after_value_refinements_are_erased() {
        let name = Name::fresh("limit");
        let refined = Type::refined_one(
            int_ty(),
            Refinement::born(Rc::new(
                Expr::binop(
                    Expr::var(Name::elem()).with_ty(int_ty()),
                    BinOpKind::Compare(CompareKind::Greater),
                    lit(0).with_ty(int_ty()),
                )
                .with_ty(bool_ty()),
            )),
        );
        let quoted = Expr::var(&name).with_ty(refined);
        let operand = Expr::var(&name).with_ty(int_ty());
        let result = Type::refined_one(
            int_ty(),
            Refinement::born(Rc::new(
                Expr::binop(
                    Expr::var(Name::elem()).with_ty(int_ty()),
                    BinOpKind::Compare(CompareKind::Equals),
                    quoted,
                )
                .with_ty(bool_ty()),
            )),
        );
        let ty = operation_type(&[&operand], &int_ty(), &result);
        assert!(crate::ccl::subst::type_free_vars(&ty).is_empty());
    }

    #[test]
    fn operation_abstraction_distinguishes_projection_domains() {
        let x = Name::fresh("x");
        let pair_ty = Type::tuple(vec![Type::tuple(vec![int_ty(), int_ty()]), int_ty()]);
        let pair = Expr::var(&x).with_ty(pair_ty.clone());
        let inner = Expr::projection_of(&Expr::projection_of(&pair, 0), 1);
        let predicate = Expr::binop(
            Expr::var(Name::elem()).with_ty(int_ty()),
            BinOpKind::Compare(CompareKind::Equals),
            inner,
        )
        .with_ty(bool_ty());
        let result = Type::refined_one(int_ty(), Refinement::born(Rc::new(predicate)));
        let projection = Expr::proj_index(1).with_ty(pair_ty.projection_type(1).unwrap());
        let input = Type::tuple(vec![pair_ty, projection.ty.clone()]);
        let ty = operation_type(&[&pair, &projection], &input, &result);
        assert!(crate::ccl::subst::type_free_vars(&ty).is_empty());
        crate::ccl::infer::typecheck_against_std(&Expr::builtin(Builtin::Apply).with_ty(ty))
            .unwrap();
    }

    #[test]
    fn operation_abstraction_reaches_a_quoted_cast_target() {
        let limit = Name::fresh("limit");
        let uint = Type::Base(BaseType::UInt);
        let operand = Expr::var(&limit).with_ty(uint.clone());
        let guard = Expr::binop(
            Expr::var(Name::elem()).with_ty(uint.clone()),
            BinOpKind::Compare(CompareKind::Greater),
            operand.duplicate(),
        )
        .with_ty(bool_ty());
        let domain = Type::refined_one(Type::UIntRange(3), Refinement::born(Rc::new(guard)));
        let collection_ty = Type::data_fun(domain, uint.clone());
        let identity =
            Expr::builtin(Builtin::Id).with_ty(Type::data_fun(Type::UIntRange(3), uint.clone()));
        let filtered = Expr::cast(identity, collection_ty.clone());
        let contains_ty = Type::fun(uint.clone(), bool_ty());
        let contains = Expr::apply(
            filtered,
            Expr::builtin(Builtin::CollectionContains)
                .with_ty(Type::fun(collection_ty, contains_ty.clone())),
        )
        .with_ty(contains_ty);
        let predicate =
            Expr::apply(Expr::var(Name::elem()).with_ty(uint.clone()), contains).with_ty(bool_ty());
        let result = Type::refined_one(uint.clone(), Refinement::born(Rc::new(predicate)));
        let ty = operation_type(&[&operand], &uint, &result);
        assert!(
            crate::ccl::subst::type_free_vars(&ty).is_empty(),
            "an operand in a quoted cast's target is bound by the operation: {ty}",
        );
    }

    /// Compare two expressions structurally, ignoring type annotations.
    ///
    /// The lambda-elimination unit tests care about combinator structure, not
    /// about the exact types that inference fills in.  Comparing via
    /// [`symbolic`] strips types and gives a clean structural diff.
    fn assert_expr_eq(result: Expr, expected: Expr) {
        assert_eq!(
            symbolic(&result),
            symbolic(&expected),
            "left: {} vs expected: {}",
            symbolic(&result),
            symbolic(&expected)
        );
    }

    // -----------------------------------------------------------------------
    // Unit tests for elim_lambda (one rule each)
    // -----------------------------------------------------------------------

    /// Identity: λ x → x  ⟹  id
    #[test]
    fn identity() {
        let param_ty = int_ty();
        let result = elim_lambda(
            &mut ElimContext::new(),
            &Name::raw("x"),
            &param_ty,
            var("x").with_ty(int_ty()),
        )
        .unwrap();
        assert_eq!(result, id().with_ty(fun_ty(int_ty(), int_ty())));
    }

    /// λ x → x.0  ⟹  .0  (via application rule + simplification)
    #[test]
    fn proj0_via_apply() {
        // Typed: x: (Int, Int), .0: (Int, Int) → Int, body: Int
        let param_ty = Type::Tuple(vec![int_ty(), int_ty()]);
        let body = Expr::apply(
            var("x").with_ty(param_ty.clone()),
            Expr::proj_index(0).with_ty(fun_ty(param_ty.clone(), int_ty())),
        )
        .with_ty(int_ty());
        let expr = Expr::lambda("x", Occurrence::mint(), param_ty, body);
        let result = run(expr).unwrap();
        assert_expr_eq(result, Expr::proj_index(0));
    }

    /// Constant (literal): λ x → 42  ⟹  const(42)
    #[test]
    fn literal_constant() {
        let param_ty = int_ty();
        let result = elim_lambda(
            &mut ElimContext::new(),
            &Name::raw("x"),
            &param_ty,
            lit(42).with_ty(int_ty()),
        )
        .unwrap();
        assert_expr_eq(result, const_(lit(42)));
    }

    /// Constant (free var): λ x → y  ⟹  const(y)  (y ≠ x, free in outer scope)
    #[test]
    fn var_constant() {
        let param_ty = int_ty();
        let result = elim_lambda(
            &mut ElimContext::new(),
            &Name::raw("x"),
            &param_ty,
            var("y").with_ty(int_ty()),
        )
        .unwrap();
        assert_expr_eq(result, const_(var("y")));
    }

    /// Application: λ x → x ▷ f  ⟹  ⟨id, const(f)⟩ ≫ apply  (pre-simplification)
    #[test]
    fn apply_pre_simplification() {
        // Typed: x: Int, f: Int → Int, body: Int
        let param_ty = int_ty();
        let body = app(
            var("x").with_ty(param_ty.clone()),
            var("f").with_ty(fun_ty(int_ty(), int_ty())),
        )
        .with_ty(int_ty());
        let result =
            elim_lambda(&mut ElimContext::new(), &Name::raw("x"), &param_ty, body).unwrap();
        let f_ty = fun_ty(int_ty(), int_ty());
        let apply_ty = fun_ty(Type::Tuple(vec![int_ty(), f_ty.clone()]), int_ty());
        // const(f) where f: Int → Int has type Int -> ((Int → Int) -> (Int → Int))
        let const_f_ty = fun_ty(f_ty.clone(), fun_ty(f_ty.clone(), f_ty.clone()));
        let const_var = Expr::builtin(Builtin::Const).with_ty(const_f_ty);
        let const_f = Expr::apply(var("f").with_ty(f_ty.clone()), const_var)
            .with_ty(fun_ty(f_ty.clone(), f_ty.clone()));
        let expected = compose(
            zip_pair(
                id().with_ty(fun_ty(int_ty(), int_ty())),
                const_f,
                &FunKind::Compute,
            ),
            Expr::builtin(Builtin::Apply).with_ty(apply_ty),
        );
        assert_expr_eq(result, expected);
    }

    /// Tuple: λ x → (x, f)  ⟹  zip(id, const(f))  (pre-simplification)
    #[test]
    fn tuple() {
        // Typed: x: Int, f: Int, body: (Int, Int)
        let param_ty = int_ty();
        let body = Expr::tuple(vec![
            var("x").with_ty(param_ty.clone()),
            var("f").with_ty(int_ty()),
        ])
        .with_ty(Type::Tuple(vec![int_ty(), int_ty()]));
        let result =
            elim_lambda(&mut ElimContext::new(), &Name::raw("x"), &param_ty, body).unwrap();
        // const(f) where f: Int has type Int -> (Int -> Int)
        let const_f_ty = fun_ty(int_ty(), fun_ty(int_ty(), int_ty()));
        let const_var = Expr::builtin(Builtin::Const).with_ty(const_f_ty);
        let const_f =
            Expr::apply(var("f").with_ty(int_ty()), const_var).with_ty(fun_ty(int_ty(), int_ty()));
        let expected = zip_pair(
            id().with_ty(fun_ty(int_ty(), int_ty())),
            const_f,
            &FunKind::Compute,
        );
        assert_expr_eq(result, expected);
    }

    /// Nested lambda: λ x → λ y → x  ⟹  curry(.0)
    #[test]
    fn nested_lambda_uses_first() {
        // Typed: x: Int, y: Int; inner lambda type Int → Int
        let inner = Expr::lambda(
            "y",
            Occurrence::mint(),
            int_ty(),
            var("x").with_ty(int_ty()),
        )
        .with_ty(fun_ty(int_ty(), int_ty()));
        let expr = Expr::lambda("x", Occurrence::mint(), int_ty(), inner);
        let result = run(expr).unwrap();
        assert_expr_eq(result, curry_at(Expr::proj_index(0), Type::Hole));
    }

    /// Let binding: λ x → let v = x in v  ⟹  let v = id in v.
    ///
    /// elim_lambda produces `let v = id in ⟨id, const(v)⟩ ≫ apply`,
    /// which simplifies to `let v = id in v` via const-apply.
    #[test]
    fn let_binding() {
        // Typed: x: Int, v: Int
        let param_ty = int_ty();
        let let_expr = Expr::let_bind(
            "v",
            Occurrence::mint(),
            var("x").with_ty(param_ty.clone()),
            var("v").with_ty(int_ty()),
        )
        .with_ty(int_ty());
        let expr = Expr::lambda("x", Occurrence::mint(), param_ty, let_expr);
        let result = run(expr).unwrap();
        let expected = Expr::let_bind(
            "v",
            Occurrence::mint(),
            id().with_ty(fun_ty(int_ty(), int_ty())),
            var("v").with_ty(fun_ty(int_ty(), int_ty())),
        )
        .with_ty(fun_ty(int_ty(), int_ty()));
        assert_expr_eq(result, expected);
    }

    #[test]
    fn substitute_in_refinement() {
        // A refinement predicate is a bare `Bool` over the implicit element
        // binder. Build one whose body uses the free variable `y` in a Bool
        // position: `y > 0`. We substitute `y` and confirm the replacement
        // reached into the predicate body.
        let pred_of = |y_expr: Expr| {
            Expr::binop(
                y_expr,
                BinOpKind::Compare(CompareKind::Greater),
                lit(0).with_ty(int_ty()),
            )
            .with_ty(bool_ty())
        };
        let refinement_pred = pred_of(var("y").with_ty(int_ty()));

        // Refinements ride the type lattice (introduced by `cast`), so the
        // predicate lives in the lambda's *domain type* `{Int | y > 0}`, not on
        // a dedicated AST field. `substitute` must descend through the type
        // (via `substitute_in_type`) into the predicate body.
        let refinement = Refinement::born(Rc::new(refinement_pred));
        let refined_param = Type::refined_one(int_ty(), refinement);
        let expr = Expr::lambda(
            "x",
            Occurrence::mint(),
            int_ty(),
            Expr::var("x").with_ty(int_ty()),
        )
        .with_ty(fun_ty(refined_param, int_ty()));

        // Substitute "y" with a literal value in the expression
        let replacement = Expr::lit(Lit::int(42)).with_ty(int_ty());
        let result = substitute(expr, &Name::raw("y"), &replacement);

        // Extract the refinement predicate from the result's domain type to
        // verify substitution descended into it.
        let pred_after_subst = match &result.ty {
            Type::Fun { domain, .. } => match domain.refinements() {
                [r] => (*r.predicate).duplicate(),
                _ => panic!("expected a singly-refined domain, got {domain}"),
            },
            other => panic!("expected function type, got {other}"),
        };

        // The predicate's `y` should now be `42`: `λ _p : Int → 42 > 0`.
        assert_expr_eq(pred_after_subst, pred_of(replacement.duplicate()));
    }

    // -----------------------------------------------------------------------
    // Integration tests — worked examples from docs/operational-semantics/lowering.md
    // -----------------------------------------------------------------------

    /// λ i → i ▷ f ▷ g  ⟹  f ≫ g
    #[test]
    fn example_basic_compose() {
        // Typed: i: Int, f: Int → Int, g: Int → Int
        let param_ty = int_ty();
        let f_ty = fun_ty(int_ty(), int_ty());
        let g_ty = fun_ty(int_ty(), int_ty());
        let if_ = app(var("i").with_ty(param_ty.clone()), var("f").with_ty(f_ty)).with_ty(int_ty());
        let body = app(if_, var("g").with_ty(g_ty)).with_ty(int_ty());
        let expr = Expr::lambda("i", Occurrence::mint(), param_ty, body);
        let result = run(expr).unwrap();
        assert_expr_eq(result, compose(var("f"), var("g")));
    }

    /// λ r → r.0 ▷ c1 + r.1 ▷ c2  ⟹  ⟨.0 ≫ c1, .1 ≫ c2⟩ ≫ add
    #[test]
    fn example_lambda_of_tuple() {
        // Typed: r: (Int, Int), .0/.1: (Int,Int)→Int, c1/c2: Int→Int,
        //        add: (Int,Int)→Int
        let r_ty = Type::Tuple(vec![int_ty(), int_ty()]);
        let proj_ty = fun_ty(r_ty.clone(), int_ty());
        let c_ty = fun_ty(int_ty(), int_ty());
        let add_ty = fun_ty(Type::Tuple(vec![int_ty(), int_ty()]), int_ty());

        let r0 = Expr::apply(
            var("r").with_ty(r_ty.clone()),
            Expr::proj_index(0).with_ty(proj_ty.clone()),
        )
        .with_ty(int_ty());
        let r1 = Expr::apply(
            var("r").with_ty(r_ty.clone()),
            Expr::proj_index(1).with_ty(proj_ty.clone()),
        )
        .with_ty(int_ty());
        let r0c1 = app(r0, var("c1").with_ty(c_ty.clone())).with_ty(int_ty());
        let r1c2 = app(r1, var("c2").with_ty(c_ty.clone())).with_ty(int_ty());
        let tuple_result =
            Expr::tuple(vec![r0c1, r1c2]).with_ty(Type::Tuple(vec![int_ty(), int_ty()]));
        let body = app(
            tuple_result,
            Expr::builtin(Builtin::BinOp(BinOpKind::Arithmetic(ArithmeticKind::Add)))
                .with_ty(add_ty.clone()),
        )
        .with_ty(int_ty());
        let expr = Expr::lambda("r", Occurrence::mint(), r_ty.clone(), body);
        let result = run(expr).unwrap();
        // Expected: zip(.0 ≫ c1, .1 ≫ c2) ≫ add
        let r_to_int = fun_ty(r_ty.clone(), int_ty());
        let proj0_c1 = compose(
            Expr::proj_index(0).with_ty(proj_ty.clone()),
            var("c1").with_ty(c_ty.clone()),
        )
        .with_ty(r_to_int.clone());
        let proj1_c2 = compose(
            Expr::proj_index(1).with_ty(proj_ty.clone()),
            var("c2").with_ty(c_ty.clone()),
        )
        .with_ty(r_to_int.clone());
        let expected = compose(
            zip_pair(proj0_c1, proj1_c2, &FunKind::Compute),
            Expr::builtin(Builtin::BinOp(BinOpKind::Arithmetic(ArithmeticKind::Add)))
                .with_ty(add_ty),
        );
        assert_expr_eq(result, expected);
    }

    /// λ i → (i, c) ▷ f  ⟹  ⟨id, const(c)⟩ ≫ f
    #[test]
    fn example_free_var_capture() {
        // Typed: i: Int, c: Int, f: (Int, Int) → Int
        let param_ty = int_ty();
        let f_ty = fun_ty(Type::Tuple(vec![int_ty(), int_ty()]), int_ty());
        let tuple_body = Expr::tuple(vec![
            var("i").with_ty(param_ty.clone()),
            var("c").with_ty(int_ty()),
        ])
        .with_ty(Type::Tuple(vec![int_ty(), int_ty()]));
        let body = app(tuple_body, var("f").with_ty(f_ty.clone())).with_ty(int_ty());
        let expr = Expr::lambda("i", Occurrence::mint(), param_ty, body);
        let result = run(expr).unwrap();
        let int_to_int = fun_ty(int_ty(), int_ty());
        let tuple_ty = Type::Tuple(vec![int_ty(), int_ty()]);
        let zip_result_ty = fun_ty(tuple_ty.clone(), int_ty());
        // const(c) where c: Int has type Int -> (Int -> Int)
        let const_c_ty = fun_ty(int_ty(), int_to_int.clone());
        let const_var = Expr::builtin(Builtin::Const).with_ty(const_c_ty);
        let const_c =
            Expr::apply(var("c").with_ty(int_ty()), const_var).with_ty(int_to_int.clone());
        let expected = compose(
            zip_pair(id().with_ty(int_to_int.clone()), const_c, &FunKind::Compute)
                .with_ty(zip_result_ty),
            var("f").with_ty(f_ty),
        );
        assert_expr_eq(result, expected);
    }

    /// Test direct elimination of a lambda whose parameter has a refined type
    ///
    /// Refinements ride the type lattice (introduced by `cast`), so a refined
    /// parameter shows up as a `Type::Refinement` domain. Eliminating `λ y → y`
    /// over such a domain should yield `id` with the refinement preserved.
    #[test]
    fn lambda_with_refined_param_type() {
        let bool_ty = Type::Base(BaseType::Bool);

        // Uncorrelated refinement (a Bool constant predicate) on the param.
        let refinement = Refinement::born(Rc::new(Expr::lit(Lit::Bool(true)).with_ty(bool_ty)));
        let refined_y_ty = Type::refined_one(int_ty(), refinement);
        let body = var("y").with_ty(int_ty());

        // Eliminate λ y → y over the refined domain.
        let mut ctx = ElimContext::new();
        let result = elim_lambda(&mut ctx, &Name::raw("y"), &refined_y_ty, body);

        assert!(result.is_ok(), "Lambda elimination should succeed");
        let eliminated = result.unwrap();

        // Eliminating λ y → y is `id`; the refined domain is preserved and the
        // codomain is the body's type (`Int`, the type recorded on `Var(y)`).
        assert_eq!(
            eliminated.ty,
            fun_ty(refined_y_ty, int_ty()),
            "Result of eliminating λ y → y should be id with the refined domain"
        );
    }

    // -----------------------------------------------------------------------
    // is_free / is_free_in_type
    // -----------------------------------------------------------------------

    /// Two properties of `is_free_in_type`, on one fixture so they contrast:
    ///
    /// 1. A name is free in a tuple type if it appears in **any** component. The
    ///    original bug here used `.all()`, so a variable appearing in only one
    ///    component of a multi-element tuple went undetected and `substitute`
    ///    silently skipped it.
    /// 2. `REFINEMENT_BINDER` is **never** free in a type: a refinement is a
    ///    binding form, and every `__elem` occurrence sits under the refinement
    ///    that binds it. Reporting it free tripped the "value-dependent dependent
    ///    function" guard below on any nested filter, whose predicate carries a
    ///    refinement over `__elem`.
    ///
    /// One predicate exercises both — `__elem > x` mentions the bound element
    /// binder and a free reference to the enclosing scope — so an implementation
    /// that answered uniformly (everything free, or nothing free) fails one half.
    #[test]
    fn is_free_in_type_sees_free_names_but_not_the_bound_element_binder() {
        use crate::ccl::Refinement;
        use std::rc::Rc;

        // pred = `__elem > x`: `__elem` is bound by the enclosing refinement,
        // `x` is a free reference to whatever scope the type sits in.
        let pred = Rc::new(Expr::binop(
            Expr::var(Name::elem()),
            BinOpKind::Compare(CompareKind::Greater),
            Expr::var("x"),
        ));
        // A predicate this call site is creating, so `born` — see `Refinement`.
        let refinement = Refinement::born(pred);

        // Tuple([Int, {Int | __elem > x}]): the predicate rides only the second
        // component, so `any`-vs-`all` is observable.
        let tuple_ty = Type::Tuple(vec![int_ty(), Type::refined_one(int_ty(), refinement)]);

        // Lit(42) typed with the tuple above — the expression node itself has no
        // free vars, so both answers come entirely from `is_free_in_type`.
        let expr = Expr::lit(Lit::int(42)).with_ty(tuple_ty);

        assert!(
            is_free(&Name::raw("x"), &expr),
            "x should be free: it appears in the refinement of the second tuple component"
        );
        assert!(
            !is_free(&Name::elem(), &expr),
            "the refinement element binder is bound by its refinement, so it is never \
             free in a type — reporting it free is what falsely tripped the \
             value-dependent-dependent-function guard on nested filters"
        );
    }

    // -----------------------------------------------------------------------
    // Scrutinee-`Case` over a variant: the point-free shape, and its typing
    // -----------------------------------------------------------------------

    fn unit_ty() -> Type {
        Type::Base(BaseType::Unit)
    }

    /// ``{`idle | `fired{Int}}``, the two-arm sum a write holds.
    fn fired_idle_ty() -> Type {
        Type::variant(vec![
            (FieldKey::Name("fired".into()), int_ty()),
            (FieldKey::Name("idle".into()), unit_ty()),
        ])
    }

    /// A pattern-matching branch `` `tag(binder: ty) → body `` with the trivial
    /// guard a scrutinee-`Case` always carries.
    fn arm(tag: &str, binder: &str, binder_ty: Type, body: Expr) -> Branch {
        use crate::ccl::{Pattern, TypedBinding};
        Branch {
            pattern: Some(Pattern {
                head_occurrence: Occurrence::mint(),
                head: crate::ccl::PatternHead::Tag(tag.into()),
                binding: TypedBinding {
                    parameter_mode: Default::default(),
                    occurrence: Occurrence::mint(),
                    name: binder.into(),
                    ty: binder_ty,
                    user_annotation: None,
                    transparency: BindingTransparency::Transparent,
                    site: None,
                },
                empty_payload: false,
            }),
            guard: Expr::lit(Lit::Bool(true)).with_ty(bool_ty()),
            body,
        }
    }

    /// Eliminate `λ binder: 𝑇 → body` and **typecheck the result**, returning
    /// its symbolic form.
    ///
    /// The typecheck is the load-bearing half: it confirms the emitted arms are
    /// well-typed `≫`-chains and not merely well-shaped ones — that
    /// `variant_project(cᵢ)`'s stamped `scrut_ty ⇒ Pᵢ` composes between the
    /// eliminated scrutinee and the eliminated arm body. `run` checks nothing
    /// itself: the pass-boundary walls in `compile_program` do, and a unit test
    /// calling `run` directly sits below them.
    fn elim_and_typecheck(binder: &str, binder_ty: Type, body: Expr) -> String {
        let result = run(Expr::lambda(binder, Occurrence::mint(), binder_ty, body))
            .expect("lambda elimination");
        assert_eq!(
            crate::ccl::infer::check_pre_channelize(
                &result,
                &Rc::new(crate::ccl::lower::std_instances()),
                crate::ccl::infer::CheckMode::Full
            ),
            Ok(()),
            "the eliminated form must typecheck: {}",
            crate::ccl::symbolic::symbolic_typed(&result)
        );
        symbolic(&result)
    }

    /// The **payload-only** arm shape:
    ///
    ///   λ x → match x { fired(w) → w + 1 ; idle(a) → 0 }
    ///     ⟹  ⧺ᵢ ( variant_project(cᵢ) ≫ (λ wᵢ → eᵢ) )
    ///
    /// Every element of an arm is a morphism out of the eliminated binder, so
    /// the arm is a `≫`-**composition**, not an application chain — pinned here
    /// because the two read the same in prose and only one of them typechecks.
    /// The scrutinee is the binder itself, so its own morphism is `id` and drops
    /// out of the chain, leaving the projection at the head.
    #[test]
    fn scrutinee_case_elaborates_to_a_composition_of_tag_restricts() {
        let x_ty = fired_idle_ty();
        let w_plus_1 = Expr::binop(
            var("w").with_ty(int_ty()),
            BinOpKind::Arithmetic(ArithmeticKind::Add),
            lit(1).with_ty(int_ty()),
        )
        .with_ty(int_ty());
        let case = Expr::new(TypedExprNode::Case {
            scrutinee: Some(Box::new(var("x").with_ty(x_ty.clone()))),
            branches: vec![
                arm("fired", "w", int_ty(), w_plus_1),
                arm("idle", "a", unit_ty(), lit(0).with_ty(int_ty())),
            ],
            refuted: Default::default(),
        })
        .with_ty(int_ty());

        assert_eq!(
            elim_and_typecheck("x", x_ty, case),
            "variant_project(`fired) ≫ (id, 1 ▷ const) ▷ zip ≫ add \
             ⊔ variant_project(`idle) ≫ 0 ▷ const"
        );
    }

    /// A `match` outside any lambda takes the one-shot C-form, each arm reading the scrutinee
    /// as `const(𝑠)`. A scrutinee that is not a variable is bound once for the arms:
    ///
    ///   match `fired(1) { fired(w) → w + 1 ; idle(a) → 0 }
    ///     ⟹  let 𝑠 = `fired(1) in (𝑠 ▷ const ≫ variant_project(`fired) ≫ … ⊎ …) ▷ final_or_default
    #[test]
    fn a_scalar_match_reads_its_scrutinee_once() {
        let fired = Expr::new(TypedExprNode::VariantCtor {
            tag_occurrence: Occurrence::mint(),
            tag: "fired".into(),
            payload: Box::new(lit(1).with_ty(int_ty())),
        })
        .with_ty(fired_idle_ty());
        let w_plus_1 = Expr::binop(
            var("w").with_ty(int_ty()),
            BinOpKind::Arithmetic(ArithmeticKind::Add),
            lit(1).with_ty(int_ty()),
        )
        .with_ty(int_ty());
        let case = Expr::new(TypedExprNode::Case {
            scrutinee: Some(Box::new(fired)),
            branches: vec![
                arm("fired", "w", int_ty(), w_plus_1),
                arm("idle", "a", unit_ty(), lit(0).with_ty(int_ty())),
            ],
            refuted: Default::default(),
        })
        .with_ty(int_ty());
        let result = run(case).expect("lambda elimination");
        assert_eq!(
            crate::ccl::infer::check_pre_channelize(
                &result,
                &Rc::new(crate::ccl::lower::std_instances()),
                crate::ccl::infer::CheckMode::Full
            ),
            Ok(()),
            "the eliminated form must typecheck: {}",
            crate::ccl::symbolic::symbolic_typed(&result)
        );
        assert_eq!(
            symbolic(&result),
            "let __scrutinee : {`fired{Int} | `idle} = `fired(1)\n\
             in (__scrutinee ▷ const ≫ variant_project(`fired) ≫ (id, 1 ▷ const) ▷ zip ≫ add \
             ⊎ __scrutinee ▷ const ≫ variant_project(`idle) ≫ 0 ▷ const) ▷ final_or_default"
        );
    }

    /// A `match` on a variable a `let` in the lambda binds reads that variable, so it binds no
    /// second variable for the arms. The `Let` rule reads the variable at the parameter,
    /// `c ▷ o`, so the scrutinee is decided before elimination:
    ///
    ///   λ c → let o = c.write in match o { fired(w) → w + 1 ; idle(a) → 0 }
    ///     ⟹  let o = .write in o ≫ variant_project(`fired) ≫ … ⊔ o ≫ variant_project(`idle) ≫ …
    #[test]
    fn a_match_on_a_let_variable_binds_no_scrutinee() {
        let write_ty = fired_idle_ty();
        let c_ty = Type::Record(vec![("write".into(), write_ty.clone())]);
        let c_write = Expr::apply(
            var("c").with_ty(c_ty.clone()),
            Expr::proj_field("write").with_ty(fun_ty(c_ty.clone(), write_ty.clone())),
        )
        .with_ty(write_ty.clone());
        let w_plus_1 = Expr::binop(
            var("w").with_ty(int_ty()),
            BinOpKind::Arithmetic(ArithmeticKind::Add),
            lit(1).with_ty(int_ty()),
        )
        .with_ty(int_ty());
        let case = Expr::new(TypedExprNode::Case {
            scrutinee: Some(Box::new(var("o").with_ty(write_ty))),
            branches: vec![
                arm("fired", "w", int_ty(), w_plus_1),
                arm("idle", "a", unit_ty(), lit(0).with_ty(int_ty())),
            ],
            refuted: Default::default(),
        })
        .with_ty(int_ty());
        let body =
            Expr::let_bind(Name::from("o"), Occurrence::mint(), c_write, case).with_ty(int_ty());
        assert_eq!(
            elim_and_typecheck("c", c_ty, body),
            "let o : ({write: {`fired{Int} | `idle}} ⇒ {`fired{Int} | `idle}) = .write\n\
             in o ≫ variant_project(`fired) ≫ (id, 1 ▷ const) ▷ zip ≫ add \
             ⊔ o ≫ variant_project(`idle) ≫ 0 ▷ const"
        );
    }

    /// The **outer-binder** arm shape: an arm body that reads the enclosing
    /// element as well as its payload zips the two, so the merged binder can
    /// project either half.
    ///
    ///   λ c → match c.write { fired(w) → (c.time, w) }
    ///     ⟹  let 𝑠 = .write in ⟨id, 𝑠 ≫ variant_project(`fired)⟩ ≫ (λ pair → …) ⊔ …
    ///
    /// The scrutinee `.write` is bound once, since both arms read it.
    /// `id` sits *beside* the projection chain rather than inside it: both
    /// components are morphisms out of the **outer** binder, and the left one
    /// must deliver the whole element `c`. Composing the pair after the
    /// scrutinee instead — ``.write ≫ ⟨id, variant_project(`fired)⟩`` — would
    /// pair the write with its own payload and lose `c.time` entirely.
    #[test]
    fn outer_binder_arm_zips_the_element_beside_the_projection() {
        let write_ty = fired_idle_ty();
        let c_ty = Type::Record(vec![
            ("write".into(), write_ty.clone()),
            ("time".into(), int_ty()),
        ]);
        let c_write = Expr::apply(
            var("c").with_ty(c_ty.clone()),
            Expr::proj_field("write").with_ty(fun_ty(c_ty.clone(), write_ty.clone())),
        )
        .with_ty(write_ty);
        let c_time = Expr::apply(
            var("c").with_ty(c_ty.clone()),
            Expr::proj_field("time").with_ty(fun_ty(c_ty.clone(), int_ty())),
        )
        .with_ty(int_ty());
        let body_ty = Type::Tuple(vec![int_ty(), int_ty()]);
        let pair_body = Expr::tuple(vec![c_time, var("w").with_ty(int_ty())]).with_ty(body_ty);

        let case = Expr::new(TypedExprNode::Case {
            scrutinee: Some(Box::new(c_write)),
            branches: vec![
                arm("fired", "w", int_ty(), pair_body),
                arm(
                    "idle",
                    "a",
                    unit_ty(),
                    Expr::tuple(vec![lit(0).with_ty(int_ty()), lit(0).with_ty(int_ty())])
                        .with_ty(Type::Tuple(vec![int_ty(), int_ty()])),
                ),
            ],
            refuted: Default::default(),
        })
        .with_ty(Type::Tuple(vec![int_ty(), int_ty()]));

        // The fired arm reads `c.time`, so it takes the zip path; the idle arm
        // is constant in both binders, so it stays on the payload-only path.
        //
        // The left component reads `.time` off the first half of the pair, a
        // morphism out of `c` running beside the scrutinee chain rather than after
        // it. Simplification keeps the pair: projecting `.0` out of it would drop
        // the `variant_project`, which narrows the keys (`simplify::narrows_keys`).
        assert_eq!(
            elim_and_typecheck("c", c_ty, case),
            "let __scrutinee : ({write: {`fired{Int} | `idle}, time: Int} ⇒ {`fired{Int} | `idle}) \
             = .write\n\
             in ((id, __scrutinee ≫ variant_project(`fired)) ▷ zip ≫ .0 ≫ .time, \
             __scrutinee ≫ variant_project(`fired)) ▷ zip \
             ⊔ __scrutinee ≫ variant_project(`idle) ≫ (0, 0) ▷ const"
        );
    }

    /// A closure captures the values it reads, not the input around it: in
    /// `λ x → let a = x.0 + 1 in λ y → a * y` the inner lambda reads `a` alone, so it curries
    /// over `a` read off the input (`src/ccl/design/optimization.md`, "Elimination against an
    /// environment").
    #[test]
    fn a_closure_captures_only_the_names_it_reads() {
        let x_ty = Type::Tuple(vec![int_ty(), int_ty()]);
        let x0 = Expr::apply(
            var("x").with_ty(x_ty.clone()),
            Expr::proj_index(0).with_ty(fun_ty(x_ty.clone(), int_ty())),
        )
        .with_ty(int_ty());
        let a = Expr::binop(
            x0,
            BinOpKind::Arithmetic(ArithmeticKind::Add),
            lit(1).with_ty(int_ty()),
        )
        .with_ty(int_ty());
        let product = Expr::binop(
            var("a").with_ty(int_ty()),
            BinOpKind::Arithmetic(ArithmeticKind::Mul),
            var("y").with_ty(int_ty()),
        )
        .with_ty(int_ty());
        let closure = Expr::lambda("y", Occurrence::mint(), int_ty(), product)
            .with_ty(fun_ty(int_ty(), int_ty()));
        let body =
            Expr::let_bind("a", Occurrence::mint(), a, closure).with_ty(fun_ty(int_ty(), int_ty()));
        assert_eq!(
            elim_and_typecheck("x", x_ty, body),
            "let a : ((Int, Int) ⇒ Int) = (.0, 1 ▷ const) ▷ zip ≫ add\n\
             in a ≫ ((.0, .1) ▷ zip ≫ mul) ▷ curry"
        );
    }

    /// `{0..4 | 𝑛}`: a key domain whose refinement reads `𝑛`.
    fn keys_reading(n: &Name) -> Type {
        Type::refined(
            Type::UIntRange(3),
            RefinementSet::one(Refinement::born(Rc::new(
                Expr::var(n.clone()).with_ty(Type::Base(BaseType::Bool)),
            ))),
        )
    }

    /// Under `λ 𝑖`, rows whose domains read `𝑖` differ for each `𝑖` though the outer domain
    /// does not read it, so the body varies, as it does when it holds such rows in a tuple.
    #[test]
    fn a_held_collection_whose_domain_reads_the_parameter_varies() {
        let i = Name::raw("i");
        let rows = Type::data_fun(
            Type::UIntRange(1),
            Type::data_fun(keys_reading(&i), Type::Base(BaseType::Int)),
        );
        let env = Env::of_parameter(&i, &Type::Base(BaseType::Int));
        assert!(reads_in_collection_domain(&env, &rows));
        let held = Type::Tuple(vec![
            Type::Base(BaseType::Int),
            Type::data_fun(keys_reading(&i), Type::Base(BaseType::Int)),
        ]);
        assert!(reads_in_collection_domain(&env, &held));
    }

    /// A group's domain reads the group's key, a binder of the type, so the group-by family
    /// is Pi-constant in `𝑖`. The type walk stops at a compute function, whose term
    /// [`builds_domain_reading`] reads instead: the group `λ 𝑔 → (𝑔, 1)` takes and returns
    /// comes from its argument.
    #[test]
    fn a_group_family_and_a_function_do_not_vary() {
        let i = Name::raw("i");
        let k = Name::raw("k");
        let family = Type::pi_kinded(
            &k,
            Type::UIntRange(1),
            Type::data_fun(keys_reading(&k), Type::Base(BaseType::Int)),
            FunKind::Data(None),
        );
        let env = Env::of_parameter(&i, &Type::Base(BaseType::Int));
        assert!(!reads_in_collection_domain(&env, &family));
        let group = Type::data_fun(keys_reading(&i), Type::Base(BaseType::Int));
        let passes_it_on = Type::fun(
            group.clone(),
            Type::Tuple(vec![group, Type::Base(BaseType::Int)]),
        );
        assert!(!reads_in_collection_domain(&env, &passes_it_on));
    }
}
