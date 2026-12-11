//! Constraint emission, type materialization, and specialization.
//!
//! [`infer`] writes solver types into `expr.ty` and then materializes them.
//! Those slots expose a live bound graph until materialization; specialization
//! can add bounds during the coalesce walk. For pass order and failure behavior,
//! see `src/ccl/design/type-inference.md`, "2. The Inference Pipeline".
//!
//! [`should_generalize`](context::should_generalize) selects generalized lets;
//! [`specialize_use`](solve::specialize_use) resolves their uses for later passes.
//! Eligibility and clone ownership are specified in `src/ccl/design/type-inference.md`,
//! "3.1 Let-Polymorphism is Freshening (Instantiation)".
//! Clone reuse does not imply runtime sharing; see
//! `src/ccl/design/type-inference.md`, "Key timing and precision limits".
//!
//! # Operator types
//!
//! [`OperatorSchemes`] supplies polymorphic schemes for registered operators and
//! projection cases. Uses instantiate those schemes independently. Arithmetic and
//! comparison use trait requirements instead; see `src/ccl/design/type-inference.md`,
//! "Traits".
//!
//! Builtins introduced after inference carry stamped types. Registered polymorphic
//! builtins that reach inference, including `FinalOrDefault`, use instantiated
//! schemes.

mod api;
mod check;
mod context;
mod emit;
mod schemes;
mod selection;
pub(crate) mod solve;
pub mod solver;
mod typing;

// Public surface (consumed by `crate::ccl::infer`): the entry points, the check
// pass, and the operator-scheme registry. (Inference is the only type-synthesis
// pass: feed reads type concretely via their rigid `ChanDom` channel domains,
// which `crate::ccl::channelize` erases by substitution — no post-channelize
// re-typing.)
#[cfg(debug_assertions)]
pub use api::debug_assert_no_free_witness;
pub use api::*;
pub use check::CheckMode;
#[cfg(test)]
pub(crate) use check::check_against_std;
pub use schemes::OperatorSchemes;

/// A type parameter of a module checked on its own, and how the check holds it
/// (`docs/modules.md`, "Checking a module on its own").
#[derive(Debug, Clone)]
pub enum ModuleCheckParam {
    /// `T` with no kind written: one inference variable for the whole module,
    /// which its uses bound.
    Inferred(Rc<crate::ccl::ty::TypeParam>),
    /// `T <: B`, or an abstract type member of a Module type: opaque, known only
    /// through its bound, if it has one.
    Opaque {
        param: Rc<crate::ccl::ty::TypeParam>,
        bound: Option<Type>,
    },
}

impl ModuleCheckParam {
    /// The declared parameter the module writes.
    pub fn param(&self) -> &Rc<crate::ccl::ty::TypeParam> {
        match self {
            ModuleCheckParam::Inferred(param) | ModuleCheckParam::Opaque { param, .. } => param,
        }
    }
}

use crate::ccl::infer::solver::Solver;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

use crate::ccl::Duplicate;
use crate::ccl::FieldKey;
use crate::ccl::infer::solver::{CoalesceError, ConstrainError, prim};
use crate::ccl::{BaseType, BinOpKind, CompareKind, Lit, Refinement, Type, TypedExpr};

use context::InferCtx;
use emit::emit_node;
use solve::{coalesce_pass, push_barrier_failures, resolve_var_type};

// `Name` is no longer debug-only: `lit_singleton` builds its predicate over the
// refinement binder in every build.
use crate::ccl::Name;
use crate::ccl::provenance::NodeId;
use solve::check_scope_valid;

/// Build a structural product [`Type`] from a `FieldKey`-keyed field map:
/// all-`Name` keys → `Record`, otherwise a dense `Tuple` (the emitter only
/// builds dense `Index` products from 0). For a *sparse* / open index
/// position (an index projection's domain), the emitter pads to a dense
/// `Tuple` explicitly rather than going through here — see `emit_proj`.
///
/// **No fields → [`BaseType::Unit`]**, via [`Type::tuple`] / [`Type::record`]:
/// the product of zero types is the unit type, and it has exactly one
/// representation (`docs/chl-spec.md`, "6.6 The empty product is unit").
pub(super) fn product(fields: BTreeMap<FieldKey, Type>) -> Type {
    if fields.keys().all(|k| matches!(k, FieldKey::Name(_))) {
        // Empty is all-`Name` vacuously, so this arm also takes the no-field
        // case; `Type::record` maps it to `Unit`.
        Type::record(
            fields
                .into_iter()
                .map(|(k, t)| match k {
                    FieldKey::Name(n) => (n, t),
                    _ => unreachable!(),
                })
                .collect(),
        )
    } else {
        // BTreeMap iterates in key order, so dense `Index` keys come out
        // in position order.
        Type::tuple(fields.into_values().collect())
    }
}

/// Build a [`Type::Variant`] from a `FieldKey`-keyed tag map.
pub(super) fn variant_type(tags: BTreeMap<FieldKey, Type>) -> Type {
    Type::variant(tags.into_iter().collect())
}

/// The first node whose type names a variable of a failing operand place.
/// Equivalent requirement copies are grouped before this walk, so a copy only the solver holds
/// contributes the live variables of the same conflict. An attribution miss reports at
/// the root and leaves no statement out of recovery, since the root may be unrelated.
fn blame_node_for_place(expr: &Expr, uids: &[crate::ccl::InferVarId]) -> Option<NodeId> {
    /// Structural only — deliberately does **not** follow a variable's bounds. The
    /// question is which node's type *is written in terms of* this variable, and
    /// chasing bounds would answer a different one (nearly every node, transitively).
    ///
    /// Exhaustive on purpose: a new [`Type`] variant that can hold a type must break
    /// this build rather than silently degrade a span to the program root.
    fn mentions(ty: &Type, uid: crate::ccl::InferVarId) -> bool {
        match ty {
            Type::Infer(v) => v.uid == uid,
            Type::Refinement(inner, _) => mentions(inner, uid),
            // Unlike the solver walks, this one reads *node type slots* and runs
            // before coalesce clears annotations, so a bounded annotation is still
            // in place. Its bound is an ordinary type and can name the variable.
            Type::BoundedHole(bound) => mentions(bound, uid),
            Type::Fun {
                domain, codomain, ..
            } => mentions(domain, uid) || mentions(codomain, uid),
            Type::History { function, .. } => mentions(function, uid),
            Type::Tuple(elems) | Type::OpenTuple(elems) | Type::Nominal(_, elems) => {
                elems.iter().any(|t| mentions(t, uid))
            }
            Type::Split { input, output } => mentions(input, uid) || mentions(output, uid),
            Type::DepTuple(cs) => cs.iter().any(|(_, t)| mentions(t, uid)),
            Type::Family { binders, body } => {
                binders.iter().any(|(_, t)| mentions(t, uid)) || mentions(body, uid)
            }
            Type::Record(fields) => fields.iter().any(|(_, t)| mentions(t, uid)),
            Type::Variant(arms, _) => arms.iter().any(|(_, t)| mentions(t, uid)),
            Type::WitnessRef(_) | Type::CollectionProjection(_) | Type::FamilyApp(_) => false,
            // The definition is a held term, which a node's type is not written in terms of.
            Type::Let(l) => mentions(&l.body, uid),
            Type::Base(_)
            | Type::UIntRange(_)
            | Type::Hole
            | Type::BarrierHole(_)
            | Type::SharedHole(_)
            | Type::DataSource(_)
            | Type::Undetermined(_)
            | Type::ChanDom(_, _)
            | Type::Param(_)
            | Type::Txn(_) => false,
            Type::Poly(poly) => poly.types().any(|t| mentions(t, uid)),
        }
    }
    /// The slots that make this node *itself* the place: its own type, an
    /// annotation written on it, a cast's target. Deliberately **not** the
    /// binder slots [`Expr::walk_type_slots`] also visits — a binder's type is
    /// always mirrored either in the node's own type (a lambda's domain is its
    /// type's domain) or in a child's (a `let` binder's type is the
    /// definition's), so a binder slot never reaches a variable the walk would
    /// otherwise miss. It only lets an enclosing node answer for a type its
    /// child owns, which costs the span its precision: with the binder slot
    /// counted, `f = \a -> …` shadows the `\a -> …` that actually carries the
    /// conflicting requirements.
    fn owns(e: &Expr, uid: crate::ccl::InferVarId) -> bool {
        let own = mentions(&e.ty, uid);
        let annotated = e.user_annotation.as_ref().is_some_and(|a| mentions(a, uid));
        let cast = matches!(
            &e.node,
            crate::ccl::TypedExprNode::Cast { target, .. } if mentions(target, uid)
        );
        own || annotated || cast
    }
    fn go(e: &Expr, uid: crate::ccl::InferVarId) -> Option<NodeId> {
        if owns(e, uid) {
            return Some(e.node_id());
        }
        let mut found = None;
        e.walk_children(|child| {
            if found.is_none() {
                found = go(child, uid);
            }
        });
        found
    }
    let node = uids.iter().find_map(|uid| go(expr, *uid));
    debug_assert!(
        node.is_some(),
        "a failing operand place is named by the emitted tree after equivalent copies are grouped",
    );
    node
}

/// `error`, a loop's refusal located at its source, moved to where the source is written:
/// lowering binds a loop's source to a name the loop walks, and the binding holds the
/// expression the program wrote.
fn at_written_source(expr: &Expr, mut error: LocatedInferError) -> LocatedInferError {
    fn bound_at(e: &Expr, name: &Name) -> Option<NodeId> {
        if let crate::ccl::TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } = &e.node
            && binding.name == *name
        {
            // The source's operands are bound before it, so the expression is the tail.
            let mut tail: &Expr = bound_expr;
            while let crate::ccl::TypedExprNode::Let { body, .. } = &tail.node {
                tail = body;
            }
            return Some(tail.node_id());
        }
        let mut found = None;
        e.walk_children(|c| {
            if found.is_none() {
                found = bound_at(c, name);
            }
        });
        found
    }
    if let Some(crate::ccl::TypedExprNode::Var(name)) =
        find_node(expr, error.node_id).map(|e| &e.node)
        && let Some(bound) = bound_at(expr, name)
    {
        error.node_id = bound;
    }
    error
}

/// The node of `expr` whose id is `id`.
fn find_node(expr: &Expr, id: NodeId) -> Option<&Expr> {
    if expr.node_id() == id {
        return Some(expr);
    }
    let mut found = None;
    expr.walk_children(|child| {
        if found.is_none() {
            found = find_node(child, id);
        }
    });
    found
}

/// Why two functions' kinds do not relate, read off what each side's kind settled to.
fn kind_mismatch_reason(solver: &mut Solver, lhs: &Type, rhs: &Type) -> &'static str {
    use crate::ccl::ty::KindPin;
    let pin = |t: &Type| {
        t.peel_refinements()
            .fun_kind_of()
            .map(|k| k.resolved_in(solver))
    };
    match (pin(lhs), pin(rhs)) {
        (Some(KindPin::Sum(_)), Some(KindPin::Plain)) => {
            "a sum reached a plain collection — a sum's domain is its witness, which no written \
             domain names; an annotation admits a sum with the domain `_`, as in `_ |=> V`, or \
             as `Collection(V)`"
        }
        (Some(KindPin::Plain), Some(KindPin::Sum(_))) => {
            "a plain collection reached a sum — a collection becomes a sum only through `box`"
        }
        (Some(KindPin::Sum(a)), Some(KindPin::Sum(b))) if a != b => {
            "two sums over different numbers of witnesses met at one position"
        }
        _ => {
            "a compute function ⇒ and a data collection ⤇ met at one position — the two \
             kinds are incomparable, so neither stands in for the other"
        }
    }
}
/// Resolve a (possibly variable-laden) [`Type`] to a concrete type for use
/// in error messages. Falls back to [`Type::Hole`] if coalesce fails (which
/// can happen for types with incompatible bounds that triggered the error).
///
/// The types inside its refinement predicates are resolved too, here rather than
/// when the message is written: the variables' bounds are gone by then, and the
/// message reads them (`chl_print` writes a read of a collection as `xs[i]!` and a
/// call as `f(x)`, which only the callee's type tells apart).
pub(super) fn coalesce_for_error(solver: &mut Solver, ty: &Type) -> Type {
    let mut resolved = resolve_var_type(solver, ty).unwrap_or(Type::Hole);
    resolve_predicate_types(solver, &mut resolved);
    respell_tuple_binders(solver, &mut resolved);
    resolved
}

/// Write each dependent tuple in `ty` with the component names a reader can use: a component
/// no later one reads is unnamed, as a plain tuple's are, and a name the compiler minted that a
/// later component reads, as `uncurry`'s scheme names its keys, is respelled `k`, numbered where
/// the type already holds that spelling (the spelling `chl_print` gives a minted key binder).
fn respell_tuple_binders(solver: &mut Solver, ty: &mut Type) {
    let mut taken: HashSet<String> = crate::ccl::subst::type_free_vars(ty)
        .iter()
        .map(|n| n.base().to_string())
        .collect();
    respell_in(solver, ty, &mut taken);

    fn respell_in(solver: &mut Solver, ty: &mut Type, taken: &mut HashSet<String>) {
        ty.walk_children_mut(|child| respell_in(solver, child, taken));
        let Type::DepTuple(components) = ty else {
            return;
        };
        // Open every component at a placeholder per earlier component, so a later component
        // reads an earlier one by a name whether it was open or closed.
        let placeholders: Vec<Name> = (0..components.len())
            .map(|_| Name::fresh("__respelled"))
            .collect();
        let mut opened = crate::ccl::subst::open_tuple_components(
            solver,
            components,
            |j, _| crate::ccl::subst::Mapping::Rename(placeholders[j].clone()),
            crate::ccl::Ids::Fresh,
        );
        let mut names: Vec<Option<Name>> = Vec::with_capacity(components.len());
        for i in 0..components.len() {
            let own = components[i].0.clone();
            let read = opened[i + 1..].iter().any(|t| {
                let free = crate::ccl::subst::type_free_vars(t);
                free.contains(&placeholders[i]) || own.as_ref().is_some_and(|n| free.contains(n))
            });
            let name = match own {
                _ if !read => None,
                Some(n) if !n.base().starts_with("__") => Some(n),
                _ => {
                    let spelling = std::iter::once("k".to_string())
                        .chain((1..).map(|i| format!("k{i}")))
                        .find(|s| !taken.contains(s))
                        .expect("an unbounded sequence of spellings has one not taken");
                    taken.insert(spelling.clone());
                    Some(Name::from(spelling.as_str()))
                }
            };
            if let Some(to) = &name {
                let renames = std::iter::once(&placeholders[i])
                    .chain(components[i].0.as_ref())
                    .filter(|from| *from != to);
                for from in renames {
                    let rename = crate::ccl::subst::Subst::rename(from.clone(), to.clone());
                    for later in &mut opened[i + 1..] {
                        *later = rename.apply_type_in(solver, later);
                    }
                }
            }
            names.push(name);
        }
        *components = names.into_iter().zip(opened).collect();
    }
}

/// Resolve every node type inside `ty`'s refinement predicates, on a copy of each
/// predicate: the copy is for a message, so nothing shares it. See
/// [`coalesce_for_error`] for why a message's types are resolved when it is raised.
pub(super) fn resolve_predicate_types(solver: &mut Solver, ty: &mut Type) {
    resolve_predicate_types_inside(solver, ty, &mut Vec::new());
}

/// [`resolve_predicate_types`] inside the held terms `path` holds, outermost first, which a
/// term must not repeat ([`solve::assert_resolution_not_repeated`]).
fn resolve_predicate_types_inside(
    solver: &mut Solver,
    ty: &mut Type,
    path: &mut Vec<Rc<crate::ccl::HeldTerm>>,
) {
    fn resolve_expr(
        solver: &mut Solver,
        e: &mut TypedExpr,
        path: &mut Vec<Rc<crate::ccl::HeldTerm>>,
    ) {
        // A collection's `elements` call is the identity, which coalescing drops; the message
        // reads the collection as the program spells it.
        while let Some(collection) = solve::elements_of_a_collection(e) {
            *e = collection;
        }
        if let Ok(resolved) = resolve_var_type(solver, &e.ty) {
            e.ty = resolved;
        }
        resolve_predicate_types_inside(solver, &mut e.ty, path);
        e.walk_children_mut(|x| resolve_expr(solver, x, path));
    }
    // A copy of `term`, its types resolved.
    fn resolved(
        solver: &mut Solver,
        term: &Rc<crate::ccl::HeldTerm>,
        path: &mut Vec<Rc<crate::ccl::HeldTerm>>,
    ) -> Rc<crate::ccl::HeldTerm> {
        solve::assert_resolution_not_repeated(path, term);
        let _frame = crate::ccl::provenance::copy_frame("infer.error_predicate_types");
        let mut copy = term.term().duplicate();
        path.push(Rc::clone(term));
        resolve_expr(solver, &mut copy, path);
        path.pop();
        crate::ccl::HeldTerm::derived(copy, term)
    }
    match ty {
        Type::Refinement(_, refinements) => {
            refinements.rewrite_each(|_, r| {
                *r = Refinement::born(resolved(solver, &r.predicate, path));
            });
        }
        // A projection holds the sum it reads, which a loop source reads through its
        // `elements` call.
        Type::CollectionProjection(p) => {
            *p = p.with_term(resolved(solver, &p.term, path));
        }
        Type::Let(l) => {
            let l = Rc::make_mut(l);
            l.definition = resolved(solver, &l.definition, path);
        }
        _ => {}
    }
    ty.walk_children_mut(|x| resolve_predicate_types_inside(solver, x, path));
}

/// Map a [`ConstrainError`] onto the public [`InferError`] enum.
pub(super) fn map_constrain_err(
    solver: &mut Solver,
    err: ConstrainError,
    ctx_label: &str,
) -> InferError {
    match err {
        ConstrainError::Mismatch { lhs, rhs } => {
            let lhs_ty = coalesce_for_error(solver, &lhs);
            let rhs_ty = coalesce_for_error(solver, &rhs);
            // `constrain_subtype(lhs, rhs)` means `lhs <: rhs`. If rhs is a function
            // and lhs is not, the caller passed a non-function where a function
            // was expected (e.g. applying a non-function at an Apply site).
            if matches!(*rhs, Type::Fun { .. }) && !matches!(*lhs, Type::Fun { .. }) {
                InferError::ExpectedFunction {
                    found: lhs_ty,
                    at: ctx_label.to_string(),
                }
            } else {
                InferError::TypeMismatch {
                    ctx: ctx_label.to_string(),
                    found: Box::new(lhs_ty),
                    expected: Some(Box::new(rhs_ty)),
                }
            }
        }
        ConstrainError::MissingField { key, in_type } => InferError::MissingField {
            key,
            found: Box::new(coalesce_for_error(solver, &in_type)),
            at: ctx_label.to_string(),
        },
        // `ExtraTag` is `MissingField`'s dual: the width violation is a *tag set*,
        // not a second type, so there is no demand to report and `expected` is
        // `None`. Giving it its own variant — as `MissingField` now has — is the
        // better fix, and is left to whoever next works the variant diagnostics.
        ConstrainError::ExtraTag { tag, in_type } => InferError::TypeMismatch {
            ctx: format!("{ctx_label} (variant tag .{tag} not accepted)"),
            found: Box::new(coalesce_for_error(solver, &in_type)),
            expected: None,
        },
        ConstrainError::NotAFeed { found, required } => InferError::TypeMismatch {
            ctx: format!("{ctx_label} (a feed is required here, but the value is not one)"),
            found: Box::new(coalesce_for_error(solver, &found)),
            expected: Some(Box::new(coalesce_for_error(solver, &required))),
        },
        ConstrainError::KindMismatch { lhs, rhs } => InferError::TypeMismatch {
            ctx: format!("{ctx_label} ({})", kind_mismatch_reason(solver, &lhs, &rhs)),
            found: Box::new(coalesce_for_error(solver, &lhs)),
            expected: Some(Box::new(coalesce_for_error(solver, &rhs))),
        },
        ConstrainError::ParamReadsBinder { chosen, binder } => {
            let binder = binder.source_spelling().map(str::to_string);
            match chosen {
                crate::ccl::infer_var::StandsFor::Param(param) => InferError::ParamReadsBinder {
                    param: param.to_string(),
                    binder,
                },
                crate::ccl::infer_var::StandsFor::ConstantFamily(param) => {
                    InferError::ConstantFamilyReadsBinder {
                        param: param.to_string(),
                        binder,
                    }
                }
            }
        }
        ConstrainError::TypeParamEscapes { param } => InferError::TypeParamEscapes {
            param: param.spelling.to_string(),
            target: None,
            at: ctx_label.to_string(),
        },
        // A method called on a value of a type parameter's type, which has no methods.
        ConstrainError::AmbiguousAssociation { trait_, member } => {
            InferError::AmbiguousAssociation {
                trait_: trait_.to_string(),
                member: member.to_string(),
            }
        }
        ConstrainError::MissingRequirement { trait_, param, .. } if trait_.is_method() => {
            InferError::UnresolvedMethod {
                method: trait_.name().to_string(),
                receiver: Some(Type::Param(param)),
            }
        }
        ConstrainError::MissingRequirement {
            trait_,
            position,
            param,
        } => InferError::MissingRequirement {
            trait_: trait_.to_string(),
            position,
            param: param.spelling.to_string(),
            at: ctx_label.to_string(),
        },
        // What a method's receiver turned out to be: a type with no method of the name, or
        // one that is not nominal.
        ConstrainError::NoTraitInstance { trait_, found, .. } if trait_.is_method() => {
            InferError::UnresolvedMethod {
                method: trait_.name().to_string(),
                receiver: Some(found),
            }
        }
        ConstrainError::MethodCall(error) => *error,
        ConstrainError::NoTraitInstance {
            trait_,
            position,
            found,
            accepted,
            ..
        } => InferError::NoTraitInstance {
            trait_: trait_.to_string(),
            position,
            found: Box::new(found),
            accepted,
            at: ctx_label.to_string(),
        },
        // Reported with the same `ctx` a coalesce-time kinding failure uses: the two
        // differ only in when the type side became known.
        ConstrainError::NotOfKind { found, type_kind } => InferError::TypeMismatch {
            found: Box::new(coalesce_for_error(solver, &found)),
            expected: Some(Box::new(Type::sum_over(type_kind, None, Type::Hole))),
            ctx: "collection annotation".to_string(),
        },
        // A **demand**: `rhs` is the domain a declaration or parameter requires and `lhs`
        // is what was supplied, so this is the ordinary expected/found sentence. No `box`
        // advice — nothing is being joined here, and boxing the value would change what it
        // is rather than reconcile two arms. No `ctx_label` either: the report's span
        // underlines the expression already, so rendering it again says the same thing
        // twice, once in source and once in CCL.
        ConstrainError::NotCompiledYet(what) => {
            InferError::Unsupported(format!("{what} is not compiled yet"))
        }
        ConstrainError::NoJoinOverBinder {
            binders,
            refinement,
            site,
        } => InferError::NoJoinOverBinder {
            binders,
            reads: Vec::new(),
            predicate: Rc::new(refinement.predicate.clone_preserving_ids()),
            position: solver::compact::JoinedPosition::Keys,
            site,
            fed_elsewhere: false,
        },
        ConstrainError::DataDomainMismatch { lhs, rhs, cause } => {
            // A side whose bounds do not coalesce holds the conflict itself: two domains reached
            // one of its variables, and the comparison only exposed them. The report is that
            // conflict, since the side would otherwise render as `_`.
            if let Some(conflict) = [&lhs, &rhs]
                .into_iter()
                .find_map(|t| resolve_var_type(solver, t).err())
            {
                return map_coalesce_err(conflict, ctx_label);
            }
            let (found, expected) = (
                coalesce_for_error(solver, &lhs),
                coalesce_for_error(solver, &rhs),
            );
            // Where the two render alike, the report is the sub-comparison that found
            // them unequal ([`ConstrainError::DataDomainMismatch`]'s `cause`, whose doc
            // says why it is carried): its own sides differ structurally, so
            // [`identical_rendering_hint`] can quote the divergence.
            if crate::ccl::chl_print::renders_alike(&found, &expected) {
                return map_constrain_err(solver, *cause, ctx_label);
            }
            InferError::TypeMismatch {
                ctx: "collection domain (a collection's domain is its data, so it is \
                      invariant — a collection over one domain does not stand in for a \
                      collection over another)"
                    .to_string(),
                found: Box::new(found),
                expected: Some(Box::new(expected)),
            }
        }
        // A **join**, and the same fact the coalesce-time face reports. Converted to the
        // same `InferError` so the message follows the situation rather than which phase
        // noticed it.
        ConstrainError::DomainJoinConflict { domains } => InferError::DomainJoinConflict {
            domains: domains
                .iter()
                .map(|x| coalesce_for_error(solver, x))
                .collect(),
            origin: ctx_label.to_string(),
        },
        ConstrainError::NoJoin { types } => InferError::IncompatibleBounds {
            polarity: true,
            conflicting: types
                .iter()
                .map(|t| coalesce_for_error(solver, t).to_string())
                .collect::<Vec<_>>()
                .join(" | "),
            origin: ctx_label.to_string(),
        },
        ConstrainError::NotProven { lhs, rhs, why } => InferError::NotProven {
            found: Box::new(coalesce_for_error(solver, &lhs)),
            expected: Box::new(coalesce_for_error(solver, &rhs)),
            why: *why,
            ctx: ctx_label.to_string(),
        },
    }
}

/// Map a [`CoalesceError`] onto the public [`InferError`] enum.
pub(super) fn map_coalesce_err(err: CoalesceError, ctx_label: &str) -> InferError {
    match err {
        CoalesceError::IncompatibleBounds {
            polarity, details, ..
        } => InferError::IncompatibleBounds {
            polarity,
            conflicting: details,
            origin: ctx_label.to_string(),
        },
        CoalesceError::TupleWidthConflict { widths, .. } => InferError::TupleWidthConflict {
            widths,
            origin: ctx_label.to_string(),
        },
        // A kinding failure *is* an annotation mismatch: the user wrote a collection
        // kind and the value's domain does not inhabit it. Reported with the same
        // `ctx` a constraint-time collection mismatch uses, because the two differ
        // only in when the shape became known.
        // The *kind* is the demand, rendered as the sum it classifies — the form the
        // annotation was written as — and the resolved domain is what failed it.
        CoalesceError::KindMismatch {
            resolved,
            type_kind,
        } => InferError::TypeMismatch {
            found: resolved,
            expected: Some(Box::new(Type::sum_over(type_kind, None, Type::Hole))),
            ctx: "collection annotation".to_string(),
        },
        CoalesceError::UnresolvedPartial { details, .. } => InferError::UnresolvedPartial {
            keys: details,
            at: ctx_label.to_string(),
        },
        CoalesceError::RecursiveType { details } => InferError::Unsupported(format!(
            "recursive type: {details} (residual μ-types are forbidden)"
        )),
        CoalesceError::DomainJoinConflict { domains, .. } => InferError::DomainJoinConflict {
            domains,
            origin: ctx_label.to_string(),
        },
        CoalesceError::NoJoinOverBinder {
            binders,
            refinement,
            position,
            site,
        } => InferError::NoJoinOverBinder {
            binders,
            reads: Vec::new(),
            predicate: Rc::new(refinement.predicate.clone_preserving_ids()),
            position,
            site,
            fed_elsewhere: false,
        },
        // The same violation `check_scope_valid` reports post-inference, caught where it is
        // made: a materialized type carrying a witness reference no binder covers. A
        // compiler bug in whatever built the position, like `KindConflict` below.
        CoalesceError::WitnessScope { details } => InferError::Unsupported(format!(
            "a witness reference escaped its binder: {details} (a \
             `WitnessRef` denotes \"whichever domain\", so outside its sum it denotes nothing)"
        )),
        CoalesceError::KindConflict { details, .. } => InferError::Unsupported(format!(
            "one function was required to be both a compute function ⇒ and a data collection ⤇: \
             {details} (the two kinds are incomparable, so no function is both)"
        )),
    }
}

/// Map a literal to its base [`Type`].
pub(super) fn lit_base(lit: &Lit) -> Type {
    prim(lit.base_type())
}

/// The type of a literal: its base refined by the **singleton** predicate
/// `__elem == lit`, so `5 : {Int | __elem == 5}`.
///
/// A literal knows more about itself than its base type does, and that knowledge is
/// what a proof obligation needs: `a[0]!` can only discharge against `Array(3, 𝑇)`'s
/// index range if `0`'s type says it *is* `0`. Typing `5` as plain `Int` throws that
/// away at the one place it is free to keep.
///
/// Carried as an ordinary [`Type::Refinement`] rather than a `Literal(base, value)`
/// type, so every existing rule applies unchanged and none has to learn a new case:
/// the refinement drops on the way up (a literal stays usable wherever its base is),
/// refinements intersect at a join (so `[1, 2]` has element type `Int`) and union at
/// a meet, and the predicate compiles like any other.
///
/// The predicate is built **typed**, not with `Hole`s. Only *node* annotations get
/// their embedded predicates re-inferred (`emit_annotation_predicates`), and
/// this one rides a type made here rather than written by a user, so an untyped
/// predicate would strand unresolved variables at the post-inference wall. Every type
/// involved is known: both sides are the base and the comparison is `Bool`. The inner
/// literal takes [`lit_base`] — refining *it* too would not terminate.
pub fn lit_singleton(lit: &Lit) -> Type {
    match singleton_predicate(lit) {
        Some(predicate) => Type::refined_one(lit_base(lit), Refinement::born(predicate)),
        None => lit_base(lit),
    }
}

/// The bare predicate of `lit`'s singleton — `__elem == lit` — or `None` for
/// `unit`, whose single inhabitant makes a singleton add nothing to its base.
///
/// Split out from [`lit_singleton`] because the term is **ground**: fully typed at
/// construction, closed but for [`crate::ccl::REFINEMENT_BINDER`], and a pure
/// function of `lit`. That is what lets one `Rc` serve every occurrence of a
/// literal value (`InferCtx::lit_singleton`) — nothing about an occurrence can
/// make its singleton resolve differently, because there is nothing left to
/// resolve.
pub(crate) fn singleton_predicate(lit: &Lit) -> Option<Rc<crate::ccl::HeldTerm>> {
    if matches!(lit, Lit::Unit) {
        return None;
    }
    let base = lit_base(lit);
    Some(crate::ccl::HeldTerm::new(
        TypedExpr::binop(
            TypedExpr::var(Name::elem()).with_ty(base.clone()),
            BinOpKind::Compare(CompareKind::Equals),
            TypedExpr::lit(lit.clone()).with_ty(base.clone()),
        )
        .with_ty(prim(BaseType::Bool)),
    ))
}

/// Test shorthand for an integer literal's *type* — its singleton, `{Int | __elem == n}`.
/// Tests assert the *real* answer rather than the base, since downstream work depends
/// on a literal carrying what it is.
#[cfg(test)]
pub(crate) fn int_lit_ty(n: i64) -> Type {
    lit_singleton(&Lit::int(n))
}

/// Test shorthand for a string literal's type — see [`int_lit_ty`].
#[cfg(test)]
pub(crate) fn str_lit_ty(s: &str) -> Type {
    lit_singleton(&Lit::String(s.into()))
}

/// Test shorthand for a boolean literal's type — see [`int_lit_ty`].
#[cfg(test)]
pub(crate) fn bool_lit_ty(b: bool) -> Type {
    lit_singleton(&Lit::Bool(b))
}

/// Join resolved types using the inference rule for a `Case` result: a fresh variable
/// with each input as a lower bound. Record width, variant tags and refinements join
/// as they do during inference.
///
/// Each arm is closed over the bindings local to it, so an arm type reads only names bound
/// around the `Case`. The variable's telescope is those names, which is the part of the
/// enclosing scope the bounds can mention.
pub(crate) fn join_resolved_types<'a>(
    arms: impl IntoIterator<Item = &'a Type>,
) -> Result<Type, InferError> {
    // A run of its own: the join is decided by the arms' types alone.
    let solver = &mut Solver::new();
    let arms: Vec<&Type> = arms.into_iter().collect();
    let mut telescope = crate::ccl::infer_var::Telescope::empty();
    for name in arms
        .iter()
        .flat_map(|ty| crate::ccl::subst::type_free_vars(ty))
        .collect::<std::collections::BTreeSet<_>>()
    {
        telescope = telescope.extended(name);
    }
    let result = Type::Infer(crate::ccl::InferVar::fresh_in(solver, 0, &telescope));
    let mut cache = solver::ConstrainCache::for_derivation(solver::Derivation::PostPass);
    for arm in arms {
        solver::constrain_subtype_in(solver, arm, &result, &mut cache, &solver::smt::NoScope)
            .map_err(|e| map_constrain_err(solver, e, "Case arm"))?;
    }
    let mut resolved =
        resolve_var_type(solver, &result).map_err(|e| map_coalesce_err(e, "Case arm"))?;
    // A run of its own closes what it hands back, as every run does.
    solve::Closer::new(&crate::ccl::ccl_utils::PredMemo::replacing()).ty(&mut resolved);
    Ok(resolved)
}

/// Run Cambra's type inference on `expr`.
///
/// Two-pass: emit constraints, then coalesce. Source types come from
/// the public [`crate::ccl::infer::TypeInferenceContext`] and are
/// normalized (holes → fresh vars) up front.
/// [`run_with_params`] over the linked program: its type, the expression statements that cause
/// nothing, and the scheme each generalized binding in `reported` is bound at.
pub(crate) fn run(
    expr: &mut Expr,
    sources: &HashMap<String, Type>,
    instances: &Rc<solver::traits::InstanceTable>,
    reported: &HashSet<Name>,
    public: &HashSet<Name>,
    marks: &HashMap<NodeId, crate::ccl::lower::Mark>,
) -> Result<(Type, Vec<LocatedInferError>, NotedSchemes), Vec<LocatedInferError>> {
    let outcome = run_with_params(
        expr,
        sources,
        instances,
        &[],
        reported,
        public,
        marks,
        false,
    );
    match outcome.typed {
        Some(inferred) if outcome.errors.is_empty() => {
            Ok((inferred.ty, inferred.inert, inferred.schemes))
        }
        _ => Err(outcome.errors),
    }
}

/// An error for each capability variable's upper bound that its capabilities exceed, at the node where
/// the first capability beyond it entered, with the clause or the written type as the secondary
/// label, after each relation that failed ([`InferCtx::take_relation_failures`]).
/// `beyond_clause` spells a capability a clause does not list ([`InferCtx::item_beyond_clause`]).
fn push_capability_failures(
    errors: &mut Vec<LocatedInferError>,
    expr: &Expr,
    ctx: &mut InferCtx,
    from: crate::ccl::capabilities::CapabilityCheckpoint,
) {
    use crate::ccl::capabilities::Blame;
    use crate::ccl::infer_var::Origin;
    errors.extend(ctx.take_relation_failures(expr.node_id()));
    // Each use of a polymorphic definition checks its own copy of the definition's bounds,
    // and the copies name the definition's nodes, so one failure is reported once.
    let mut reported = HashSet::new();
    for failure in crate::ccl::capabilities::exceeded_uppers(&mut ctx.solver, from) {
        let item = match (&failure.blame, &failure.capability.item) {
            (Blame::Clause(at), item) => ctx.item_beyond_clause(item, *at),
            // The check read the decided realm ([`Requirement::implied_by`]), so the error
            // names it.
            (_, crate::ccl::capabilities::Capability::Requires(r))
                if r.transaction_realm().is_some() =>
            {
                crate::ccl::capabilities::Capability::Requires(r.resolved_types(&mut ctx.solver))
                    .rendered(&mut ctx.solver)
            }
            (_, item) => item.rendered(&mut ctx.solver),
        };
        if !reported.insert((failure.capability.at, item.clone(), failure.blame)) {
            continue;
        }
        // A compiler trait's signature is written nowhere, so it labels nothing.
        let (error, written) = match failure.blame {
            Blame::Clause(at) => (InferError::CapabilityBeyondClause { item }, Some(at)),
            Blame::Signature(at) => (
                InferError::CapabilityBeyondSignature {
                    item,
                    compiler: at.is_none(),
                },
                at,
            ),
            // Through a polymorphic definition, the use passing what commits is at fault: the
            // error is there, with the commit inside the definition and the block beside it.
            Blame::NestedTransaction { block, used_at } => {
                let committed = failure.capability.at;
                let top = match &failure.capability.item {
                    crate::ccl::capabilities::Capability::Every(_) => {
                        Some(failure.capability.item.rendered(&mut ctx.solver))
                    }
                    _ => None,
                };
                let mut error = LocatedInferError::new(
                    InferError::NestedTransaction {
                        through_use: used_at.is_some(),
                        top,
                    },
                    used_at.or(committed).unwrap_or_else(|| expr.node_id()),
                );
                if used_at.is_some()
                    && let Some(committed) = committed
                {
                    error.related.set(Related {
                        origin: Origin::Node(committed),
                        role: RelatedRole::Commit,
                    });
                }
                error.related.set(Related {
                    origin: Origin::Node(block),
                    role: RelatedRole::Block,
                });
                errors.push(error);
                continue;
            }
            Blame::Written(at) => (InferError::CapabilityNotStated { item }, Some(at)),
            Blame::Bound(at) => (InferError::CapabilityBeyondBound { item }, Some(at)),
            Blame::Predicate(predicate) => {
                errors.push(LocatedInferError::new(
                    InferError::PredicateCauses { item },
                    failure.capability.at.unwrap_or(predicate),
                ));
                continue;
            }
            Blame::Supply(_) | Blame::Agrees(_) => {
                unreachable!("a supply and an agreement relate operands and bound no variable")
            }
        };
        errors.push(
            LocatedInferError {
                error,
                node_id: failure.capability.at.unwrap_or_else(|| expr.node_id()),
                also: Box::default(),
                related: RelatedPositions::default(),
            }
            .with_failure((None, written.map(Origin::Written))),
        );
    }
}

/// What a failed relation between two items of a clause is for: a context supplies one
/// transaction, so the realms the clause states are one (`docs/chl-spec.md`, "Inferred realms").
pub(super) const CLAUSE_REALMS_SUBJECT: &str =
    "the realm of the one transaction a context supplies, which a clause states";

/// The type mismatch a failed relation is, at `node`, where the capability entered, beside what
/// states the item it met ([`crate::ccl::capabilities::FailedRelation`]).
pub(super) fn relation_error(
    solver: &mut Solver,
    failure: crate::ccl::capabilities::FailedRelation,
    node: NodeId,
) -> LocatedInferError {
    use crate::ccl::capabilities::Blame;
    use crate::ccl::infer_var::Origin;
    let subject = relation_subject(&failure);
    let error = map_constrain_err(solver, failure.error, &subject);
    let stated = match failure.blame {
        Blame::Clause(at) | Blame::Written(at) | Blame::Bound(at) => Some(Origin::Written(at)),
        Blame::Signature(at) => at.map(Origin::Written),
        Blame::Agrees(at) => at.map(Origin::Node),
        // The block supplying the transaction is where the requirement stands, not a demand.
        Blame::Supply(block) => {
            let mut error = LocatedInferError::new(error, node);
            if let Some(block) = block {
                error.related.set(Related {
                    origin: Origin::Node(block),
                    role: RelatedRole::Block,
                });
            }
            return error;
        }
        Blame::NestedTransaction { .. } | Blame::Predicate(_) => {
            unreachable!("a block's commit bound and a predicate's state no item with operands")
        }
    };
    LocatedInferError::new(error, node).with_failure((None, stated))
}

/// What a failed relation's type mismatch is for: the exception type or the realm the bound
/// states ([`crate::ccl::capabilities::FailedRelation`]).
fn relation_subject(failure: &crate::ccl::capabilities::FailedRelation) -> String {
    use crate::ccl::capabilities::{Blame, Capability, Effect};
    let stater = match failure.blame {
        Blame::Clause(_) => "the definition's clause",
        Blame::Written(_) => "the written function type",
        Blame::Bound(_) => "the clause variable's bound",
        Blame::Signature(_) => "the trait's signature",
        // `docs/chl-spec.md`, "Inferred realms": a context supplies one transaction.
        Blame::Supply(_) => return "the realm the enclosing block supplies".to_string(),
        Blame::Agrees(Some(_)) => {
            return "the realm of the one transaction a context supplies, which another \
                    access requires"
                .to_string();
        }
        Blame::Agrees(None) => return CLAUSE_REALMS_SUBJECT.to_string(),
        Blame::NestedTransaction { .. } | Blame::Predicate(_) => {
            unreachable!("a block's commit bound and a predicate's state no item with operands")
        }
    };
    match &failure.stated {
        Capability::Causes(Effect::Raise(_)) => format!("the exception type {stater} lists"),
        Capability::Requires(r) if r.transaction_realm().is_some() => {
            format!("the realm {stater} states")
        }
        _ => unreachable!("only an exception and a transaction requirement carry operands"),
    }
}

/// A reported generalized binding and its callable clause from the checking run.
pub(crate) struct NotedScheme {
    pub(crate) name: Name,
    pub(crate) source: NodeId,
    scope: Option<Rc<solver::generalize::ReductionScope>>,
    pub(crate) scheme: Type,
    pub(crate) callable: Option<crate::ccl::capabilities::Capabilities>,
}

pub(crate) type NotedSchemes = Vec<NotedScheme>;

pub(crate) fn callable_capabilities(ty: &Type) -> Option<crate::ccl::capabilities::Capabilities> {
    let ty = match ty {
        Type::Poly(poly) => &poly.body,
        ty => ty,
    };
    match ty.peel_refinements() {
        Type::Fun { capabilities, .. } => Some(capabilities.clone()),
        _ => None,
    }
}

/// The variable each [`ModuleCheckParam::Inferred`] parameter is opened as, with the
/// parameter.
pub(crate) type OpenedVars = HashMap<crate::ccl::InferVarId, Rc<crate::ccl::ty::TypeParam>>;

/// A run's errors and the result of its last successful recovery run.
pub(crate) struct RunOutcome {
    /// The tree before emission, at the identities earlier errors can still name.
    pub before: Expr,
    pub typed: Option<Inferred>,
    pub errors: Vec<LocatedInferError>,
    pub recovered: HashMap<NodeId, StandIn>,
    pub unavailable: HashSet<Name>,
}

/// [`run`] with a module's type parameters `params` open throughout `expr`, returning what it
/// infers ([`Inferred`]): besides the type, the scheme each generalized binding in `reported` is
/// bound at (when its scheme is formed), the variable each parameter with no kind written is
/// opened as, what the top level requires and causes, and the expression statements that cause
/// nothing.
///
/// A run whose emission recovered from a statement stops after emission, and inference
/// starts over, with a solver of its own, on a copy of `expr` as it was, with the expression of
/// each statement recovered from replaced by the [`Error`](crate::ccl::TypedExprNode::Error)
/// stand-in. A run the barrier check or the requirement sweep stops starts over the same
/// way, without the statements enclosing their failures ([`context::InferCtx::failure`]). The
/// statements left in are then solved over a graph holding exactly their constraints, and
/// what that run reports is added, but for a value it leaves undetermined
/// ([`InferError::is_undetermined`]): the missing statements' constraints may be what
/// determines it. Each run that stops so again starts over the same way. See
/// `src/ccl/design/type-inference.md`, "An error stops its statement, not the pass".
///
/// Module checks set `recover_all`: failures after coalescing also omit their statements,
/// and the last successful run supplies partial contracts. Its tree replaces `expr`, while
/// errors from earlier runs remain reported. A failed function retains its declared
/// parameters and result for checking its callers.
#[expect(
    clippy::too_many_arguments,
    reason = "the module check's inputs, each read by every run, and the recovery switch"
)]
pub(crate) fn run_with_params(
    expr: &mut Expr,
    sources: &HashMap<String, Type>,
    instances: &Rc<solver::traits::InstanceTable>,
    params: &[ModuleCheckParam],
    reported: &HashSet<Name>,
    public: &HashSet<Name>,
    marks: &HashMap<NodeId, crate::ccl::lower::Mark>,
    recover_all: bool,
) -> RunOutcome {
    // Emission rewrites the tree it types, so a run that starts over needs it as it was: a
    // snapshot, at the same identities, since the statements recovered from are named by
    // node. Neither copy joins the tree `expr` is.
    let pristine = expr.clone_preserving_ids();
    let mut unavailable = if recover_all {
        unavailable_contracts(&pristine)
    } else {
        HashSet::new()
    };
    let RunFailure {
        mut errors,
        mut recovered,
        ..
    } = match run_once(expr, sources, instances, params, reported, public, marks) {
        Ok(typed) => {
            return RunOutcome {
                before: pristine,
                typed: Some(typed),
                errors: Vec::new(),
                recovered: HashMap::new(),
                unavailable,
            };
        }
        Err(failure) => failure,
    };
    // A tree lowering failed in holds statements left out already, which may be what
    // determines a value, as a run that starts over does.
    if holds_stand_in(&pristine) {
        errors.retain(|e| !e.error.is_undetermined());
    }
    let mut stood_in: HashMap<NodeId, StandIn> = HashMap::new();
    let mut typed = None;
    if recover_all && recovered.is_empty() {
        recovered = failed_after_coalesce(&pristine, errors.clone()).recovered;
    }
    loop {
        // A statement recovered from stands in; one that is recovered from as a stand-in
        // stands in bare. Each statement goes the two steps at most, so this ends.
        let mut changed = false;
        for node in recovered {
            let next = match stood_in.get(&node) {
                None => StandIn::Expression,
                Some(StandIn::Expression) => StandIn::Bare,
                Some(StandIn::Bare) => continue,
            };
            stood_in.insert(node, next);
            changed = true;
        }
        if !changed {
            break;
        }
        let mut rest = pristine.clone_preserving_ids();
        stand_in_for_recovered(&mut rest, &stood_in, recover_all);
        if recover_all {
            unavailable = unavailable_contracts(&rest);
        }
        let failure = match run_once(
            &mut rest, sources, instances, params, reported, public, marks,
        ) {
            Ok(found) => {
                typed = Some(found);
                if recover_all {
                    *expr = rest;
                }
                break;
            }
            Err(failure) => failure,
        };
        // Restart copies preserve node identities. Equal messages at different nodes can
        // report independent defects, so only a repeat at the same node is dropped.
        recovered = if recover_all && failure.recovered.is_empty() {
            failed_after_coalesce(&pristine, failure.errors.clone()).recovered
        } else {
            failure.recovered
        };
        for error in failure.errors {
            if !error.error.is_undetermined()
                && !errors.iter().any(|said| {
                    said.node_id == error.node_id && said.error.same_defect(&error.error)
                })
            {
                errors.push(error);
            }
        }
    }
    drop_met_downstream(&pristine, &mut errors);
    RunOutcome {
        before: pristine,
        typed,
        errors,
        recovered: stood_in,
        unavailable,
    }
}

/// Bindings whose recovered definitions establish no complete contract. An unconstrained
/// result of an omitted body is a poison for diagnosis, not a polymorphic export.
fn unavailable_contracts(tree: &Expr) -> HashSet<Name> {
    fn declared_reads(expr: &Expr) -> Option<std::collections::BTreeSet<Name>> {
        match &expr.node {
            crate::ccl::TypedExprNode::Lambda { params, body } => {
                let mut reads = declared_reads(body)?;
                for param in params {
                    let annotation = param.annotation_ty().unwrap_or(&param.ty);
                    if annotation.holds_type(&Type::is_unresolved) {
                        return None;
                    }
                    reads.extend(crate::ccl::subst::type_free_vars(annotation));
                }
                for param in params {
                    reads.remove(&param.name);
                }
                Some(reads)
            }
            _ => match crate::ccl::opaque_output::annotated_result(expr).map(|e| &e.node) {
                Some(crate::ccl::TypedExprNode::Let { binding, .. }) => binding
                    .annotation_ty()
                    .filter(|ty| !ty.holds_type(&Type::is_unresolved))
                    .map(crate::ccl::subst::type_free_vars),
                _ => None,
            },
        }
    }
    fn walk(
        tree: &Expr,
        out: &mut HashSet<Name>,
        dependencies: &mut Vec<(Name, std::collections::BTreeSet<Name>)>,
    ) {
        if let crate::ccl::TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } = &tree.node
        {
            let declared = binding
                .annotation_ty()
                .filter(|ty| !ty.holds_type(&Type::is_unresolved))
                .map(crate::ccl::subst::type_free_vars)
                .or_else(|| declared_reads(bound_expr));
            if holds_stand_in(bound_expr) && declared.is_none() {
                out.insert(binding.name.clone());
            }
            // A complete declaration depends on its own types, independently of the body.
            // Partial declarations remain on the recovered tree for checking callers;
            // their missing parts do not establish an inferred export contract.
            let mut reads =
                declared.unwrap_or_else(|| crate::ccl::ccl_utils::free_names(bound_expr));
            if let Some(annotation) = binding.annotation_ty() {
                reads.extend(crate::ccl::subst::type_free_vars(annotation));
            }
            dependencies.push((binding.name.clone(), reads));
        }
        tree.walk_children(|child| walk(child, out, dependencies));
    }
    let mut out = HashSet::new();
    let mut dependencies = Vec::new();
    walk(tree, &mut out, &mut dependencies);
    loop {
        let before = out.len();
        for (name, reads) in &dependencies {
            if reads.iter().any(|read| out.contains(read)) {
                out.insert(name.clone());
            }
        }
        if out.len() == before {
            return out;
        }
    }
}

/// Drop each error whose value came from inside a join already reported as having no common
/// type (`src/ccl/design/diagnostics.md`, "One report per defect"): `x + 1` over the
/// elements of `[1, "a"]` fails at `"a"` because the list joins `Int` and `String`, and fixing
/// the list fixes both. The join is the defect, and the error is it met downstream.
fn drop_met_downstream(tree: &Expr, errors: &mut Vec<LocatedInferError>) {
    fn find(e: &Expr, node: NodeId) -> Option<&Expr> {
        if e.node_id() == node {
            return Some(e);
        }
        let mut found = None;
        e.walk_children(|c| {
            if found.is_none() {
                found = find(c, node);
            }
        });
        found
    }
    fn collect(e: &Expr, out: &mut HashSet<NodeId>) {
        use crate::ccl::TypedExprNode;
        // A statement's type is its continuation's value. A failure at the statement
        // therefore identifies neither its initializer nor later statements as join
        // contributors. The expression forming the join supplies its own report.
        if matches!(
            e.node,
            TypedExprNode::Let { .. }
                | TypedExprNode::MutDecl { .. }
                | TypedExprNode::ExprStmt { .. }
                | TypedExprNode::DefGroup { .. }
        ) {
            return;
        }
        out.insert(e.node_id());
        e.walk_children(|child| collect(child, out));
    }

    let is_join = |error: &LocatedInferError| {
        matches!(
            error.error,
            InferError::IncompatibleBounds { polarity: true, .. }
        )
    };
    let joins: Vec<HashSet<NodeId>> = errors
        .iter()
        .filter(|error| is_join(error))
        .filter_map(|error| find(tree, error.node_id))
        .map(|join| {
            let mut joined = HashSet::new();
            collect(join, &mut joined);
            joined
        })
        .collect();
    if joins.is_empty() {
        return;
    }
    // A join's own values come from inside it, as do the values of a join nested in it. So a
    // join's error is dropped only for a join that does not contain its node. `x + 1`'s operand
    // meeting the elements of `[1, "a"]` is that list's defect met downstream. A conditional
    // around `[1, "a"]` does not drop the list's report.
    errors.retain(|error| {
        !error.related.iter().any(|related| {
            related.role == RelatedRole::Value
                && matches!(related.origin, crate::ccl::infer_var::Origin::Node(node)
                        if joins.iter().any(|joined| joined.contains(&node)
                            && !(is_join(error) && joined.contains(&error.node_id))))
        })
    });
    assert!(
        !errors.is_empty(),
        "dropping the joins' defects met downstream keeps the join each chain starts at"
    );
}

/// Whether `expr` holds the [`Error`](crate::ccl::TypedExprNode::Error) placeholder of a
/// statement lowering failed in.
fn holds_stand_in(expr: &Expr) -> bool {
    matches!(expr.node, crate::ccl::TypedExprNode::Error) || expr.any_child(holds_stand_in)
}

/// Why one run of inference ([`run_once`]) failed.
struct RunFailure {
    /// Whether coalesce has settled the tree's capabilities.
    coalesced: bool,
    /// What it reports.
    errors: Vec<LocatedInferError>,
    /// The expression of each statement a run that starts over leaves out: one emission
    /// owned during emission, including deferred calls and whole-graph failures
    /// ([`context::InferCtx::failure`]). Empty when coalesce or a later pass failed, since those
    /// report every failing node already.
    recovered: Vec<NodeId>,
}

/// How much of a statement recovered from a run that starts over leaves out
/// ([`run_with_params`]).
#[derive(Clone, Copy)]
pub(crate) enum StandIn {
    /// Its expression: a `let` still binds at an exact annotation, and a `:=` at its
    /// declared history.
    Expression,
    /// Its expression and its declared type, for a statement whose annotation fails on its
    /// own: a `let` binds at a poison, and a `:=` at a history of undeclared value type.
    Bare,
}

/// Replace each statement expression in `stood_in` with the
/// [`Error`](crate::ccl::TypedExprNode::Error) stand-in: a `let`'s right-hand side, an
/// expression statement's expression, a `:=`'s initializer, or a
/// [`DefGroup`](crate::ccl::TypedExprNode::DefGroup) member's definition. A
/// [bare](StandIn::Bare) one's statement loses its declared type too. With `keep_signature`,
/// an omitted function retains its lambdas and annotated result: callers still have to
/// meet declarations whose implementations failed.
pub(crate) fn stand_in_for_recovered(
    expr: &mut Expr,
    stood_in: &HashMap<NodeId, StandIn>,
    keep_signature: bool,
) {
    use crate::ccl::TypedExprNode;
    /// Stand in for `part` if it is listed, returning whether to drop its declared type.
    fn stand_in(
        part: &mut Expr,
        stood_in: &HashMap<NodeId, StandIn>,
        keep_signature: bool,
    ) -> bool {
        let Some(how) = stood_in.get(&part.node_id()) else {
            return false;
        };
        if keep_signature && matches!(how, StandIn::Expression) {
            stand_in_body(part);
        } else {
            part.node = TypedExprNode::Error;
            part.ty = Type::Hole;
        }
        matches!(how, StandIn::Bare)
    }
    fn stand_in_body(part: &mut Expr) {
        if let TypedExprNode::Lambda { body, .. } = &mut part.node {
            stand_in_body(body);
        } else if crate::ccl::opaque_output::is_annotated_result(part) {
            // The temporaries peeled ahead of the annotation belong to the omitted body.
            let mut statement = part;
            loop {
                let TypedExprNode::Let {
                    binding,
                    bound_expr,
                    body,
                } = &mut statement.node
                else {
                    unreachable!("an annotated result is a chain of lets")
                };
                bound_expr.node = TypedExprNode::Error;
                bound_expr.ty = Type::Hole;
                if !binding.name.is_anf_temp() {
                    break;
                }
                statement = body;
            }
        } else {
            part.node = TypedExprNode::Error;
            part.ty = Type::Hole;
        }
    }
    match &mut expr.node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } => {
            if stand_in(bound_expr, stood_in, keep_signature) {
                binding.user_annotation = None;
            }
        }
        TypedExprNode::ExprStmt { expr: e, .. } => {
            stand_in(e, stood_in, keep_signature);
        }
        TypedExprNode::MutDecl { binding, init, .. } => {
            if stand_in(init, stood_in, keep_signature)
                && let Some((domain, _, _)) = binding.ty.history_parts()
            {
                binding.ty = Type::mutable(domain.clone(), Type::Hole);
            }
        }
        TypedExprNode::DefGroup { bindings, .. } => {
            for (binding, def) in bindings {
                if stand_in(def, stood_in, keep_signature) {
                    binding.user_annotation = None;
                }
            }
        }
        _ => {}
    }
    expr.walk_children_mut(|child| stand_in_for_recovered(child, stood_in, keep_signature));
}

/// Locate post-coalesce failures in the original tree for partial module contracts.
/// Pre-coalesce failures use the ownership recorded while emitting each statement.
fn failed_after_coalesce(expr: &Expr, errors: Vec<LocatedInferError>) -> RunFailure {
    use crate::ccl::TypedExprNode;
    fn go(e: &Expr, within: Option<NodeId>, nodes: &HashSet<NodeId>, out: &mut Vec<NodeId>) {
        let expression = match &e.node {
            TypedExprNode::Let { bound_expr, .. } => Some(&**bound_expr),
            TypedExprNode::ExprStmt { expr, .. } => Some(&**expr),
            TypedExprNode::MutDecl { init, .. } => Some(&**init),
            _ => None,
        };
        // A statement's own node is blamed for what its rule raises, an annotation
        // mismatch, and stands for its expression.
        if nodes.contains(&e.node_id())
            && let Some(at) = expression.map(Expr::node_id).or(within)
        {
            out.push(at);
        }
        let members: Vec<&Expr> = match &e.node {
            TypedExprNode::DefGroup { bindings, .. } => bindings.iter().map(|(_, d)| d).collect(),
            _ => expression.into_iter().collect(),
        };
        e.walk_children(|child| {
            let within = if members.iter().any(|m| std::ptr::eq(*m, child)) {
                Some(child.node_id())
            } else {
                within
            };
            go(child, within, nodes, out);
        });
    }
    let nodes = errors.iter().map(|e| e.node_id).collect();
    let mut recovered = Vec::new();
    go(expr, None, &nodes, &mut recovered);
    RunFailure {
        errors,
        recovered,
        coalesced: true,
    }
}

/// The last statements, with a value other than `unit`, of each `with begin():` block that ends a
/// function body. Lowering builds such a block as a statement, whose value is `unit`, while the
/// function's value is its block's (`docs/chl-spec.md`, "A block is also the value it
/// computes"), so these are refused rather than discarded. An `if`, `match` or `try` ending the
/// block ends it in each of its blocks, and a `raise` has no value.
fn values_ending_function_blocks(expr: &TypedExpr) -> Vec<NodeId> {
    use crate::ccl::expr::TypedExprNode as N;
    let is_unit = |e: &TypedExpr| matches!(e.node, N::Lit(Lit::Unit));
    /// The `with begin():` body ending the statement chain `e`, through the binding of a
    /// function's result ([`crate::ccl::opaque_output::output_body`]).
    fn ending_block(e: &TypedExpr) -> Option<&TypedExpr> {
        if let Some(body) = crate::ccl::opaque_output::output_body(e) {
            return ending_block(body);
        }
        match &e.node {
            N::Let { body, .. } | N::MutDecl { body, .. } => ending_block(body),
            N::ExprStmt { expr, body } => match &expr.node {
                N::Begin { body: block, .. } if matches!(body.node, N::Lit(Lit::Unit)) => {
                    Some(block)
                }
                _ => ending_block(body),
            },
            _ => None,
        }
    }
    fn last_values(e: &TypedExpr, is_unit: &impl Fn(&TypedExpr) -> bool, out: &mut Vec<NodeId>) {
        match &e.node {
            N::Let { body, .. } | N::MutDecl { body, .. } => last_values(body, is_unit, out),
            N::ExprStmt { expr, body } if is_unit(body) => match &expr.node {
                N::Case { branches, .. } => {
                    for branch in branches {
                        last_values(&branch.body, is_unit, out);
                    }
                }
                N::Try { body, handlers } => {
                    last_values(body, is_unit, out);
                    for handler in handlers {
                        last_values(&handler.body, is_unit, out);
                    }
                }
                N::Raise { .. } => {}
                _ if !matches!(expr.ty.former(), Type::Base(BaseType::Unit)) => {
                    out.push(e.node_id());
                }
                _ => {}
            },
            N::ExprStmt { body, .. } => last_values(body, is_unit, out),
            _ => {}
        }
    }
    fn go(e: &TypedExpr, is_unit: &impl Fn(&TypedExpr) -> bool, out: &mut Vec<NodeId>) {
        if let N::Lambda { body, .. } = &e.node
            && let Some(block) = ending_block(body)
        {
            last_values(block, is_unit, out);
        }
        e.walk_children(|c| go(c, is_unit, out));
    }
    let mut out = Vec::new();
    go(expr, &is_unit, &mut out);
    out
}

/// One run of inference over `expr`, as [`run_with_params`] describes. A run that fails before
/// coalesce settles its tree's capabilities as coalesce does
/// ([`solve::settle_capabilities`]), and every run closes what it hands back besides
/// ([`solve::close_outputs`]), so nothing of the run's capability variables leaves it.
fn run_once(
    expr: &mut Expr,
    sources: &HashMap<String, Type>,
    instances: &Rc<solver::traits::InstanceTable>,
    params: &[ModuleCheckParam],
    reported: &HashSet<Name>,
    public: &HashSet<Name>,
    marks: &HashMap<NodeId, crate::ccl::lower::Mark>,
) -> Result<Inferred, RunFailure> {
    #[cfg(debug_assertions)]
    crate::ccl::scope::assert_binders_unique(expr);
    let solver = Solver::new();
    let emission_start = EmissionCheckpoint::of(&solver);
    // Convert source registry once; reuse across all node emissions.
    let mut sub_ctx = {
        // The run's solver: the sources' variables are minted in it, and the context that
        // types the tree takes it over, so the two share one graph.
        let mut pre = InferCtx::new(solver, HashMap::new(), expr.node_id());
        let translated: HashMap<String, Type> = sources
            .iter()
            .map(|(k, v)| (k.clone(), pre.normalize_annotation(v)))
            .collect();
        // Seed the blame cursor with the root: every error is stamped with the
        // node whose rule raised it, and the root is the outermost such node.
        let mut ctx = InferCtx::new(std::mem::take(&mut pre.solver), translated, expr.node_id());
        ctx.instances = Rc::clone(instances);
        ctx
    };
    sub_ctx.public = public.clone();
    sub_ctx.enter_run_owned(expr);
    let mut result = attempt_run(&mut sub_ctx, expr, params, reported, marks, emission_start);
    match &mut result {
        Err(failure) => {
            if !failure.coalesced {
                solve::settle_capabilities(&mut sub_ctx.solver, expr);
            }
            solve::close_outputs(
                &mut sub_ctx.solver,
                &sub_ctx.instances,
                &mut failure.errors,
                &mut [],
                &mut [],
            );
        }
        Ok(inferred) => solve::close_outputs(
            &mut sub_ctx.solver,
            &sub_ctx.instances,
            &mut inferred.inert,
            &mut inferred.schemes,
            &mut inferred.top_level,
        ),
    }
    close_run(expr, &mut result);
    #[cfg(debug_assertions)]
    {
        solve::assert_capabilities_settled(expr);
        let mut seen = HashSet::new();
        let (errors, schemes): (&[LocatedInferError], &[NotedScheme]) = match &result {
            Ok(inferred) => {
                solve::assert_settled(&inferred.ty, &mut seen);
                for capability in &inferred.top_level {
                    solve::assert_settled(&capability.item, &mut seen);
                }
                (&inferred.inert, &inferred.schemes)
            }
            Err(failure) => (&failure.errors, &[]),
        };
        let mut types = Vec::new();
        for e in errors {
            e.error.clone().map_types(&mut |ty| {
                types.push(ty.clone());
                ty.clone()
            });
        }
        for noted in schemes {
            solve::assert_settled(&noted.scheme, &mut seen);
            if let Some(callable) = &noted.callable {
                solve::assert_settled(callable, &mut seen);
            }
        }
        for ty in &types {
            solve::assert_settled(ty, &mut seen);
        }
    }
    result
}

/// Close `term` as a run closes what it hands back ([`solve::Closer`]). Whether it held any
/// variable to close.
pub(crate) fn close_term(term: &mut Expr) -> bool {
    solve::Closer::new(&crate::ccl::ccl_utils::PredMemo::replacing()).expr(term)
}

/// Close what a run hands back as it ends ([`solve::Closer`]): its tree, its errors, and on
/// success its type, its schemes, its top level's capabilities and its inert statements. No
/// variable of the run is read once the run ends.
fn close_run(expr: &mut Expr, result: &mut Result<Inferred, RunFailure>) {
    let memo = crate::ccl::ccl_utils::PredMemo::replacing();
    let mut closer = solve::Closer::new(&memo);
    closer.expr(expr);
    match result {
        Ok(inferred) => {
            closer.ty(&mut inferred.ty);
            use crate::ccl::infer::solver::held::HoldsSolverState;
            for noted in &mut inferred.schemes {
                closer.ty(&mut noted.scheme);
                if let Some(callable) = &mut noted.callable {
                    callable.rewrite_held(&mut closer);
                }
            }
            for capability in &mut inferred.top_level {
                capability.item.rewrite_held(&mut closer);
            }
            for error in &mut inferred.inert {
                closer.error(error);
            }
        }
        Err(failure) => {
            for error in &mut failure.errors {
                closer.error(error);
            }
        }
    }
}

/// Emit constraints for a lowered expression in the supplied lexical context.
fn emit_constraints(sub_ctx: &mut InferCtx, expr: &mut Expr) -> Result<(), RunFailure> {
    // Pass 1: emit constraints. The high-value variants
    // (`UnboundVariable`/`TypeMismatch`/`ExpectedFunction`) all originate here.
    // Emission recovers at each statement (`Typing::recover`), so it reports
    // one error per failing statement, each carrying the node whose rule raised
    // it (`Typing::raise`). An error no statement encloses ends the walk.
    //
    // After any error the passes below do not run: the graph holds whatever
    // constraints the failed statements wrote before they failed, and lacks the
    // rest. `run_with_params` starts over without those statements instead.
    let emitted = {
        let opaque = crate::ccl::infer_var::body_opaque_binders(expr);
        typing::Typing::under_opaque_binders(sub_ctx, &opaque, |ctx| emit_node(expr, ctx))
    };
    if emitted.is_err() || typing::Typing::recoveries(&*sub_ctx) != 0 {
        solver::traits::clear_held_answers(&mut sub_ctx.solver);
    }
    // Every definition settled its own families' held answers as it closed; what remains
    // names a family no definition declares, such as a module check's parameter.
    let emitted = emitted.and_then(|ty| {
        solver::traits::settle_held_answers(
            &mut sub_ctx.solver,
            None,
            &mut solver::ConstrainCache::new(),
        )
        .map_err(|e| LocatedInferError {
            error: map_constrain_err(&mut sub_ctx.solver, e, "a requirement under `forall`"),
            node_id: expr.node_id(),
            also: Box::default(),
            related: RelatedPositions::default(),
        })?;
        Ok(ty)
    });
    let mut errors = std::mem::take(&mut sub_ctx.errors);
    // A method call the program's own statements deferred, and nothing after it resolved
    // or failed (`src/ccl/design/nominal-types.md`, "Method calls"). A walk an error ended leaves
    // the calls of the statements it was inside, which report nothing.
    if emitted.is_ok() {
        let [calls] = std::mem::take(&mut sub_ctx.method_calls)
            .try_into()
            .unwrap_or_else(|_| panic!("every definition closes the method calls it opens"));
        errors.extend(
            calls
                .iter()
                .filter(|call| call.obligation.is_waiting())
                .map(|call| call.unresolved()),
        );
    }
    if let Err(e) = emitted {
        errors.push(e);
    }
    let failure = sub_ctx.failure(errors);
    if !failure.errors.is_empty() || !failure.recovered.is_empty() {
        return Err(failure);
    }
    Ok(())
}

/// The solver records that precede an emission walk. The root walk checks the entire run;
/// another walk can start at a checkpoint on a solver whose earlier emission was checked.
#[derive(Clone, Copy)]
struct EmissionCheckpoint {
    first_var: usize,
    capabilities: crate::ccl::capabilities::CapabilityCheckpoint,
    #[cfg(debug_assertions)]
    first_watch: usize,
}

impl EmissionCheckpoint {
    fn of(solver: &Solver) -> Self {
        Self {
            first_var: solver.infer_vars().len(),
            capabilities: crate::ccl::capabilities::CapabilityCheckpoint::of(solver),
            #[cfg(debug_assertions)]
            first_watch: solver.watch_log.len(),
        }
    }
}

/// A declaration's obligations hold for its generic body; a specialization checks
/// the particular instance without requiring every generic alternative to be used.
#[derive(Clone, Copy, PartialEq, Eq)]
enum EmissionValidation {
    Definition,
    Specialization,
}

/// Check the constraints recorded by emission before the coalescing walk reads them.
fn validate_emission(
    sub_ctx: &mut InferCtx,
    expr: &Expr,
    from: EmissionCheckpoint,
    validation: EmissionValidation,
) -> Result<(), RunFailure> {
    let failed = |errors| RunFailure {
        coalesced: false,
        errors,
        recovered: Vec::new(),
    };
    let mut errors = Vec::new();

    // A root or a specialization has no caller to supply further premises.
    if let Err(error) = sub_ctx.settle_bounds(0, None) {
        return Err(sub_ctx.failure(vec![error]));
    }
    let (_, join_errors) = sub_ctx.check_joins_since(0, None);
    if !join_errors.is_empty() {
        return Err(sub_ctx.failure(join_errors));
    }

    // Check each barrier variable's upper bounds against its resolution. The checks add
    // bounds, so they run before anything reads the graph: compaction reads a barrier
    // variable's lower bounds and nothing else (`solver::barrier`).
    push_barrier_failures(
        &mut sub_ctx.solver,
        &mut errors,
        expr.node_id(),
        "this value",
    );
    if !errors.is_empty() {
        return Err(sub_ctx.failure(errors));
    }

    // A relation that failed is a type mismatch, and the bounds it wrote before failing stay, as a
    // failed constraint's do. The trait sweep below judges every bound, so it reads none of a
    // rejected relation's.
    errors.extend(sub_ctx.take_relation_failures(expr.node_id()));
    if !errors.is_empty() {
        return Err(sub_ctx.failure(errors));
    }
    // Definite effects can constrain types; preserve that information for the sweep.
    // Pending trait effects must not include all candidates while type demands can
    // still select a particular instance.
    sub_ctx.settle_ready_effect_links();
    crate::ccl::capabilities::constrain_typed_subsets(&mut sub_ctx.solver, from.capabilities);

    // Eager narrowing has seen what reached each operand as a value. An operand
    // determined only by its upper bounds is offered after the requirement sweep.
    #[cfg(debug_assertions)]
    solver::traits::verify_narrowing_is_complete(
        &mut sub_ctx.solver,
        from.first_watch,
        solve::value_type,
    );

    // Every requirement a definition places on one of its own values is recorded by
    // now, so this is where they can be read *together* — the step narrowing cannot
    // take, since it only ever sees one contribution at a time. Runs before coalesce
    // for two reasons: the tree is still whole, so a conflict can be blamed on a real
    // node, and a generalized definition's variables are still reachable, which after
    // coalesce they are not.
    {
        use solver::traits::{InstanceHead, OperandFailure, OperandRequirement};
        /// Render a solver-side requirement for display: bases become types, and the
        /// trait becomes its name, so no message borrows the solver's vocabulary.
        fn stated(r: OperandRequirement) -> StatedRequirement {
            StatedRequirement {
                trait_: r.trait_.to_string(),
                position: r.position,
                accepted: r.accepted.iter().map(InstanceHead::as_type).collect(),
                siblings: r
                    .siblings
                    .into_iter()
                    .map(|(pos, accepted)| {
                        (pos, accepted.iter().map(InstanceHead::as_type).collect())
                    })
                    .collect(),
            }
        }
        let mut cache = solver::ConstrainCache::new();
        let failures = solver::traits::resolve_operand_requirements(
            &mut sub_ctx.solver,
            from.first_var,
            &mut cache,
        );
        let located = failures.into_iter().map(|failure| {
            let (blame_vars, error, origins) = match failure {
                OperandFailure::Unsatisfiable { vars, requirements } => (
                    vars,
                    InferError::UnsatisfiableOperand {
                        requirements: requirements.into_iter().map(stated).collect(),
                    },
                    (None, None),
                ),
                OperandFailure::ContradictsBound {
                    vars,
                    requirements,
                    required,
                    found,
                } => (
                    vars,
                    InferError::RequirementContradictsBound {
                        requirements: requirements.into_iter().map(stated).collect(),
                        required: Box::new(Type::Base(required)),
                        found: Box::new(Type::Base(found)),
                    },
                    (None, None),
                ),
                OperandFailure::Conflict {
                    vars,
                    error,
                    origins,
                } => (
                    vars,
                    map_constrain_err(&mut sub_ctx.solver, error, "a value an operator constrains"),
                    origins,
                ),
            };
            let node_id = match origins.0 {
                Some(crate::ccl::infer_var::Origin::Node(node)) => Some(node),
                _ => blame_node_for_place(expr, &blame_vars),
            };
            (
                LocatedInferError::new(error, node_id.unwrap_or(expr.node_id()))
                    .with_failure(origins),
                node_id.is_some(),
            )
        });
        let located: Vec<_> = located.collect();
        if !located.is_empty() {
            let attributed = located
                .iter()
                .filter(|(_, known)| *known)
                .map(|(e, _)| e.clone())
                .collect();
            let mut failure = sub_ctx.failure(attributed);
            failure.errors = located.into_iter().map(|(error, _)| error).collect();
            return Err(failure);
        }
    }
    // An ordered loop over a keyed collection requires `Orderable` of its keys, which its
    // source's type states once resolved.
    let unordered = sub_ctx.order_keyed_loops();
    if !unordered.is_empty() {
        return Err(failed(
            unordered
                .into_iter()
                .map(|e| at_written_source(expr, e))
                .collect(),
        ));
    }
    // An operand no contribution reached is judged by what it resolves to, which the sweep's
    // own deposits can determine, so this follows the sweep.
    {
        let mut cache = solver::ConstrainCache::new();
        let vars = sub_ctx.solver.infer_vars()[from.first_var..].to_vec();
        if let Err((error, node)) = solver::traits::deliver_resolutions(
            &mut sub_ctx.solver,
            &vars,
            &mut cache,
            |solver, ty| resolve_var_type(solver, ty).ok(),
        ) {
            let failure = cache.take_failure();
            // A loop's positions are the one operand known to reach here
            // (`deliver_resolutions`); anything else is named generically.
            let unordered = match (find_node(expr, node).map(|e| &e.node), &error) {
                (
                    Some(crate::ccl::TypedExprNode::For { iter, .. }),
                    ConstrainError::NoTraitInstance { found, .. },
                ) => typing::Typing::unordered_loop(sub_ctx, node, iter.node_id(), found),
                _ => None,
            };
            if let Some(unordered) = unordered {
                return Err(failed(vec![at_written_source(expr, unordered)]));
            }
            let what = match find_node(expr, node).map(|e| &e.node) {
                Some(crate::ccl::TypedExprNode::For { .. }) => {
                    "the positions of a loop whose iterations interact, which runs in their order"
                        .to_owned()
                }
                Some(crate::ccl::TypedExprNode::TraitFn {
                    trait_, function, ..
                }) => format!("{trait_}::{function}"),
                _ => "a value a trait requires".to_owned(),
            };
            return Err(failed(vec![
                LocatedInferError::new(map_constrain_err(&mut sub_ctx.solver, error, &what), node)
                    .with_failure(failure),
            ]));
        }
    }
    // Type demands have been delivered. Account for each pending trait effect from
    // the selected evidence, or from all the alternatives that remain.
    sub_ctx.settle_effect_links();
    crate::ccl::capabilities::constrain_typed_subsets(&mut sub_ctx.solver, from.capabilities);
    // Which exceptions each `try` catches depends on their types, which emission has now
    // finished constraining; every check reading labels below sees what is left.
    errors.extend(sub_ctx.uncompiled_exceptions());
    errors.extend(sub_ctx.settle_catches(validation));
    for (node, clause, top, variable) in
        crate::ccl::capabilities::unbounded_catch_inputs(&mut sub_ctx.solver, from.capabilities)
    {
        errors.push(LocatedInferError::new(
            InferError::ExceptAroundEveryRaise {
                clause: crate::ccl::chl_print::chl_type_in_run(&mut sub_ctx.solver, &clause),
                top,
                variable,
            },
            node,
        ));
    }
    errors.extend(
        crate::ccl::capabilities::partly_caught(&mut sub_ctx.solver, from.capabilities)
            .into_iter()
            .map(|p| {
                LocatedInferError::new(
                    InferError::ExceptTakesPart {
                        at_bound: p.at_bound,
                        clause: crate::ccl::chl_print::chl_type_in_run(
                            &mut sub_ctx.solver,
                            &p.clause,
                        ),
                        raised: crate::ccl::chl_print::chl_type_in_run(
                            &mut sub_ctx.solver,
                            &p.raised,
                        ),
                    },
                    p.node,
                )
            }),
    );
    errors.extend(sub_ctx.escaping_results());
    // A relation failing while effects and catches settle is a type mismatch too.
    errors.extend(sub_ctx.take_relation_failures(expr.node_id()));
    if !errors.is_empty() {
        return Err(sub_ctx.failure(errors));
    }

    // Deferred delivery has now also offered operands determined by their demands.
    #[cfg(debug_assertions)]
    solver::traits::verify_narrowing_is_complete(
        &mut sub_ctx.solver,
        from.first_watch,
        |solver, ty| resolve_var_type(solver, ty).ok(),
    );
    // A loop's refusal moves to its written source, and a use's stays at the use; a
    // capability's failure stays where it is raised, at a use of a definition among them.
    let mut conditional: Vec<_> = sub_ctx
        .check_loop_orders(from.capabilities)
        .into_iter()
        .map(|e| match e.error {
            InferError::UnorderedLoop { at_use: true, .. } => e,
            _ => at_written_source(expr, e),
        })
        .collect();
    push_capability_failures(&mut conditional, expr, sub_ctx, from.capabilities);
    conditional.extend(sub_ctx.requirements_beyond_clauses());
    if !conditional.is_empty() {
        return Err(failed(conditional));
    }
    Ok(())
}

/// [`run_once`] up to settling a failed run's capabilities, in `sub_ctx`, which holds the run's
/// solver.
fn attempt_run(
    sub_ctx: &mut InferCtx,
    expr: &mut Expr,
    params: &[ModuleCheckParam],
    reported: &HashSet<Name>,
    marks: &HashMap<NodeId, crate::ccl::lower::Mark>,
    emission_start: EmissionCheckpoint,
) -> Result<Inferred, RunFailure> {
    let failed = |errors| RunFailure {
        coalesced: false,
        errors,
        recovered: Vec::new(),
    };
    let opened = sub_ctx
        .open_module_params(params)
        .map_err(|e| failed(vec![e]))?;
    sub_ctx.reported = reported.clone();
    sub_ctx.marks = Rc::new(marks.clone());

    emit_constraints(sub_ctx, expr)?;
    validate_emission(
        sub_ctx,
        expr,
        emission_start,
        EmissionValidation::Definition,
    )?;
    // Sealed *after* the requirement sweep, not before: the sweep itself narrows, and
    // legitimately so. What must not happen is a later pass narrowing a definition's
    // obligation, which would leave the sweep's verdict stale.
    #[cfg(debug_assertions)]
    solver::traits::seal_emission(&mut sub_ctx.solver);
    sub_ctx.solver.proxies.finish_emission();

    // Pass 2: resolve each node's inference variables in place into expr.ty,
    // fill the binder slots that aren't any node's expr.ty (the `Let` binding
    // slot in particular — this subsumed the former `saturate` pass), and
    // monomorphize generalized `let`s in the same walk: a use specializes at
    // first visit, the `let` rebuilds as its per-type specializations (see
    // `coalesce_node`). Refinement predicates are immutable terms, so a
    // specialization clone freshens its predicates as proper substitution
    // instances and a use-site coalesce *rebuilds* a predicate rather than
    // mutating one shared with the definition — occurrences share no mutable
    // state, so nothing needs to be kept in sync across them.
    // Each coalesce error arrives blamed on the node whose rule raised it, so
    // this pass's (potentially several) errors need no post-hoc attribution.
    let retained_emission = sub_ctx.take_retained_emission();
    let (mut errors, checked_alone) = coalesce_pass(
        &mut sub_ctx.solver,
        expr,
        std::mem::take(&mut sub_ctx.definition_telescopes),
        Rc::clone(&sub_ctx.instances),
        retained_emission,
    );
    let failed = |errors| RunFailure {
        coalesced: true,
        errors,
        recovered: Vec::new(),
    };
    sub_ctx.name_varying_binders(&mut errors);
    sub_ctx.name_other_feed_places(&mut errors);
    // The mutability rules on resolved types read the tree coalesce left, which is
    // whole past a node coalesce failed at, and each definition it checked alone.
    errors.extend(
        sub_ctx
            .solver
            .read(|solver| check_places_in(solver, expr, &checked_alone))
            .err()
            .unwrap_or_default(),
    );
    if !errors.is_empty() {
        return Err(failed(errors));
    }

    // Coalesce can retain a witness before its enclosing binder is known. Validate
    // the complete expression before accepting inference, in every build.
    let mut scope_errors = Vec::new();
    check_scope_valid(expr, &Default::default(), &mut scope_errors);
    if !scope_errors.is_empty() {
        return Err(failed(scope_errors));
    }
    // Also inspect predicate, binder and target type slots, which the node-type scope
    // validator does not traverse for witness references. This additional walk is debug-only.
    #[cfg(debug_assertions)]
    debug_assert_no_free_witness(expr, "post-inference");
    // A function body ending in a block whose last statement has a value is refused by name,
    // and that statement is not also reported as doing nothing.
    let block_results = values_ending_function_blocks(expr);
    if !block_results.is_empty() {
        return Err(failed(
            block_results
                .into_iter()
                .map(|node| {
                    LocatedInferError::new(
                        InferError::Unsupported(
                            "a function body that ends in a `with begin():` block whose last \
                             statement has a value is not compiled yet; bind the block's value, \
                             `r = with begin(): …`, and end the body in `r`"
                                .to_string(),
                        ),
                        node,
                    )
                })
                .collect(),
        ));
    }
    // An expression statement, and a `with begin():` block, does something only by what it
    // causes.
    let inert: Vec<LocatedInferError> = sub_ctx
        .does_nothing()
        .into_iter()
        .map(|(node, error)| LocatedInferError::new(error, node))
        .collect();
    // A public function's type naming a variable its module keeps is a type the module's
    // interface cannot state, so it fails inference outright.
    let exported = sub_ctx.exported_capabilities();
    let escaping: Vec<LocatedInferError> = exported
        .escaping
        .into_iter()
        .map(|(node, name, capability)| {
            let item = capability.item.rendered(&mut sub_ctx.solver);
            LocatedInferError::new(
                InferError::VariablePastItsScope {
                    member: name.base().to_string(),
                    item,
                },
                node,
            )
        })
        .collect();
    if !escaping.is_empty() {
        return Err(failed(escaping));
    }
    // A private feed a public function appends to is appended to by other modules, so it is
    // the run's, as a public feed is.
    let mut top_level = sub_ctx.top_level_capabilities();
    // Only a `with begin():` block's body supplies a transaction, so one a top level requires,
    // itself or through a top holding one, is supplied by nothing. A top that takes away the
    // default realm's transaction still holds every other realm's, as `Context except
    // Transaction` does. A program that lowers no `std::txn` has no realm, so nothing it does
    // requires a transaction.
    let default_realm = sub_ctx.instances.default_realm().cloned();
    let unsupplied: Vec<LocatedInferError> = top_level
        .iter()
        .filter_map(|l| {
            use crate::ccl::capabilities::{Capability, Family, Requirement};
            let error = match (&l.item, &default_realm) {
                (Capability::Every(every), Some(realm))
                    if every.holds(
                        &mut sub_ctx.solver,
                        &Capability::Requires(Requirement::transaction_in(realm)),
                    ) =>
                {
                    InferError::TransactionOutsideBlock {
                        realm: Box::new(realm.clone()),
                    }
                }
                (Capability::Every(every), Some(_))
                    if every.overlaps_in(
                        &mut sub_ctx.solver,
                        &Capability::Every(Family::Transaction.top()),
                    ) =>
                {
                    InferError::TopTransactionOutsideBlock {
                        top: l.item.rendered(&mut sub_ctx.solver),
                    }
                }
                (Capability::Requires(requirement), _) => {
                    let realm = requirement.transaction_realm()?;
                    InferError::TransactionOutsideBlock {
                        realm: Box::new(coalesce_for_error(&mut sub_ctx.solver, realm)),
                    }
                }
                _ => return None,
            };
            let at = l
                .at
                .expect("a top-level requirement enters at the node that records or carries it");
            Some(LocatedInferError::new(error, at))
        })
        .collect();
    if !unsupplied.is_empty() {
        return Err(failed(unsupplied));
    }
    // No exception escapes the program: one the top level raises is an error at the
    // statement it escapes from, with a label at the `raise`.
    let escaping_exceptions: Vec<LocatedInferError> = top_level
        .iter()
        .filter_map(|l| match &l.item {
            crate::ccl::capabilities::Capability::Causes(
                crate::ccl::capabilities::Effect::Raise(raised),
            ) => {
                let ty = raised
                    .resolved(&mut sub_ctx.solver)
                    .unwrap_or_else(|| raised.ty.clone());
                let at = l.at.unwrap_or(raised.site);
                Some(
                    LocatedInferError::new(
                        InferError::ExceptionEscapes {
                            ty: crate::ccl::chl_print::chl_type_in_run(&mut sub_ctx.solver, &ty),
                        },
                        at,
                    )
                    .with_failure((Some(crate::ccl::infer_var::Origin::Node(raised.site)), None)),
                )
            }
            // `Effect` raises every type unless it takes `Raise(*)` away.
            crate::ccl::capabilities::Capability::Every(every)
                if every.raises_anything(&mut sub_ctx.solver) =>
            {
                Some(LocatedInferError::new(
                    InferError::ExceptionEscapes {
                        ty: l.item.rendered(&mut sub_ctx.solver),
                    },
                    l.at.unwrap_or(expr.node_id()),
                ))
            }
            _ => None,
        })
        .collect();
    if !escaping_exceptions.is_empty() {
        return Err(failed(escaping_exceptions));
    }
    top_level.extend(exported.appends);
    #[cfg(debug_assertions)]
    if std::env::var_os("DUMP_KINDS").is_some() {
        eprintln!(
            "=== kind vars ===\n{}",
            crate::ccl::ty::dump_kind_vars(&sub_ctx.solver)
        );
        eprintln!(
            "=== correspondences ===\n{}",
            solver::compact::dump_kind_correspondences(&mut sub_ctx.solver)
        );
        eprintln!(
            "=== typed tree ===\n{}",
            crate::ccl::symbolic::symbolic_typed_in(
                &crate::ccl::ty::RenderCtx::new(&mut sub_ctx.solver),
                expr
            )
        );
    }
    Ok(Inferred {
        ty: expr.ty.clone(),
        schemes: std::mem::take(&mut sub_ctx.schemes_noted),
        opened,
        top_level,
        inert,
    })
}

/// What [`run_with_params`] infers of a tree.
pub(crate) struct Inferred {
    pub(crate) ty: Type,
    pub(crate) schemes: NotedSchemes,
    pub(crate) opened: OpenedVars,
    /// What the tree's top level requires and causes, less what its scopes discharge, each
    /// label at the node where it entered.
    pub(crate) top_level: Vec<crate::ccl::capabilities::LocatedCapability>,
    /// The expression statements that cause nothing, each an error the caller reports once
    /// the checks that diagnose a statement more precisely have run.
    pub(crate) inert: Vec<LocatedInferError>,
}

use crate::ccl::Expr;

#[cfg(test)]
pub(crate) mod test_helpers {
    use super::*;
    use crate::ccl::TypedExpr;
    use crate::ccl::infer::TypeInferenceContext;
    use crate::ccl::{Name, TypedExprNode};

    thread_local! {
        static KIND_BOUND_COUNT: std::cell::RefCell<Option<(String, Option<usize>)>> =
            const { std::cell::RefCell::new(None) };
    }

    pub(crate) fn note_kind_bound_count(name: &Name, bounds: usize) {
        KIND_BOUND_COUNT.with_borrow_mut(|pending| {
            if let Some((target, count)) = pending
                && target.as_str() == name.base()
            {
                count.get_or_insert(bounds);
            }
        });
    }

    pub(crate) fn count_definition_kind_bounds<T>(
        name: &str,
        check: impl FnOnce() -> T,
    ) -> (T, usize) {
        KIND_BOUND_COUNT.set(Some((name.to_owned(), None)));
        let result = check();
        let count = KIND_BOUND_COUNT.take().and_then(|(_, count)| count);
        (
            result,
            count.unwrap_or_else(|| panic!("expected a scheme for {name}")),
        )
    }

    pub(crate) fn lit_int(n: i64) -> TypedExpr {
        TypedExpr::new(TypedExprNode::Lit(Lit::int(n)))
    }

    pub(crate) fn lit_string(s: &str) -> TypedExpr {
        TypedExpr::new(TypedExprNode::Lit(Lit::String(s.into())))
    }

    pub(crate) fn run_inference(expr: &mut Expr) -> Result<Type, Vec<InferError>> {
        let mut ctx = TypeInferenceContext::with_instances(crate::ccl::lower::std_instances());
        // These tests assert on error payloads, not blame nodes.
        infer(expr, &mut ctx).map_err(LocatedInferError::bare)
    }

    /// `{Int | __elem > rhs}` — a refinement whose bare predicate compares
    /// the implicit element binder ([`crate::ccl::REFINEMENT_BINDER`]) against `rhs`.
    /// Used by scope-validation and type-comparison tests.
    pub(crate) fn refined_int(rhs: TypedExpr) -> Type {
        use crate::ccl::{BinOpKind, CompareKind, Refinement};

        let pred = TypedExpr::binop(
            TypedExpr::var(Name::elem()),
            BinOpKind::Compare(CompareKind::Greater),
            rhs,
        );
        Type::refined_one(
            Type::Base(BaseType::Int),
            Refinement::born(crate::ccl::ty::HeldTerm::new(pred)),
        )
    }

    /// Walk `expr`, counting `Let` bindings minted by specialization (their
    /// names carry the `__mono` marker) and the distinct specialization names
    /// that `Var` nodes reference.
    pub(crate) fn specialization_stats(expr: &Expr) -> (usize, std::collections::BTreeSet<Name>) {
        use crate::ccl::names::SyntheticKind;
        fn is_mono(n: &Name) -> bool {
            matches!(
                n,
                Name::Synthetic {
                    kind: SyntheticKind::Mono(_),
                    ..
                }
            )
        }
        fn go(e: &Expr, lets: &mut usize, used: &mut std::collections::BTreeSet<Name>) {
            match &e.node {
                TypedExprNode::Let { binding, .. } if is_mono(&binding.name) => *lets += 1,
                TypedExprNode::Var(v) if is_mono(v) => {
                    used.insert(v.clone());
                }
                _ => {}
            }
            e.walk_children(|c| go(c, lets, used));
        }
        let mut lets = 0;
        let mut used = std::collections::BTreeSet::new();
        go(expr, &mut lets, &mut used);
        (lets, used)
    }

    /// Collect the lambda param types of every monomorphization specialization
    /// (used by the nested-polymorphism test). A `Synthetic` carries no source
    /// base any more, so this no longer filters to the `inner` binding — but
    /// the test's discriminator stands: only `inner` specializes at `Int`
    /// (the `outer` specialization is at `String`), so finding `Int` here
    /// proves `inner` was specialized per-type.
    pub(crate) fn collect_mono_param_types(expr: &Expr) -> Vec<Type> {
        use crate::ccl::names::SyntheticKind;
        fn go(e: &Expr, out: &mut Vec<Type>) {
            if let TypedExprNode::Let {
                binding,
                bound_expr,
                ..
            } = &e.node
                && matches!(
                    binding.name,
                    Name::Synthetic {
                        kind: SyntheticKind::Mono(_),
                        ..
                    }
                )
                && let TypedExprNode::Lambda { params, .. } = &bound_expr.node
            {
                out.extend(params.iter().map(|p| p.ty.clone()));
            }
            e.walk_children(|c| go(c, out));
        }
        let mut out = Vec::new();
        go(expr, &mut out);
        out
    }
}

#[cfg(test)]
mod tests {
    use super::test_helpers::*;
    use super::*;
    use crate::ccl::Occurrence;
    use crate::ccl::RecordEntry;
    use crate::ccl::{BindingTransparency, TypedBinding, TypedExpr, TypedExprNode};

    #[test]
    fn distinct_domain_variables_keep_the_domain_mismatch() {
        let solver = &mut Solver::new();
        let lhs = crate::ccl::InferVar::fresh(solver, 0);
        let rhs = crate::ccl::InferVar::fresh(solver, 0);
        let error = map_constrain_err(
            solver,
            ConstrainError::DataDomainMismatch {
                lhs: Box::new(Type::Infer(lhs)),
                rhs: Box::new(Type::Infer(rhs)),
                cause: Box::new(ConstrainError::Mismatch {
                    lhs: Box::new(Type::Base(BaseType::Int)),
                    rhs: Box::new(Type::Base(BaseType::String)),
                }),
            },
            "this call",
        );
        assert!(
            matches!(&error, InferError::TypeMismatch { ctx, .. } if ctx.starts_with("collection domain")),
            "{error:?}"
        );
    }

    /// A refinement edge past the solver's resource limit reaches the diagnostic as not
    /// proven, naming the limit. Nine pigeons in eight holes, as fields of one record, takes
    /// Z3 far more than the limit to refute.
    #[test]
    fn an_edge_past_the_resource_limit_is_refused_as_not_proven() {
        use crate::ccl::ty::Refinement;
        use crate::ccl::{BinOpKind, CompareKind, Lit, LogicKind, Name};
        let int = || Type::Base(BaseType::Int);
        let bool_ = || Type::Base(BaseType::Bool);
        let fields: Vec<String> = (0..9).map(|i| format!("p{i}")).collect();
        let field = |key: &str| {
            TypedExpr::apply(TypedExpr::var(Name::elem()), TypedExpr::proj_field(key))
                .with_ty(int())
        };
        let compare = |l: TypedExpr, op, r: TypedExpr| {
            TypedExpr::binop(l, BinOpKind::Compare(op), r).with_ty(bool_())
        };
        let lit = |n: i64| TypedExpr::lit(Lit::int(n)).with_ty(int());
        let mut atoms = Vec::new();
        for (i, a) in fields.iter().enumerate() {
            atoms.push(compare(lit(1), CompareKind::LessOrEq, field(a)));
            atoms.push(compare(field(a), CompareKind::LessOrEq, lit(8)));
            for b in &fields[i + 1..] {
                atoms.push(compare(field(a), CompareKind::NotEquals, field(b)));
            }
        }
        let pigeons = atoms
            .into_iter()
            .reduce(|l, r| {
                TypedExpr::binop(l, BinOpKind::BoolLogic(LogicKind::And), r).with_ty(bool_())
            })
            .expect("nine pigeons make atoms");
        let holes = Type::Record(
            fields
                .iter()
                .map(|f| (crate::ccl::Label::new(f.as_str()), int()))
                .collect(),
        );
        let refined = |predicate: TypedExpr| {
            Type::refined_one(
                holes.clone(),
                Refinement::born(crate::ccl::ty::HeldTerm::new(predicate)),
            )
        };
        let lhs = refined(pigeons);
        let rhs = refined(TypedExpr::lit(Lit::Bool(false)).with_ty(bool_()));

        let solver = &mut Solver::new();
        let error = solver::constrain::constrain_subtype_in(
            solver,
            &lhs,
            &rhs,
            &mut solver::constrain::ConstrainCache::new(),
            &solver::smt::NoScope,
        )
        .expect_err("the solver neither proves nor refutes the edge");
        let error = map_constrain_err(solver, error, "this argument");
        let InferError::NotProven { why, ctx, .. } = &error else {
            panic!("expected a not-proven refusal, got {error:?}");
        };
        assert_eq!(*why, solver::smt::Undecided::ResourceLimit);
        assert_eq!(ctx, "this argument");
        let message = format!("{error:?}");
        assert!(
            message.contains(&solver::smt::RLIMIT.to_string()),
            "the message names the resource limit: {message}"
        );
    }

    #[test]
    fn smoke_lambda_identity_inferred_int() {
        // λx. x applied to 42 → Int
        let lam = TypedExpr::new(TypedExprNode::Lambda {
            params: vec![TypedBinding {
                parameter_mode: Default::default(),
                occurrence: Occurrence::mint(),
                name: "x".into(),
                ty: Type::Hole,
                user_annotation: None,
                transparency: BindingTransparency::Transparent,
                site: None,
            }],
            body: Box::new(TypedExpr::new(TypedExprNode::Var("x".into()))),
        });
        let app = TypedExpr::new(TypedExprNode::Apply {
            function: Box::new(lam),
            argument: Box::new(lit_int(42)),
        });
        let mut e = app;
        let ty = run_inference(&mut e).expect("inference succeeds");
        assert_eq!(ty, int_lit_ty(42));
    }

    #[test]
    fn smoke_tuple_literal() {
        let mut e = TypedExpr::new(TypedExprNode::Tuple(vec![lit_int(1), lit_string("x")]));
        let ty = run_inference(&mut e).expect("inference succeeds");
        assert_eq!(ty, Type::Tuple(vec![int_lit_ty(1), str_lit_ty("x")]));
    }

    #[test]
    fn smoke_record_literal() {
        let mut e = TypedExpr::new(TypedExprNode::Record(vec![
            RecordEntry::new("a", Occurrence::mint(), lit_int(1)),
            RecordEntry::new("b", Occurrence::mint(), lit_string("x")),
        ]));
        let ty = run_inference(&mut e).expect("inference succeeds");
        assert_eq!(
            ty,
            Type::Record(vec![
                ("a".into(), int_lit_ty(1)),
                ("b".into(), str_lit_ty("x")),
            ])
        );
    }

    #[test]
    fn smoke_let_monomorphic() {
        // let x = 42 in x → Int
        let mut e = TypedExpr::new(TypedExprNode::Let {
            binding: TypedBinding {
                parameter_mode: Default::default(),
                occurrence: Occurrence::mint(),
                name: "x".into(),
                ty: Type::Hole,
                user_annotation: None,
                transparency: BindingTransparency::Transparent,
                site: None,
            },
            bound_expr: Box::new(lit_int(42)),
            body: Box::new(TypedExpr::new(TypedExprNode::Var("x".into()))),
        });
        let ty = run_inference(&mut e).expect("inference succeeds");
        assert_eq!(ty, int_lit_ty(42));
    }
}
