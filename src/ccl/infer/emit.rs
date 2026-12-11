// ---------------------------------------------------------------------------
// Constraint emitter
// ---------------------------------------------------------------------------

use crate::ccl::Label;
use crate::ccl::RecordEntry;
use crate::ccl::expr::CallObligation;
use crate::ccl::infer::solver::Solver;
use std::collections::BTreeMap;

use crate::ccl::FieldKey;
use crate::ccl::FunBinder;
use crate::ccl::capabilities::{Capability, CapabilityVar, Effect, Requirement};
use crate::ccl::ccl_utils::cast_target_refinement;
use crate::ccl::chl_print::chl_type;
use crate::ccl::infer::solver::{PolyScheme, fun, prim};
use crate::ccl::infer::{EscapeTarget, InferError, LocatedInferError};
use crate::ccl::provenance::NodeId;
use crate::ccl::symbolic::symbolic;
use crate::ccl::ty::FunKind;
use crate::ccl::{
    AggregateKind, BaseType, BinOpKind, Branch, Expr, Name, PatternHead, ProjKey, Refinement,
    TransactKey, Type, TypedBinding, TypedExprNode, UnaryOpKind, WriterSite,
};

use super::context::InferCtx;
use super::schemes::{OpSignature, OperatorResult};
use super::solver::scheme::SchemeUse;
use super::typing::{LetScheme, MethodCallsEnd, Typing};
use super::{product, variant_type};
use crate::ccl::Duplicate;
use crate::ccl::infer::solver::traits::{
    Assoc, MethodRow, MethodTarget, Signature, StdTrait, Trait, TraitObligation, function_over,
    replace_params,
};
use crate::ccl::infer_var::{Origin, TelescopeWalk};
use crate::ccl::mut_read::selections::Selecting;
use crate::ccl::nominal::Variance;
use crate::ccl::ty::{PolyType, TraitRequirement, TypeParamId};
use std::collections::HashMap;

/// Walk one expression node, emit constraints for it, write its inferred
/// `Type` onto `expr.ty`, and return that `Type`. Sub-expressions recurse;
/// their `Type`s are stored on their own nodes the same way.
///
/// Thin wrapper over [`emit_node_inner`] that marks this node as the one whose
/// rule is running, so any error raised beneath it is blamed on it
/// ([`Typing::raise`]). Set on entry, restored on exit — the error path included.
/// All recursion (including the generic `Typing::subexpr` impl) routes through
/// here, so the mark is maintained for every emitted node.
///
/// The innermost rule wins for free: a nested rule overwrites the mark for its
/// own extent, so an error is stamped with the node that raised it, not with an
/// ancestor that propagated it. Nothing is read after the walk unwinds.
///
/// An error propagates up to the nearest statement, whose rule records it and
/// types the continuation ([`Typing::recover`]), so emission reports at most one
/// error per statement. A binding whose definition failed is bound at a
/// generalized fresh variable (`poison`), and a statement that reads it reports
/// nothing ([`LetScheme::Poisoned`]).
/// The run-wide `ConstrainCache` keeps whatever pairs a failed constraint wrote:
/// a later constraint over one of them is skipped, which can hide a second error
/// in an already rejected program and cannot accept a program.
pub(super) fn emit_node(expr: &mut Expr, ctx: &mut InferCtx) -> Result<Type, LocatedInferError> {
    emit_node_reading(expr, false, ctx)
}

/// [`emit_node`] in a position that reads the node's value where `reads` holds
/// ([`Typing::subexpr_reading`]).
pub(super) fn emit_node_reading(
    expr: &mut Expr,
    reads: bool,
    ctx: &mut InferCtx,
) -> Result<Type, LocatedInferError> {
    emit_node_reading_at(expr, reads, None, None, ctx)
}

pub(super) fn emit_node_reading_at(
    expr: &mut Expr,
    reads: bool,
    argument: Option<&Expr>,
    ascribed: Option<&Type>,
    ctx: &mut InferCtx,
) -> Result<Type, LocatedInferError> {
    let prev = ctx.enter_node(expr.node_id());
    ctx.enter_node_capabilities(&expr.node);
    // A read's region is what its uses select (`super::selection`): a type naming a copy of one
    // takes it whole, and a node selecting from an operand takes the operand's selection.
    let operand = ctx.enter_selecting(expr);
    let outer = ctx.selection.take();
    // One stack frame per node over the whole tree; grow on demand, as the other
    // pass-level walks do.
    let result = crate::util::ensure_sufficient_stack(|| {
        emit_node_inner(expr, reads, argument, ascribed, ctx)
    })
    .and_then(|ty| {
        // A relation of a capability's type operands that failed while this node was emitted
        // is a type mismatch, and fails the node as a failed constraint does, so its
        // statement reports one error and what reads its bindings reports none.
        let node = ctx.current_node();
        ctx.take_relation_failures(node)
            .into_iter()
            .next()
            .map_or(Ok(ty), Err)
    });
    let taken = operand.and_then(|_| ctx.selection_taken());
    let began = std::mem::replace(&mut ctx.selection, outer);
    if result.is_ok() {
        ctx.yield_selection(expr, began, taken);
    }
    // The node's capabilities, and what it does of its own, which coalesce resolves in their slots
    // as it resolves `ty` (`src/ccl/design/type-inference.md`, "4.9 Capabilities").
    (expr.capabilities, expr.own_capabilities) = ctx.leave_node_capabilities();
    ctx.leave_node(prev);
    if result.is_err() {
        // A failed rule's selected calls report nothing, as a failed statement's waiting
        // calls do.
        ctx.selected_methods.borrow_mut().clear();
    } else if !ctx.selected_methods.borrow().is_empty() {
        instantiate_selected_methods(ctx)?;
    }
    result
}

/// The body of [`emit_node`]: the actual per-node constraint emission. See the
/// wrapper for the `current_node_id` bookkeeping.
fn emit_node_inner(
    expr: &mut Expr,
    reads: bool,
    argument: Option<&Expr>,
    ascribed: Option<&Type>,
    ctx: &mut InferCtx,
) -> Result<Type, LocatedInferError> {
    // An annotation names the value at this position unless it is itself a place type, so a
    // mutable variable mention under one reads (`src/ccl/design/mutability.md`, "A
    // mutable variable read is an explicit operation"). The condition is the
    // annotation's own shape and nothing narrower: reading the generator-source stamp
    // off the term instead would make the rule depend on which stamp lowering used.
    let reads = reads || expr.user_annotation.as_ref().is_some_and(|a| !a.is_place());
    // Compute the label before the mutable borrow so Case can pass it to emit_case. Only
    // the rule that reads it pays for it: a label spells the node's whole subtree, so one per
    // node is quadratic in the tree.
    let label = match &expr.node {
        TypedExprNode::Case { .. } => {
            crate::ccl::symbolic::symbolic_in(&crate::ccl::ty::RenderCtx::new(ctx.solver()), expr)
        }
        _ => String::new(),
    };
    // The literal's own id, taken before the walk borrows the node — the node the
    // `Lit` rule records its singleton predicate against. See there.
    let node_id = expr.node_id();
    // The `Lambda` rule reads the node's own type for its kind (see
    // `emit_lambda`), taken before the walk borrows the node.
    let recorded_ty = expr.ty.clone();
    let has_ann = expr.user_annotation.is_some();
    let mut ty = match &mut expr.node {
        TypedExprNode::Borrow(place) => emit_borrow(place, ctx)?,
        TypedExprNode::Comprehension { .. } => {
            unreachable!("a Comprehension reached inference; the comprehension phase eliminates it")
        }
        TypedExprNode::Raise { value } => emit_raise(value, node_id, &recorded_ty, ctx)?,
        TypedExprNode::Try { body, handlers } => emit_try(body, handlers, node_id, ctx)?,
        // Lowering builds a `Method` only as an application's function, which
        // `emit_apply` resolves before emitting it, or defers, typing it as the variable
        // the selected method's type flows into ([`defer_method`]).
        TypedExprNode::Method { obligation, .. } if obligation.get().is_some() => {
            recorded_ty.clone()
        }
        TypedExprNode::Method { name, .. } => {
            unreachable!("method `{name}` reached emission outside the application it resolves in")
        }
        TypedExprNode::TraitFn {
            trait_,
            function,
            operands,
            assoc,
            obligation,
        } => emit_trait_fn(
            trait_.clone(),
            function,
            operands,
            assoc,
            obligation,
            node_id,
            ctx,
        )?,
        TypedExprNode::Lit(lit) => {
            // A literal's type is its singleton, `{Int | __elem == n}`, and the
            // three nodes of that `__elem == n` term are minted *here* — the
            // predicate is a pure function of the literal value, memoized per
            // pass, so it is born the first time each distinct value is seen.
            // The recording names the literal's own node.
            let _g = crate::ccl::provenance::enter(
                node_id,
                "infer.lit_singleton",
                crate::ccl::provenance::Nature::Machinery,
            );
            ctx.lit_singleton(lit)
        }

        // Resolve a variable through its bound scheme. A monomorphic binder
        // freshens nothing and returns its type verbatim. A *polymorphic* `let`
        // instantiates fresh quantified variables, so this use accumulates its
        // own constraints and coalesces to this call site's concrete type
        // independently of every other use. The `Var` node stays in place; the
        // coalesce walk reads the resolved use type back off the live graph
        // and rewrites the use to a per-type specialization
        // (`specialize_use`).
        //
        // A scheme quantifying type parameters also states their bounds, which each
        // use checks at its own types (`src/ccl/design/type-parameters.md`,
        // "Instantiation").
        TypedExprNode::Var(name) => {
            emit_group_member_for(name, ctx)?;
            ctx.note_use(name);
            ctx.remember_specialization_scope(name);
            let channel_names = ctx.take_channel_names(node_id);
            let site = ctx.instantiation_site(node_id);
            match ctx.scopes.lookup(name) {
                None => return Err(ctx.raise(InferError::UnboundVariable(name.to_string()))),
                Some(binding) if binding.poisoned => ctx.fresh(),
                Some(binding) => {
                    let ty = if binding.generalized {
                        let scheme = binding.scheme.clone();
                        let scheme_use = scheme.at_use(
                            &mut ctx.solver,
                            ctx.level,
                            &ctx.telescope,
                            site,
                            &ctx.assumptions,
                            channel_names,
                        );
                        check_instance(scheme_use, name, node_id, argument, ascribed, ctx)?
                    } else {
                        debug_assert!(
                            channel_names.is_empty(),
                            "a monomorphic binding quantifies no channel domains"
                        );
                        binding.scheme.monomorphic_type()
                    };
                    // A read inside a `match` arm over this name knows what the arm matched
                    // (`src/ccl/design/type-inference.md`, "Arm facts").
                    let narrowing: Vec<Refinement> = ctx
                        .narrowed
                        .iter()
                        .filter(|(narrowed, _)| narrowed == name)
                        .flat_map(|(_, refinements)| refinements.iter().cloned())
                        .collect();
                    if narrowing.is_empty() {
                        ty
                    } else {
                        Type::refined(ty, narrowing.into_iter().collect())
                    }
                }
            }
        }

        // `unbox` reads its argument's witnesses out of the value: `(c : 𝐴) ⇒ 𝐴‹elim(c)›`, the
        // argument's collection type with each binder of its sum read as `σᵢ(c)`
        // (`crate::ccl::subst::Elim`). Which binders those are is the argument's funkind's to
        // say, so the type names none of them; a plain collection is the sum over none.
        TypedExprNode::Builtin(crate::ccl::Builtin::Unbox) => {
            let _g = crate::ccl::provenance::enter(
                node_id,
                "infer.unbox",
                crate::ccl::provenance::Nature::Machinery,
            );
            let arg = ctx.fresh();
            if let Type::Infer(v) = &arg {
                v.fun_kind().stamp_data(ctx.solver());
            }
            unbox_signature(arg, ctx)
        }

        // Builtins with a polymorphic signature (shared type variables across positions) live
        // in the `OperatorSchemes` registry, and each use site instantiates a fresh copy:
        // `Box`, `CollectionContains`, `Uncurry`, `FinalOrDefault`, `CtorIs`, `CtorPayload`, the
        // two `get_prev_*` causal accessors, and `AwaitFinal`. All other builtins arrive
        // pre-stamped from lowering and are converted in place.
        TypedExprNode::Builtin(b) => {
            if let Some(scheme) = ctx.schemes.builtin(&mut ctx.solver, b.clone()) {
                // Through [`Typing::instantiate`], which stamps the *use site's*
                // telescope: an operator template's variables stand nowhere, and a
                // refinement flowing into an operand variable (a filtered
                // collection meeting `box`'s parameter) must find the names it
                // references in that variable's scope.
                let scheme = scheme.into_owned();
                let instantiated = ctx.instantiate(&scheme);
                match b {
                    crate::ccl::Builtin::Uncurry(_) => {
                        crate::ccl::infer::schemes::uncurried_value_at_its_tuple(
                            ctx.solver(),
                            instantiated,
                            expr.node_id(),
                        )
                    }
                    _ => instantiated,
                }
            } else if let crate::ccl::Builtin::Primitive(_) = b {
                // A primitive's stamped type is the one its `@Builtin def` writes, so its
                // predicates are typed as a written annotation's. The compiler builds every other
                // stamped type with its predicates already typed, as `int_to_uint_type` does.
                let mut ty = expr.ty.clone();
                ctx.type_annotation_predicates(&mut ty)?;
                ctx.normalize_annotation(&ty)
            } else {
                ctx.normalize_annotation(&expr.ty)
            }
        }

        TypedExprNode::Lambda { params, body } => {
            let stamped = expr.user_annotation.clone();
            emit_lambda(params, body, &recorded_ty, stamped.as_ref(), ctx)?
        }

        // Cast: rebuild `value`'s function type with `target`'s domain refinements.
        // See [`emit_cast`] (shared with `check_node`).
        TypedExprNode::Cast { value, target } => emit_cast(value, target, ctx)?,
        TypedExprNode::Apply { .. } => {
            let input_mark = expr.input_mark.take();
            emit_apply(expr, input_mark, ctx)?
        }

        // Scheme-based rules: the dispatcher looks up the op's scheme and hands it to the
        // shared rule. Cloning releases the `ctx` borrow on the registry so the rule can take
        // `ctx` mutably; schemes are `Rc`-shaped, so the clone is cheap.
        TypedExprNode::BinOp {
            left,
            op,
            right,
            obligation,
        } => {
            let sig = ctx.schemes.binop(*op);
            let (ty, placed) = emit_binop(node_id, *op, left, right, &sig, ctx)?;
            *obligation = placed;
            ty
        }

        TypedExprNode::UnaryOp(op, inner, obligation) => {
            let sig = ctx.schemes.unary(*op);
            let (ty, placed) = emit_unary(*op, inner, node_id, &sig, ctx)?;
            *obligation = placed;
            ty
        }

        TypedExprNode::Aggregate { input, kind } => {
            let scheme = ctx.schemes.aggregate(*kind).clone();
            emit_aggregate(input, node_id, &scheme, *kind, ctx)?
        }

        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } => {
            presence_of_compound_target(body, ctx)?;
            emit_let(binding, bound_expr, body, reads, ctx)?
        }

        TypedExprNode::LetType { .. } => {
            unreachable!("uniquify removes every `LetType`")
        }
        TypedExprNode::Run { .. } => unreachable!("linking expands every `Run`"),
        TypedExprNode::MutDecl {
            storage,
            binding,
            init,
            body,
        } => emit_mut_decl(*storage, binding, init, body, ctx)?,

        TypedExprNode::Tuple(elts) => emit_tuple(elts, ctx)?,

        // A call's argument list passes the tuple of its arguments, and the empty one unit;
        // the call checks it against the callee's parameter list (`emit_apply`).
        TypedExprNode::Arguments(elts) if elts.is_empty() => Type::Base(BaseType::Unit),
        TypedExprNode::Arguments(elts) => emit_tuple(elts, ctx)?,

        TypedExprNode::Record(fs) => emit_record(fs, ctx)?,

        TypedExprNode::Proj(key) => match recorded_ty.lets_distributed().peel_refinements() {
            Type::Fun {
                binder: FunBinder::Whole(_),
                domain,
                ..
            } if matches!(domain.former(), Type::DepTuple(_)) => {
                emit_proj(key, &recorded_ty, expr.node_id, ctx)?
            }
            _ => {
                let field = ctx.fresh();
                let requirement = proj_requirement(key, field.clone(), ctx);
                let domain = match key {
                    ProjKey::Field(_) => requirement,
                    ProjKey::Index(_) => {
                        // The argument supplies the tuple's width. Its open
                        // requirement is only an upper bound on the domain.
                        let domain = ctx.fresh();
                        ctx.require_sub(&domain, &requirement, &|| projection(key))?;
                        domain
                    }
                };
                Type::fun(domain, field)
            }
        },

        TypedExprNode::List(elts) => emit_list(elts, &recorded_ty, ctx)?,

        TypedExprNode::Case {
            scrutinee,
            branches,
            refuted,
        } => emit_case(scrutinee.as_deref_mut(), branches, refuted, &label, ctx)?,

        TypedExprNode::VariantCtor {
            tag_occurrence: _,
            tag,
            payload,
        } => emit_variant_ctor(tag, payload, ctx)?,

        TypedExprNode::NominalCtor {
            decl,
            ctor,
            payload,
        } => {
            // `emit_nominal_ctor` checks the payload against the parameter type with its
            // refinements stripped, because the function's parameter annotation discharged
            // them; a node built anywhere else would have its refinements never discharged.
            // Inference meets the node as lowering built it; the post-inference check meets
            // it after inlining has substituted the argument, which is already checked.
            let parameter = |e: &Expr| matches!(&e.node, TypedExprNode::Var(n) if n.base().starts_with("__ctor_arg"));
            debug_assert!(
                parameter(payload)
                    || matches!(&payload.node, TypedExprNode::Tuple(parts) if parts.iter().all(parameter))
                    || matches!(&payload.node, TypedExprNode::Lit(crate::ccl::Lit::Unit)),
                "a NominalCtor is built only as its constructor function's body or as a \
                 nullary constructor's value; anywhere else its refinements are never \
                 discharged, got payload {}",
                symbolic(payload)
            );
            emit_nominal_ctor(decl, ctor, payload, ctx)?
        }

        // Inference sees whole reads: projection pruning mints the projected ones after planning,
        // and the post-planning check derives their type ([`projected_source_type`]).
        TypedExprNode::Source(name, paths) => {
            debug_assert!(
                paths.is_empty(),
                "a projected source reached inference; projection pruning runs after planning"
            );
            let Some(registered) = ctx.sources.get(name).cloned() else {
                return Err(ctx.raise(InferError::UnboundVariable(name.to_string())));
            };
            ctx.record_capability(Capability::Requires(Requirement::observe_world()));
            registered
        }

        // A reading is an input from outside the program, so it requires `ObserveWorld`
        // (`docs/chl-spec.md`, "Inputs from outside the program").
        TypedExprNode::Reading(_) => {
            ctx.record_capability(Capability::Requires(Requirement::observe_world()));
            Type::Base(BaseType::Int)
        }

        // `@LoadFrom(x)` is typed by its declaration. The value it denotes belongs to
        // the retired version of the program, which this compilation cannot see:
        // it is handed a `HashMap<VarPath, Value>` at operator conversion, long
        // after inference, and a runtime `Value` carries no CCL type to read a
        // shape off. So the node produces a value of the declared type, which lowering
        // stamps on it; a hole in that type is pinned by the expression around it, as
        // the arithmetic reading it. An unpinned variable is the ordinary "cannot
        // infer" error, raised against the source span the node carries.
        //
        // What the predecessor holds is checked against the type this concludes,
        // and a reload whose value does not fit it is refused
        // (`src/interpreter/operator_conversion.rs`, `state_conflicts`).
        TypedExprNode::LoadFrom(_) => ctx.normalize_annotation(&expr.ty),

        TypedExprNode::Compose(elts) => {
            // A chain's kind is *decided where it is built*, never by what
            // consumes it: lowering stamps the one shape it mints (a loop / a
            // floated comprehension arm — both `Data`) with a `data_fun`
            // annotation, and a later pass rebuilding a chain carries the
            // original node's function type across. A chain with neither would fall to
            // the `Compute` default silently, which is how a collection ends up
            // reading as a compute function.
            debug_assert!(
                has_ann || matches!(recorded_ty, Type::Fun { .. }),
                "a Compose reached inference with no kind stamp (node {node_id:?})"
            );
            let stamped = expr.user_annotation.clone();
            emit_compose(elts, &recorded_ty, node_id, stamped.as_ref(), ctx)?
        }

        TypedExprNode::ExprStmt { expr: e, body } => emit_expr_stmt(e, body, node_id, ctx)?,

        TypedExprNode::Defer => emit_defer(ctx),
        // A value known only by its type, which the `let` binding it states.
        TypedExprNode::Abstract => ctx.fresh(),

        TypedExprNode::Begin { domain, body, .. } => emit_begin(domain, body, ctx)?,

        // The feed/define target names the place at its binding.
        TypedExprNode::Feed {
            name_occurrence: _,
            name,
            value,
            row,
            site: _,
        } => {
            let target_ty = ctx.place_binding_type(name)?;
            ctx.record_append(name);
            let ty =
                emit_feed(name, &target_ty, value, row, &feed_role(name), ctx).map_err(|e| {
                    e.with_escape_target(EscapeTarget::Feed {
                        channel: name.to_string(),
                    })
                })?;
            ctx.note_handed_out(name, &value.ty, true);
            ty
        }

        TypedExprNode::Define {
            name_occurrence: _,
            name,
            value,
        } => {
            let target_ty = ctx.place_binding_type(name)?;
            let label = match name.source_spelling() {
                Some(name) => format!("a definition of `{name}`"),
                None => "this definition".to_string(),
            };
            ctx.record_append(name);
            let ty = emit_define(name, &target_ty, value, &label, ctx)?;
            ctx.note_handed_out(name, &value.ty, true);
            ty
        }

        TypedExprNode::Copair(exprs) => emit_copair(exprs, &recorded_ty, ctx)?,
        TypedExprNode::DisjointJoin(exprs) => emit_disjoint_join(exprs, &recorded_ty, ctx)?,
        TypedExprNode::Realized { .. } => {
            unreachable!("Realized is born in planning, after inference")
        }

        // `Transact` is born by `planning::plan_loops`, which runs *after*
        // inference, so constraint emission never sees one. Gathered
        // `Transact` nodes are typed in the Check pass (`emit_transact`).
        TypedExprNode::Transact { .. } => {
            unreachable!(
                "Transact is born post-inference by letrec recognition; Emit never sees it"
            )
        }

        TypedExprNode::LetRec { bindings, body } => emit_letrec(bindings, body, ctx)?,

        TypedExprNode::DefGroup { bindings, body } => {
            let (node, ty) = emit_def_group(
                node_id,
                std::mem::take(bindings),
                std::mem::take(body.as_mut()),
                ctx,
            );
            expr.node = node;
            ty?
        }

        TypedExprNode::For {
            position,
            target,
            iter,
            body,
        } => emit_for(node_id, position, target, iter, body, ctx)?,

        // Look up the write target: the written value must flow into the
        // mutable variable's binding type.
        // Instantiation is a no-op for the monomorphic accumulator bindings
        // lowering produces (a polymorphic init would under-constrain the
        // write and surface as `UnresolvedInfer`).
        TypedExprNode::MutWrite { place, value } => {
            let name = &place.root;
            let var_ty = ctx.place_binding_type(name)?;
            ctx.record_capability(Capability::Causes(Effect::Write(place.footprint())));
            ctx.record_cell_access(name);
            // The written value flows into the mutable variable's *value* type, not
            // the `Mut` place itself — which is what a write means: it updates `V`.
            // Nothing would deref it on the way in, since the relation holds no
            // mutable variable rule; naming `V` here is the whole of it.
            let mut_value = var_ty.mut_value_type();
            // A write's target is a mutable variable: a binder bound at its history, which a
            // `:=` introduction and a borrowed parameter are and nothing else is
            // (`src/ccl/design/mutability.md`, "Mutable declarations and writes").
            // `x = 0; x += 1` writes a value.
            let Some(mut_val) = mut_value else {
                return Err(ctx.raise(InferError::MutWriteToNonMutable {
                    name: name.base().to_string(),
                }));
            };
            // The *target* is a place, resolved by name above. The written **value** is
            // an ordinary value position, so a mutable variable mention there reads: `b := a`
            // between two mutable variables writes `a`'s current value into `b`.
            // The key is an ordinary value position, like the written value: a mutable
            // variable mentioned there reads rather than lending its place along.
            let access = if place.reads_entry {
                PathAccess::Compound
            } else {
                PathAccess::Write
            };
            let target = emit_place_path(&mut place.path, mut_val, &place.root, access, ctx)?;
            let value_ty = emit_value_read(value, ctx)?;
            ctx.note_handed_out(name, &value_ty, false);
            ctx.require_contribution(name, &value_ty, &target, &|| {
                if matches!(
                    place.path.last(),
                    Some(crate::ccl::place::Projection::Index(_))
                ) {
                    format!("keyed write to mutable variable `{name}`")
                } else {
                    format!("write to mutable variable `{name}`")
                }
            })?;
            Type::Base(BaseType::Unit)
        }

        // A statement lowering failed in, or a reference into a module that failed
        // lowering: a value nothing states. A statement rule keeps declared constraints
        // over the placeholder (`Typing::stand_in`).
        TypedExprNode::Error => ctx.fresh(),
    };
    // A mention of a mutable variable in a position that reads it records the read while it is
    // under emission, on its own variable.
    if let TypedExprNode::Var(name) = &expr.node {
        if reads && ty.mut_value_type().is_some() {
            ctx.record_read(name);
        } else if let Some(copy) = ctx.use_copy(name) {
            ctx.selection = Some(copy);
        }
    }

    // User-annotation check: constrain_subtype the inferred type to the user's
    // annotation. Annotation wins on success; on conflict we surface
    // AnnotationMismatch.
    if expr.user_annotation.is_some() {
        // The annotation may carry refinement predicates (e.g. a
        // filter-feed source annotation `Fun(Refinement(Hole, r), Hole)`
        // from `channelize`). Now that refinements ride the lattice,
        // those predicates surface on the node's coalesced type and reach
        // the post-inference checks, so their expression trees must be
        // inferred in the current scope and rebuilt on the annotation itself.
        // (Lambda-node refinements are handled in `emit_lambda`; this covers
        // annotation-only ones.)
        if let Some(annotation) = &mut expr.user_annotation {
            ctx.freshen_written_binders(annotation);
            emit_type_predicates(annotation, ctx)?;
        }
        let annotation = expr
            .user_annotation
            .clone()
            .expect("user_annotation is present");
        // A non-place annotation reads the value, which the mention it names recorded through
        // `reads` above.
        if !annotation.is_place() {
            ty = ctx.read_value_type(&ty);
        }
        // A **concrete** function kind on the annotation is a *provenance stamp*:
        // lowering marks a data collection (a comprehension / `groupby`) with a
        // `data_fun(_, _)` annotation, and here we set that kind concretely on the
        // node's own type (see `stamp_fun_kind_from`). `bind_annotation` below still
        // reconciles the domain/codomain.
        stamp_fun_kind_from(ctx.solver(), &mut ty, &annotation);
        ctx.bind_annotation(&ty, &annotation)?;
    }

    // Write the emitted type straight into the node. It carries shared
    // `Infer` vars (via `Rc`), so constraints emitted by *later* nodes
    // accumulate into the same variables and are visible here at coalesce
    // time — no side table needed.
    expr.ty = ty.clone();

    Ok(ty)
}

/// Stamp a concrete function **kind** from a *provenance-declaring* reference
/// type onto a `target` function type. FunKind is a provenance property decided
/// at lowering, not a function of the domain (see `FunKind::resolved`,
/// `src/ccl/infer/solver/compact.rs`), and a bare lambda is built `Compute` by
/// construction (`emit_lambda`). The two sites that *declare* a lambda to be a
/// data collection instead — a `data_fun` annotation on a comprehension /
/// `groupby`, and a declared `Data` recurrence carrier on a `letrec` binder —
/// carry a concrete (non-`Var`) function kind; this copies that kind onto the
/// target so it is data by construction over *any* domain, rather than routed
/// through `bind_annotation`/`require_sub` (which only draws a kind *edge* — and
/// the two kinds are incomparable, so an edge between them is a hard reject, not
/// a coercion). A concrete `Data` kind here is always lowering-internal or a
/// declared carrier type — user function annotations are `Compute`/unkinded — so
/// this never silently relabels a user's kind.
fn stamp_fun_kind_from(solver: &mut Solver, target: &mut Type, reference: &Type) {
    use crate::ccl::ty::FunKind;
    if let Some(ref_kind) = reference.fun_kind()
        && let Type::Fun { fun_kind, .. } = target
    {
        // The **flag**, never the binders. A sum's witnesses ride its kind, and they are
        // the reference's own — transplanting them would wrap the target in a sum it
        // never entered, which is the introduction edge spelled as a stamp.
        //
        // A kind **variable** stamps only when lowering pinned it `Data` at construction
        // ([`FunKind::fresh_data`]) — that is the consumer stamp, and the variable itself
        // is shared so the collection pinning the annotation pins the node's own function.
        // An unpinned variable (an elimination's demand) declares nothing and is skipped.
        // A target already carrying a **concrete data kind** is already what the stamp
        // would say, and overwriting it loses what it says: a sum loses its binders, and a
        // plain collection loses the one fact that would have reached the annotation's kind
        // variable as an edge — leaving that variable's width unknown.
        if matches!(fun_kind, FunKind::Data(_)) {
            return;
        }
        *fun_kind = match ref_kind {
            FunKind::Data(_) => FunKind::Data(None),
            FunKind::Var(v) if v.resolved_in(solver).is_data() => ref_kind.clone(),
            FunKind::Var(_) => return,
            other => other.clone(),
        };
    }
}

/// Emit constraints for every refinement predicate embedded in an
/// annotation `Type`, so their expression sub-trees get inferred types.
/// Refinement predicates are `Expr`s that mention free variables of the
/// enclosing scope; this must run while those bindings are live (i.e.
/// during `emit_node` of the annotated node, or of the `let` whose binder the
/// annotation types). Each predicate is rebuilt in place
/// ([`emit_bare_predicate`]) so the typed term lands on the annotation.
///
/// Every annotation that becomes a *type* owes this: an annotation reaching a
/// node's `ty` or a binder's `ty` carries its predicate terms to the
/// post-inference wall, where an untyped one surfaces as `UnresolvedInfer` on
/// the predicate's own nodes.
pub(super) fn emit_type_predicates<C: Typing>(
    ty: &mut Type,
    ctx: &mut C,
) -> Result<(), LocatedInferError> {
    match ty {
        // Runs *before* `normalize_annotation`, so a bounded annotation is still a
        // `BoundedHole` here: recurse into the bound, or a predicate written inside one
        // (`x <: {Int | p}`) never gets typed.
        Type::BoundedHole(bound) => emit_type_predicates(bound, ctx),
        // A compact contract can retain a local definition read by its predicate.
        Type::Let(l) => {
            let mut body = l.body.clone();
            ctx.scoped_type_let(l, |ctx| emit_type_predicates(&mut body, ctx))?;
            std::rc::Rc::make_mut(l).body = body;
            Ok(())
        }
        Type::Refinement(inner, refinements) => {
            emit_type_predicates(inner, ctx)?;
            // The annotation's refinements are bare over REFINEMENT_BINDER, just
            // like a cast target's — bind the element over the refined base and
            // check `Bool`. The base can name a declared type parameter, which the
            // element sees as the opened one.
            let domain = ctx.refinement_domain(inner);
            refinements.try_rewrite_each(|_, r| {
                ctx.in_type_predicate(|ctx| emit_bare_predicate(r, &domain, ctx))
            })?;
            Ok(())
        }
        // A codomain reading the binder is typed opened, with the binder in scope at the
        // domain, and closed again.
        Type::Fun {
            binder,
            fun_kind,
            domain: d,
            codomain: c,
            capabilities,
            ..
        } => {
            for w in fun_kind.witnesses_mut() {
                for t in w.types_mut() {
                    emit_type_predicates(t, ctx)?;
                }
            }
            emit_type_predicates(d, ctx)?;
            let of_def = capabilities.clause().is_some_and(|w| w.of_def);
            // A definition's stamp has holes for its domain. Its actual parameters are
            // checked while emitting the body.
            if of_def {
                return emit_type_predicates(c, ctx);
            }
            let own_keys = capabilities.has_argument_key();
            let reads_binder =
                !binder.is_none() && crate::ccl::subst::references_enclosing_function(c);
            if !own_keys && !reads_binder {
                ctx.check_written(capabilities, binder)?;
                return emit_type_predicates(c, ctx);
            }
            let b = crate::ccl::subst::named_binder(binder);
            let key_type = annotation_binder_domain(d, fun_kind, ctx)?;
            let scope: Vec<(Name, Type)> = crate::ccl::subst::binder_scope(
                ctx.solver(),
                &b,
                &key_type,
                crate::ccl::Ids::Fresh,
            )
            .into_iter()
            .map(|(n, t)| (n, ctx.normalize(&ctx.refinement_domain(&t))))
            .collect();
            with_scope(&scope, ctx, |ctx| {
                ctx.check_written(capabilities, &b)?;
                if reads_binder {
                    let mut opened = crate::ccl::subst::open_at_binder_in(
                        ctx.solver(),
                        &b,
                        &key_type,
                        c,
                        crate::ccl::Ids::Fresh,
                    );
                    emit_type_predicates(&mut opened, ctx)?;
                    **c = crate::ccl::subst::close_at_binder(
                        ctx.solver(),
                        &b,
                        &opened,
                        crate::ccl::Ids::Fresh,
                    );
                    Ok(())
                } else {
                    emit_type_predicates(c, ctx)
                }
            })?;
            Ok(())
        }
        // The body is typed opened, with each binder in scope at its domain, and closed again.
        Type::Family { binders, body } => {
            let mut scope = Vec::with_capacity(binders.len());
            for (name, domain) in binders.iter_mut() {
                if let Some(name) = name {
                    let bound = with_scope(&scope, ctx, |ctx| {
                        emit_type_predicates(domain, ctx)?;
                        Ok(ctx.normalize(&ctx.refinement_domain(domain)))
                    })?;
                    scope.push((name.clone(), bound));
                } else {
                    under_scope(&scope, domain, ctx)?;
                }
            }
            // A constant family's body reads no binder, so it is typed where the family stands.
            if scope.is_empty() {
                return emit_type_predicates(body, ctx);
            }
            let names: Vec<Name> = scope.iter().map(|(n, _)| n.clone()).collect();
            assert_eq!(
                names.len(),
                binders.len(),
                "a dependent family names every index"
            );
            let mut opened = crate::ccl::subst::opened_family_body(
                ctx.solver(),
                binders,
                body,
                crate::ccl::Ids::Fresh,
            )
            .unwrap_or_else(|| (**body).clone());
            under_scope(&scope, &mut opened, ctx)?;
            let enclosing: Vec<Option<Name>> = names.into_iter().map(Some).collect();
            **body = crate::ccl::subst::close_pi_binders(
                ctx.solver(),
                &enclosing,
                &opened,
                crate::ccl::Ids::Fresh,
            );
            Ok(())
        }
        // A family's arguments are terms the declaration writes, typed where they stand.
        Type::FamilyApp(app) => {
            for arg in &mut app.args {
                emit_index_term(arg, ctx)?;
            }
            if let Some(applied) = ctx.apply_written_family(app)? {
                *ty = applied;
            }
            Ok(())
        }
        Type::Tuple(ts) | Type::OpenTuple(ts) | Type::Nominal(_, ts) => {
            for t in ts.iter_mut() {
                emit_type_predicates(t, ctx)?;
            }
            Ok(())
        }
        Type::Split { input, output } => {
            emit_type_predicates(input, ctx)?;
            emit_type_predicates(output, ctx)
        }
        // Each component is typed opened, with the components before it in scope at their
        // types, and closed again, as a family's body is.
        Type::DepTuple(cs) => {
            let names = crate::ccl::subst::tuple_component_names(cs);
            let mut opened = crate::ccl::subst::open_tuple_components(
                ctx.solver(),
                cs,
                |j, _| crate::ccl::subst::Mapping::Rename(names[j].clone()),
                crate::ccl::Ids::Fresh,
            );
            let mut scope: Vec<(Name, Type)> = Vec::with_capacity(cs.len());
            for (name, component) in names.iter().zip(opened.iter_mut()) {
                under_scope(&scope, component, ctx)?;
                scope.push((
                    name.clone(),
                    ctx.normalize(&ctx.refinement_domain(component)),
                ));
            }
            let mut closed: Vec<(Option<Name>, Type)> =
                names.into_iter().map(Some).zip(opened).collect();
            crate::ccl::subst::close_tuple_components(
                ctx.solver(),
                &mut closed,
                crate::ccl::Ids::Fresh,
            );
            *cs = closed;
            Ok(())
        }
        Type::Record(fs) => {
            for (_, t) in fs.iter_mut() {
                emit_type_predicates(t, ctx)?;
            }
            Ok(())
        }
        Type::Variant(tags, _) => {
            for (_, t) in tags.iter_mut() {
                emit_type_predicates(t, ctx)?;
            }
            Ok(())
        }
        Type::History { function, .. } => emit_type_predicates(function, ctx),
        Type::CollectionProjection(p) if p.part == crate::ccl::ty::CollectionPart::Keys => {
            ctx.in_type_predicate(|ctx| emit_index_term(p, ctx))
        }
        Type::Base(_)
        | Type::UIntRange(_)
        | Type::DataSource(_)
        | Type::ChanDom(..)
        | Type::WitnessRef(_)
        | Type::CollectionProjection(_)
        | Type::Txn(_)
        | Type::Hole
        | Type::BarrierHole(_)
        | Type::SharedHole(_)
        | Type::Param(_)
        | Type::Infer(_)
        | Type::Undetermined(_) => Ok(()),
        // Reached only after `emit_let` has opened the `Poly`, so its parameters
        // are registered when a predicate in the body mentions one. The bounds were
        // typed as they were opened (`Typing::open_poly`).
        Type::Poly(poly) => emit_type_predicates(&mut std::rc::Rc::make_mut(poly).body, ctx),
    }
}

/// Check a term in a written type while its enclosing binders are in scope.
fn emit_index_term<C: Typing>(
    arg: &mut impl crate::ccl::ty::TermHolder,
    ctx: &mut C,
) -> Result<(), LocatedInferError> {
    let mut typed = Ok(());
    ctx.pred_memo().rebuild_always(arg, |term| {
        super::solver::scheme::freshen_type_term(ctx.solver(), term);
        typed = ctx.type_term(term).map(|_| ());
    });
    typed
}

/// The value type at which to check a predicate reading the key of a written collection.
/// A sum's structural domain is its witness. A key in its predicate can come from any
/// candidate domain, so its value type receives all candidates through ordinary lower bounds.
fn annotation_binder_domain<'a, C: Typing>(
    domain: &'a Type,
    kind: &FunKind,
    ctx: &mut C,
) -> Result<std::borrow::Cow<'a, Type>, LocatedInferError> {
    use crate::ccl::ty::TypeKind;
    use std::borrow::Cow;

    if let Type::WitnessRef(id) = domain
        && let Some(witness) = kind.witnesses().iter().find(|w| w.id() == id)
    {
        let key_type = match witness.type_kind() {
            TypeKind::Enumerated(mut candidates) if candidates.len() == 1 => candidates.remove(0),
            TypeKind::Enumerated(candidates) => {
                let keys = ctx.fresh();
                let at = || "the key of the boxed collection annotation".to_owned();
                let mut fixed = true;
                for candidate in candidates {
                    let candidate = ctx.normalize(&ctx.refinement_domain(&candidate));
                    fixed &= candidate.names_no_variable();
                    ctx.require_sub(&candidate, &keys, &at)?;
                }
                // A join of already written types supplies a known value type. The
                // temporary variable collecting those types is private to this check.
                if fixed {
                    ctx.solver()
                        .read(|solver| super::solve::resolve_join(solver, &keys))
                        .map_err(|err| ctx.raise(super::map_coalesce_err(err, &at())))?
                } else {
                    keys
                }
            }
            TypeKind::SubtypesOf(bound) => *bound,
            TypeKind::UIntRanges => prim(BaseType::UInt),
            TypeKind::Type | TypeKind::Family { .. } => return Ok(Cow::Borrowed(domain)),
        };
        return Ok(Cow::Owned(key_type));
    }
    Ok(Cow::Borrowed(domain))
}

/// [`emit_type_predicates`] on `body`, with each binder of `scope`, outermost first, in
/// scope at its type.
fn under_scope<C: Typing>(
    scope: &[(Name, Type)],
    body: &mut Type,
    ctx: &mut C,
) -> Result<(), LocatedInferError> {
    with_scope(scope, ctx, |ctx| emit_type_predicates(body, ctx))
}

fn with_scope<C: Typing, R>(scope: &[(Name, Type)], ctx: &mut C, f: impl FnOnce(&mut C) -> R) -> R {
    match scope.split_first() {
        None => f(ctx),
        Some(((name, bound), rest)) => ctx.scoped(name, bound, |ctx| with_scope(rest, ctx, f)),
    }
}

/// Type a refinement's **bare** predicate (design §6.2). The refinement is a
/// binding form: its element is the implicit [`crate::ccl::REFINEMENT_BINDER`], bound to
/// the refined base type `domain` while the predicate is inferred, and the
/// predicate itself must be `Bool` — exactly as `emit_lambda` binds a
/// parameter for its body, but with the refinement doing the binding.
///
/// The predicate is immutable, so emission types a *copy* (which seeds the
/// constraint graph and acquires inference-variable type slots) and reinstalls
/// it as a fresh `Rc` on `r`. The caller holds `&mut Refinement` so the typed
/// predicate lands on the syntactic node; the cast/annotation result type then
/// clones the typed refinement, carrying the same slots.
///
/// **Emission is therefore a predicate-rebuilding pass**, and it preserves
/// predicate `Rc` sharing — but it shares *terms* rather than *results*, so it
/// uses [`TermMemo::rebuild_always`](crate::ccl::ccl_utils::TermMemo) rather than
/// [`PredMemo::rebuild`](crate::ccl::ccl_utils::PredMemo), which would reuse an
/// earlier occurrence's answer.
///
/// The distinction is load-bearing here. This function's result depends on
/// `domain`, which is **not** part of the memo key: the element binder is bound to
/// it, so the predicate's constraints land on *that* domain. `emit_cast` mints a
/// fresh domain variable per cast node, so two occurrences of one shared
/// predicate `Rc` are two genuinely different typing problems. Skipping emission
/// on a memo hit would leave the second occurrence's domain carrying none of the
/// constraints the predicate imposes on `REFINEMENT_BINDER` — silently
/// under-determined rather than wrong-looking.
///
/// So emission runs at **every** occurrence, and only the resulting *term* is
/// unified. That keeps sharing without borrowing an answer: without it the first
/// pass over the tree splits sharing before any later pass can preserve it — a
/// nested comprehension's inner filter is reached twice (once on the term-level
/// `Cast`'s `target`, once on the copy of that `Cast` inside the enclosing
/// comprehension's own filter predicate), so it would emerge from emit as two
/// `Rc`s. Discarding this occurrence's copy in favour of the first's is sound
/// because refinement identity is type-blind: the occurrences denote one
/// refinement, and each has already discharged its own typing obligation.
fn emit_bare_predicate<C: Typing>(
    r: &mut Refinement,
    domain: &Type,
    ctx: &mut C,
) -> Result<(), LocatedInferError> {
    let memo = ctx.pred_memo();
    // The closure cannot leave the rebuild half-done: there is no token to drop on
    // an early return, so the error is captured and propagated after the term is
    // installed rather than skipping the install.
    let mut typed = Ok(());
    memo.rebuild_always(r, |pred| {
        // Each occurrence is its own typing problem, so it binds names of its own: every
        // binder is bound in one place
        // (`src/ccl/design/type-inference.md`, "Every binder is bound in one place").
        super::solver::scheme::freshen_type_term(ctx.solver(), pred);
        let element = Name::fresh("elem");
        crate::ccl::subst::Subst::rename(Name::elem(), element.clone())
            .rewrite_expr_in(ctx.solver(), pred);
        typed = ctx
            .scoped(&element, domain, |ctx| ctx.type_term(pred))
            .and_then(|pred_ty| {
                ctx.require_sub(&pred_ty, &prim(BaseType::Bool), &|| {
                    "refinement predicate".to_string()
                })
            });
        crate::ccl::subst::Subst::rename(element, Name::elem()).rewrite_expr_in(ctx.solver(), pred);
    });
    typed
}

/// Check an operator's curried signature against its operands. A closed atomic result is
/// already the type of the application. A result that depends on an operand, such as
/// the element returned by an aggregate, is inferred from the same constraint.
fn apply_operator_scheme<C: Typing>(
    ctx: &mut C,
    scheme: &PolyScheme,
    operands: &[&Type],
    at: &dyn Fn() -> String,
) -> Result<Type, LocatedInferError> {
    let body = ctx.instantiate(scheme);
    let result = body
        .closed_call_result(operands.len())
        .cloned()
        .unwrap_or_else(|| ctx.fresh());
    let expected = operands
        .iter()
        .rev()
        .fold(result.clone(), |ty, operand| fun((*operand).clone(), ty));
    ctx.require_sub(&body, &expected, at)?;
    Ok(result)
}

/// Complete an **exact** annotation with the type inferred for its initializer:
/// every unspecified position (`_`, a [`Type::Hole`]) takes the corresponding
/// position of `inferred`.
///
/// `x: T = e` binds `x` at `T`, but an annotation may be only *partly* specified
/// — `x: List(_) = […]`, or the `Feed(_)` bindings the corpus uses — and there a
/// `Hole` means "infer this position", exactly as it does when it stands alone
/// (`x: _ = e` is then equivalent to `x = e`).
///
/// This is a structural function rather than a constraint, and deliberately so:
/// binding at a *normalized* annotation and relying on the one-way `inferred <:
/// ann` edge to drive its fresh variables does not work — they are minted at the
/// outer level, after the RHS's level has been popped, and escape inference
/// unresolved.
///
/// Positions where the two shapes disagree keep the annotation's: a value that
/// cannot flow into its annotation at all is already an `AnnotationMismatch`, so
/// there is no second diagnosis to make here.
///
fn complete_annotation(solver: &mut Solver, ann: &Type, inferred: &Type) -> Type {
    match (ann, inferred) {
        (Type::Hole, _) => inferred.clone(),
        // Every bound on the variable must close in its telescope. If that scope cannot
        // name a hidden binder, the result already satisfies the barrier at every use.
        (Type::BarrierHole(opaque), Type::Infer(v))
            if !v.is_barrier() && opaque.iter().all(|n| !v.telescope.contains(n)) =>
        {
            inferred.clone()
        }
        // A refinement's base can be the unspecified part (`{_ | p}`); the
        // refinement itself is the user's claim and is kept. `peel_refinements`
        // on the inferred side because its own refinements describe the *value*,
        // and this is filling in a *shape*.
        (Type::Refinement(base, refinements), _) => Type::refined(
            complete_annotation(solver, base, inferred.peel_refinements()),
            refinements.clone(),
        ),
        // Complete the unspecified parts while retaining the annotation's claims.
        (
            Type::Fun {
                binder: an,
                fun_kind,
                domain: ad,
                codomain: ac,
                capabilities,
            },
            Type::Fun {
                binder: inn,
                fun_kind: inferred_kind,
                domain: id,
                codomain: ic,
                ..
            },
        ) => {
            // An annotation writing its domain states its parameter list, and one of another
            // length fails the initializer's edge, so it is kept as written. One leaving its
            // domain to inference takes the initializer's binder, as a `def`'s clauses do.
            if an.parameter_count() != inn.parameter_count() && !matches!(**ad, Type::Hole) {
                return ann.clone();
            }
            let domain = complete_annotation(solver, ad, id);
            let annotated = crate::ccl::subst::named_binder(if an.is_none() { inn } else { an });
            let alignment = crate::ccl::subst::Subst::id().aligned_binders(inn, &annotated);
            let inferred =
                crate::ccl::subst::open_at_binder_in(solver, inn, id, ic, crate::ccl::Ids::Fresh);
            // Preserve the annotation's binder when the initializer's variables can be
            // transported by an invertible correspondence. A product reindexing maps names
            // to terms, so completion stays in the initializer's scope there.
            let (target, inferred) = if alignment.invert().is_some() {
                (annotated, alignment.apply_type_in(solver, &inferred))
            } else {
                (crate::ccl::subst::named_binder(inn), inferred)
            };
            let declared =
                crate::ccl::subst::close_at_binder(solver, an, ac, crate::ccl::Ids::Fresh);
            let declared = crate::ccl::subst::open_at_binder_in(
                solver,
                &target,
                &domain,
                &declared,
                crate::ccl::Ids::Fresh,
            );
            let cod = complete_annotation(solver, &declared, &inferred);
            // A data-kind hole accepts the initializer's collection kind. Its domain
            // can already refer to the witnesses bound by that kind.
            let fun_kind = match fun_kind {
                FunKind::Var(k) if k.is_hole() && inferred_kind.resolved_in(solver).is_data() => {
                    inferred_kind
                }
                _ => fun_kind,
            };
            Type::Fun {
                codomain: Box::new(crate::ccl::subst::close_at_binder(
                    solver,
                    &target,
                    &cod,
                    crate::ccl::Ids::Fresh,
                )),
                binder: target,
                fun_kind: fun_kind.clone(),
                domain: Box::new(domain),
                capabilities: capabilities.clone(),
            }
        }
        // A nominal type's arguments are left to normalization, which makes each hole a
        // variable the initializer bounds. Filled from the initializer here, a family argument
        // would carry the binders its inferred form opens into the annotation, outside the
        // family that binds them (`two_applications_relate_their_families`).
        (Type::Nominal(..), _) => ann.clone(),
        // Every other shape is filled position by position. Records pair by *name*, and
        // width-subtyping means the inferred record may carry fields the annotation does not
        // mention; those are exactly what an exact annotation discards, so only the annotated
        // positions are completed. A position under a binder the initializer names and the
        // annotation does not keeps the annotation's: filled from the initializer, it could
        // read that binder outside anything binding it, as a dependent tuple's component reads
        // the components before it where a plain tuple annotation names none.
        (ann, inferred) => crate::ccl::pairing::rebuilt(ann, inferred, &mut |part| {
            if part.binders.iter().any(|(a, i)| i.is_some() && a != i) {
                part.left.clone()
            } else {
                complete_annotation(solver, part.left, part.right)
            }
        }),
    }
}

pub(super) fn emit_lambda<C: Typing>(
    params: &mut [TypedBinding],
    body: &mut Expr,
    recorded: &Type,
    stamped: Option<&Type>,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    let binder = match &*params {
        [param] => FunBinder::Whole(param.name.clone()),
        params => FunBinder::Parameters(
            params
                .iter()
                .map(|param| Some(param.name.clone()))
                .collect(),
        ),
    };
    // The first parameter's annotation is read in the scope enclosing the lambda; a later
    // one's is read with the parameters before it bound, as a dependent tuple's component
    // reads the components before it.
    let first = match params.first_mut() {
        Some(first) => Some(bind_parameter(first, ctx)?),
        None => None,
    };
    // A lambda's result passes its value along, as a statement's continuation does: a
    // mutable variable or a feed it ends in is read, since a function never returns a place
    // (`docs/chl-spec.md`, "8.3 Reads").
    // Where the body's labels go depends on the lambda's kind, which a lowering stamp
    // states where there is one, as `emit_node` applies to this result.
    let ((domain, body_ty), capabilities) =
        ctx.function_body(stamped.unwrap_or(recorded), &binder, |ctx| {
            let mut domain = Vec::with_capacity(params.len());
            let written = match stamped.unwrap_or(recorded) {
                Type::Fun { capabilities, .. }
                    if capabilities.clause().is_some_and(|w| w.of_def) =>
                {
                    Some(capabilities)
                }
                _ => None,
            };
            let body_ty =
                emit_under_params(params, first, &binder, &mut domain, body, written, ctx)?;
            Ok::<_, LocatedInferError>((domain, body_ty))
        })?;
    ctx.note_result(&body_ty, returned_node(body));

    // Emit a *named* Pi: the parameter binds in the codomain, so a refinement
    // predicate nested in `body_ty` that closes over the parameter (the
    // dependent-refinement case) stays bound. The binder is cosmetic for
    // ordinary functions — coalesce strips it when the codomain does not
    // reference it (see `coalesce_compact_go`) — so monomorphic output is
    // unchanged. Any other number of parameters binds their list, each by its own name
    // ([`FunBinder::Parameters`]).
    //
    // The rule derives the domain and the codomain; the **kind is inferred**. A
    // `λ` node is the same node whether it denotes a collection or a compute function —
    // a comprehension's `λ __iter_record → __iter_record ▷ xs ▷ f` and a plain
    // `λ x → x + 1` are indistinguishable *here* — so the rule says what it
    // knows: a function of some kind. What decides it is everywhere the lambda is
    // used or declared, and those are ordinary constraints: a `data_fun`
    // annotation from lowering, a declared `Data` recurrence carrier, an
    // aggregate's `Data` demand, a `Compute` parameter position. Each pins the
    // variable at the edge where the claim is actually made
    // (`constrain_fun_kind`), and an unconstrained kind resolves to the compute-function
    // default at coalesce (`FunKind::resolved`).
    //
    // In Check mode `recorded` is the node's resolved type, so reading the kind
    // back reproduces what inference settled instead of minting a second
    // variable that nothing would constrain.
    // A lambda of any other number of parameters than one takes their list
    // ([`FunBinder::Parameters`]), the empty one included.
    let domain = match (&binder, domain.as_slice()) {
        (FunBinder::Whole(_), [ty]) => ty.clone(),
        (FunBinder::Parameters(names), []) if names.is_empty() => Type::Base(BaseType::Unit),
        (FunBinder::Parameters(names), tys) => {
            let mut components: Vec<(Option<Name>, Type)> =
                names.iter().cloned().zip(tys.iter().cloned()).collect();
            crate::ccl::subst::close_tuple_components(
                ctx.solver(),
                &mut components,
                crate::ccl::Ids::Fresh,
            );
            Type::DepTuple(components)
        }
        _ => unreachable!("a signature binds the emitted parameter types"),
    };
    let ty = Type::Fun {
        binder,
        // Under the type `let`s the recorded type can hold at its root.
        fun_kind: match crate::ccl::ty::TypeLet::peel(recorded).1 {
            Type::Fun { fun_kind, .. } => fun_kind.clone(),
            _ => FunKind::Compute,
        },
        domain: Box::new(domain),
        codomain: Box::new(body_ty),
        capabilities,
    };
    if stamped
        .unwrap_or(recorded)
        .fun_kind()
        .is_some_and(|k| k.resolved_in(ctx.solver()).is_data())
    {
        ctx.note_data_loop(ctx.current_node(), &ty);
    }
    Ok(ty)
}

/// Emit `body` under `params`, entering each in turn: `first`, the type the first was bound at
/// outside the function body, and each later one bound ([`bind_parameter`]) under the ones
/// before it. Pushes each parameter's type onto `domain`, and returns the body's type.
fn emit_under_params<C: Typing>(
    params: &mut [TypedBinding],
    first: Option<Type>,
    binder: &FunBinder,
    domain: &mut Vec<Type>,
    body: &mut Expr,
    written: Option<&crate::ccl::capabilities::Capabilities>,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    let Some((param, rest)) = params.split_first_mut() else {
        if let Some(capabilities) = written {
            ctx.check_written(capabilities, binder)?;
        }
        let opaque = crate::ccl::infer_var::body_opaque_binders(body);
        return ctx.with_argument_assumptions(
            binder,
            || {
                Type::params_domain(
                    binder
                        .names()
                        .cloned()
                        .zip(domain.iter().cloned())
                        .collect(),
                )
            },
            |ctx| ctx.under_opaque_binders(&opaque, |ctx| emit_value_read(body, ctx)),
        );
    };
    let ty = match first {
        Some(ty) => ty,
        None => bind_parameter(param, ctx)?,
    };
    domain.push(ty.clone());
    // A contribution through any parameter crosses the whole signature, named by its first.
    let group = binder.names().next().expect("a nonempty parameter list");
    // The param is bound in scope under the *unrefined* simple type, so `Var(param)` body
    // references stay bare; restriction refinements decorate only the function boundary.
    ctx.scoped_parameter(param, group, &ty, |ctx| {
        emit_under_params(rest, None, binder, domain, body, written, ctx)
    })
}

/// The type `param` binds at, written to its slot: its **declared** type when it has one, and
/// its slot otherwise.
fn bind_parameter<C: Typing>(
    param: &mut TypedBinding,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    // User annotation on the param might contain a predicate, so we
    // call emit_type_predicates on it.
    if let Some(annotation) = &mut param.user_annotation {
        ctx.freshen_written_binders(&mut annotation.ty);
        emit_type_predicates(&mut annotation.ty, ctx)?;
    }
    // The parameter binds at its **declared** type when there is one, and at its
    // slot otherwise. Normalizing does the work of both annotation forms with no
    // dispatch here:
    //
    // - exact `p: 𝑇` normalizes to `𝑇` itself, so the body sees exactly `𝑇` and
    //   every call site owes `arg <: 𝑇`. A `Hole` position inside it becomes a
    //   fresh variable resolved from the call sites — a parameter has no
    //   initializer, so there is nothing to complete it from the way
    //   `complete_annotation` completes a `let`'s.
    // - bounded `p <: 𝑇` normalizes to a fresh variable carrying `𝑇` as an upper
    //   bound, which *is* "inferred, and no wider than `𝑇`": body usage and call
    //   sites add their own bounds, so the parameter lands on the meet.
    //
    // Reconciling the slot against the annotation afterwards would make an exact
    // annotation behave as neither reading: it would contribute one upper bound
    // among several instead of being the type.
    //
    // A Hole (no annotation) turns into a fresh Var accumulating bounds from body
    // usage and call sites. Either way `param.ty` is linked to that type so
    // `coalesce_node` resolves the binding slot in place. Domain refinements ride
    // the type lattice (introduced by `cast`), not the lambda node, so the param
    // binds under its bare type here.
    let declared = param.annotation_ty().unwrap_or(&param.ty).clone();
    let mut simple = ctx.normalize(&declared);
    // A refinement riding `param.ty` rather than a `user_annotation` — the shape
    // lowering gives a re-keying producer's key binder,
    // `{K | __elem ▷ ((c ≫ key) ▷ collection_contains)}` — has its predicate typed
    // here, in the enclosing scope, because its terms reference the collection bound
    // outside the param.
    //
    // The annotated param is covered by the call above and must not be typed twice:
    // `normalize` preserves the refinement's `Rc`, and `TermMemo::rebuild_always` keys
    // on the current one, so a second pass re-emits the predicate against a fresh copy
    // rather than hitting the memo. Routed through the mode because `check` trusts a
    // resolved predicate and would mistype planning's function predicates (`D ⇒ Bool`)
    // as bare `__elem`-Bool ones. A no-op for the ordinary unrefined param.
    if param.user_annotation.is_none() {
        ctx.type_annotation_predicates(&mut simple)?;
    }
    ctx.seed_parameter(param, &mut simple)?;
    param.ty = simple.clone();
    ctx.prepare_place_read(param, &simple)?;
    Ok(simple)
}

/// Type a [`TypedExprNode::Cast`]: `cast(value, target)` re-views `value` at
/// `target`, attaching `target`'s domain refinement `r` to `value`'s type.
///
/// The rule decomposes `value`'s type into `D ⇒ V` and re-wraps the domain
/// with `r`, yielding `{D | r} ⇒ V`. The refined-domain function is a
/// *supertype* of `value`, but the rule builds it *constructively* rather than
/// raising a bare `value <: target` obligation, and has to: the refinement
/// lattice is strict (`unrefined ⊀ refined`), so the value cannot flow into the
/// refined target by subsumption, and behind a data function — the kind a filtered
/// comprehension's target carries — the domain is invariant, so contravariance
/// supplies no edge either. Re-wrapping the domain stacks `r` over any
/// refinements `value` already carries, so chained casts (nested list-comprehension
/// filters) compose.
///
/// `as_function` is the mode-generic decompose: in Emit the one-way
/// `value_ty <: d ⇒ v` bounds fresh `d`/`v` (the contravariant edge gives `d`
/// the value's domain as an upper bound, the covariant edge gives `v` its
/// codomain as a lower bound — exactly the polarities at which they occur in
/// the rebuilt result, so coalesce resolves both), in Check it peels
/// `value_ty`'s already-resolved `D`/`V`. `target`'s own holes are *not* used
/// for the result — Check's `normalize` is the identity, so they would survive
/// as unsolved vars; reconstructing from `value` keeps both modes honest. The
/// domain-refinement's bare predicate is typed by `emit_bare_predicate` (the
/// element bound to `D`, the predicate checked `Bool`) exactly as [`emit_lambda`]
/// handles a lambda's own refinement; `coalesce_type_predicates(&expr.ty)`
/// resolves it later (the result shares `target`'s refinement `r`).
///
/// Shared by `emit_node` (Emit) and `check_node` (Check) via [`Typing`].
pub(super) fn emit_cast<C: Typing>(
    value: &mut Expr,
    target: &mut Type,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    let value_ty = emit_value_read(value, ctx)?;
    // Re-view `value : D ⇒ V` as `{D | r} ⇒ V` (the refinement on the domain).
    let (d, v) = ctx.as_function(&value_ty, &|| "this expression".to_string())?;
    // A target holding definitions (`let 𝑥 = 𝑒 in 𝑇`) re-views at `𝑇`, and the domain built
    // from it keeps the `let`s it reads.
    let lets: Vec<crate::ccl::ty::TypeLet> = crate::ccl::ty::TypeLet::peel(target)
        .0
        .into_iter()
        .cloned()
        .collect();
    let target = target.under_lets_mut();
    // Type the domain-refinement's bare predicate with the implicit binder
    // bound to the (unrefined) domain `d`, enforcing `Bool` (§6.2). Rebuilding
    // it on the `target` slot is what carries the typed predicate onto the
    // syntactic node; the result domain below then clones the typed refinement.
    //
    // **A sum target's predicate is not re-typed here.** A filter over a conditional
    // source carries its own copy of the conditional inside the predicate, and that copy
    // names its own witness — the site's and the copy's are reconciled by candidates
    // in planning (`read_the_arm_instead`), not by identity during inference. Re-running
    // the predicate's rules against the site's recorded types compares the two binders
    // and rejects a tree the pipeline compiles correctly.
    if let Type::Fun {
        fun_kind, domain, ..
    } = target
        && fun_kind.witnesses().is_empty()
        && let domain_lets = crate::ccl::ty::TypeLet::peel(domain)
            .0
            .into_iter()
            .cloned()
            .collect::<Vec<_>>()
        && let Type::Refinement(_, refinements) = domain.under_lets_mut()
    {
        // Each predicate is typed at the element type it sees in the restrict
        // pipeline — the value's domain narrowed by the refinements applied
        // before it (`application_order`, the single place that order is
        // chosen) — because that is the context planning compiled its interior
        // at. A lowering-born target carries one refinement, whose element
        // type is `d` itself, so Emit is unchanged; a multi-refinement target
        // is planning's (a gate over a filter), seen here only by Check.
        let elem_tys = crate::ccl::application_elem_types(refinements.as_slice(), &d);
        // The predicates read the binders of the `let`s the target and its domain hold, which
        // are in scope for them as a term's binder is.
        let around: Vec<crate::ccl::ty::TypeLet> = lets
            .iter()
            .cloned()
            .chain(domain_lets.iter().cloned())
            .collect();
        under_type_lets(&around, ctx, |ctx| {
            refinements.try_rewrite_each(|i, r| emit_bare_predicate(r, &elem_tys[i], ctx))
        })?;
    }
    // The target domain's refinements read the definitions the domain holds, so the domain
    // built from them holds those too.
    let (domain_lets, refinements) = match target.domain() {
        Some(target_domain) => {
            let (held, under) = crate::ccl::ty::TypeLet::peel(&target_domain);
            let refinements = match under {
                Type::Refinement(_, refinements) => Some(refinements.clone()),
                _ => None,
            };
            (held.into_iter().cloned().collect::<Vec<_>>(), refinements)
        }
        None => (Vec::new(), None),
    };
    debug_assert_eq!(
        refinements.is_some(),
        domain_lets.is_empty() && cast_target_refinement(target).is_some()
            || !domain_lets.is_empty() && refinements.is_some(),
        "the cast target's refinement is read under the domain's `let`s or not at all"
    );
    let domain = match refinements {
        Some(refinements) => Type::refined(d, refinements),
        None => d,
    };
    let domain = crate::ccl::ty::TypeLet::rewrap(&domain_lets.iter().collect::<Vec<_>>(), domain);
    let domain = crate::ccl::ty::TypeLet::rewrap(&lets.iter().collect::<Vec<_>>(), domain);
    // A cast re-views the value *at* `target`, so the result carries `target`'s
    // kind: a cast to a filtered-collection target (`refined_data_fun`, `Data`)
    // yields a `Data` collection even though the underlying value is a `Compute`
    // element projection (`λ u → u.score`, record ⇒ scalar). Preserving only the
    // domain refinement while dropping `Data` would make every filtered
    // comprehension / groupby a compute function again, and the aggregate that
    // consumes it would reject it as compute-where-data.
    // Peel refinements: a target that is a *refined function* (`{Fun | p}`)
    // still carries its kind, which a match on the raw target would drop
    // to the `Compute` default.
    let fun_kind = match target.fun_kind() {
        Some(fun_kind) => ctx.normalize_fun_kind(fun_kind),
        None => FunKind::Compute,
    };
    // Preserve the value's Pi binder so the cast result stays a *named* function.
    // A dependent application of the cast then reconciles binders by the identity
    // correspondence (reusing the binder rather than minting a fresh `__arg`),
    // which is what keeps the O8 contravariant-domain discharge from leaving an
    // undischarged binder in the domain's refinement predicate (design §5.2, O8).
    let binder = match value_ty.former() {
        Type::Fun { binder, .. } => binder.clone(),
        _ => FunBinder::None,
    };
    // Construction closes (see `Type::pi`): re-viewing the value at the
    // target rebuilds a function around the value's codomain, so references to
    // the preserved binder close here. Idempotent when `v` came out of a
    // closed function (its references are already indices).
    let v = crate::ccl::subst::close_at_binder(ctx.solver(), &binder, &v, crate::ccl::Ids::Fresh);
    // The re-viewed value does what the value does, settled by the target's kind: a
    // function re-viewed as a collection runs where the cast stands.
    let capabilities = ctx.composed_capabilities(target, std::slice::from_ref(&value_ty));
    Ok(Type::Fun {
        binder,
        fun_kind,
        domain: Box::new(domain),
        codomain: Box::new(v),
        capabilities,
    })
}

pub(super) fn unbox_signature<C: Typing>(arg: Type, ctx: &mut C) -> Type {
    let c = Name::fresh("__boxed");
    let result = ctx.scoped(&c, &arg, |ctx| {
        let term = crate::ccl::ty::HeldTerm::new(Expr::var(c.clone()).with_ty(arg.clone()));
        crate::ccl::subst::Subst::eliminating(term).apply_type_in(ctx.solver(), &arg)
    });
    Type::pi_in(ctx.solver(), c, arg, result)
}

pub(super) fn emit_apply<C: Typing>(
    expr: &mut Expr,
    input_mark: Option<crate::ccl::lower::Mark>,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    let annotated = expr.user_annotation.is_some();
    let TypedExprNode::Apply { function, argument } = &mut expr.node else {
        unreachable!("an application emits its function and argument");
    };
    // The **checked** lookup `c[k]`, intercepted rather than given a scheme. A scheme
    // would have to name the key type, and only a `SubtypesOf(𝐾)` kind states one — so it
    // would read `(Σ (σ : SubtypesOf(𝑘)). σ ⤇ 𝑣, 𝑘) ⇒ Option(𝑣)` and every concrete
    // collection would need an entry term first, which is a term only a typed pass can
    // decide to insert. The rule states the same relation directly instead.
    if matches!(
        &function.node,
        TypedExprNode::Builtin(crate::ccl::Builtin::LookupChecked)
    ) {
        // The argument is the `(collection, key)` pair lowering built, so emitting it
        // types both halves.
        let pair_ty = ctx.subexpr(argument)?;
        let Type::Tuple(elts) = &pair_ty else {
            return Err(ctx.raise(InferError::Unsupported(format!(
                "`lookup?` is applied to a `(collection, key)` pair, got `{}`",
                chl_type(&pair_ty)
            ))));
        };
        let [collection, key_ty] = elts.as_slice() else {
            return Err(ctx.raise(InferError::Unsupported(format!(
                "`lookup?` takes exactly a collection and a key, got `{}`",
                chl_type(&pair_ty)
            ))));
        };
        let collection = match &argument.node {
            // The tuple's rule recorded reading the collection, or borrowing it.
            TypedExprNode::Tuple(pair) if pair.len() == 2 => ctx.read_value_type(collection),
            _ => read_through(collection),
        };
        let key_ty = key_ty.clone();
        // The key **term**, not just its type: a dependent codomain discharges its key
        // binder to it, so `g[k]` reads the group refined at `k`. A `Type::Tuple` does not
        // make the node one — a `Var` bound to a pair has that type, as does a `Proj` or a
        // `Let` yielding one — so the pair is required as a term here, and its absence is a
        // diagnosable shape failure like the two above rather than an impossibility.
        let TypedExprNode::Tuple(pair) = &argument.node else {
            return Err(ctx.raise(InferError::Unsupported(
                "`lookup?` needs its `(collection, key)` pair as a term, so that the key can \
                 discharge a dependent codomain's binder"
                    .to_string(),
            )));
        };
        let [_, key] = pair.as_slice() else {
            unreachable!("`lookup?`'s argument typed as a two-element Tuple");
        };
        let key = key.clone_preserving_ids();
        return emit_lookup_checked(function, &collection, &key, &key_ty, ctx);
    }
    // The arguments of a call with several are a tuple, which A-normalization may have put
    // under `let`s naming its operands, and each component passes to one parameter: a borrowed
    // place as itself, a value read ([`emit_tuple`]). The callee is emitted first, since its
    // domain's later components may read the arguments before them. A method and a lambda
    // applied where it stands read their argument's type, so they are
    // emitted after it.
    //
    // A call passing other than one argument passes a list of them, which only a function of a
    // parameter list that long takes (`docs/chl-spec.md`, "Parameter lists"). A builtin takes
    // the tuple of its operands as one argument.
    let list = argument_tuple(argument, false)
        .map(|(_, n)| n)
        .filter(|_| !matches!(function.node, TypedExprNode::Builtin(_)));
    let arguments = argument_tuple(argument, !ctx.reads_argument_lists()).filter(|_| {
        !matches!(
            function.node,
            TypedExprNode::Method { .. } | TypedExprNode::Lambda { .. }
        )
    });
    let (fn_ty, arg_ty) = if arguments.is_some() && ctx.requirements_read_argument(function) {
        let arg_ty = ctx.subexpr(argument)?;
        (ctx.subexpr_callee(function, argument)?, arg_ty)
    } else if arguments.is_some() {
        let fn_ty = emit_function(function, ctx)?;
        // Each component is typed by the tuple's rule: a borrowed place keeps its place type,
        // and a value is read ([`emit_tuple`]).
        (fn_ty, ctx.subexpr(argument)?)
    } else {
        // A borrowed place passes as itself; `await_final` takes the variable whose final
        // value it awaits; every other argument is a value, which reads a place.
        let reads = !matches!(argument.node, TypedExprNode::Borrow(_))
            && !matches!(
                function.node,
                TypedExprNode::Builtin(crate::ccl::Builtin::AwaitFinal)
            );
        let raw_arg_ty = ctx.subexpr_reading(argument, reads)?;
        let arg_ty = if reads {
            ctx.read_value_type(&raw_arg_ty)
        } else {
            raw_arg_ty.clone()
        };
        if matches!(
            function.node,
            TypedExprNode::Builtin(crate::ccl::Builtin::Unbox)
        ) && function.user_annotation.is_none()
            && matches!(function.ty, Type::Hole | Type::Infer(_))
            && let Some(result) = ctx.unbox_at(function, argument, &arg_ty)
        {
            return Ok(result);
        }
        // A structural collection is its own `Iterable::Elements`. A known data kind
        // proves this rule before the call needs an operand or associated type slot.
        if let TypedExprNode::TraitFn {
            trait_,
            function: name,
            operands,
            assoc,
            ..
        } = &function.node
            && trait_.is_std(StdTrait::Iterable)
            && name.as_str() == crate::ccl::infer::solver::traits::ITERABLE_ELEMENTS
            && matches!(operands.as_slice(), [Type::Hole])
            && assoc.is_empty()
            && function.user_annotation.is_none()
            && !annotated
            && argument.user_annotation.is_none()
            && argument.ty == arg_ty
            && ctx.iterates_itself(&arg_ty)
        {
            *expr = *std::mem::take(argument);
            return Ok(arg_ty);
        }
        // A method call's function is resolved here, the argument now typed: the receiver's
        // type picks the candidate that replaces the placeholder.
        if matches!(function.node, TypedExprNode::Method { .. }) {
            resolve_method(function, &raw_arg_ty, ctx)?;
        }
        // A lambda of one parameter applied where it stands, `𝑎 ▷ (λ 𝑥 → body)`, binds `𝑥`
        // at the argument's structural type. A comprehension's element can then read a type
        // family at the key supplied by its generator. An inference slot receives the argument
        // through a bound so the parameter's uses meet it in the binding's scope.
        // (`src/ccl/design/type-inference.md`, "A lambda applied where it stands binds its
        // parameter first").
        if let TypedExprNode::Lambda { params, .. } = &mut function.node
            && let [param] = params.as_mut_slice()
            && param.user_annotation.is_none()
            && matches!(param.ty, Type::Hole)
        {
            if param.parameter_mode == crate::ccl::place::ParameterMode::Value
                && !matches!(arg_ty.former(), Type::Infer(_))
            {
                param.ty = arg_ty.clone();
            } else {
                let slot = ctx.binding_slot(&mut param.ty);
                ctx.require_sub(&arg_ty, &slot, &|| "this argument".to_string())?;
            }
        }
        // `(𝑟 ▷ 𝑠) ▷ (λ 𝑥 → body)` is a loop's step at the position `𝑟`, the form a `for`
        // loop lowers to (`lower::loops::tagged_for_loop`): `𝑥` is `𝑠`'s value at `𝑟`.
        if let TypedExprNode::Lambda { params, .. } = &function.node
            && let [param] = params.as_slice()
            && let TypedExprNode::Apply {
                argument: position,
                function: source,
            } = &argument.node
            && let TypedExprNode::Var(r) = &position.node
        {
            ctx.note_loop_source(&param.name, r, source, &position.ty, &raw_arg_ty);
        }
        // `.𝑘` out of a dependent tuple reads its component at the projected value, which the
        // projection's own type binds: seeded so before the projection is emitted, since an
        // open tuple's positions stand outside the components a later one reads.
        if let TypedExprNode::Proj(ProjKey::Index(_)) = &function.node
            && matches!(function.ty, Type::Hole | Type::Infer(_))
        {
            let tuple = read_through(&raw_arg_ty);
            if let Type::DepTuple(_) = tuple.former() {
                let b = Name::fresh("__tuple");
                let codomain = ctx.scoped(&b, &tuple, |ctx| ctx.fresh());
                function.ty = Type::Fun {
                    binder: FunBinder::Whole(b),
                    fun_kind: FunKind::Compute,
                    domain: Box::new(tuple),
                    codomain: Box::new(codomain),
                    capabilities: crate::ccl::capabilities::Capabilities::none(),
                };
            }
        }
        (ctx.subexpr_callee(function, argument)?, arg_ty)
    };
    if ctx.reads_argument_lists() {
        call_arity(function, &fn_ty, list)?;
    }
    borrowed_arguments(function, &fn_ty, argument, ctx)?;
    // The application's type is the function's codomain with its Pi binder
    // discharged to the argument (dependent application, design §5). `apply`
    // also pins the function/argument shapes with the one-way Apply edges
    // (see `Typing::constrain_argument` for the full story): the shape edge
    // `fn_ty <: (x: domain) ⇒ codomain` and the argument edge `arg <: domain`.
    // A projection's contravariant domain, left under-determined by the one-way
    // edges, is recovered structurally at coalesce
    // (`specialize_projection_domain`).
    let declared = function
        .user_annotation
        .as_ref()
        .and_then(Type::fun_kind)
        .cloned()
        .or_else(|| ctx.kind_by_use(input_mark));
    // A trait function's failure names the function, which a loop's source calls without
    // spelling it (`docs/chl-spec.md`, "4.6 `for` — iteration"), and a tuple's projection
    // names itself, since a tuple pattern applies one the program never wrote.
    let at = match &function.node {
        TypedExprNode::TraitFn {
            trait_, function, ..
        } => format!("{trait_}::{function}"),
        TypedExprNode::Proj(key @ ProjKey::Index(_)) => projection(key),
        _ => "this call".to_string(),
    };
    // A borrow's place is what a dependent codomain reads.
    let borrowed_term;
    let argument_term = match &argument.node {
        TypedExprNode::Borrow(place) => {
            borrowed_term = place.read_term(&argument.ty, crate::ccl::Ids::Kept);
            &borrowed_term
        }
        _ => argument,
    };
    // A proven lookup can read a collection before the caller supplies
    // its domain. Keep the key comparison and the result at that key
    // independent. A known shape takes the ordinary application below.
    if declared
        .as_ref()
        .is_some_and(|kind| kind.resolved_in(ctx.solver()).is_data())
        && let TypedExprNode::Var(name) = &function.node
        && ctx.solver().parameter_groups.contains_key(name)
        && match fn_ty.former() {
            Type::Param(p) => p.bound.is_none() && p.upper.is_empty(),
            Type::Infer(v) => {
                v.bounds(ctx.solver()).lower().is_empty()
                    && !fn_ty.has_collection_upper_bound(ctx.solver())
            }
            _ => false,
        }
    {
        let collection = crate::ccl::ty::HeldTerm::new(crate::ccl::ccl_utils::predicate_term(
            ctx.solver(),
            function,
        ));
        let key = crate::ccl::ty::HeldTerm::new(crate::ccl::ccl_utils::predicate_term(
            ctx.solver(),
            argument_term,
        ));
        let app = crate::ccl::ty::FamilyApp::collection_lookup(collection, key);
        ctx.require_lookup_key(&app, &arg_ty, &|| "this lookup key".into())?;
        let lookup = Type::FamilyApp(app);
        if matches!(fn_ty, Type::Infer(_)) {
            let result = ctx.fresh();
            ctx.require_sub(&lookup, &result, &|| "the value at this key".into())?;
            return Ok(result);
        }
        return Ok(lookup);
    }
    let applied = ctx.apply(
        &fn_ty,
        &arg_ty,
        argument_term,
        declared.as_ref(),
        list,
        &|| at.clone(),
    );
    if applied.is_ok() && matches!(function.node, TypedExprNode::TraitFn { .. }) {
        ctx.bind_instance_function_called(function)?;
    }
    // A call that fails against a generalized definition the definition alone already
    // rejects is the definition's error, reported at the definition rather than at a
    // call that only met it. Any other failure names the function a type parameter
    // escapes into.
    match &function.node {
        TypedExprNode::Var(name) => applied.map_err(|e| {
            ctx.definition_alone_error(name).unwrap_or_else(|| {
                e.with_escape_target(EscapeTarget::Argument {
                    function: name.to_string(),
                })
            })
        }),
        _ => applied,
    }
}

/// Refuse a call whose function is known to take a parameter list of another length than the
/// arguments it passes: `list` is the length of the call's argument list, or `None` for one
/// argument. Functions are never partially applied, and a tuple passed as one argument does not
/// spread over a parameter list (`docs/chl-spec.md`, "Parameter lists"). A function known only
/// once inference solves it fails its application's function edge instead
/// as a type mismatch if its parameter count differs.
fn call_arity(function: &Expr, fn_ty: &Type, list: Option<usize>) -> Result<(), LocatedInferError> {
    if matches!(
        function.node,
        TypedExprNode::Builtin(_) | TypedExprNode::Method { .. }
    ) {
        return Ok(());
    }
    let Type::Fun { binder, .. } = fn_ty.former() else {
        return Ok(());
    };
    let params = binder.parameter_count();
    if params == list {
        return Ok(());
    }
    let function_name = match &function.node {
        TypedExprNode::Var(name) => name.source_spelling().map(str::to_string),
        _ => None,
    };
    Err(LocatedInferError::new(
        InferError::CallArity {
            function: function_name,
            params: params.unwrap_or(1),
            args: list.unwrap_or(1),
        },
        function.node_id(),
    ))
}

fn emit_borrow(
    place: &mut crate::ccl::place::Place,
    ctx: &mut InferCtx,
) -> Result<Type, LocatedInferError> {
    let root = &place.root;
    let ty = ctx.place_binding_type(root)?;
    if !ty.is_place() && !(matches!(ty, Type::Infer(_)) && ctx.binds_place(root)) {
        return Err(LocatedInferError::new(
            InferError::Place {
                name: root.source_spelling().unwrap_or_default().to_string(),
                defect: crate::ccl::infer::PlaceDefect::BorrowsAValue,
            },
            place.occurrence.id(),
        ));
    }
    let cell = ctx.is_root_cell(root);
    if cell {
        ctx.record_cell_access(root);
    }
    let borrowed = loan_type(place, &ty, ctx)?;
    if cell || !place.is_whole() {
        place.root_ty = Some(Box::new(ty));
    }
    Ok(borrowed)
}

/// The type of a loan of `place`, whose root has type `root_ty`. A cell lends one version of its
/// content inside one commit, so the loan has a domain of its own, a fresh variable, and no
/// position in the cell's history over `Txn`. The place retains the type of its storage root.
pub(super) fn loan_type<C: Typing>(
    place: &mut crate::ccl::place::Place,
    root_ty: &Type,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    let cell = ctx.is_root_cell(&place.root);
    if !cell && place.is_whole() {
        return Ok(root_ty.clone());
    }
    let Some((domain, content, kind)) = root_ty.history_parts() else {
        return Err(ctx.raise(InferError::Unsupported(
            "a projected loan requires a mutable variable with a known content type".to_string(),
        )));
    };
    if kind != crate::ccl::HistoryKind::Overwrite {
        return Err(ctx.raise(InferError::Unsupported(
            "a feed is lent whole: write `&feed`, not a path into it".to_string(),
        )));
    }
    let selected = emit_place_path(&mut place.path, content, &place.root, PathAccess::Loan, ctx)?;
    let domain = if cell { ctx.fresh() } else { domain.clone() };
    Ok(Type::mutable(domain, selected))
}

/// Check a call's borrows against its parameters, one argument per parameter: the argument
/// itself, or each component of the tuple of several. A place passed without `&` to a
/// parameter that borrows is refused, naming the missing `&`, rather than reported as a place
/// meeting a value. A borrowed place records what the callee may do with it: read and write a
/// `Mut`, append to a `Feed` (`docs/chl-spec.md`, "Discharging requirements and effects").
fn borrowed_arguments<C: Typing>(
    function: &Expr,
    fn_ty: &Type,
    argument: &Expr,
    ctx: &mut C,
) -> Result<(), LocatedInferError> {
    if matches!(function.node, TypedExprNode::Builtin(_)) {
        return Ok(());
    }
    let parts = argument
        .argument_parts()
        .unwrap_or(std::slice::from_ref(argument));
    // Each parameter's type under the `let`s the function's type holds.
    let fn_ty = fn_ty.lets_distributed();
    let params: Option<Vec<Type>> = match fn_ty.lets_distributed().peel_refinements() {
        Type::Fun { domain, .. } if parts.len() == 1 => Some(vec![(**domain).clone()]),
        Type::Fun { domain, .. } => param_components(domain, parts.len()),
        _ => None,
    };
    for (j, part) in parts.iter().enumerate() {
        let param = params.as_ref().and_then(|ps| ps.get(j));
        match &part.node {
            TypedExprNode::Borrow(place) => {
                // A parameter typed as a value cannot take a place, and says so rather than
                // failing the application as a type mismatch.
                if param.is_some_and(|param| {
                    !param.is_place()
                        && !matches!(param.peel_refinements(), Type::Hole | Type::Infer(_))
                }) {
                    let Type::Fun { binder, .. } = fn_ty.peel_refinements() else {
                        unreachable!("parameters come from a function type");
                    };
                    let parameter = match binder {
                        FunBinder::Whole(name) => Some(name),
                        FunBinder::Parameters(names) => names.get(j).and_then(Option::as_ref),
                        FunBinder::None => None,
                    };
                    return Err(LocatedInferError::new(
                        InferError::Place {
                            name: parameter
                                .and_then(|name| name.source_spelling())
                                .unwrap_or_default()
                                .to_string(),
                            defect: crate::ccl::infer::PlaceDefect::ValueParameterBorrowed,
                        },
                        part.node_id(),
                    ));
                }
                let name = &place.root;
                // A declared place's type is known where it is borrowed. One still unknown
                // here is a borrowed parameter forwarded before inference settles its kind,
                // and a parameter's reads and writes are its caller's, so the forwarding call
                // records none.
                let borrowed = part
                    .ty
                    .as_place()
                    .or_else(|| param.and_then(Type::as_place));
                if let Some(borrowed) = borrowed {
                    match borrowed.kind {
                        crate::ccl::place::PlaceKind::Mutable
                        | crate::ccl::place::PlaceKind::Cell => {
                            ctx.record_capability(Capability::Requires(Requirement::read_region(
                                place.footprint(),
                            )));
                            ctx.record_capability(Capability::Causes(Effect::Write(
                                place.footprint(),
                            )));
                        }
                        crate::ccl::place::PlaceKind::Deferred => ctx.record_append(name),
                    }
                }
            }
            TypedExprNode::Builtin(_) => {}
            _ if param.is_some_and(Type::is_place) => {
                // A read A-normalization named has no source spelling of its own.
                let name = match &part.node {
                    TypedExprNode::Var(name) => {
                        name.source_spelling().unwrap_or_default().to_string()
                    }
                    _ => String::new(),
                };
                return Err(LocatedInferError::new(
                    InferError::Place {
                        name,
                        defect: crate::ccl::infer::PlaceDefect::BorrowMissing,
                    },
                    part.node_id(),
                ));
            }
            _ => {}
        }
    }
    Ok(())
}

/// Check the key against the collection domain's base and return the supplied value type.
/// Presence is not a typing obligation here: reads check it at runtime, and writes can add keys.
/// See `src/ccl/design/collections.md`, "The checked lookup `𝑐[𝑘]`".
fn keyed_access_value<C: Typing>(
    keys: &Type,
    value: Type,
    key_ty: &Type,
    at: &dyn Fn() -> String,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    // A common-supertype constraint would widen mismatched key types instead of rejecting
    // them. Keep the collection's base as the upper bound; only presence is checked later.
    // A range's base is `UInt`: `0..𝑛` states which keys are present, and a key outside it is
    // a lookup that answers `none`.
    let keys_shape = keys.lets_distributed();
    let base = match keys_shape.peel_refinements() {
        Type::UIntRange(_) => &Type::Base(BaseType::UInt),
        base => base,
    };
    ctx.require_sub(key_ty, base, at)?;
    Ok(value)
}

/// Type the **checked** lookup `(𝑐, 𝑘) ▷ lookup?`: the codomain `𝑐[𝑘]` names, wrapped in
/// `Option`.
///
/// The key is related to the collection's keys and nothing is applied at it
/// ([`keyed_access_value`]); presence is what the operator decides at runtime.
fn emit_lookup_checked<C: Typing>(
    function: &mut Expr,
    collection: &Type,
    key: &Expr,
    key_ty: &Type,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    let (keys, binder, codomain) = keyed_access_types(ctx.solver(), collection)
        .ok_or_else(|| not_a_keyed_access(collection, "checked lookup `c[k]`"))
        .map_err(|e| ctx.raise(e))?;
    let value = ctx.keyed_value_at(&codomain, binder.as_ref(), key, &function.ty);
    let at_key = keyed_access_value(
        &keys,
        value,
        key_ty,
        &|| "checked lookup key".to_string(),
        ctx,
    )?;
    // `Option(V)` requires `Equatable(V, V)`, which no constructor call checks here (`std`'s
    // `type Option(T) requires Equatable(T, T)`, `stdlib/src/std.cambra`).
    ctx.require_trait(
        ctx.std_trait(StdTrait::Equatable),
        function.node_id(),
        &[&at_key, &at_key],
        None,
        &|| "the value a checked lookup answers".to_string(),
    )?;
    let option = stamped_option(&function.ty);
    let result = Type::option_of(&option, at_key);
    // Stamp the builtin with the concrete instance at this site so later
    // passes read a consistent type off the node. The domain is the pair the operator is
    // applied to, which is what op-conversion reads to size its output.
    function.ty = Type::fun(
        Type::Tuple(vec![collection.clone(), key_ty.clone()]),
        result.clone(),
    );
    Ok(result)
}

/// The `Option` declaration lowering stamped on `lookup?` as its answer's head,
/// `(_ ⇒ Option(_))` (`lower_subscript` in `src/ccl/lower/exprs.rs`), or that an earlier
/// emission of the same node stamped with the concrete instance.
fn stamped_option(ty: &Type) -> std::rc::Rc<crate::ccl::nominal::NominalDecl> {
    match ty.lets_distributed().peel_refinements() {
        Type::Fun { codomain, .. } => match codomain.lets_distributed().peel_refinements() {
            Type::Nominal(decl, _) if decl.is_option() => std::rc::Rc::clone(decl),
            other => panic!("`lookup?` answers `Option`, stamped `{other}`"),
        },
        other => {
            panic!("`lookup?` is stamped with a function type answering `Option`, got `{other}`")
        }
    }
}

/// A compound write `p op= v` reads the entry it replaces through a binding emitted before the
/// write, so a key a partial map cannot show present is refused here, with the message the
/// write's own path gives (`emit_write_path`), before that read fails as a type mismatch.
fn presence_of_compound_target(
    mut body: &Expr,
    ctx: &mut InferCtx,
) -> Result<(), LocatedInferError> {
    use crate::ccl::place::Projection;
    while let TypedExprNode::Let { body: inner, .. } = &body.node {
        body = inner;
    }
    let TypedExprNode::MutWrite { place, .. } = &body.node else {
        return Ok(());
    };
    if !place.reads_entry {
        return Ok(());
    }
    let root_ty = ctx.place_binding_type(&place.root)?;
    let Some(mut content) = root_ty.mut_value_type().cloned() else {
        return Ok(());
    };
    for step in &place.path {
        match step {
            Projection::Field { key, .. } => match field_of(&content, key) {
                Ok(field) => content = field.clone(),
                Err(_) => return Ok(()),
            },
            Projection::Index(key) => {
                if content.sum().is_some() {
                    return Err(LocatedInferError::new(
                        InferError::Unsupported(PRESENCE_NEEDED.to_string()),
                        key.node_id(),
                    ));
                }
                let Some((_, _, value)) = keyed_access_types(ctx.solver(), &content) else {
                    return Ok(());
                };
                content = value;
            }
        }
    }
    Ok(())
}

const PRESENCE_NEEDED: &str =
    "a path through a map entry needs a proof that the key is present in this map";

/// How a path from a mutable variable is accessed, which decides what its keys may select.
#[derive(Clone, Copy)]
pub(super) enum PathAccess {
    /// A write, whose terminal index may introduce a map entry.
    Write,
    /// A compound write, which reads the entry it replaces: its terminal index must be present.
    Compound,
    /// A loan, which selects only parts that exist.
    Loan,
    /// A written capability's region, whose terminal index may name an entry a write would
    /// introduce.
    Capability,
}

impl PathAccess {
    /// The access at a key of `label`, as a message names it.
    fn keyed(self, label: &Name) -> String {
        match self {
            Self::Write | Self::Compound => format!("keyed write `{label}[k] := …`"),
            Self::Loan => format!("keyed loan `&{label}[k]`"),
            Self::Capability => format!("written capability on `{label}[k]`"),
        }
    }

    /// The key of such an access, as a message names it.
    fn key_of(self, label: &Name) -> String {
        match self {
            Self::Write | Self::Compound => format!("keyed write key of `{label}`"),
            Self::Loan => format!("keyed loan key of `{label}`"),
            Self::Capability => format!("written capability key of `{label}`"),
        }
    }
}

/// Check the selected content type of a writable path. Each enclosing value must
/// permit replacement of the selected part. Only a terminal write may insert a map entry.
fn emit_place_path<C: Typing>(
    path: &mut [crate::ccl::place::Projection],
    content: &Type,
    root: &Name,
    access: PathAccess,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    use crate::ccl::place::Projection;
    let Some((step, rest)) = path.split_first_mut() else {
        return Ok(content.clone());
    };
    let at = match step {
        Projection::Field { occurrence, .. } => occurrence.id(),
        Projection::Index(key) => key.node_id(),
    };
    check_projected_container(content, at)?;
    let child = match step {
        Projection::Field { key, .. } => projected_field_type(content, root, key, at)?,
        Projection::Index(key) => {
            let key_ty = emit_value_read(key, ctx)?;
            projected_entry_type(content, &key_ty, root, access, rest.is_empty(), at, ctx)?
        }
    };
    emit_place_path(rest, &child, root, access, ctx)
}

pub(super) fn check_projected_container(
    content: &Type,
    at: NodeId,
) -> Result<(), LocatedInferError> {
    if matches!(content, Type::Refinement(..)) {
        return Err(LocatedInferError::new(
            InferError::Unsupported(
                "a projected access must preserve the containing value's refinement".to_string(),
            ),
            at,
        ));
    }
    Ok(())
}

pub(super) fn projected_field_type(
    content: &Type,
    root: &Name,
    key: &ProjKey,
    at: NodeId,
) -> Result<Type, LocatedInferError> {
    if matches!(content, Type::Infer(_) | Type::Hole) {
        return Err(LocatedInferError::new(
            InferError::Unsupported(format!(
                "projected access to `{root}` needs the product's type at this point — annotate its introduction"
            )),
            at,
        ));
    }
    if matches!(content, Type::DepTuple(..)) {
        return Err(LocatedInferError::new(
            InferError::Unsupported("a projected access must preserve the containing product's refinement or dependent field types".to_string()), at));
    }
    field_of(content, key).map_err(|(key, found)| {
        LocatedInferError::new(
            InferError::MissingField {
                key,
                found: Box::new(found),
                at: format!("access to `{root}`"),
            },
            at,
        )
    })
}

/// The type of the entry `key_ty` selects in `content`, the collection a path through `root`
/// reaches. Only a terminal write or written capability may name an entry the map lacks.
pub(super) fn projected_entry_type<C: Typing>(
    content: &Type,
    key_ty: &Type,
    root: &Name,
    access: PathAccess,
    terminal: bool,
    at: NodeId,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    let allow_missing = terminal && matches!(access, PathAccess::Write | PathAccess::Capability);
    if !allow_missing && content.sum().is_some() {
        return Err(LocatedInferError::new(
            InferError::Unsupported(PRESENCE_NEEDED.to_string()),
            at,
        ));
    }
    keyed_access_type(content, key_ty, root, access, ctx)
}

fn keyed_access_type<C: Typing>(
    collection: &Type,
    key_ty: &Type,
    label: &Name,
    access: PathAccess,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    if matches!(
        collection.peel_refinements(),
        Type::Fun {
            fun_kind: FunKind::Compute,
            ..
        }
    ) {
        return Err(ctx.raise(InferError::Unsupported(format!(
            "{} on a function: a function is written only whole, so no entry of it is a place",
            access.keyed(label)
        ))));
    }
    let (keys, binder, value) = keyed_access_types(ctx.solver(), collection)
        .ok_or_else(|| {
            if matches!(collection, Type::Infer(_) | Type::Hole) {
                return InferError::Unsupported(format!(
                    "{} needs the collection's type at this point, but `{}` is not resolved \
                     yet — annotate the introduction with its collection type",
                    access.keyed(label),
                    chl_type(collection)
                ));
            }
            not_a_keyed_access(collection, &access.keyed(label))
        })
        .map_err(|e| ctx.raise(e))?;
    // A **dependent** codomain has no write. The read discharges the key binder to the key
    // term and answers `Option` of the result; a write would have to state the obligation
    // on the value at a key the write itself is what makes present, and a `Mut(Map(𝐾, 𝑉))`
    // mutable variable holds a fixed `𝑉` besides, so no mutable variable reaches this.
    if let Some(binder) = binder.as_ref()
        && crate::ccl::subst::codomain_depends_on(binder, &value)
    {
        return Err(ctx.raise(InferError::Unsupported(format!(
            "{} on a collection whose values depend on the key: `{}`'s codomain names its \
             key binder, so the value written at one key is a different type from the value \
             written at another",
            access.keyed(label),
            chl_type(collection)
        ))));
    }
    // A write is `Unit`-valued, so nothing downstream would resolve a fresh variable
    // standing in for the value type; the obligation is stated here directly.
    // The instantiated domain of an abstract map is its declared key type.
    // An explicit domain is the set of existing keys. Inserting outside that
    // domain would change the collection's type.
    ctx.require_sub(key_ty, &keys, &|| access.key_of(label))?;
    Ok(value)
}

/// Describe a target that `keyed_access_types` could not expose.
/// This fallback does not define the supported dependent-lookup cases.
fn not_a_keyed_access(collection: &Type, what: &str) -> InferError {
    if matches!(collection, Type::Infer(_) | Type::Hole) {
        return InferError::Unsupported(format!(
            "{what} needs the collection's type at this point, but `{}` is not resolved \
             yet. Reaching a collection through a *parameter* is not supported yet — bind it \
             with `=` in the same scope, or iterate it instead",
            chl_type(collection)
        ));
    }
    if crate::ccl::subst::is_dependent(collection) {
        return InferError::Unsupported(format!(
            "{what} is not supported on a collection whose values depend on the key: `{}`'s \
             codomain names its key binder, so the answer at a key that is only *maybe* \
             present would have to be typed under the assumption that it is. Iterate the \
             collection instead, which binds each key to a group that is present by \
             construction",
            chl_type(collection)
        ));
    }
    InferError::ExpectedFunction {
        found: collection.clone(),
        at: format!("{what} target"),
    }
}

/// Expose a function's domain, key binder and codomain for keyed access.
/// A sum must begin with a `SubtypesOf(K)` witness; instantiate it at `K`.
/// Return the binder without discharging it: `Typing::keyed_value_at` owns that step.
/// This helper checks the function shape, not the function kind or runtime answer extent.
/// See `src/ccl/design/collections.md`, "The checked lookup `𝑐[𝑘]`".
fn keyed_access_types(
    solver: &mut Solver,
    collection: &Type,
) -> Option<(Type, Option<Name>, Type)> {
    let collection = collection.peel_refinements();
    let viewed = match collection.sum() {
        Some([witness, ..]) => {
            let crate::ccl::ty::TypeKind::SubtypesOf(key) = witness.type_kind() else {
                return None;
            };
            collection.instantiate_sum_in(solver, &key)
        }
        _ => collection.clone(),
    };
    let Type::Fun {
        binder,
        domain,
        codomain,
        ..
    } = &viewed
    else {
        return None;
    };
    // The binder rides out with the codomain rather than being applied here: whether the
    // discharge is computed or read back is the context's call. A codomain that names it in
    // neither reference form makes the discharge vacuous, so this needs no dependence test
    // of its own ([`crate::ccl::subst::discharge_codomain`]).
    Some((
        (**domain).clone(),
        binder.whole().cloned(),
        (**codomain).clone(),
    ))
}

/// Record an operator's single obligation and give back its result type, with the obligation
/// for the operator's node to hold.
///
/// The translation between the two halves of the contract: [`OperatorResult`] is what
/// the *operator* declares, [`Typing::require_trait`] speaks only of associations.
fn require_single_obligation<C: Typing>(
    ctx: &mut C,
    trait_: StdTrait,
    operator_node_id: NodeId,
    operand_types: &[&Type],
    operand_exprs: &[&Expr],
    result: &OperatorResult,
    at: &dyn Fn() -> String,
) -> Result<(Type, CallObligation), LocatedInferError> {
    let trait_ = ctx.std_trait(trait_);
    match result {
        OperatorResult::Associated(name, Some(refinement)) => ctx.require_trait_refined(
            trait_,
            operator_node_id,
            operand_types,
            operand_exprs,
            name.clone(),
            *refinement,
            at,
        ),
        OperatorResult::Associated(name, None) => {
            let (ty, obligation) = ctx.require_trait(
                trait_,
                operator_node_id,
                operand_types,
                Some(name.clone()),
                at,
            )?;
            let ty = ty.expect("an operator asking for an association gets its position back");
            Ok((ty, obligation))
        }
        OperatorResult::Fixed(base, refinement) => {
            let (_, obligation) =
                ctx.require_trait(trait_, operator_node_id, operand_types, None, at)?;
            let obligation = if obligation
                .get()
                .is_some_and(|check| check.discharged_admissibility(ctx.solver(), operand_types))
            {
                CallObligation::default()
            } else {
                obligation
            };
            let result = Type::Base(base.clone());
            let ty = refine_result(
                ctx.solver(),
                operator_node_id,
                *refinement,
                result,
                operand_exprs,
            );
            Ok((ty, obligation))
        }
    }
}

/// `result` refined by `refinement` applied to the operand terms, under a recording naming the
/// operator: the predicate copies the operand nodes.
fn refine_result(
    solver: &mut Solver,
    operator_node_id: NodeId,
    refinement: Option<crate::ccl::RefinementTemplate>,
    result: Type,
    operand_exprs: &[&Expr],
) -> Type {
    let Some(refinement) = refinement else {
        return result;
    };
    let _f = crate::ccl::provenance::enter(
        operator_node_id,
        "infer.refine_result",
        crate::ccl::provenance::Nature::Machinery,
    );
    let operands: Vec<crate::ccl::TypedExpr> =
        operand_exprs.iter().map(|e| (*e).duplicate()).collect();
    refinement.refine(solver, result, &operands)
}

/// Type the function of an application: a function position is a value position, so a
/// mutable variable mention there reads (`src/ccl/design/mutability.md`, "A mutable variable
/// read is an explicit operation"). Undereffed it meets the demand `fn_ty <: (x: d) ⇒
/// result` as a mismatch, the relation relating a mutable variable only to another.
fn emit_function<C: Typing>(function: &mut Expr, ctx: &mut C) -> Result<Type, LocatedInferError> {
    emit_value_read(function, ctx)
}

/// `domain`, a dependent tuple, read at `value`: the tuple whose component `𝑘` is read with each
/// earlier component at `value.𝑗`, the part a tuple built in place has in hand. Any other type is
/// unchanged. Mints the projections, so the caller opens a recording.
fn dep_tuple_at(solver: &mut Solver, domain: &Type, value: &Expr) -> Type {
    let distributed = domain.lets_distributed();
    let Type::DepTuple(components) = distributed.peel_refinements() else {
        return domain.clone();
    };
    let mut tuple = crate::ccl::ccl_utils::predicate_term(solver, value);
    tuple.ty = domain.clone();
    // A tuple built in place has its components in hand; any other is read by projection.
    let part = |j: usize| match &tuple.node {
        TypedExprNode::Tuple(parts) if parts.len() == components.len() => {
            parts[j].clone_preserving_ids()
        }
        _ => Expr::projection_of(&tuple, j),
    };
    let opened: Vec<Type> = (0..components.len())
        .map(|k| {
            domain
                .component_type_in(solver, k, |j, _| part(j))
                .expect("a component of the dependent tuple")
        })
        .collect();
    Type::tuple(opened)
}

/// Whether `value` is a tuple built in place, under the `let`s A-normalization puts around it
/// to name its parts.
fn built_tuple(value: &Expr) -> bool {
    match &value.node {
        TypedExprNode::Tuple(_) => true,
        TypedExprNode::Let { body, .. } => built_tuple(body),
        _ => false,
    }
}

/// The argument list `argument` is ([`TypedExprNode::Arguments`]), under the `let`s
/// A-normalization puts around a call's argument to name its operands, with its length. A check
/// meets every list as the tuple inference rewrote it to (`erased`), whose components pass to
/// the callee's parameters alike.
fn argument_tuple(argument: &Expr, erased: bool) -> Option<(NodeId, usize)> {
    match &argument.node {
        TypedExprNode::Arguments(components) => Some((argument.node_id(), components.len())),
        TypedExprNode::Tuple(components) if erased => Some((argument.node_id(), components.len())),
        TypedExprNode::Let { body, .. } => argument_tuple(body, erased),
        _ => None,
    }
}

/// The types of the `width` parameters a domain `param` is the product of, when it is one
/// (`Type::params_domain`). A dependent tuple's components read the ones before them by
/// index, which a by-reference test of their head does not open.
fn param_components(param: &Type, width: usize) -> Option<Vec<Type>> {
    match param.lets_distributed().peel_refinements() {
        Type::Tuple(ts) if ts.len() == width => Some(ts.clone()),
        Type::DepTuple(cs) if cs.len() == width => {
            Some(cs.iter().map(|(_, t)| t.clone()).collect())
        }
        _ => None,
    }
}

pub(super) fn emit_binop<C: Typing>(
    operator_node_id: NodeId,
    op: BinOpKind,
    left: &mut Expr,
    right: &mut Expr,
    sig: &OpSignature,
    ctx: &mut C,
) -> Result<(Type, CallObligation), LocatedInferError> {
    let left_ty = emit_value_read(left, ctx)?;
    let right_ty = emit_value_read(right, ctx)?;
    let at = || crate::ccl::chl_print::chl_operator(&op);
    match sig {
        OpSignature::Scheme(scheme, refinement) => {
            let result = apply_operator_scheme(ctx, scheme, &[&left_ty, &right_ty], &at)?;
            let ty = refine_result(
                ctx.solver(),
                operator_node_id,
                *refinement,
                result,
                &[left, right],
            );
            Ok((ty, CallObligation::default()))
        }
        OpSignature::SingleObligation { trait_, result } => require_single_obligation(
            ctx,
            *trait_,
            operator_node_id,
            &[&left_ty, &right_ty],
            &[left, right],
            result,
            &at,
        ),
    }
}

pub(super) fn emit_unary<C: Typing>(
    op: UnaryOpKind,
    inner: &mut Expr,
    operator_node_id: NodeId,
    sig: &OpSignature,
    ctx: &mut C,
) -> Result<(Type, CallObligation), LocatedInferError> {
    let inner_ty = emit_value_read(inner, ctx)?;
    let at = || match op {
        UnaryOpKind::Neg => "`-`".to_string(),
        UnaryOpKind::Not => "`not`".to_string(),
        UnaryOpKind::NotRefined => "`^not`".to_string(),
    };
    match sig {
        OpSignature::Scheme(scheme, refinement) => {
            let result = apply_operator_scheme(ctx, scheme, &[&inner_ty], &at)?;
            let ty = refine_result(
                ctx.solver(),
                operator_node_id,
                *refinement,
                result,
                &[inner],
            );
            Ok((ty, CallObligation::default()))
        }
        OpSignature::SingleObligation { trait_, result } => require_single_obligation(
            ctx,
            *trait_,
            operator_node_id,
            &[&inner_ty],
            &[inner],
            result,
            &at,
        ),
    }
}

/// Tuple literal: each element type becomes a positional product field.
pub(super) fn emit_tuple<C: Typing>(
    elts: &mut [Expr],
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    let mut fields = BTreeMap::new();
    for (i, e) in elts.iter_mut().enumerate() {
        // Product fields store values read through either history kind. A call's argument
        // tuple is the one product a component may be a borrowed place in, which passes as
        // itself.
        let field = if matches!(e.node, TypedExprNode::Borrow(_)) {
            ctx.subexpr(e)?
        } else {
            emit_value_read(e, ctx)?
        };
        fields.insert(FieldKey::Index(i), field);
    }
    Ok(product(fields))
}

/// Record literal: each field value type becomes a named product field.
pub(super) fn emit_record<C: Typing>(
    fs: &mut [RecordEntry],
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    let mut fields = BTreeMap::new();
    for entry in fs.iter_mut() {
        // Deref a bare mutable read to its value, as in `emit_tuple`: the field
        // takes the dereferenced type so no `Mut` appears in the record type.
        let field = emit_value_read(&mut entry.value, ctx)?;
        fields.insert(FieldKey::Name(entry.label.clone()), field);
    }
    Ok(product(fields))
}

/// `expr; body`: the statement's value is discarded (but still inferred for
/// its constraints/side-types); the node takes the body's type.
pub(super) fn emit_expr_stmt<C: Typing>(
    e: &mut Expr,
    body: &mut Expr,
    statement: NodeId,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    ctx.in_statement(e.node_id(), |ctx| {
        // A failed statement is recovered from: its value is discarded either way, and the
        // method calls it deferred report nothing.
        let reads_before = ctx.poisoned_reads();
        if matches!(e.node, TypedExprNode::Error) {
            ctx.stand_in();
        } else {
            ctx.open_method_calls();
            let emitted = ctx.statement(statement, |ctx| ctx.subexpr(e));
            ctx.close_method_calls(if emitted.is_ok() {
                MethodCallsEnd::Monomorphic
            } else {
                MethodCallsEnd::Failed
            });
            if let Err(error) = emitted {
                ctx.recover(error, reads_before)?;
            }
        }
        Ok(())
    })?;
    // A statement continuation produces a value read.
    emit_value_read(body, ctx)
}

/// Type a `Defer` node: a fresh feed place. `let d = Defer in body` binds
/// `d : Feed(ρ)`, with `ρ` accumulating the channel's eventual type from
/// the feeds/defines targeting `d` and discharging into the reads of `d`.
///
/// A bare `Defer` RHS is never generalized (`should_generalize` requires a
/// lambda RHS), so every use of the binding shares one place — feeds and
/// reads of the same defer meet in one `ρ`. A defer minted *inside* a
/// generalized function body (`λn → let x = Defer in …`) generalizes with
/// the function and instantiates a fresh `ρ` per call site — exactly the
/// "fresh defer per call" semantics the channelization float gives it.
pub(super) fn emit_defer<C: Typing>(ctx: &mut C) -> Type {
    // A feed channel is a non-causal history `domain ⤇ value`: fresh vars for
    // both. The `value` accumulates the fed element type. The `domain` is a
    // placeholder here — for a `let d = Defer` (the only shape lowering emits)
    // [`emit_let`] immediately replaces it with the rigid nominal `ChanDom(d)`
    // naming the defer binder, so every consumer types concretely against that
    // name (no `Infer` channel-domain residue) and `channelize` erases it to
    // the concrete channel domain by substitution.
    Type::feed(ctx.fresh(), ctx.fresh())
}

/// Read a state reference in a value position. Mutable variables yield their
/// current value; Feeds yield their collection. Non-reference values retain
/// their refinements. Both history kinds use the same rule and call sites.
pub(super) fn read_through(ty: &Type) -> Type {
    ty.read_value_type().clone()
}

/// Type a value position using the common history read. Writable argument positions
/// and write targets preserve references; subtype constraints never perform the read. A
/// mutable variable `e` names is read, which its mention records ([`Typing::subexpr_reading`]).
fn emit_value_read<C: Typing>(e: &mut Expr, ctx: &mut C) -> Result<Type, LocatedInferError> {
    let ty = ctx.subexpr_reading(e, true)?;
    Ok(ctx.read_value_type(&ty))
}

/// A feed into `target` as a diagnostic names it: by the target's name, or as
/// `this feed` for a target the compiler minted, a generator's result.
fn feed_role(target: &Name) -> String {
    match target.source_spelling() {
        Some(name) => format!("a feed to `{name}`"),
        None => "this feed".to_string(),
    }
}

/// Type a `Feed { name, value }`: the fed value contributes one element to
/// the target place's channel; the feed expression itself is `Unit` (it is
/// statement-positioned — channelize extracts the value into a channel and
/// leaves `Unit` residue).
///
/// The contribution is `Fun(fresh δ, value_ty)`, constrained into the target
/// place whose domain is the rigid `ChanDom(d)` — so `δ` pins to that name
/// rather than a free `Infer`, and `channelize` erases `ChanDom(d)` to the
/// concrete channel domain (a source domain, or a `Variant` union of feed
/// sites) by substitution.
pub(super) fn emit_feed(
    target: &Name,
    target_ty: &Type,
    value: &mut Expr,
    row: &mut Type,
    label: &str,
    ctx: &mut InferCtx,
) -> Result<Type, LocatedInferError> {
    // A feed payload is a *value* (`Mut` never appears in a feed payload — the
    // discipline forbids it), so a mutable variable mention here reads.
    //
    // Dereffing at the emitting rule is what makes that work at all, and this is the
    // site that shows why no later fixup could: the payload is wrapped into a `Fun`
    // codomain, and two contributions to one channel become `Fun` lower bounds that
    // are *joined* (codomains lub'd) rather than constrained against a demand. There
    // is no demand for a place to be reconciled against — an undereferenced
    // `Mut(V, D)` would simply collide with a plain-`V` feed to the same channel.
    let value_ty = emit_value_read(value, ctx)?;
    let channel = feed_channel(target, target_ty, label, ctx)?;
    *row = ctx.feed_row(target, &value_ty, &channel);
    ctx.require_feed(target, &value_ty, &channel, &|| label.to_string())?;
    Ok(prim(BaseType::Unit))
}

/// Type a `Define { name, value }`: the defined value *is* the place's
/// eventual payload (`x <<= v` sets the whole channel); the define
/// expression itself is `Unit`, like `Feed`.
pub(super) fn emit_define(
    target: &Name,
    target_ty: &Type,
    value: &mut Expr,
    label: &str,
    ctx: &mut InferCtx,
) -> Result<Type, LocatedInferError> {
    let value_ty = emit_value_read(value, ctx)?;
    constrain_into_feed(target, target_ty, &value_ty, label, ctx)
}

/// Land `payload_sub` inside the feed place `target_ty`, returning `Unit`
/// (the type of the feed/define expression itself).
fn constrain_into_feed(
    target: &Name,
    target_ty: &Type,
    payload_sub: &Type,
    label: &str,
    ctx: &mut InferCtx,
) -> Result<Type, LocatedInferError> {
    let channel = feed_channel(target, target_ty, label, ctx)?;
    ctx.require_contribution(target, payload_sub, &channel, &|| label.to_string())?;
    Ok(prim(BaseType::Unit))
}

/// The channel a feed or define into a place of type `target_ty` flows into: the history's
/// data function `domain ⤇ value`, its read view. A **data** function, so a collection defined
/// into it meets a collection.
///
/// A declaration or annotated parameter supplies its contract, including its key binder.
/// A write cannot infer Feed capability for an unresolved ordinary parameter.
fn feed_channel(
    target: &Name,
    target_ty: &Type,
    label: &str,
    ctx: &mut InferCtx,
) -> Result<Type, LocatedInferError> {
    if target_ty.as_feed().is_some() {
        return Ok(target_ty.read_view().into_owned());
    }
    let error = if matches!(target_ty.former(), Type::Infer(_)) {
        InferError::Place {
            name: target.base().to_string(),
            defect: crate::ccl::infer::PlaceDefect::FeedTargetNotAPlace,
        }
    } else {
        let required = Type::feed(ctx.fresh(), ctx.fresh());
        super::map_constrain_err(
            &mut ctx.solver,
            super::solver::ConstrainError::NotAFeed {
                found: Box::new(target_ty.clone()),
                required: Box::new(required),
            },
            &format!("the target of {label}"),
        )
    };
    Err(ctx.raise(error))
}

pub(super) fn emit_copair<C: Typing>(
    exprs: &mut [Expr],
    recorded: &Type,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    // Copair: the result is a collection (a function from index
    // to element) whose *domain* is tagged and whose *codomain* is the
    // join of branch codomains.
    //
    // The domain is a `Variant({_0: …, _1: …, …})` because the union
    // genuinely discriminates at runtime — `UnionOperator`
    // (`src/interpreter/operator_conversion.rs`) must know which operand
    // to dispatch to. Surface `a ++ b ++ c` flattens to a single N-ary
    // node at construction (see `TypedExpr::copair`), so we
    // emit one flat N-tag variant rather than the nested binary variants
    // of the pre-flattening design.
    //
    // The codomain is a single fresh var with every branch codomain as a
    // lower bound (a join), not a Variant. Once the union has dispatched
    // on the input tag, the runtime presents one combined output stream
    // regardless of which branch produced an element, so the codomain
    // carries no useful tag information. Encoding it as a join lets
    // `coalesce_compact` dedupe matching atoms (homogeneous unions like
    // `[1] ++ [2]` collapse to the common element type — consumers like
    // `Sum` then constrain the join `<: Int` directly) and surface
    // `IncompatibleBounds` on genuinely heterogeneous branches (the right
    // answer until traits / proper union elimination land).
    //
    // The domain tags are anonymous `FieldKey::Index` positions (the
    // dual of a tuple): operand `i` contributes tag `Index(i)`. These are
    // distinct from source-level `FieldKey::Name` tags, so a user variant
    // can never collide with a collection-union tag, and `Type::Display`
    // flattens all-`Index` variants back to a bare `A | B | C`.
    //
    // A channel fed from several places is a copairing channelize builds, after inference,
    // with each operand tagged by its feed's site (`crate::ccl::site`). It records those tags
    // on the node's type, and they stand.
    let recorded_tags = crate::ccl::site::channel_tags(recorded, exprs.len());
    let cod_var = ctx.fresh_join();
    let mut tags = BTreeMap::new();
    for (i, e) in exprs.iter_mut().enumerate() {
        let ty = emit_value_read(e, ctx)?;
        let (kind, mut dom, cod) = ctx.as_collection(&ty, &|| "an operand of `++`".to_string())?;
        // The tagged domain outlives the collection's witness binders. Read
        // its keys through the value, after constraining the collection itself.
        if let Some(kind @ (FunKind::Var(_) | FunKind::Data(Some(_)))) = kind {
            let term = crate::ccl::ty::HeldTerm::new(crate::ccl::ccl_utils::predicate_term(
                ctx.solver(),
                e,
            ));
            dom = crate::ccl::subst::Subst::id()
                .project_witnesses_through(ctx.solver(), &kind, &term)
                .apply_domain(ctx.solver(), &kind, &dom);
        }
        // The codomain left this element's Σ behind, so the edge carries it.
        let binders = ty.sum_binders();
        ctx.record_join_operand(
            &cod_var,
            &cod,
            join_operand_has_witness_context(&cod, &binders),
        );
        ctx.require_sub_under(&cod, &binders, &cod_var, &[], &|| {
            "Copair codomain".to_string()
        })?;
        let tag = recorded_tags
            .as_ref()
            .map_or(FieldKey::Index(i), |tags| tags[i].clone());
        tags.insert(tag, dom);
    }
    let dom_variant = variant_type(tags);
    // `++` produces a collection — a **data** function over the tagged union of
    // its operands' domains.
    Ok(Type::data_fun(dom_variant, ctx.join_result(cod_var)))
}

fn join_operand_has_witness_context(ty: &Type, witnesses: &[crate::ccl::ty::Witness]) -> bool {
    !witnesses.is_empty() && crate::ccl::ty::has_free_witness_ref(ty, &[])
}

/// Disjoint join: every operand is a partial collection over the **same** domain,
/// so the result lives on that domain rather than on a coproduct of them.
///
/// The dual of [`emit_copair`], and the difference is the whole point of
/// the two nodes: copairing takes operands over *distinct* index sets and tags them
/// apart, so its domain is `Variant({Index(i): dᵢ})`; a disjoint join takes operands
/// over *one* index set and merges them, so its domain is that set. Definedness
/// differs too — a join requires the operands' domains to be disjoint, which no type
/// records, so it is checked where it is relied on (`flat_merge`).
pub(super) fn emit_disjoint_join<C: Typing>(
    exprs: &mut [Expr],
    recorded: &Type,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    assert!(
        !exprs.is_empty(),
        "DisjointJoin requires at least one operand"
    );
    // A join whose value reads its input is dependent, as the lambda it eliminates was, and
    // the type lambda elimination stamped names that lambda's binder. Each arm's codomain is
    // opened at that one name and related under it, so the joined codomain is minted where
    // the binder is in scope.
    let binder = match recorded.former() {
        Type::Fun {
            binder: FunBinder::Whole(b),
            ..
        } => Some(b.clone()),
        _ => None,
    };
    let dom_var = ctx.fresh_join();
    // Every arm is reached with the join's input, which instantiates a generalized type, as a
    // chain's input does at its head (`compose_chain`).
    let incoming = recorded.domain();
    let mut codomains: Vec<(Type, Vec<crate::ccl::ty::Witness>)> = Vec::new();
    for e in exprs.iter_mut() {
        let ty = emit_value_read(e, ctx)?;
        let ty = match &incoming {
            Some(input) => ctx.instantiate_generalized(&ty, input),
            None => ty,
        };
        let ty = ctx.open_generic(ty);
        let (dom, cod) = ctx.as_function(&ty, &|| "this expression".to_string())?;
        // One shared domain: each operand's domain flows into the same variable, so
        // operands over genuinely different index sets are a type error here rather
        // than being silently tagged apart.
        // Both parts left this element's Σ behind, so both edges carry it.
        let binders = ty.sum_binders();
        ctx.record_join_operand(
            &dom_var,
            &dom,
            join_operand_has_witness_context(&dom, &binders),
        );
        ctx.require_sub_under(&dom, &binders, &dom_var, &[], &|| {
            "DisjointJoin domain".to_string()
        })?;
        let cod = match &binder {
            Some(b) if crate::ccl::subst::references_enclosing_function(&cod) => {
                crate::ccl::subst::open_pi_binder_in(
                    ctx.solver(),
                    &crate::ccl::subst::Mapping::Rename(b.clone()),
                    &dom,
                    &cod,
                    crate::ccl::Ids::Fresh,
                )
            }
            _ => cod,
        };
        codomains.push((cod, binders));
    }
    let relate = |ctx: &mut C| {
        let cod_var = ctx.fresh_join();
        for (cod, binders) in &codomains {
            ctx.record_join_operand(
                &cod_var,
                cod,
                join_operand_has_witness_context(cod, binders),
            );
            ctx.require_sub_under(cod, binders, &cod_var, &[], &|| {
                "DisjointJoin codomain".to_string()
            })?;
        }
        Ok(ctx.join_result(cod_var))
    };
    let dom_var = ctx.join_result(dom_var);
    let cod_var = match &binder {
        Some(b) => ctx.scoped(b, &dom_var, relate)?,
        None => relate(ctx)?,
    };
    // The kind rides the node's own function type, as at every other rebuilt shape
    // (`emit_compose`). Only `lambda_elim` mints a `DisjointJoin` — it is the
    // point-free form of a value-`Case` fan-out — so the type it stamped is the
    // eliminated lambda's, and reconstructing a kind here instead would let this
    // rule disagree with the pass that built the node. A join with no function type to
    // read is a collection: the node *is* the merged map.
    let fun_kind = recorded.fun_kind().cloned().unwrap_or(FunKind::Data(None));
    Ok(ctx.requantify_opened(Type::Fun {
        binder: binder.into(),
        fun_kind,
        domain: Box::new(dom_var),
        codomain: Box::new(cod_var),
        capabilities: crate::ccl::capabilities::Capabilities::none(),
    }))
}

/// Aggregate (`Sum`, `Max`): the scheme is the full operator type
/// `(α → γ) → γ`, applied directly to the input collection (function). The
/// scheme's own domain shape enforces that the input is a function and folds
/// its codomain.
pub(super) fn emit_aggregate<C: Typing>(
    input: &mut Expr,
    operator_node_id: NodeId,
    scheme: &PolyScheme,
    kind: AggregateKind,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    let input_ty = emit_value_read(input, ctx)?;
    let at = || match kind {
        AggregateKind::Sum | AggregateKind::Max | AggregateKind::Min => {
            format!("`{}`", crate::ccl::Builtin::for_aggregate(kind).name())
        }
        AggregateKind::Drain | AggregateKind::Sole => "this expression".to_string(),
    };
    let result = apply_operator_scheme(ctx, scheme, &[&input_ty], &at)?;
    // `max` and `min` return an element of what they consume, so the scheme already gives it a
    // type; what the scheme cannot say is that the elements must be *orderable*
    // against each other, `Orderable(γ, γ)` (`docs/chl-spec.md`, "Trait
    // requirements"). That is a pure requirement: `Orderable` associates nothing, and
    // the result type stays the scheme's.
    if kind == AggregateKind::Max || kind == AggregateKind::Min {
        ctx.require_trait(
            ctx.std_trait(StdTrait::Orderable),
            operator_node_id,
            &[&result, &result],
            None,
            &at,
        )?;
    }
    Ok(result)
}

/// Run `f` with the binder of each of `lets` in scope, outermost first, each at its
/// definition's type: a term a type `let` is around reads them as it reads a term's binder.
fn under_type_lets<C: Typing, R>(
    lets: &[crate::ccl::ty::TypeLet],
    ctx: &mut C,
    f: impl FnOnce(&mut C) -> R,
) -> R {
    match lets.split_first() {
        None => f(ctx),
        Some((l, rest)) => ctx.scoped_type_let(l, |ctx| under_type_lets(rest, ctx, f)),
    }
}

/// Emit/check a `let`, returning the body type.
///
/// A genuinely-polymorphic function definition ([`Typing::is_generalizable`])
/// is generalized so each `Var` use instantiates a fresh copy; the coalesce
/// walk later specializes the definition per distinct use instantiation
/// ([`specialize_use`](super::solve::specialize_use)). Everything else is bound
/// monomorphically and shared (the pre-let-poly behavior). Generalization
/// carries no use-count or generator condition — see
/// [`should_generalize`](super::context::should_generalize).
///
/// A position reading the `let`'s value reads its body, which carries that value.
pub(super) fn emit_let<C: Typing>(
    binding: &mut TypedBinding,
    bound_expr: &mut Expr,
    body: &mut Expr,
    reads: bool,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    let recoveries_before = ctx.recoveries();
    // The binder copies the read selection the right-hand side yields (`super::selection`).
    ctx.take_selection_from(bound_expr.node_id());
    let definition = emit_let_definition(binding, bound_expr, Some(body), ctx);
    let selection = ctx.taken_selection();
    let (scheme, defined) = definition?;
    ctx.note_binding(&binding.name, &bound_expr.ty, bound_expr.node_id());
    // An annotation states what the binding's type is, which other modules see.
    if binding.user_annotation.is_some() {
        ctx.note_binding(&binding.name, &binding.ty, bound_expr.node_id());
    }
    // A right-hand side holding a statement recovered from has untyped nodes, so, like one
    // that did not type, it has no value to discharge.
    let defined = defined && ctx.recoveries() == recoveries_before;
    let declares_feed = matches!(bound_expr.node, TypedExprNode::Defer);
    let body_ty = ctx.scoped_let(binding, defined.then_some(&*bound_expr), scheme, |ctx| {
        if declares_feed {
            ctx.declare_feed(&binding.name, &binding.ty, bound_expr.node_id());
        }
        ctx.with_read_copy(binding, selection, |ctx| ctx.subexpr_reading(body, reads))
    })?;
    // Lifting the body type out of the binder's scope must close it over the
    // binding (design §6.2) — see [`Typing::close_let_type`] for the per-mode
    // story.
    Ok(ctx.close_let_type(binding, bound_expr, body_ty))
}

/// [`emit_let`]'s definition: emit the right-hand side, reconcile the binding's annotation,
/// and decide the scheme it is bound at. Returns the scheme and whether the right-hand side
/// typed. `body` is the `let`'s body, absent for a member of an `impl` or `instance` block,
/// which binds a function.
fn emit_let_definition<C: Typing>(
    binding: &mut TypedBinding,
    bound_expr: &mut Expr,
    body: Option<&Expr>,
    ctx: &mut C,
) -> Result<(LetScheme, bool), LocatedInferError> {
    if let Some(annotation) = &mut binding.user_annotation {
        ctx.freshen_written_binders(&mut annotation.ty);
    }
    ctx.retain_definition(binding, bound_expr);
    let at = bound_expr.node_id();
    ctx.in_statement(at, |ctx| {
        ctx.check_definition_requirements(|ctx| {
            emit_let_definition_inner(binding, bound_expr, body, ctx)
        })
    })
}

fn emit_let_definition_inner<C: Typing>(
    binding: &mut TypedBinding,
    bound_expr: &mut Expr,
    body: Option<&Expr>,
    ctx: &mut C,
) -> Result<(LetScheme, bool), LocatedInferError> {
    let reads_before = ctx.poisoned_reads();
    let recoveries_before = ctx.recoveries();
    // Emit the RHS at a deeper level so its locally-minted variables can be
    // generalized at the binding site (`scoped_let`). A polymorphic annotation is
    // opened at that level first, so its type parameters sit with the right-hand
    // side's own variables and are quantified with them.
    let poly = match binding.annotation_ty() {
        Some(Type::Poly(poly)) => Some(std::rc::Rc::clone(poly)),
        _ => None,
    };
    // The `Poly` stays open through the annotation's reconcile, which normalizes
    // the parameters the annotation names, and is closed on every path out. So are the
    // method calls the right-hand side defers.
    ctx.open_method_calls();
    let links_before = ctx.pending_effect_links();
    let bound = emit_let_bound(
        binding,
        bound_expr,
        body,
        poly.as_deref(),
        reads_before,
        ctx,
    );
    let bound = if let Some(poly) = &poly {
        let complete = bound.is_ok() && ctx.recoveries() == recoveries_before;
        let closed = ctx
            .close_poly(poly, complete)
            .map_err(|error| ctx.ascription_error(bound_expr, binding, error));
        bound.and_then(|bound| closed.map(|()| bound))
    } else {
        bound
    };
    let LetBound {
        written,
        ty: scheme_ty,
        opened,
        defined,
        mut poisoned,
    } = bound.inspect_err(|_| {
        ctx.close_method_calls(MethodCallsEnd::Failed);
    })?;
    // The annotation is the `Poly` opened from here on, over the completed body: its
    // parameters and `requires` clause are this binding's own, which its scheme
    // states to each use (`scoped_let`) and the coalesce walk assumes while it checks
    // the definition alone.
    if let Some(opened) = opened
        && let Some(annotation) = &mut binding.user_annotation
    {
        annotation.ty = Type::Poly(std::rc::Rc::new(PolyType {
            body: scheme_ty.clone(),
            ..opened
        }));
    }
    // The binder slot records the type the variable is *bound at*, not its
    // initializer's type — an exact annotation binds at the annotation, not at
    // what flowed in. Writing it here, for coalesce to resolve in place, is the same
    // binder-slot discipline `emit_lambda` uses for `param.ty` and `emit_letrec`
    // for its declared types; `let` was the one binder whose slot was
    // reconstructed from its RHS afterwards instead, which is what forced the
    // mutability checks to read `user_annotation` as a proxy for it.
    binding.ty = scheme_ty.clone();
    // A stand-in for a polymorphic member of a Module-typed parameter is
    // generalized at its polymorphic annotation, as a function definition is:
    // each use's copy takes that use's instance. Unannotated, it stays one type,
    // which all its uses settle.
    let generalize = ctx.is_generalizable(bound_expr)
        || (poly.is_some() && matches!(bound_expr.node, TypedExprNode::Abstract));
    // A method call waiting for a receiver's type that the scheme quantifies is refused:
    // each use instantiates its own copy, and a use choosing the method would make the
    // definition polymorphic over every type declaring it, which is a trait's job
    // (`docs/chl-spec.md`, "Associated functions and methods").
    let end = match (defined, generalize) {
        (false, _) => MethodCallsEnd::Failed,
        (true, true) => MethodCallsEnd::Generalized,
        (true, false) => MethodCallsEnd::Monomorphic,
    };
    for error in ctx.close_method_calls(end) {
        ctx.recover(error, reads_before)?;
        poisoned = true;
    }
    // Lowering refuses a polymorphic annotation on a call or a collection; a name
    // of a monomorphic binding is known only here. A failed right-hand side names
    // nothing, so it is not asked.
    if defined && poly.is_some() && !generalize {
        let error = ctx.raise(InferError::MonomorphicPolyBinding {
            name: binding.name.base().to_string(),
        });
        ctx.recover(error, reads_before)?;
        poisoned = true;
    }
    let scheme = if poisoned {
        LetScheme::Poisoned
    } else if !defined || generalize {
        LetScheme::Generalized {
            written,
            joins: Vec::new(),
            subtypes: Vec::new(),
        }
    } else {
        LetScheme::Monomorphic
    };
    if defined && generalize {
        ctx.settle_effect_links_since(links_before, &scheme_ty);
        ctx.note_definition(&scheme_ty, bound_expr);
    }
    Ok((scheme, defined))
}

/// Emit a [`DefGroup`](TypedExprNode::DefGroup), the functions of an `impl` or `instance`
/// block, and rewrite it into the `Let`s it means (`src/ccl/design/nominal-types.md`,
/// "Associated functions"). Returns the node replacing the group and its type.
///
/// Each member is a `let`'s definition, emitted at the group's position and bound in the
/// group's scope. The members are emitted in source order, except that a reference to one
/// not yet emitted emits it first ([`emit_group_member_for`]), from wherever the reference
/// stands. So each member is bound before the members whose definitions name it, which is
/// the order of the `Let`s the group becomes. Which function a method call names is decided
/// as its call is emitted, so this is the order of the calls the program makes; a call
/// waiting for its receiver's type names its function once that type selects it
/// ([`instantiate_selected_methods`]).
fn emit_def_group(
    group_id: NodeId,
    bindings: Vec<(TypedBinding, Expr)>,
    mut body: Expr,
    ctx: &mut InferCtx,
) -> (TypedExprNode, Result<Type, LocatedInferError>) {
    use super::context::GroupMember;
    let members = bindings
        .into_iter()
        .map(|(binding, def)| GroupMember {
            binding,
            def: Some(def),
        })
        .collect::<Vec<_>>();
    let n = members.len();
    let entry = ctx.open_group(members);
    let g = ctx.groups.len() - 1;
    let emitted = (0..n)
        .try_for_each(|at| {
            if ctx.groups[g].done.contains(&at) {
                return Ok(());
            }
            emit_group_member(g, at, ctx)
        })
        .and_then(|()| ctx.subexpr(&mut body));
    let group = ctx.close_group(entry);
    let mut members: Vec<Option<GroupMember>> = group.members.into_iter().map(Some).collect();
    let body_ty = match emitted {
        Ok(ty) => ty,
        // The walk ends here; the tree is reported against as it stood.
        Err(error) => {
            let bindings = members
                .into_iter()
                .map(|m| {
                    let m = m.expect("each member once");
                    (m.binding, m.def.expect("no member is under emission"))
                })
                .collect();
            return (
                TypedExprNode::DefGroup {
                    bindings,
                    body: Box::new(body),
                },
                Err(error),
            );
        }
    };
    // Each `Let`'s type is its body's closed over its binder, innermost first, with the
    // telescope holding the members bound outside it, as nested `let`s have.
    let order = group.done;
    let telescopes: Vec<_> = order
        .iter()
        .scan(ctx.telescope.clone(), |t, &at| {
            let outside = t.clone();
            *t = t.extended(
                members[at]
                    .as_ref()
                    .expect("each member once")
                    .binding
                    .name
                    .clone(),
            );
            Some(outside)
        })
        .collect();
    let _recording = crate::ccl::provenance::enter(
        group_id,
        "infer.def_group",
        crate::ccl::provenance::Nature::Machinery,
    );
    assert!(
        !order.is_empty(),
        "an `impl` or `instance` block declares a function"
    );
    let mut acc = body;
    let mut acc_ty = body_ty;
    for (k, &at) in order.iter().enumerate().rev() {
        let m = members[at].take().expect("each member once");
        let def = m.def.expect("an emitted member has its definition");
        let saved = std::mem::replace(&mut ctx.telescope, telescopes[k].clone());
        acc_ty = ctx.close_let_type(&m.binding, &def, acc_ty);
        ctx.telescope = saved;
        let node = TypedExprNode::Let {
            binding: m.binding,
            bound_expr: Box::new(def),
            body: Box::new(acc),
        };
        if k == 0 {
            return (node, Ok(acc_ty));
        }
        acc = Expr::new(node).with_ty(acc_ty.clone());
    }
    unreachable!("the outermost `Let` is returned")
}

/// Emit member `at` of group `g` and bind it in the group's scope.
fn emit_group_member(g: usize, at: usize, ctx: &mut InferCtx) -> Result<(), LocatedInferError> {
    let member = &mut ctx.groups[g].members[at];
    // The member's binder is written back where it stands, not duplicated.
    let mut binding = member.binding.clone_preserving_ids();
    let mut def = member.def.take().expect("a member is emitted once");
    ctx.groups[g].in_progress.push(at);
    // The definition is the node that binds the member, as a `let` is for a `let`: its rule
    // blames what the binding raises.
    let prev = ctx.enter_node(def.node_id());
    let result = ctx.at_group(g, |ctx| {
        let recoveries_before = ctx.recoveries();
        let (scheme, defined) = emit_let_definition(&mut binding, &mut def, None, ctx)?;
        // A definition holding a statement recovered from has untyped nodes, so nothing is
        // discharged or closed over it, as for a `let` ([`emit_let`]).
        let defined = defined && ctx.recoveries() == recoveries_before;
        ctx.bind_group_member(g, &binding, defined.then_some(&def), scheme);
        Ok(())
    });
    ctx.leave_node(prev);
    let group = &mut ctx.groups[g];
    group.in_progress.pop();
    let member = &mut group.members[at];
    member.binding = binding;
    member.def = Some(def);
    // Emitted once either way: a definition that failed is not emitted again by a later
    // reference, whose statement may have recovered from the failure.
    group.done.push(at);
    result
}

/// Before a reference to `name` is resolved: when `name` is a member of an open group that
/// is not yet emitted, emit it, so the reference finds it bound. A member under emission is
/// a cycle, which no definition reaches (`docs/chl-spec.md`, "Associated functions and
/// methods").
fn emit_group_member_for(name: &Name, ctx: &mut InferCtx) -> Result<(), LocatedInferError> {
    match group_member_state(name, ctx) {
        Some(MemberState::Pending(g, at)) => emit_group_member(g, at, ctx),
        Some(MemberState::InProgress(names)) => {
            Err(ctx.raise(InferError::DefinitionCycle { names }))
        }
        Some(MemberState::Done) | None => Ok(()),
    }
}

/// Where a member of an open group stands in its group's emission.
enum MemberState {
    /// Not emitted yet: the member `at` of the open group `g`.
    Pending(usize, usize),
    /// Under emission, so a reference to it is a cycle through the members named.
    InProgress(Vec<String>),
    /// Emitted.
    Done,
}

/// Where `name` stands in its group's emission, if it is a member of an open group.
fn group_member_state(name: &Name, ctx: &InferCtx) -> Option<MemberState> {
    let (g, at) = ctx.groups.iter().enumerate().rev().find_map(|(g, group)| {
        let at = group.members.iter().position(|m| m.binding.name == *name)?;
        Some((g, at))
    })?;
    let group = &ctx.groups[g];
    if group.done.contains(&at) {
        return Some(MemberState::Done);
    }
    if let Some(from) = group.in_progress.iter().position(|&m| m == at) {
        let names = group.in_progress[from..]
            .iter()
            .map(|&m| group.members[m].binding.name.base().to_string())
            .collect();
        return Some(MemberState::InProgress(names));
    }
    Some(MemberState::Pending(g, at))
}

/// What [`emit_let_bound`] binds a `let` at.
struct LetBound {
    /// The declared scheme when the annotation needs no completion.
    written: Option<PolyScheme>,
    /// The type the binding is bound at.
    ty: Type,
    /// The `Poly` the annotation opened.
    opened: Option<PolyType>,
    /// Whether the right-hand side typed.
    defined: bool,
    /// Whether `ty` is a poison ([`LetScheme::Poisoned`]) rather than a type the
    /// program states.
    poisoned: bool,
}

/// [`emit_let`]'s right-hand side and annotation: emit the right-hand side one level
/// deeper, opening `poly` there first with its `requires` clause in scope as
/// assumptions, and reconcile it against the binding's annotation. `poly` is left
/// open for the caller to close.
///
/// A failed right-hand side is recovered from ([`Typing::recover`], against
/// `reads_before`). A usable annotation retains its declared constraints; without
/// one the binding is bound at a poison (see [`poison`]). A failed initializer
/// contributes no inferred type to a plain annotation. A `poly` whose bounds do not
/// type is recovered from too, and
/// declares nothing usable: the binding is bound at a poison, and the right-hand
/// side is not emitted, since it would be typed without the parameters' bounds and
/// the assumptions the annotation states.
fn emit_let_bound<C: Typing>(
    binding: &mut TypedBinding,
    bound_expr: &mut Expr,
    body: Option<&Expr>,
    poly: Option<&PolyType>,
    reads_before: usize,
    ctx: &mut C,
) -> Result<LetBound, LocatedInferError> {
    // Source initializers read values before checking annotations. Declaration and
    // compiler parameter bindings retain the reference being introduced or borrowed.
    let binds_value = !matches!(
        bound_expr.node,
        TypedExprNode::Defer | TypedExprNode::Abstract
    ) && !binding.ty.is_place()
        && binding.parameter_mode != crate::ccl::place::ParameterMode::Borrow;
    let opening = ctx.in_let_rhs(|ctx| {
        let mut written = None;
        let mut opened = poly.map(|poly| ctx.open_poly(poly)).transpose()?;
        if let Some(opened) = &mut opened {
            // Both the reference and its binding use the checked predicates.
            ctx.with_assumptions(&opened.requires, |ctx| {
                emit_type_predicates(&mut opened.body, ctx)
            })?;
            written = ctx.written_scheme(opened, bound_expr);
            if opened.requirements_read_argument() {
                seed_argument_types(bound_expr, &opened.body, ctx);
            }
        }
        let rhs = if matches!(bound_expr.node, TypedExprNode::Error) {
            Err(None)
        } else {
            ctx.with_signature(opened.as_ref(), |ctx| match opened.as_ref() {
                Some(opened) => ctx
                    .subexpr_ascribed(bound_expr, binds_value, &opened.body)
                    .map_err(|error| {
                        if error.node_id != bound_expr.node_id() {
                            return error;
                        }
                        ctx.ascription_error(bound_expr, binding, error)
                    }),
                None => ctx.subexpr_reading(bound_expr, binds_value),
            })
            .map_err(Some)
        };
        if let (Some(poly), Ok(ty)) = (&opened, &rhs) {
            check_catch_bounds(poly, ty, bound_expr, ctx)?;
        }
        Ok((rhs, opened, written))
    });
    let (rhs, opened, written) = match opening {
        Ok(emitted) => emitted,
        Err(error) => {
            ctx.recover(error, reads_before)?;
            return Ok(LetBound {
                written: None,
                ty: poison(ctx),
                opened: None,
                defined: false,
                poisoned: true,
            });
        }
    };
    let mut defined = true;
    let bound_ty = match rhs {
        Ok(ty) => ty,
        Err(error) => {
            match error {
                Some(error) => ctx.recover(error, reads_before)?,
                None => ctx.stand_in(),
            }
            defined = false;
            poison(ctx)
        }
    };
    // A `let d = Defer` binding names its channel's domain rigidly — replace
    // the place's (fresh, otherwise-unconstrained) domain var with the
    // literal nominal `ChanDom(d)`, so every consumer of a read of `d` types
    // concretely against the rigid name (no `Infer` channel-domain residue).
    // The slot must hold the *literal* rigid type, not a var pinned to it: a
    // var would carry `ChanDom(d)` as a *bound*, and a cross-channel edge
    // (`x <<= y`) would then mix two channels' rigid names in one bound set
    // (`Incompatible lower bounds`). The discarded fresh var is referenced
    // nowhere else; the rigid name inherits its *level*, which is what lets
    // instantiation treat the channel identity as quantified (a defer inside
    // a generalized definition is a distinct channel per specialization —
    // `freshen_above`'s `ChanDom` arm). Gated on the domain still being an
    // `Infer`: in Check mode (and any re-run) the recorded domain is already
    // `ChanDom` and is left untouched.
    let bound_ty = if matches!(bound_expr.node, TypedExprNode::Defer)
        && let Some((domain, value, crate::ccl::HistoryKind::Append)) = bound_ty.history_parts()
        && let Type::Infer(dv) = domain
    {
        // The value variable is minted again here, at the binding's level rather than the
        // right-hand side's: a `let` of a `Defer` binds monomorphically, so the channel's
        // element type stands where the place is bound. A contribution from a generalized
        // `def` then lowers the variables it carries to this level, so `def f(y): out << y`
        // leaves `y` monomorphic; at the right-hand side's level `y` would be quantified,
        // and the channel would receive the generic variable rather than what each call
        // passes. The discarded variable, like the domain's, is referenced nowhere else.
        debug_assert!(
            matches!(value, Type::Infer(_)),
            "a `Defer`'s element type is a fresh variable: {value}"
        );
        // The channel's row at key `𝑘` may read `𝑘` (a feed in a loop reads its position),
        // so the element variable stands under a key binder, which coalescing keeps only
        // where the element reads it (`src/ccl/design/type-inference.md`, "A history's
        // value may depend on its position").
        let key = Name::fresh("__key");
        let domain = Type::ChanDom(
            ctx.channel_domain_name(&binding.name, bound_expr.node_id()),
            crate::ccl::ChanLevel(dv.level(ctx.solver())),
        );
        let element = ctx.scoped(&key, &domain, |ctx| ctx.fresh());
        let place_ty = Type::history_keyed(
            ctx.solver(),
            key,
            domain,
            element,
            crate::ccl::HistoryKind::Append,
        );
        let body = body.expect("a `defer` is bound by a `let`, which has a body");
        ctx.note_feed_places(&binding.name, feed_places(&binding.name, body));
        bound_expr.ty = place_ty.clone();
        place_ty
    } else {
        bound_ty
    };
    let bound_ty = if binds_value {
        ctx.read_value_type(&bound_ty)
    } else {
        bound_ty
    };
    let mut annotation_typed = true;
    if let Some(ann) = &mut binding.user_annotation {
        let typed = if opened.is_some() {
            Ok(())
        } else if matches!(ann.ty.fun_kind(), Some(FunKind::Compute)) {
            ctx.in_let_rhs(|ctx| emit_type_predicates(&mut ann.ty, ctx))
        } else {
            emit_type_predicates(&mut ann.ty, ctx)
        };
        if let Err(error) = typed {
            ctx.recover(error, reads_before)?;
            annotation_typed = false;
        } else if !defined && super::context::impure_annotation(ctx.solver(), &ann.ty).is_some() {
            // An invalid annotation cannot supply a type for a failed initializer.
            annotation_typed = false;
        }
    }
    // Whether the variable is bound at a poison rather than at a type the program
    // states.
    let mut poisoned = !defined;
    // The type the variable is bound at over the body.
    let annotation = binding.user_annotation.as_ref();
    let _completion = crate::ccl::provenance::enter(
        bound_expr.node_id(),
        "infer.annotation_completion",
        crate::ccl::provenance::Nature::Machinery,
    );
    let scheme_ty = match annotation.map(|a| &a.ty) {
        // An annotation whose predicates did not type declares nothing usable.
        Some(_) if !annotation_typed => {
            poisoned = true;
            poison(ctx)
        }
        // Every other annotation: the variable binds at what the annotation
        // *declares*, and the two forms differ only in what that is. An exact
        // `x: 𝑇` is completed from the initializer at its unspecified positions
        // and then declares that; a bounded `x <: 𝑇` declares a variable bounded
        // above by `𝑇`, whose lower bound is the initializer — so it resolves to
        // the initializer's type, and `𝑇` only has to admit it.
        //
        // One normalization serves both the reconcile and the binding, which is why
        // `bind_annotation` hands it back: normalizing is not idempotent, and
        // minting a second variable here would leave the one the binder is bound at
        // unrelated to the one the initializer flowed into.
        //
        // There is no mutable-variable arm and no deref-copy case. A mutable variable
        // introduction is a `MutDecl` (see `emit_mut_decl`), and a mutable-variable-typed
        // initializer was already deref'd above — so `y: Int = x` off a mutable variable
        // needs no special handling, and `y: _ = x` completes from the *value* rather
        // than the history, which is what makes it mean exactly `y = x`.
        //
        // An exact annotation over a failed initializer still binds at what it
        // declares, so its uses are typed against the program's own statement and
        // the binding is not poisoned. A bounded annotation retains its upper bound
        // even without an initializer type, so independent uses still meet that bound.
        //
        // A polymorphic annotation is exact, and binds at its body: the
        // right-hand side is checked once against it with the parameters opaque. The
        // reconcile runs at the right-hand side's level, so a hole in the body is
        // quantified with the definition.
        // A `def`'s `Poly` is over a `Hole`: the lambda's own annotations state the
        // signature, so the binding is bound at the right-hand side's type, and there
        // is nothing to reconcile or to show in a mismatch.
        Some(Type::Poly(poly)) if matches!(poly.body, Type::Hole) => bound_ty,
        Some(Type::Poly(poly)) => {
            poisoned = false;
            let checked = &opened
                .as_ref()
                .expect("the annotation opened successfully")
                .body;
            let declared = complete_annotation(ctx.solver(), checked, &bound_ty);
            // The annotation as written, over the completed body, for a mismatch.
            let shown = Type::Poly(std::rc::Rc::new(PolyType {
                body: declared.clone(),
                ..(**poly).clone()
            }));
            match ctx.in_let_rhs(|ctx| {
                ctx.with_signature(opened.as_ref(), |ctx| {
                    ctx.bind_poly_annotation(bound_expr, &bound_ty, &declared, &shown)
                })
            }) {
                Ok(ty) => ty,
                Err(error) => {
                    ctx.recover(error.at_annotation(annotation), reads_before)?;
                    poisoned = true;
                    poison(ctx)
                }
            }
        }
        Some(ann) if !defined => {
            poisoned = false;
            // A failed initializer supplies no subtype to infer. Its declared upper
            // bound is still a usable guarantee; holes within it remain unknown.
            let declared = match ann {
                Type::BoundedHole(bound) => &**bound,
                _ => ann,
            };
            ctx.in_let_rhs(|ctx| ctx.normalize(declared))
        }
        Some(ann) => {
            let declared = match ann {
                Type::BoundedHole(_) => ann.clone(),
                _ => complete_annotation(ctx.solver(), ann, &bound_ty),
            };
            // A tuple built in place meets a written dependent tuple with each later
            // component read at the parts before it, as a call's arguments meet a dependent
            // domain; the binder keeps the dependent tuple ([`dep_tuple_at`]).
            let bind = |ctx: &mut C| {
                match (
                    declared.lets_distributed().peel_refinements(),
                    built_tuple(bound_expr),
                ) {
                    (Type::DepTuple(_), true) => {
                        let _g = crate::ccl::provenance::enter(
                            bound_expr.node_id(),
                            "infer.annotation_components",
                            crate::ccl::provenance::Nature::Machinery,
                        );
                        let at_parts = dep_tuple_at(ctx.solver(), &declared, bound_expr);
                        // A mismatch names the annotation as written.
                        match ctx.bind_annotation(&bound_ty, &at_parts) {
                            Ok(_) => Ok(ctx.normalize(&declared)),
                            Err(mut error) => {
                                if let InferError::AnnotationMismatch { annotation, .. } =
                                    &mut error.error
                                {
                                    **annotation = declared.clone();
                                }
                                Err(error)
                            }
                        }
                    }
                    _ => ctx.bind_annotation(&bound_ty, &declared),
                }
            };
            // A generalized annotation quantifies its own holes, including
            // holes in a capability clause. A shared binding checks its
            // initializer at the binding level, where its uses settle it.
            let bound = if ctx.is_generalizable(bound_expr) {
                ctx.in_let_rhs(bind)
            } else {
                bind(ctx)
            };
            match bound {
                Ok(ty) => ty,
                Err(error) => {
                    ctx.recover(error.at_annotation(annotation), reads_before)?;
                    poisoned = true;
                    poison(ctx)
                }
            }
        }
        None => bound_ty,
    };
    Ok(LetBound {
        written,
        ty: scheme_ty,
        opened,
        defined,
        poisoned,
    })
}

/// A handler in a definition reads the lambda's parameter names. When checking
/// a function value, both the assumption and its use read the same argument slots.
fn check_catch_bounds<C: Typing>(
    poly: &PolyType,
    inferred: &Type,
    rhs: &Expr,
    ctx: &mut C,
) -> Result<(), LocatedInferError> {
    use crate::ccl::capabilities::CapabilityPremise;
    use crate::ccl::place::EvaluatedKey;
    if poly.capability_scheme.premises.is_empty() {
        return Ok(());
    }
    let actual = matches!(rhs.node, TypedExprNode::Lambda { .. });
    let signature = if actual { inferred } else { &poly.body };
    let (binder, scope) = match signature.former() {
        Type::Fun { binder, domain, .. } if poly.capability_scheme.reads_function_argument() => {
            let binder = crate::ccl::subst::named_binder(binder);
            let scope = crate::ccl::subst::binder_scope(
                ctx.solver(),
                &binder,
                domain,
                crate::ccl::Ids::Fresh,
            );
            (binder, scope)
        }
        _ => (FunBinder::None, Vec::new()),
    };
    let refs = binder.parameter_refs();
    with_scope(&scope, ctx, |ctx| {
        for premise in &poly.capability_scheme.premises {
            if let CapabilityPremise::Catchable { input, catch } = premise
                && let Some(p) = CapabilityPremise::catchable_parameter(input)
            {
                ctx.check_clause_arguments(p, &refs, &[])?;
                let mut p = p.clone();
                if actual {
                    for key in p.arguments.iter_mut().flatten() {
                        if let EvaluatedKey::Value(name) = key
                            && let Some(open) = refs
                                .iter()
                                .find_map(|(n, slot)| (slot == name).then_some(*n).flatten())
                        {
                            *name = open.clone();
                        }
                    }
                }
                ctx.solver()
                    .capability_run_mut()
                    .assume_catchable(p, std::rc::Rc::clone(catch));
            }
        }
        Ok(())
    })
}

/// A requirement on an argument can be read as soon as an annotated lambda binds its
/// inputs. Use the stated parameter types where the lambda leaves them implicit.
fn seed_argument_types<C: Typing>(expr: &mut Expr, expected: &Type, ctx: &mut C) {
    let (TypedExprNode::Lambda { params, .. }, Type::Fun { binder, domain, .. }) =
        (&mut expr.node, expected.former())
    else {
        return;
    };
    let types = match (binder.parameter_count(), params.len(), domain.former()) {
        (None, 1, _) => vec![(**domain).clone()],
        (Some(count), len, Type::Tuple(items)) if count == len && items.len() == len => {
            items.clone()
        }
        (Some(count), len, Type::DepTuple(items)) if count == len && items.len() == len => {
            crate::ccl::subst::open_tuple_components(
                ctx.solver(),
                items,
                |i, _| crate::ccl::subst::Mapping::Rename(params[i].name.clone()),
                crate::ccl::Ids::Fresh,
            )
        }
        _ => return,
    };
    for (param, ty) in params.iter_mut().zip(types) {
        if param.user_annotation.is_none() && matches!(param.ty, Type::Hole) {
            param.ty = ty;
        }
    }
}

/// The type a binding whose definition failed is bound at: a fresh variable one
/// level inside the binding, which the binding generalizes.
///
/// Generalized, every use of the name instantiates its own copy, so two uses
/// that would demand different types of the definition never meet. A use can
/// still fail where its rule needs the value's shape as it emits (`m[k]` on the
/// bare variable), so the binding is [`LetScheme::Poisoned`] and a statement that
/// reads it reports nothing: a failed definition reports once, at the definition.
/// The program is already rejected, so nothing downstream reads what the
/// variable resolves to.
fn poison<C: Typing>(ctx: &mut C) -> Type {
    ctx.in_let_rhs(|ctx| ctx.fresh())
}

/// Run `f` with every `(name, ty)` pair bound monomorphically, innermost-last
/// — the scope-extension step of the `LetRec` rule. Nesting [`Typing::scoped`]
/// keeps the push/pop discipline (and its error-path restoration) in the one
/// place that owns it.
fn scoped_group<C: Typing, R>(
    ctx: &mut C,
    binders: &[(Name, Type)],
    f: &mut dyn FnMut(&mut C) -> Result<R, LocatedInferError>,
) -> Result<R, LocatedInferError> {
    match binders.split_first() {
        None => f(ctx),
        Some(((name, ty), rest)) => ctx.scoped(name, ty, |ctx| scoped_group(ctx, rest, f)),
    }
}

/// The places in `body` that feed `defer`: each `<<` and `<<=` naming it, and each call
/// lending it with `&`. A place has one name, so no alias or product reaches it.
fn feed_places(defer: &Name, body: &Expr) -> Vec<NodeId> {
    fn lends(defer: &Name, argument: &Expr) -> bool {
        match &argument.node {
            TypedExprNode::Borrow(place) => &place.root == defer,
            TypedExprNode::Tuple(parts) => parts.iter().any(|part| lends(defer, part)),
            TypedExprNode::Let { body, .. } => lends(defer, body),
            _ => false,
        }
    }
    fn walk(defer: &Name, e: &Expr, places: &mut Vec<NodeId>) {
        match &e.node {
            TypedExprNode::Feed { name, .. } | TypedExprNode::Define { name, .. }
                if name == defer =>
            {
                places.push(e.node_id())
            }
            TypedExprNode::Apply { argument, .. } if lends(defer, argument) => {
                places.push(e.node_id())
            }
            _ => {}
        }
        e.walk_children(|c| walk(defer, c, places));
    }
    let mut places = Vec::new();
    walk(defer, body, &mut places);
    places
}

/// Emit/check a `letrec` group (design doc `src/ccl/design/mutability.md`,
/// "`LetRec`"), returning the body type.
///
/// Typing rule: with `Γ, b₁ : T₁, …, bₙ : Tₙ` — every binding's *declared*
/// type in scope for the whole group — check each binding body against its
/// declared `Tᵢ`, then synthesize the letrec body in the same extended scope.
/// Declared types are bound *before* any body is visited (mutual recursion:
/// a body may reference any group binder, including its own).
///
/// The unified phase generates each binding's `ty` concretely, so the common
/// case is pure checking; a `Hole` slot still allocates an inference variable
/// through [`Typing::normalize`] (the same binding-slot mechanism every
/// binder uses), which coalesce then resolves in place.
pub(super) fn emit_letrec<C: Typing>(
    bindings: &mut [(TypedBinding, Expr)],
    body: &mut Expr,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    // Normalize every declared type first and write it back onto the binder
    // slot, so references and coalesce share the same (possibly fresh)
    // variables — mirroring `emit_lambda`'s param handling.
    let declared: Vec<(Name, Type)> = bindings
        .iter_mut()
        .map(|(b, _)| {
            let ty = ctx.normalize(&b.ty);
            b.ty = ty.clone();
            (b.name.clone(), ty)
        })
        .collect();
    for ((b, _), (_, ty)) in bindings.iter().zip(&declared) {
        if let Some(ann) = &b.user_annotation {
            ctx.bind_annotation(ty, &ann.ty)
                .map_err(|error| error.at_annotation(Some(ann)))?;
        }
    }
    scoped_group(ctx, &declared, &mut |ctx| {
        for (i, (b, def)) in bindings.iter_mut().enumerate() {
            let mut def_ty = ctx.subexpr(def)?;
            // The declared binder type is the recurrence carrier's type; when it
            // is a `Data` collection (an induction store indexed by the iteration
            // domain), it declares the value lambda's kind by provenance — stamp
            // it, so a `Compute`-by-construction accumulator body reconciles rather
            // than tripping the kind-mismatch reject in `require_sub`.
            stamp_fun_kind_from(ctx.solver(), &mut def_ty, &declared[i].1);
            stamp_fun_kind_from(ctx.solver(), &mut def.ty, &declared[i].1);
            let label = b.name.clone();
            ctx.require_sub(&def_ty, &declared[i].1, &|| {
                format!("LetRec binding `{label}`")
            })?;
        }
        ctx.subexpr(body)
    })
}

/// Emit/check a [`TypedExprNode::MutDecl`] — a mutable variable introduction `x := init`.
///
/// The binder is bound at the history `Mut(V, D)`, so references to `x` carry
/// `Mut` and a read derefs to `V` at the rule that emits it ([`emit_value_read`], not
/// the subtyping relation — see `src/ccl/design/mutability.md`, "A mutable variable
/// read is an explicit operation"). `normalize` mints the declared type's `Hole`
/// value/domain as fresh variables in Emit — so `?V` receives the seed and every
/// write — and is the identity in Check.
///
/// The seed is one **contribution** to `V`, not its definition, and flows in
/// verbatim: the join with the mutable variable's writes is what keeps `x := 0` from
/// pinning the mutable variable to `{Int | __elem == 0}`. A mutable variable with *no*
/// writes keeps its seed's refinement, and that is correct — it really does hold that
/// value at every position. The constraint is skipped when `V` is still a `Hole`
/// (Check's identity-normalize), which the already-resolved tree validates on its own.
///
/// The node's own type is its body's: a mutable variable introduction scopes a mutable variable
/// over `body` and yields whatever `body` yields, exactly as a `let` does.
pub(super) fn emit_mut_decl<C: Typing>(
    storage: crate::ccl::StorageKind,
    binding: &mut TypedBinding,
    init: &mut Expr,
    body: &mut Expr,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    if let Some(realm) = binding
        .ty
        .history_parts()
        .and_then(|(domain, _, _)| domain.transaction_realm())
    {
        ctx.require_realm(realm, init.node_id(), &|| {
            format!("a cell in realm `{realm}`")
        })?;
    }
    let history = ctx.in_statement(init.node_id(), |ctx| {
        // A failed initializer is recovered from: the variable is bound at its
        // declared history all the same, so its writes still constrain one value type,
        // and only the seed's contribution is missing.
        let reads_before = ctx.poisoned_reads();
        let init_ty = if matches!(init.node, TypedExprNode::Error) {
            ctx.stand_in();
            None
        } else {
            ctx.open_method_calls();
            let init_ty = ctx.in_let_rhs(|ctx| emit_value_read(init, ctx));
            ctx.close_method_calls(if init_ty.is_ok() {
                MethodCallsEnd::Monomorphic
            } else {
                MethodCallsEnd::Failed
            });
            match init_ty {
                Ok(ty) => Some(ty),
                Err(error) => {
                    ctx.recover(error, reads_before)?;
                    None
                }
            }
        };
        let mut history = ctx.normalize(&binding.ty);
        // The declared value type's predicates are terms, and the binder's slot is what
        // carries them to the post-inference wall — an untyped one surfaces there as
        // `UnresolvedInfer` on the predicate's own nodes (see
        // `emit_type_predicates`). A mutable variable declares its refinement on the
        // binder rather than in a `user_annotation`, so this is the only place that types it.
        // Routed through the mode for the reason `emit_lambda`'s call is: Check trusts a
        // resolved predicate.
        if let Err(error) = ctx.type_annotation_predicates(&mut history) {
            ctx.recover(error, reads_before)?;
        }
        debug_assert!(
            history.mut_value_type().is_some(),
            "a MutDecl binder must be an Overwrite history, got {history}"
        );
        if let Some(init_ty) = init_ty
            && let Some(value) = history.mut_value_type()
            && !matches!(value, Type::Hole)
        {
            let value_ty = value.clone();
            let label = binding.name.clone();
            let seeded = ctx.require_sub(&init_ty, &value_ty, &|| {
                format!("initializer of mutable `{label}`")
            });
            if let Err(error) = seeded {
                ctx.recover(error, reads_before)?;
            }
        }
        binding.ty = history.clone();
        Ok(history)
    })?;
    // Monomorphic, like every other non-`let` binder: a mutable variable is a single
    // object with one writer set, so there is nothing to generalize and
    // specializing it would duplicate the mutable variable.
    let body_ty = ctx.scoped_mut(&binding.name, &history, |ctx| {
        ctx.declare_mutable(&binding.name, &history, Some(storage));
        emit_value_read(body, ctx)
    })?;
    // The body type is returned as-is, *not* through `close_let_type`. A `let`'s
    // binder can be discharged into the lifted type because the binder simply *is*
    // its bound expression; a mutable variable is not — its value is the join over the seed
    // and every write, so `[x ↦ seed]` would assert that it never changed. There is
    // no term to substitute, which is also why coalesce has no closing step for this
    // node (`solve.rs`'s let-closing matches `Let` alone).
    //
    // A mutable variable free in a body type's refinement predicate therefore has nothing to
    // close it, and is an unsupported shape rather than a silently wrong one: it fails
    // downstream on the mutable type surviving the unified phase.
    Ok(body_ty)
}

/// Emit/check a direct-mirror statement `for` loop ([`TypedExprNode::For`]):
/// the source must be a function `Fun(D, T)`, the target binds at `T` in the
/// body's scope, and the node is `Unit` (a statement, not a value). The
/// `MutWrite`s inside the body are typed by their own (context-specific)
/// rule; the unified phase (src/ccl/design/mutability.md) eliminates the
/// node before anything downstream runs.
pub(super) fn emit_for<C: Typing>(
    node: NodeId,
    position: &Name,
    target: &mut TypedBinding,
    iter: &mut Expr,
    body: &mut Expr,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    let iter_ty = emit_value_read(iter, ctx)?;
    // The element is the source's value at the position, so its type is the codomain at the
    // position's name: a group's reads its key.
    let (position_ty, item_ty) = ctx.as_function_at(&iter_ty, iter, position, &|| {
        "the loop's source".to_string()
    })?;

    // The position ranges over the source's domain, a part of the demand as an application's
    // binder is (`Typing::apply`): a sum's domain is its witness, which only the demand's
    // binders name. The position has no slot; a pass after inference reads its type off the
    // resolved source, with the witnesses projected through it
    // (`crate::ccl::mut_elim::loop_domain`).
    // The element type left the source's Σ behind, so the edge carries it.
    let source_binders = iter_ty.sum_binders();
    let target_label = target.name.clone();
    // A loop whose iterations interact runs in its source's position order, so the positions
    // must be orderable (`docs/chl-spec.md`, "Ordered loops").
    fn declared_in(e: &Expr, out: &mut std::collections::HashSet<Name>) {
        if let TypedExprNode::MutDecl { binding, .. } = &e.node {
            out.insert(binding.name.clone());
        }
        e.walk_children(|c| declared_in(c, out));
    }
    let mut declared = std::collections::HashSet::new();
    declared_in(body, &mut declared);
    // The target's type may read the position, so its slot is minted in the position's scope.
    ctx.scoped_input(position, &position_ty, |ctx| {
        // The target binds at the element type, normalized as `emit_lambda`'s param is.
        let target_simple = ctx.normalize(&target.ty);
        target.ty = target_simple.clone();
        ctx.require_sub_under(&item_ty, &source_binders, &target_simple, &[], &|| {
            format!("for-loop target `{target_label}`")
        })?;
        if let Some(ann) = &target.user_annotation {
            ctx.bind_annotation(&target_simple, &ann.ty)
                .map_err(|error| error.at_annotation(Some(ann)))?;
        }

        // A `for` reaching inference as a loop node writes mutable variables declared
        // outside it: one that only feeds is a loop over its source's positions
        // (`crate::ccl::comprehension`, `index_loop`).
        ctx.note_loop_source(&target.name, position, iter, &position_ty, &target_simple);
        ctx.loop_body(node, &declared, |ctx| {
            ctx.scoped_input(&target.name, &target_simple, |ctx| ctx.subexpr(body))
        })
        .map(|_| ())
    })?;
    ctx.note_loop_order(node, iter.node_id(), &iter_ty, &position_ty)?;
    Ok(Type::Base(BaseType::Unit))
}

/// Type a `Begin { body, .. }` transaction-block marker: emit the per-transaction
/// body chain and give the block its body's type — `Unit` for a block in statement
/// position, the value of its last statement for one in value position. A mutable variable
/// there is read, as a passed value is: the block's value is the value the variable holds in
/// the transaction's snapshot, not the variable. The block introduces no binder or scope —
/// the mutable variable reads/writes/feeds inside it are typed by their own
/// `Var`/`MutWrite`/`Feed` rules. Shared by Emit and Check via [`Typing`], like [`emit_for`].
pub(super) fn emit_begin<C: Typing>(
    domain: &Type,
    body: &mut Expr,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    let realm = domain
        .transaction_realm()
        .expect("a block's domain is a commit domain");
    ctx.require_realm(realm, body.node_id(), &|| {
        format!("a `begin({realm})` block")
    })?;
    ctx.record_capability(Capability::Causes(Effect::RunTransaction));
    let valued = !ends_in_unit(body);
    ctx.transaction_body(valued, |ctx| {
        ctx.in_transaction(|ctx| emit_value_read(body, ctx))
    })
}

/// Whether a `with begin():` block's body ends in the `unit` lowering gives a block in
/// statement position, rather than in a value.
fn ends_in_unit(body: &Expr) -> bool {
    match &body.node {
        TypedExprNode::ExprStmt { body, .. } | TypedExprNode::Let { body, .. } => {
            ends_in_unit(body)
        }
        node => matches!(node, TypedExprNode::Lit(crate::ccl::Lit::Unit)),
    }
}

/// Build the open-product shape a projection of `key` requires its input to
/// satisfy: the input must carry field/position `key` typed `field_ty`.
///
/// An *index* projection `.𝑖` requires the open tuple of `𝑖 + 1` positions, fresh
/// variables in positions `0..𝑖` and `field_ty` at `𝑖`. It fixes no width: the input's
/// own tuple does (`docs/chl-spec.md`, "Tuple width"). A *named* projection uses
/// `Record{name: field_ty}`; record width-subtyping admits any record carrying that
/// field.
fn proj_requirement<C: Typing>(key: &ProjKey, field_ty: Type, ctx: &mut C) -> Type {
    match key {
        ProjKey::Index(i) => {
            let mut positions: Vec<Type> = (0..*i).map(|_| ctx.fresh()).collect();
            positions.push(field_ty);
            Type::OpenTuple(positions)
        }
        ProjKey::Field(name) => {
            Type::Record(vec![(name.required_at(ctx.current_node()), field_ty)])
        }
    }
}

/// A projection as a diagnostic names it.
fn projection(key: &ProjKey) -> String {
    format!("projection `.{key}`")
}

/// `Proj(k) : ∀α. {k: α, …} ⇒ α`. The node's own type is that function, so
/// we decompose it into `(domain, codomain)` and require the domain to carry
/// field `k` typed at the codomain.
///
/// `emit_apply` supplies the known dependent input. Check reads the recorded
/// function type directly.
///
/// A **dependent** projection reaches here: `lambda_elim`'s pairing rule carries a
/// refinement that reads one component into the other's type, so `.k`'s codomain
/// mentions the projected pair. The comparison below puts that codomain beside the
/// domain it was read off, which is the domain's coordinate, so it is opened first —
/// the same reading [`compose_chain`] takes on a chain adjacency.
pub(super) fn emit_proj<C: Typing>(
    key: &ProjKey,
    node_ty: &Type,
    node_id: NodeId,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    // Read the shape `emit_apply` supplied without adding another function demand.
    let (domain, codomain) = match node_ty.lets_distributed().peel_refinements() {
        Type::Fun {
            domain, codomain, ..
        } if matches!(domain.former(), Type::DepTuple(_)) => {
            ((**domain).clone(), (**codomain).clone())
        }
        _ => ctx.as_function(node_ty, &|| projection(key))?,
    };
    let codomain = crate::ccl::subst::open_codomain_in(ctx.solver(), node_ty, &codomain);
    if let (ProjKey::Index(k), Type::DepTuple(components)) = (key, domain.peel_refinements()) {
        let _g = crate::ccl::provenance::enter(
            node_id,
            "check.dependent_projection",
            crate::ccl::provenance::Nature::Machinery,
        );
        // An index past the last component has no type; it falls to the plain tuple's
        // requirement below, which reports it as it does an index past a `Tuple`'s end.
        // The function's binder, under the type `let`s at its root.
        let binder = match node_ty.former() {
            Type::Fun {
                binder: FunBinder::Whole(b),
                ..
            } => b.clone(),
            // An independent unary result has no input binder, even when the tuple’s
            // components depend on earlier ones. Compare its component under a fresh input.
            Type::Fun {
                binder: FunBinder::None,
                ..
            } => Name::fresh("__proj"),
            _ => {
                debug_assert!(
                    components.get(*k).is_none_or(|(_, component)| {
                        !crate::ccl::subst::references_binder_within(component, *k as u32)
                    }),
                    "a projection without a whole-input binder has a component independent of earlier components"
                );
                Name::fresh("__proj")
            }
        };
        if let Some(component) = domain.component_type_in(ctx.solver(), *k, |j, _| {
            Expr::projection(&binder, &domain, j)
        }) {
            ctx.scoped(&binder, &domain, |ctx| {
                ctx.require_sub(&component, &codomain, &|| projection(key))
            })?;
            return Ok(node_ty.clone());
        }
    }
    let requirement = proj_requirement(key, codomain, ctx);
    ctx.require_sub(&domain, &requirement, &|| projection(key))?;
    Ok(node_ty.clone())
}

pub(super) fn emit_list<C: Typing>(
    elts: &mut [Expr],
    recorded: &Type,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    // A list literal is a collection where lowering mints it, and the kind rides
    // the node's own function type from then on — the same rule as `emit_lambda` and
    // `emit_compose`. Point-free rewriting is why the two can differ: eta
    // contracting `λ i → xs(i)` to `xs` leaves the literal standing at a position
    // typed as the morphism it replaced, denoting the same function. Reading the
    // kind back reproduces what that position settled on instead of re-asserting
    // `Data` over it.
    let fun_kind = recorded.fun_kind().cloned().unwrap_or(FunKind::Data(None));
    let fun_ty = |domain, codomain| Type::Fun {
        binder: FunBinder::None,
        fun_kind: fun_kind.clone(),
        domain: Box::new(domain),
        codomain: Box::new(codomain),
        capabilities: crate::ccl::capabilities::Capabilities::none(),
    };
    // Element type: the **join** of the elements, not a type the first one fixes and
    // the rest must equal. Every element flows one-way into a shared variable, so
    // the element type is what they have in common.
    //
    // Equality was too strong. Two elements can legitimately differ while sharing a
    // type — most sharply when they carry different *refinements*, since refinements
    // intersect at a join and so simply drop out of what is common. Heterogeneous
    // elements are still rejected: two distinct atoms at one position collide as
    // `IncompatibleBounds` at coalesce, reported there rather than here.
    //
    // Zero elements is that rule at zero, not a case of its own: the join is the
    // variable unconstrained, so `[]` names no element type and the use site fixes it
    // (`empty_list_takes_its_element_type_from_the_use_site`). Naming one here — the
    // element type of a literal that has no element — is a bound the literal never
    // had, and meets every annotation naming another element type as a mismatch.
    // `pin_empty_list_element` chooses for the literal nothing demands anything of,
    // once the constraints are in.
    let elem_ty = ctx.fresh_join();
    for elt in elts.iter_mut() {
        let t = emit_value_read(elt, ctx)?;
        ctx.record_join_operand(&elem_ty, &t, false);
        ctx.with_value_at(Origin::Node(elt.node_id()), |ctx| {
            ctx.require_sub(&t, &elem_ty, &|| "a list element".to_string())
        })?;
    }
    let elem_ty = ctx.join_result(elem_ty);
    let n = elts.len();
    // Deref a bare mutable read to its value, as in `emit_tuple`: the list's
    // element (codomain) type takes the dereferenced element type so no `Mut`
    // appears in the list type. A list literal is a **data** function — its
    // domain is the index set, so a join with another collection may not narrow
    // it — see `src/ccl/design/type-inference.md`, "The domain join needs `box`".
    Ok(fun_ty(Type::index_range(n), ctx.read_value_type(&elem_ty)))
}

/// Emit constraints for a [`TypedExprNode::Case`] — the unified
/// logical/structural dispatch node.
///
/// When `scrutinee` is present, the branch patterns' tags form the expected
/// scrutinee `Variant({tag: αᵢ})`; width-subtyping enforces "scrutinee's
/// tags ⊆ branch tags", and each αᵢ (the per-tag narrowed payload) is
/// written straight into `Pattern::binding.ty` — coalesce resolves it in
/// place. Every branch's guard is constrained to `Bool` (a pattern-only
/// branch carries the literal-`true` guard), and every branch body flows
/// one-way into one shared variable, so the node's type is the arms' **join**.
pub(super) fn emit_case<C: Typing>(
    mut scrutinee: Option<&mut Expr>,
    branches: &mut [Branch],
    refuted: &mut Vec<Label>,
    label: &str,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    if branches.is_empty() {
        return Err(ctx.raise(InferError::EmptyCase {
            at: label.to_string(),
        }));
    }

    // Structural dispatch: constrain the scrutinee to the Variant of the
    // branch pattern tags, minting one payload var αᵢ per pattern branch and
    // writing it into the branch's binding slot (coalesce resolves it later).
    // Arms naming a nominal type's constructors relate the scrutinee to that declaration.
    let nominal = branches
        .iter()
        .find_map(|b| match &b.pattern.as_ref()?.head {
            PatternHead::Constructor { decl, .. } => Some(decl.clone()),
            PatternHead::Tag(_) => None,
        });
    // Both paths below rely on it, and `lower_match` is what refuses any other `Case`. A
    // `Case` some pass built with a mix is a compiler bug, stated here once.
    assert!(
        branches
            .iter()
            .filter_map(|b| b.pattern.as_ref())
            .all(|p| match (&p.head, &nominal) {
                (PatternHead::Tag(_), None) => true,
                (PatternHead::Constructor { decl, .. }, Some(d)) => decl == d,
                _ => false,
            }),
        "a `Case` names the constructors of one nominal type, or tags only (`lower_match` \
         refuses any other arms)"
    );
    // A `match` over a nominal value whose scrutinee a fact can name: each arm knows which
    // constructor built the value (`src/ccl/design/type-inference.md`, "Arm facts").
    let mut matched: Option<(
        Expr,
        std::rc::Rc<crate::ccl::nominal::NominalDecl>,
        Vec<Type>,
    )> = None;
    if let (Some(scrut), Some(decl)) = (scrutinee.as_deref_mut(), nominal) {
        let args = emit_nominal_scrutinee(scrut, &decl, branches, refuted, ctx)?;
        matched = Some((scrut.clone_preserving_ids(), decl, args));
    } else if let Some(scrut) = scrutinee {
        let scrut_ty = emit_value_read(scrut, ctx)?;
        let mut expected_tags: BTreeMap<FieldKey, Type> = BTreeMap::new();
        for b in branches.iter_mut() {
            if let Some(p) = &mut b.pattern {
                let PatternHead::Tag(tag) = &p.head else {
                    unreachable!("a `Case` names constructors of one nominal type or tags only")
                };
                let tag = tag.clone();
                let alpha = ctx.binding_slot(&mut p.binding.ty);
                expected_tags.insert(FieldKey::Name(tag), alpha);
            }
        }
        // One constraint, always the same shape: the scrutinee flows into the arms'
        // variant. That is what carries each tag's payload *into* its arm's binder
        // slot `αᵢ` — the scrutinee is on the **left**, so the width rule recurses
        // `scrut.cᵢ <: αᵢ` per shared tag.
        //
        // A default arm changes only whether the arms' tag set is **closed**:
        //
        // - **No default arm**: closed. The arms must cover everything the scrutinee
        //   can carry, and a tag they do not name is the `ExtraTag` error — this
        //   *is* the exhaustiveness check.
        // - **With a default arm**: open. The scrutinee may carry tags no arm names,
        //   which is what the default is for, so the missing-tag rejection is
        //   dropped. Every shared tag still constrains its payload.
        //
        // Relating both sides to a fresh variable *above* them instead would drop the
        // payload edge with the subset requirement: a common supertype constrains
        // neither of its subtypes against the other, so `αᵢ` would take no bound from
        // the scrutinee and get decided by whatever else touched it (in practice the
        // sibling arms' join — i.e. the *default arm's* type). See [`Openness`].
        let has_default = branches.iter().any(|b| b.pattern.is_none());
        let expected = if has_default {
            Type::open_variant(expected_tags.into_iter().collect())
        } else {
            variant_type(expected_tags)
        };
        ctx.require_sub(&scrut_ty, &expected, &|| "the matched value".to_string())?;
        // An arm that names no payload claims the tag carries nothing. The claim is
        // checked per arm rather than folded into the variant above so that the
        // rejection names the arm, and the message can point at `` case `some(_): ``.
        // Recorded after the scrutinee constraint so the payload has flowed in by
        // then; the other order leaves this constraint vacuous and fails the
        // scrutinee's instead.
        for b in branches.iter() {
            if let Some(p) = &b.pattern.as_ref().filter(|p| p.empty_payload) {
                let tag = p.tag().to_string();
                ctx.require_sub(&p.binding.ty, &prim(BaseType::Unit), &|| {
                    format!("payload of arm `` `{tag} ``, which names none")
                })?;
            }
        }
    }

    // Join all value-read arm types without stripping refinements. Plain collections
    // with distinct domains conflict; boxed arms can join their candidate kinds.
    // Relating an arm to a refinement-stripped sibling can demand D <: {D | p} and
    // reject identical filtered arms; the join retains common refinements and drops
    // differing singletons (if c: 1 else: 2 has type Int).
    // See `src/ccl/design/type-inference.md`, "Case inference" and
    // "The domain join needs box".
    //
    // Mutable-variable arms contribute values, not places. Writable-argument validation
    // still examines the argument node; selecting a value here does not create an alias.
    let result_ty = ctx.fresh_join();
    // The constructors the arms so far name, which a default arm knows did not build the value.
    let mut named = Vec::new();
    for b in branches.iter_mut() {
        let scope_info = b
            .pattern
            .as_ref()
            .map(|p| (p.binding.name.clone(), p.binding.ty.clone()));
        let facts = match (&matched, &b.pattern) {
            (Some((scrut, decl, args)), Some(p)) => {
                let PatternHead::Constructor { ctor, .. } = &p.head else {
                    unreachable!("a `Case` names constructors of one nominal type or tags only")
                };
                named.push(ctor.clone());
                let _g = arm_facts_recording(scrut);
                crate::ccl::nominal::arm_facts(
                    ctx.solver(),
                    scrut,
                    decl,
                    args,
                    ctor,
                    Some(&p.binding),
                )
                .unwrap_or_default()
            }
            (Some((scrut, decl, args)), None) => {
                let _g = arm_facts_recording(scrut);
                crate::ccl::nominal::default_arm_facts(ctx.solver(), scrut, decl, args, &named)
                    .unwrap_or_default()
            }
            (None, _) => Vec::new(),
        };
        let narrowing = matched
            .as_ref()
            .and_then(|(scrut, ..)| narrowing_of(ctx.solver(), scrut, &facts));
        let emit_arm = |ctx: &mut C| match scope_info {
            Some((name, ty)) => {
                let body_ty = ctx.scoped_input(&name, &ty, |ctx| emit_case_branch(b, ctx))?;
                Ok(ctx.close_pattern_type(&name, body_ty))
            }
            None => emit_case_branch(b, ctx),
        };
        let body_ty = ctx.assuming(facts, |ctx| match narrowing {
            Some((root, refinements)) => ctx.narrowing(&root, refinements, emit_arm),
            None => emit_arm(ctx),
        })?;
        ctx.record_join_operand(&result_ty, &body_ty, false);
        ctx.require_sub(&body_ty, &result_ty, &|| "this branch".to_string())?;
    }
    let result_ty = ctx.join_result(result_ty);
    let derived = matched
        .as_ref()
        .filter(|(_, decl, _)| crate::ccl::nominal::states_constructors(decl))
        .and_then(|(scrut, decl, args)| {
            let _g = arm_facts_recording(scrut);
            derived_case_refinement(ctx.solver(), scrut, decl, args, branches, &result_ty)
        });
    Ok(match derived {
        Some(refinement) => Type::refined_one(result_ty, refinement),
        None => result_ty,
    })
}

/// The narrowing an arm's `facts` about `scrut` give `scrut`, a name: the facts, each with the
/// name read as `__elem`. `None` when `scrut` is no name, or no fact is stated.
///
/// A scrutinee read through a projection, `𝑝.0`, narrows nothing: a refinement of `𝑝`'s type
/// would ride the projection's recorded domain, and a call inlined later replaces `𝑝` with a
/// term whose type a check derives without it. The arm's facts still hold in `Γ`.
fn narrowing_of(
    solver: &mut Solver,
    scrut: &Expr,
    facts: &[Expr],
) -> Option<(Name, Vec<Refinement>)> {
    let TypedExprNode::Var(root) = &scrut.node else {
        return None;
    };
    let root = root.clone();
    if facts.is_empty() {
        return None;
    }
    let _g = arm_facts_recording(scrut);
    let elem = Expr::var(Name::elem()).with_ty(scrut.ty.clone());
    let refinements = facts
        .iter()
        .map(|fact| {
            // Through this run's solver, as the facts' types hold its variables.
            let mut about_elem = fact.clone_preserving_ids();
            crate::ccl::subst::Subst::discharge_in_place_in(solver, &mut about_elem, &root, &elem);
            Refinement::born(crate::ccl::ty::HeldTerm::new(about_elem))
        })
        .collect();
    Some((root, refinements))
}

/// The recording the nodes of a `match`'s arm facts and its derived refinement are minted
/// under: machinery of the scrutinee they read.
fn arm_facts_recording(scrut: &Expr) -> crate::ccl::provenance::RecordingGuard {
    crate::ccl::provenance::enter(
        scrut.node_id(),
        "infer.arm_facts",
        crate::ccl::provenance::Nature::Machinery,
    )
}

/// What a `match` over `scrut`, a value of the nominal type `decl`, states of its result: the
/// disjunction over its arms of the arm's facts and `__elem == body`, the binder of the arm's
/// pattern read as the payload it binds (`src/ccl/design/type-inference.md`, "Arm facts").
/// For `unwrap_or`'s `match 𝑝.0 { Option::some(𝑣) → 𝑣; Option::none → 𝑝.1 }` it is
/// `(𝑝.0 ▷ ctor_is(Option::some) and __elem == 𝑝.0 ▷ ctor_payload(Option::some)) or
/// (𝑝.0 ▷ ctor_is(Option::none) and __elem == 𝑝.1)`.
///
/// `None` when some arm's body is not a term ([`is_term`]): copying an arbitrary body into a
/// type would copy a program into it, and an arm that writes or feeds is no term, which keeps
/// the refinement off the `match`es the mutability phases rewrite into guards.
///
/// `None` also when the scrutinee is no term, which [`arm_facts`] states no fact of.
///
/// [`is_term`]: crate::ccl::infer::solver::smt::is_term
/// [`arm_facts`]: crate::ccl::nominal::arm_facts
fn derived_case_refinement(
    solver: &mut Solver,
    scrut: &Expr,
    decl: &std::rc::Rc<crate::ccl::nominal::NominalDecl>,
    args: &[Type],
    branches: &[Branch],
    result_ty: &Type,
) -> Option<Refinement> {
    use crate::ccl::{BinOpKind, CompareKind, LogicKind};
    let bool_ty = Type::Base(BaseType::Bool);
    let and = |l: Expr, r: Expr| {
        Expr::binop(l, BinOpKind::BoolLogic(LogicKind::And), r).with_ty(bool_ty.clone())
    };
    let elem = || Expr::var(Name::elem()).with_ty(result_ty.clone());
    let mut named = Vec::new();
    let mut disjuncts = Vec::new();
    for b in branches {
        let (facts, body) = match &b.pattern {
            Some(p) => {
                let PatternHead::Constructor { ctor, .. } = &p.head else {
                    unreachable!("a `Case` names constructors of one nominal type or tags only")
                };
                named.push(ctor.clone());
                let mut facts =
                    crate::ccl::nominal::arm_facts(solver, scrut, decl, args, ctor, None)?;
                let payload = crate::ccl::nominal::arm_facts(
                    solver,
                    scrut,
                    decl,
                    args,
                    ctor,
                    Some(&p.binding),
                )?
                .into_iter()
                .nth(1)
                .and_then(|fact| match fact.node {
                    TypedExprNode::BinOp { left, .. } => Some(*left),
                    _ => None,
                });
                // Discharged through this run's solver: the body's types hold its variables, and
                // a suspension minted for one belongs with them.
                let mut body = b.body.clone_preserving_ids();
                if let Some(payload) = payload {
                    crate::ccl::subst::Subst::discharge_in_place_in(
                        solver,
                        &mut body,
                        &p.binding.name,
                        &payload,
                    );
                }
                (std::mem::take(&mut facts), body)
            }
            // A default arm: no named constructor built the value.
            None => (
                crate::ccl::nominal::default_arm_facts(solver, scrut, decl, args, &named)?,
                b.body.clone_preserving_ids(),
            ),
        };
        if !crate::ccl::infer::solver::smt::is_term(&body) {
            return None;
        }
        let mut conjuncts = facts;
        conjuncts.push(
            Expr::binop(elem(), BinOpKind::Compare(CompareKind::Equals), body)
                .with_ty(bool_ty.clone()),
        );
        let disjunct = conjuncts
            .into_iter()
            .reduce(&and)
            .unwrap_or_else(|| Expr::lit(crate::ccl::Lit::Bool(true)).with_ty(bool_ty.clone()));
        disjuncts.push(disjunct);
    }
    let predicate = disjuncts
        .into_iter()
        .reduce(|l, r| {
            Expr::binop(l, BinOpKind::BoolLogic(LogicKind::Or), r).with_ty(bool_ty.clone())
        })
        .expect("a `Case` has at least one branch");
    Some(Refinement::born(crate::ccl::ty::HeldTerm::new(predicate)))
}

/// The scrutinee of a `Case` whose patterns name constructors of the nominal type `decl`.
///
/// The scrutinee is below `decl` at fresh arguments, and each arm binds its constructor's
/// payload at those arguments. The payload keeps the declaration's refinements: every
/// value of the type was built by a constructor, whose function discharged them. Lowering
/// has checked that the arms name constructors of `decl` alone and cover it
/// (`lower::nominal::constructor_arms_type`).
fn emit_nominal_scrutinee<C: Typing>(
    scrut: &mut Expr,
    decl: &std::rc::Rc<crate::ccl::nominal::NominalDecl>,
    branches: &mut [Branch],
    refuted: &mut Vec<Label>,
    ctx: &mut C,
) -> Result<Vec<Type>, LocatedInferError> {
    let scrut_ty = emit_value_read(scrut, ctx)?;
    let args = nominal_arguments(decl, ctx, false);
    let expected = Type::Nominal(decl.clone(), args.clone());
    ctx.require_sub(&scrut_ty, &expected, &|| "the matched value".to_string())?;
    // A constructor no arm names is one the scrutinee's refinement rules out: its arm is
    // unreachable (`src/ccl/design/type-inference.md`, "Unreachable arms"). The `Case` records
    // each one proved, which is what later passes read in place of the proof.
    let recorded = std::mem::take(refuted);
    if branches.iter().all(|b| b.pattern.is_some()) {
        let named: Vec<&str> = branches
            .iter()
            .filter_map(|b| match &b.pattern.as_ref()?.head {
                PatternHead::Constructor { ctor, .. } => Some(ctor.as_str()),
                PatternHead::Tag(_) => None,
            })
            .collect();
        let mut unhandled: Vec<String> = Vec::new();
        for c in decl.body().ctors.iter() {
            if named.contains(&c.name.as_str()) {
                continue;
            }
            let tag = decl.tag(&c.name);
            let facts = {
                let _g = arm_facts_recording(scrut);
                crate::ccl::nominal::arm_facts(ctx.solver(), scrut, decl, &args, &c.name, None)
            };
            if facts.is_some_and(|facts| ctx.refutes(facts, recorded.contains(&tag))) {
                refuted.push(tag);
            } else {
                unhandled.push(format!("`{}::{}`", decl.name, c.name));
            }
        }
        if !unhandled.is_empty() {
            return Err(ctx.raise(InferError::UnhandledConstructors {
                ty: decl.name.to_string(),
                ctors: unhandled,
            }));
        }
    }
    for b in branches.iter_mut() {
        let Some(p) = &mut b.pattern else {
            continue;
        };
        let PatternHead::Constructor { decl: named, ctor } = &p.head else {
            unreachable!("a `Case` names constructors of one nominal type or tags only")
        };
        debug_assert!(
            named == decl,
            "the patterns of one `Case` name constructors of one nominal type"
        );
        let ctor_name = ctor.clone();
        let ctor = decl.ctor(&ctor_name).unwrap_or_else(|| {
            panic!(
                "`{}` declares no constructor `{ctor_name}`; lowering checks a pattern's \
                 constructor",
                decl.name
            )
        });
        let mut payload = decl.instantiate(ctx.solver(), &ctor.destructured(), &args);
        ctx.type_annotation_predicates(&mut payload)?;
        let payload = ctx.normalize(&payload);
        let slot = ctx.binding_slot(&mut p.binding.ty);
        let ty = decl.name.clone();
        ctx.require_sub(&payload, &slot, &|| {
            format!("the parameters of `{ty}::{ctor_name}`")
        })?;
    }
    Ok(args)
}

/// Type a function of an instance by its trait's signature, at the operands the trait type
/// states, each hole a fresh variable, of an obligation of the trait, and the variables it
/// settles for the trait's associated types (`src/ccl/design/type-inference.md`, "Trait
/// functions").
///
/// The node holds the obligation, whose answer coalescing carries out
/// (`src/ccl/design/type-inference.md`, "A call reads its obligation's answer"), and the
/// operands are written back into its slots. The obligation's narrowing is what rejects an
/// argument no instance accepts, here or at a use of a generalized definition. An associated
/// type the trait type states bounds the one the obligation settles, as a requirement's does.
///
/// The signature opens the function's own type parameters afresh at each call, and each
/// requirement it states becomes an obligation at the call's types.
fn emit_trait_fn(
    trait_: Trait,
    function: &str,
    operands: &mut [Type],
    assoc: &mut [(Assoc, Type)],
    placed: &mut CallObligation,
    node_id: NodeId,
    ctx: &mut InferCtx,
) -> Result<Type, LocatedInferError> {
    let declared = trait_.function(function).cloned().unwrap_or_else(|| {
        panic!("lowering names a function `{trait_}` declares, got `{trait_}::{function}`")
    });
    let at = || format!("{trait_}::{function}");
    for slot in operands
        .iter_mut()
        .filter(|slot| !matches!(slot, Type::Hole))
    {
        *slot = ctx.normalize_annotation(slot);
    }
    let (settled, obligation) = ctx.require_trait_obligation(
        trait_.clone(),
        node_id,
        &operands.iter().collect::<Vec<_>>(),
        &trait_.assocs(),
        None,
        &at,
    )?;
    if operands.iter().any(|ty| matches!(ty, Type::Hole)) {
        for (slot, position) in operands.iter_mut().zip(obligation.operands()) {
            if matches!(slot, Type::Hole) {
                *slot = position.expect("the obligation watches every operand");
            }
        }
    }
    // A call its types already answer with an instance whose functions are a group being
    // emitted, as a call within that `instance` block is, binds that function first, as a
    // reference to a member does. A call whose argument has not reached it yet is asked again by
    // the application that passes it (`Typing::bind_instance_function_called`).
    bind_selected_instance_function(&obligation, function, operands, ctx)?;
    *placed = CallObligation::placed(std::rc::Rc::clone(&obligation));
    for (name, stated) in assoc.iter_mut() {
        let at_name = trait_
            .assocs()
            .iter()
            .position(|n| n == name)
            .expect("lowering names an associated type the trait declares");
        *stated = ctx.normalize_annotation(stated);
        ctx.require_sub(&settled[at_name], stated, &at)?;
    }
    let Signature {
        params,
        inputs,
        output,
        requires,
        capabilities,
    } = &declared.signature;
    let settled: Vec<(Assoc, Type)> = trait_.assocs().into_iter().zip(settled).collect();
    let mut opened = trait_.params_at(operands, &settled);
    for param in params {
        opened.insert(param.id, ctx.fresh());
    }
    for requirement in requires {
        let requirement = requirement.map_types(|t| replace_params(t, &opened));
        let at = || {
            format!(
                "the requirement {}(…) of `{trait_}::{function}`",
                requirement.trait_
            )
        };
        require_stated(&requirement, node_id, &at, ctx)?;
    }
    // A call does what the signature states, whichever instance it reaches: each instance's
    // function is bounded by the signature (`docs/chl-spec.md`, "Effects in traits").
    let mut ty = replace_params(
        &function_over(inputs, output.clone()).with_capabilities(capabilities.clone()),
        &opened,
    );
    ctx.type_annotation_predicates(&mut ty)?;
    Ok(ctx.normalize_trait_call(&ty, &trait_, &obligation))
}

/// Emit the function `function` of the instance `obligation` selects first, where that
/// instance's functions are a group being emitted and the call is at the instance's own
/// types: its operands, read through the bounds they have gathered, bind each of the head's
/// variables to the parameter the group's function opened for it. A call at other types is
/// another specialization's, which the chain rule at coalesce judges, and orders nothing.
pub(super) fn bind_selected_instance_function(
    obligation: &TraitObligation,
    function: &str,
    operands: &[Type],
    ctx: &mut InferCtx,
) -> Result<(), LocatedInferError> {
    let Some(instance) = obligation.selected_instance() else {
        return Ok(());
    };
    let Some(crate::ccl::infer::solver::traits::Implementation::Binding(binding)) =
        instance.implementation(function)
    else {
        return Ok(());
    };
    let gathered: Option<Vec<Type>> = operands
        .iter()
        .map(|x| gathered_type(ctx.solver(), x))
        .collect();
    let at_own_types = gathered
        .and_then(|operands| instance.bind(ctx.solver(), &operands))
        .is_some_and(|bound| {
            instance.params.iter().all(|p| {
                bound
                    .get(&p.id)
                    .is_some_and(|t| ctx.opened_param(p.id).is_some_and(|opened| opened == *t))
            })
        });
    if !at_own_types {
        return Ok(());
    }
    // The open group binding the instance's functions binds one copy of them: the module's
    // own, or a run's or an import's.
    let copy = ctx.groups.iter().rev().find_map(|group| {
        group
            .members
            .iter()
            .map(|m| &m.binding.name)
            .find(|name| ctx.instances.declared_binding(name) == Some(binding))
            .cloned()
    });
    if let Some(copy) = copy {
        emit_group_member_for(&copy, ctx)?;
    }
    Ok(())
}

/// The type `ty` states: itself, or the first bound its variable has gathered.
fn gathered_type(solver: &mut Solver, ty: &Type) -> Option<Type> {
    use std::ops::ControlFlow;
    match ty.lets_distributed().peel_refinements() {
        Type::Infer(var) => for_each_gathered_bound(solver, var, |b| ControlFlow::Break(b.clone())),
        Type::Hole | Type::SharedHole(_) => None,
        other => Some(other.clone()),
    }
}

/// Check the bounds, requirements, and predicates of one function use.
fn check_instance(
    mut scheme_use: SchemeUse,
    name: &dyn std::fmt::Display,
    node_id: NodeId,
    argument: Option<&Expr>,
    ascribed: Option<&Type>,
    ctx: &mut InferCtx,
) -> Result<Type, LocatedInferError> {
    let result = if argument.is_none()
        && let Some(Type::Fun { binder, domain, .. }) = ascribed.map(Type::former)
        && scheme_use
            .poly
            .requires
            .iter()
            .any(|r| r.reads_function_argument())
    {
        let binder = crate::ccl::subst::named_binder(binder);
        ctx.under_formal_input(&binder, domain, |ctx, value| {
            emit_instance(&mut scheme_use, name, node_id, Some(value), ascribed, ctx)
        })
    } else {
        emit_instance(&mut scheme_use, name, node_id, argument, ascribed, ctx)
    };
    ctx.remember_channel_names(node_id, scheme_use.channel_names());
    result
}

fn emit_instance(
    scheme_use: &mut SchemeUse,
    name: &dyn std::fmt::Display,
    node_id: NodeId,
    argument: Option<&Expr>,
    ascribed: Option<&Type>,
    ctx: &mut InferCtx,
) -> Result<Type, LocatedInferError> {
    let reads_comparison = scheme_use
        .poly
        .subtypes
        .iter()
        .any(|r| r.reads_function_argument());
    let abstract_call = argument.is_none()
        && (reads_comparison
            || scheme_use
                .poly
                .requires
                .iter()
                .any(|r| r.reads_function_argument()));
    if abstract_call {
        scheme_use.under_formal_arguments(ctx.solver());
    }
    // A family application can record a term naming any of the scheme's proofs as
    // soon as its type is transported. Give those proofs their identities first.
    let proofs: Vec<_> = scheme_use
        .poly
        .requires
        .iter()
        .enumerate()
        .map(|(index, r)| {
            prepare_stated(
                r,
                &scheme_use.requirement_binders(index),
                Some(&scheme_use.poly),
                node_id,
                ctx,
            )
        })
        .collect();
    scheme_use.prepare_call(ctx.solver(), &proofs, argument);
    let mut ty = scheme_use.body(ctx.solver());
    let requirement_lookups = scheme_use.requirement_lookups(ctx.solver());
    let requirements = scheme_use.requirements_at(ctx.solver(), argument);
    let clause_parameters = scheme_use.clause_parameters();
    for var in clause_parameters.values() {
        var.note_use(ctx.solver(), node_id);
    }
    let kinds = scheme_use.function_kinds(ctx.solver());
    let capabilities = ctx.instance_capability_premises(scheme_use, argument);
    kinds.emit(ctx.solver());
    let capability_effects = capabilities.emit(ctx.solver(), node_id);
    ty = ctx.normalize_instance_position(&ty, &clause_parameters, Variance::Covariant);
    scheme_use.declare_premise_lets(ctx.solver());
    let at_bound = || format!("the bound of a type parameter of `{name}`");
    let mut dependent = Vec::new();
    for i in 0..scheme_use.poly.subtypes.len() {
        if scheme_use.poly.subtypes[i].defines_family {
            continue;
        }
        let relation = scheme_use.subtype(ctx.solver(), i);
        if relation.reads_function_argument() {
            dependent.push(relation);
        } else {
            ctx.require_instance_relation(relation, &clause_parameters, &at_bound)?;
        }
    }
    // Memberships can introduce parameters too. Read them before finding the
    // transitive set of declared parameter bounds and check them after the bounds.
    let memberships = scheme_use.memberships(ctx.solver());
    for relation in scheme_use.parameter_bounds(ctx.solver()) {
        ctx.require_instance_relation(relation, &clause_parameters, &at_bound)?;
    }
    for membership in memberships {
        let at = || format!("the kinding premise of `{name}`");
        let new_names: Vec<_> = membership
            .binders
            .iter()
            .map(|(n, _)| Name::fresh_like(n))
            .collect();
        let renamed = {
            let _g = crate::ccl::provenance::enter(
                node_id,
                "infer.quantified_membership",
                crate::ccl::provenance::Nature::Machinery,
            );
            membership.with_binders_named(&mut ctx.solver, &new_names)
        };
        with_scope(&renamed.binders, ctx, |ctx| {
            ctx.require_membership(&renamed.ty, &renamed.kind, &at)
        })?;
    }
    if (!requirements.is_empty() || !dependent.is_empty())
        && let Some(Type::Fun {
            domain: input,
            fun_kind: FunKind::Compute,
            ..
        }) = ascribed.map(Type::former)
        && let Type::Fun {
            domain,
            fun_kind: FunKind::Compute,
            ..
        } = ty.former()
        && !input.former().is_unresolved()
    {
        // A written function type states the inputs used to prove the instantiated
        // premises. Feed those inputs into the use before proving its premises.
        let input = ctx.normalize(input);
        ctx.require_sub(&input, domain, &|| {
            format!("the annotated argument type of `{name}`")
        })?;
    }
    let check_requirements =
        |ctx: &mut InferCtx, values: Option<&Expr>| -> Result<(), LocatedInferError> {
            if let Some(values) = values
                && let Type::Fun {
                    binder, codomain, ..
                } = ty.former()
            {
                let at_call = |ctx: &mut InferCtx, t: &Type| {
                    crate::ccl::subst::discharge_at_binder_in(ctx.solver(), binder, values, t)
                };
                // Substitute the collection value but keep the key's declared
                // type at this call. Substituting the key term first can replace
                // a shared parameter by just one argument's singleton type.
                let check_key = |ctx: &mut InferCtx, formal: &Type, actual: &Type| {
                    if let (Type::FamilyApp(app), Type::FamilyApp(value)) = (formal, actual)
                        && let Some((_, key)) = app.lookup_arguments()
                    {
                        let key_type = at_call(ctx, &key.ty);
                        ctx.require_lookup_key(value, &key_type, &at_bound)?;
                    }
                    Ok::<_, LocatedInferError>(())
                };
                for relation in dependent {
                    let actual = relation.map_types(|ty| at_call(ctx, ty));
                    check_key(ctx, &relation.lower, &actual.lower)?;
                    ctx.require_instance_relation(actual, &clause_parameters, &at_bound)?;
                }
                if argument.is_some() {
                    for formal in requirement_lookups.into_iter().chain(
                        codomain
                            .lookups()
                            .into_iter()
                            .map(|app| Type::FamilyApp(app.clone())),
                    ) {
                        let actual = at_call(ctx, &formal);
                        check_key(ctx, &formal, &actual)?;
                    }
                }
            }
            for (r, demand) in requirements.iter().zip(proofs.iter().cloned()) {
                let at = || format!("the requirement {}(…) of `{name}`", r.trait_);
                emit_stated(r, demand, node_id, &clause_parameters, &at, ctx)?;
            }
            Ok(())
        };
    if abstract_call && let Type::Fun { binder, domain, .. } = ty.former() {
        let input = match ascribed.map(Type::former) {
            Some(Type::Fun { domain, .. }) => domain,
            _ => domain,
        };
        let binder = crate::ccl::subst::named_binder(binder);
        if reads_comparison {
            ctx.under_formal_input(&binder, input, |ctx, value| {
                check_requirements(ctx, Some(value))
            })?;
        } else {
            ctx.with_argument_assumptions(
                &binder,
                || (**input).clone(),
                |ctx| check_requirements(ctx, None),
            )?;
        }
    } else {
        check_requirements(ctx, argument)?;
    }
    for (owner, premise, assoc) in capability_effects {
        let proof = proofs[premise]
            .as_ref()
            .expect("an associated effect has a trait proof");
        ctx.link_effect(proof, assoc, owner);
    }
    Ok(ty)
}

/// Prove a quantified requirement under new binders with the same index types.
fn quantified_trait(r: &TraitRequirement, node_id: NodeId, ctx: &mut InferCtx) -> TraitRequirement {
    if r.binders.is_empty() {
        return r.clone();
    }
    let fresh: Vec<Name> = r.binders.iter().map(|(n, _)| Name::fresh_like(n)).collect();
    let _g = crate::ccl::provenance::enter(
        node_id,
        "infer.quantified_requirement",
        crate::ccl::provenance::Nature::Machinery,
    );
    r.with_binders_named(&mut ctx.solver, &fresh)
}

fn requested_members(r: &TraitRequirement) -> Vec<Assoc> {
    let mut requested = Vec::new();
    for (name, _) in &r.assoc {
        if !requested.contains(name) {
            requested.push(name.clone());
        }
    }
    requested
}

/// Join is a constraint on its alternatives and has no trait proof to allocate.
fn prepare_stated(
    r: &TraitRequirement,
    binders: &[Name],
    declaration: Option<&PolyType>,
    node_id: NodeId,
    ctx: &mut InferCtx,
) -> Option<std::rc::Rc<TraitObligation>> {
    if r.trait_.is_std(StdTrait::Join) {
        return None;
    }
    ctx.under_binders(binders, |ctx| {
        ctx.with_demand_at(r.at, |ctx| {
            let demand = ctx.prepare_trait_obligation(
                r.trait_.clone(),
                node_id,
                &requested_members(r),
                None,
            );
            if let Some(poly) = declaration {
                for (member, ty) in &r.assoc {
                    if poly.declares_member_at(ty) {
                        demand.bind_exact_member(member);
                    }
                }
            }
            if let Some(source) = r.obligation_source {
                demand.inherit_diagnostic_source(source);
            }
            Some(demand)
        })
    })
}

fn emit_stated(
    r: &TraitRequirement,
    demand: Option<std::rc::Rc<TraitObligation>>,
    node_id: NodeId,
    parameters: &HashMap<TypeParamId, std::rc::Rc<CapabilityVar>>,
    at: &dyn Fn() -> String,
    ctx: &mut InferCtx,
) -> Result<Option<std::rc::Rc<TraitObligation>>, LocatedInferError> {
    // An assumption over the same telescope applies at the
    // obligation's own binders. Compare the domains in that common
    // scope, including any references to earlier indices.
    if !r.binders.is_empty()
        && let Some(demand) = &demand
    {
        let binders: Vec<_> = r.binders.iter().map(|(n, _)| n.clone()).collect();
        let _g = crate::ccl::provenance::enter(
            node_id,
            "infer.quantified_requirement",
            crate::ccl::provenance::Nature::Machinery,
        );
        for assumption in &ctx.assumptions {
            if assumption.trait_ != r.trait_ || assumption.binders.len() != r.binders.len() {
                continue;
            }
            let mut aligned = assumption.with_binders_named(&mut ctx.solver, &binders);
            if aligned
                .binders
                .iter()
                .zip(&r.binders)
                .all(|((_, a), (_, b))| crate::ccl::ty::cmp_type_for_term(a, b).is_eq())
            {
                aligned.binders.clear();
                demand.assume_more(&[std::rc::Rc::new(aligned)]);
            }
        }
    }
    if let (Some(demand), Some(refinement)) = (&demand, &r.output_refinement) {
        demand.refine_output(refinement.clone());
    }
    with_scope(&r.binders, ctx, |ctx| {
        let operands: Vec<_> = r
            .args
            .iter()
            .enumerate()
            .map(|(i, ty)| ctx.instance_operand(ty, parameters, Some((&r.trait_, &[i as u8])), at))
            .collect::<Result<_, _>>()?;
        let Some(demand) = demand else {
            ctx.with_demand_at(r.at, |ctx| {
                ctx.emit_join_requirement(r, &operands, node_id, at)
            })?;
            return Ok(None);
        };
        demand.match_shared_operands(&ctx.solver, &operands);
        let args = operands.iter().collect::<Vec<_>>();
        let (settled, obligation) =
            ctx.with_demand_at(r.at, |ctx| ctx.emit_trait_obligation(demand, &args, at))?;
        let requested = requested_members(r);
        for (member, named) in &r.assoc {
            let supplied = &settled[requested.iter().position(|n| n == member).unwrap()];
            let exact = obligation.binds_exact_member(member);
            let variance = if exact {
                Variance::Invariant
            } else {
                Variance::Contravariant
            };
            let named = ctx.normalize_instance_position(named, parameters, variance);
            ctx.require_sub(supplied, &named, at)?;
            if exact {
                ctx.require_sub(&named, supplied, at)?;
            }
        }
        ctx.link_requirement_effects(r, &obligation, parameters);
        Ok(Some(obligation))
    })
}

/// A specialization checks the body with fresh parameters. The same trait proof
/// defines the associated types and effects the body can name once the caller's
/// arguments have constrained those parameters.
pub(super) fn require_specialization_members(
    poly: &PolyType,
    requires: &[std::rc::Rc<TraitRequirement>],
    node_id: NodeId,
    clauses: &HashMap<TypeParamId, std::rc::Rc<CapabilityVar>>,
    ctx: &mut InferCtx,
) -> Result<(), LocatedInferError> {
    for r in requires {
        if r.effect_assoc.is_empty() && !r.assoc.iter().any(|(_, ty)| poly.declares_member_at(ty)) {
            continue;
        }
        let r = quantified_trait(r, node_id, ctx);
        let names: Vec<_> = r.binders.iter().map(|(n, _)| n.clone()).collect();
        let demand = prepare_stated(&r, &names, Some(poly), node_id, ctx);
        let r = ctx.under_binders(&names, |ctx| r.map_types(|ty| ctx.normalize_annotation(ty)));
        let at = || {
            format!(
                "the requirement {}(…) of the specialized definition",
                r.trait_
            )
        };
        emit_stated(&r, demand, node_id, clauses, &at, ctx)?;
    }
    Ok(())
}

/// Allocate and record the trait premise as an ordinary obligation.
pub(super) fn require_stated(
    r: &TraitRequirement,
    node_id: NodeId,
    at: &dyn Fn() -> String,
    ctx: &mut InferCtx,
) -> Result<Option<std::rc::Rc<TraitObligation>>, LocatedInferError> {
    let r = quantified_trait(r, node_id, ctx);
    let binders: Vec<_> = r.binders.iter().map(|(name, _)| name.clone()).collect();
    let demand = prepare_stated(&r, &binders, None, node_id, ctx);
    emit_stated(&r, demand, node_id, &HashMap::new(), at, ctx)
}

/// Replace the `Method` placeholder `function` with the candidate its receiver's type names
/// (`src/ccl/design/nominal-types.md`, "Method calls").
///
/// The receiver is the argument, or the first component of the argument's tuple type. Its type is
/// what the program has stated before the call: the type itself, or the bounds its
/// variable has gathered so far. Where that names no type yet, the call waits for it
/// ([`Typing::defer_method`]).
fn resolve_method<C: Typing>(
    function: &mut Expr,
    arg_ty: &Type,
    ctx: &mut C,
) -> Result<(), LocatedInferError> {
    let node = function.node_id();
    let TypedExprNode::Method { name, args, .. } = &function.node else {
        unreachable!("`resolve_method` is called on a `Method`")
    };
    let receiver_ty = if *args > 0 {
        first_component(ctx.solver(), arg_ty)
    } else {
        Some(arg_ty.clone())
    };
    let unresolved = |receiver| InferError::UnresolvedMethod {
        method: name.clone(),
        receiver,
    };
    let Some(receiver_ty) = receiver_ty else {
        return Err(ctx.raise(unresolved(None)));
    };
    let receiver = ctx.read_value_type(&receiver_ty);
    let decl = match nominal_head(ctx.solver(), &receiver) {
        Head::Nominal(decl) => decl,
        Head::Unknown => return ctx.defer_method(function, &receiver),
        Head::Other(ty) => return Err(ctx.raise(unresolved(Some(ty)))),
        Head::Two(a, b) => {
            return Err(ctx.raise(InferError::AmbiguousReceiver {
                method: name.clone(),
                types: (a.name.to_string(), b.name.to_string()),
            }));
        }
    };
    let TypedExprNode::Method {
        name,
        args,
        candidates,
        ..
    } = &mut function.node
    else {
        unreachable!("`resolve_method` is called on a `Method`")
    };
    let Some(at) = reached_candidate(candidates, &decl, ctx) else {
        let receiver = method_receiver(ctx.solver(), &decl, node);
        return Err(ctx.raise(InferError::UnresolvedMethod {
            method: name.clone(),
            receiver: Some(receiver),
        }));
    };
    let chosen = candidates.swap_remove(at);
    if chosen.params != *args {
        return Err(ctx.raise(InferError::MethodArity {
            method: format!("{}::{name}", decl.name),
            params: chosen.params,
            args: *args,
        }));
    }
    let site = function.site.take();
    *function = chosen.function;
    function.site = site;
    Ok(())
}

/// The candidate among `candidates` a call reaches for `decl`'s method: the first one bound
/// at the call. Failing that, the first one lowering found, which then reports itself
/// unbound, as a module function called above its `def` does. A copy linking added is taken
/// only where it is bound.
fn reached_candidate<C: Typing>(
    candidates: &[crate::ccl::MethodCandidate],
    decl: &crate::ccl::nominal::NominalDecl,
    ctx: &C,
) -> Option<usize> {
    let in_scope = |c: &crate::ccl::MethodCandidate| matches!(&c.function.node, TypedExprNode::Var(name) if ctx.binds(name));
    candidates
        .iter()
        .position(|c| *c.decl == *decl && in_scope(c))
        .or_else(|| candidates.iter().position(|c| *c.decl == *decl && !c.copy))
}

/// `decl` applied to its own type parameters, the receiver an unresolved method call on it
/// names. A family parameter is applied to terms naming its binders, which mint under the
/// call's node.
fn method_receiver(
    solver: &mut Solver,
    decl: &std::rc::Rc<crate::ccl::nominal::NominalDecl>,
    call: NodeId,
) -> Type {
    let _g = crate::ccl::provenance::enter(
        call,
        "infer.method_receiver",
        crate::ccl::provenance::Nature::Machinery,
    );
    decl.applied_to_params(solver, &mut |n, ty| Expr::var(n).with_ty(ty))
}

/// Defer the method call whose placeholder is `function` until its receiver's type,
/// `receiver`, is known (`src/ccl/design/nominal-types.md`, "Method calls").
///
/// The call reaches one candidate for each type declaring the method, as it would were the
/// type known here, and each is a row of an obligation of the method's trait on the receiver:
/// the method's scheme, a function of the block being emitted that is not emitted yet, or the
/// error the call raises if the type turns out to be that one. The placeholder keeps the
/// reached candidates and the obligation, by which coalescing replaces it with the selected
/// candidate, and its type is the one the selected method's type flows into.
pub(super) fn defer_method(
    function: &mut Expr,
    receiver: &Type,
    ctx: &mut InferCtx,
) -> Result<(), LocatedInferError> {
    let node = function.node_id();
    let TypedExprNode::Method {
        name,
        args,
        candidates,
        ..
    } = &mut function.node
    else {
        unreachable!("`defer_method` is called on a `Method`")
    };
    let (name, args, candidates) = (name.clone(), *args, std::mem::take(candidates));
    let mut decls: Vec<std::rc::Rc<crate::ccl::nominal::NominalDecl>> = Vec::new();
    for c in &candidates {
        if !decls.contains(&c.decl) {
            decls.push(std::rc::Rc::clone(&c.decl));
        }
    }
    let mut reached_at = Vec::new();
    let mut rows = Vec::new();
    for decl in decls {
        let at = reached_candidate(&candidates, &decl, ctx);
        let target = match at {
            Some(at) => reached_target(&candidates[at], &name, args, ctx),
            None => Err(Box::new(InferError::UnresolvedMethod {
                method: name.clone(),
                receiver: Some(method_receiver(ctx.solver(), &decl, node)),
            })),
        };
        reached_at.extend(at);
        rows.push(MethodRow { decl, target });
    }
    let mut candidates: Vec<Option<_>> = candidates.into_iter().map(Some).collect();
    let reached: Vec<_> = reached_at
        .into_iter()
        .filter_map(|at| candidates[at].take())
        .collect();
    let function_ty = ctx.fresh();
    let obligation = ctx.require_method(&name, rows, &function_ty, receiver, node)?;
    let TypedExprNode::Method {
        candidates,
        obligation: placed,
        ..
    } = &mut function.node
    else {
        unreachable!("`defer_method` is called on a `Method`")
    };
    *candidates = reached;
    *placed = CallObligation::placed(obligation);
    function.ty = function_ty;
    Ok(())
}

/// The method `chosen` references, which a deferred call of `name` passing `args` arguments
/// after its receiver reaches if its receiver's type is `chosen`'s; otherwise the error that
/// call raises. A function of a block being emitted is emitted only once its row is
/// selected ([`instantiate_selected_methods`]): emitting it now may reach the function
/// the call stands in, which the call reaches only if the type turns out to be that one.
fn reached_target(
    chosen: &crate::ccl::MethodCandidate,
    name: &str,
    args: usize,
    ctx: &mut InferCtx,
) -> Result<MethodTarget, Box<InferError>> {
    if chosen.params != args {
        return Err(Box::new(InferError::MethodArity {
            method: format!("{}::{name}", chosen.decl.name),
            params: chosen.params,
            args,
        }));
    }
    let TypedExprNode::Var(binding) = &chosen.function.node else {
        unreachable!("a method's candidate references its binding")
    };
    match group_member_state(binding, ctx) {
        // The function the call stands in, which calling would make a cycle.
        Some(MemberState::InProgress(names)) => {
            return Err(Box::new(InferError::DefinitionCycle { names }));
        }
        Some(MemberState::Pending(..)) => return Ok(MethodTarget::Member(binding.clone())),
        Some(MemberState::Done) | None => {}
    }
    ctx.note_use(binding);
    match ctx.scopes.lookup(binding) {
        Some(bound) => Ok(MethodTarget::Scheme(bound.scheme.clone())),
        None => Err(Box::new(InferError::UnboundVariable(binding.to_string()))),
    }
}

/// Check each newly selected method at its use site before generalizing the enclosing
/// definition. A pending block member must be emitted before its scheme is available.
pub(super) fn instantiate_selected_methods(ctx: &mut InferCtx) -> Result<(), LocatedInferError> {
    loop {
        let Some(call) = ({
            let mut selected = ctx.selected_methods.borrow_mut();
            (!selected.is_empty()).then(|| selected.remove(0))
        }) else {
            return Ok(());
        };
        let at = call.method_use();
        let node = at.site.node;
        let prev = ctx.enter_node(node);
        let instantiated = (|| {
            let member_scheme;
            let scheme = match call.selected_target() {
                MethodTarget::Scheme(scheme) => scheme,
                MethodTarget::Member(member) => {
                    emit_group_member_for(member, ctx)?;
                    ctx.note_use(member);
                    let bound = ctx.scopes.lookup(member).ok_or_else(|| {
                        ctx.raise(InferError::UnboundVariable(member.to_string()))
                    })?;
                    member_scheme = bound.scheme.clone();
                    &member_scheme
                }
            };
            let channels = ctx.take_channel_names(node);
            let scheme_use = scheme.at_use(
                &mut ctx.solver,
                at.level,
                &at.telescope,
                at.site,
                &at.assumptions,
                channels,
            );
            let level = std::mem::replace(&mut ctx.level, at.level);
            let telescope = std::mem::replace(&mut ctx.telescope, at.telescope);
            let assumptions = std::mem::replace(&mut ctx.assumptions, at.assumptions);
            let checked = check_instance(scheme_use, &call.trait_.name(), node, None, None, ctx);
            ctx.assumptions = assumptions;
            ctx.telescope = telescope;
            ctx.level = level;
            ctx.deposit_method(&call, checked?)
        })();
        ctx.leave_node(prev);
        if let Err(error) = instantiated {
            ctx.selected_methods.borrow_mut().clear();
            return Err(error);
        }
    }
}

/// Visit each bound `var` has gathered so far, following variable-to-variable bounds, with
/// refinements peeled. `f` sees every bound that is not a variable, and ends the walk with
/// `Break`.
fn for_each_gathered_bound<B>(
    solver: &mut Solver,
    var: &std::rc::Rc<crate::ccl::InferVar>,
    mut f: impl FnMut(&Type) -> std::ops::ControlFlow<B>,
) -> Option<B> {
    let mut seen = std::collections::HashSet::new();
    let mut stack = vec![std::rc::Rc::clone(var)];
    while let Some(v) = stack.pop() {
        if !seen.insert(v.uid) {
            continue;
        }
        let bounds = v.bounds(solver);
        // Content reached this variable along the owning edge.
        for b in bounds.lower().iter().chain(bounds.upper().iter()) {
            match b.ty.lets_distributed().peel_refinements() {
                Type::Infer(next) => stack.push(std::rc::Rc::clone(next)),
                other => {
                    if let std::ops::ControlFlow::Break(found) = f(other) {
                        return Some(found);
                    }
                }
            }
        }
    }
    None
}

/// The first component of the tuple `ty` is: directly, or through the bounds its variable
/// has gathered, as when the argument tuple is named by a binding. `None` where nothing
/// states a tuple yet.
fn first_component(solver: &mut Solver, ty: &Type) -> Option<Type> {
    use std::ops::ControlFlow;
    match ty.lets_distributed().peel_refinements() {
        Type::Tuple(elts) => elts.first().cloned(),
        Type::Infer(var) => for_each_gathered_bound(solver, var, |b| match b {
            Type::Tuple(elts) => ControlFlow::Break(elts.first().cloned()),
            _ => ControlFlow::Continue(()),
        })
        .flatten(),
        _ => None,
    }
}

/// What a receiver's type says about the nominal type it is.
enum Head {
    Nominal(std::rc::Rc<crate::ccl::nominal::NominalDecl>),
    /// Nothing stated yet: a variable without a bound naming a type.
    Unknown,
    /// A type that is not nominal.
    Other(Type),
    /// Two nominal types, which have no join.
    Two(
        std::rc::Rc<crate::ccl::nominal::NominalDecl>,
        std::rc::Rc<crate::ccl::nominal::NominalDecl>,
    ),
}

/// The nominal type `ty` names: directly, or through the bounds its variable has
/// gathered.
fn nominal_head(solver: &mut Solver, ty: &Type) -> Head {
    use std::ops::ControlFlow;
    match ty.former() {
        Type::Nominal(decl, _) => Head::Nominal(decl.clone()),
        Type::Infer(var) => {
            let mut found: Option<std::rc::Rc<crate::ccl::nominal::NominalDecl>> = None;
            let two = for_each_gathered_bound(solver, var, |b| match (b, &found) {
                (Type::Nominal(decl, _), Some(first)) if first != decl => {
                    ControlFlow::Break(Head::Two(first.clone(), decl.clone()))
                }
                (Type::Nominal(decl, _), _) => {
                    found = Some(decl.clone());
                    ControlFlow::Continue(())
                }
                _ => ControlFlow::Continue(()),
            });
            two.unwrap_or_else(|| found.map_or(Head::Unknown, Head::Nominal))
        }
        Type::Hole | Type::SharedHole(_) => Head::Unknown,
        other => Head::Other(other.clone()),
    }
}

/// Emit a single Case branch: its guard must be `Bool`; the node takes the
/// body's type. The pattern binding (if any) is already in scope.
fn emit_case_branch<C: Typing>(b: &mut Branch, ctx: &mut C) -> Result<Type, LocatedInferError> {
    let guard_ty = emit_value_read(&mut b.guard, ctx)?;
    // One-way: a guard must *be* a `Bool`, not be exactly `Bool`. A refined boolean
    // is still a boolean, and a refinement drops on the way up.
    ctx.require_sub(&guard_ty, &prim(BaseType::Bool), &|| {
        "Case guard".to_string()
    })?;
    // A **value** operand: the arms join, and rule 2 keeps `Mut` out of every
    // composite, so a mutable variable mention in an arm is a read. Letting the place
    // through instead makes the join itself `Mut`-typed — `x if c else y` over two
    // mutable variables would denote a place whose writer the compiler cannot trace, and
    // the position that catches that (`bump(x if c else y)`) reads the argument
    // *node*, not its type, precisely because the type is a value.
    emit_value_read(&mut b.body, ctx)
}

/// Type `raise value` (`docs/chl-spec.md`, "Exceptions"): the value is read, and the
/// enclosing body raises it at its type. The `raise` itself stands at whatever type its
/// position expects, so it adds no lower bound to a join ([`Typing::raise_type`]).
pub(super) fn emit_raise<C: Typing>(
    value: &mut Expr,
    site: NodeId,
    recorded: &Type,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    let raised = emit_value_read(value, ctx)?;
    ctx.record_raise(site, &raised);
    Ok(ctx.raise_type(recorded))
}

/// Type `try: body except 𝑇ᵢ as 𝑒ᵢ: handlerᵢ` (`docs/chl-spec.md`, "Exceptions"): the join of
/// the body's value and every handler's, as a `Case`'s arms join. Each handler binds its
/// exception at the type it catches. The body's exceptions reach the enclosing body less
/// those a clause catches ([`Typing::try_body`]).
pub(super) fn emit_try<C: Typing>(
    body: &mut Expr,
    handlers: &mut [crate::ccl::expr::Handler],
    node: NodeId,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    for h in handlers.iter_mut() {
        ctx.type_annotation_predicates(&mut h.catches)?;
        h.catches = ctx.normalize(&h.catches);
    }
    let catches: Vec<Type> = handlers.iter().map(|h| h.catches.clone()).collect();
    let body_ty = ctx.try_body(node, &catches, |ctx| emit_value_read(body, ctx))?;
    let result_ty = ctx.fresh_join();
    ctx.record_join_operand(&result_ty, &body_ty, false);
    ctx.require_sub(&body_ty, &result_ty, &|| "try body".to_string())?;
    for h in handlers.iter_mut() {
        h.binding.ty = h.catches.clone();
        let (name, ty) = (h.binding.name.clone(), h.binding.ty.clone());
        let handler_ty = ctx.scoped_input(&name, &ty, |ctx| emit_value_read(&mut h.body, ctx))?;
        let handler_ty = ctx.close_pattern_type(&name, handler_ty);
        ctx.record_join_operand(&result_ty, &handler_ty, false);
        ctx.require_sub(&handler_ty, &result_ty, &|| "except clause".to_string())?;
    }
    Ok(ctx.join_result(result_ty))
}

pub(super) fn emit_variant_ctor<C: Typing>(
    tag: &Label,
    payload: &mut Expr,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    let payload_ty = emit_value_read(payload, ctx)?;
    let mut tags = BTreeMap::new();
    tags.insert(FieldKey::Name(tag.clone()), payload_ty);
    Ok(variant_type(tags))
}

/// The constructor `ctor` of the nominal type `decl` builds `decl` with the payload
/// below the constructor's parameter type (`src/ccl/design/nominal-types.md`,
/// "The constructor rule"). A constructor function uses its declared type parameters
/// for the nominal arguments so that the result and its refinements name the same types.
/// A nullary constructor takes fresh arguments.
///
/// The parameter type is compared with its refinements stripped. The node is only the
/// body of the function its declaration lowers to, whose annotation states the parameter
/// type in full, or a constructor that declares no parameters, so each call discharges the
/// refinements where it applies that function ([`TypedExprNode::NominalCtor`]).
pub(super) fn emit_nominal_ctor<C: Typing>(
    decl: &std::rc::Rc<crate::ccl::nominal::NominalDecl>,
    ctor: &str,
    payload: &mut Expr,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    let payload_ty = emit_value_read(payload, ctx)?;
    let declared = decl.ctor(ctor).unwrap_or_else(|| {
        panic!(
            "`{}` declares no constructor `{ctor}`; lowering builds a nominal constructor \
             only from the declaration",
            decl.name
        )
    });
    let args = nominal_arguments(decl, ctx, !declared.params.is_empty());
    let instantiated = decl.instantiate(ctx.solver(), &declared.payload(), &args);
    let expected = crate::ccl::ccl_utils::strip_refinements_in(ctx.solver(), &instantiated);
    let expected = ctx.normalize(&expected);
    ctx.require_sub(&payload_ty, &expected, &|| {
        format!("the argument of constructor `{}::{ctor}`", decl.name)
    })?;
    if !crate::ccl::nominal::states_constructors(decl) {
        return Ok(Type::Nominal(decl.clone(), args));
    }
    // A constructed value states which constructor built it and what its payload is
    // (`docs/chl-spec.md`, "Constructors state what they build"), whatever the payload's form.
    let _g = crate::ccl::provenance::enter(
        payload.node_id(),
        "infer.ctor_refinements",
        crate::ccl::provenance::Nature::Machinery,
    );
    let ctor = crate::ccl::CtorRef {
        decl: decl.clone(),
        ctor: ctor.into(),
    };
    let refinements = crate::ccl::nominal::ctor_refinements(
        ctx.solver(),
        &ctor,
        &args,
        payload.clone_preserving_ids(),
    );
    Ok(Type::refined(
        Type::Nominal(decl.clone(), args),
        refinements,
    ))
}

/// Use the constructor function's ordinary arguments where available. A fresh family is
/// a variable minted under its index binders, like a function's codomain variable
/// (`src/ccl/design/nominal-types.md`, "Family parameters").
fn nominal_arguments<C: Typing>(
    decl: &crate::ccl::nominal::NominalDecl,
    ctx: &mut C,
    uses_declared_arguments: bool,
) -> Vec<Type> {
    fn under<C: Typing>(binders: &[(Name, Type)], ctx: &mut C) -> Type {
        match binders.split_first() {
            None => ctx.fresh(),
            Some(((name, domain), rest)) => ctx.scoped(name, domain, |ctx| under(rest, ctx)),
        }
    }
    let mut args: Vec<Type> = decl
        .params()
        .iter()
        .map(|p| match p.arity {
            0 if uses_declared_arguments => ctx
                .type_parameter_argument(p.id)
                .unwrap_or_else(|| ctx.fresh()),
            0 => ctx.fresh(),
            _ => Type::Hole,
        })
        .collect();
    for (i, p) in decl.params().iter().enumerate() {
        if p.arity == 0 {
            continue;
        }
        // The binders are the compiler's, so a diagnostic naming one reads it as a key rather
        // than by a spelling the program never wrote (`Name::source_spelling`).
        let binders: Vec<(Name, Type)> = decl
            .family_domains_at(i, &args)
            .into_iter()
            .map(|d| (Name::fresh("__family_k"), d))
            .collect();
        let body = under(&binders, ctx);
        args[i] = Type::family(ctx.solver(), binders, body);
    }
    args
}

/// What [`compose_chain`] reports back about the chain it walked.
struct ChainEnds {
    /// The head morphism's domain, the chain's.
    first_dom: Type,
    /// The last morphism's codomain, opened at its binder.
    cod: Type,
    /// Each morphism's binder with its domain, in order: the positions the chain's codomain
    /// is written over its input at (`src/ccl/design/type-inference.md`, "A chain names each
    /// position").
    binders: Vec<Option<(Name, Type)>>,
    /// The last morphism's type, which its own binder is read off of.
    last_ty: Type,
}

/// Type each morphism of a chain in the chain's own scope and draw the adjacency edges between
/// them (`src/ccl/design/type-inference.md`, "A chain names each position").
///
/// A morphism's binder is its input and binds within its own type alone. Its codomain is
/// opened at that binder for the adjacency with the next morphism, and a generalized type is
/// instantiated from the codomain that reaches it.
///
/// The adjacency is strict and refinement-aware: `prev_cod <: next_dom`,
/// refinements and all — no cast escape. A producer must already supply the
/// refinement its consumer demands. Join planning surfaces the join-satisfying /
/// iterated extent on each producing morphism (`planning`'s `refine_extent` /
/// iteration-source `set_extent`), so a `… ≫ (id ≫ cast({D|r} ⇒ V))` chain
/// composes because the upstream genuinely carries `{D | r}` — matched
/// structurally even across the predicate terms planning re-mints.
///
/// `as_function` destructures the resolved function in Check and
/// introduces-and-constrains in Emit. The single-sided `Var <: Var` rule leaves a
/// `Proj` morphism's domain under-determined here (it only ever gets the lower
/// bound from this forward edge); the concrete domain is rebuilt post-coalesce in
/// `coalesce_node`'s `Compose` arm from the preceding morphism's codomain, so
/// there is no reverse-adjacency constraint at emit time.
fn compose_chain<C: Typing>(
    elts: &mut [Expr],
    i: usize,
    // The previous morphism's codomain **and the binders it was taken from**: an adjacency
    // edge relates two parts cut out of two different functions, so each side carries the Σ
    // it left behind ([`Typing::require_sub_under`]).
    prev_cod: Option<(Type, Vec<crate::ccl::ty::Witness>)>,
    // The chain's input, at the head: what instantiates a generalized type there.
    head_input: Option<&Type>,
    ctx: &mut C,
) -> Result<ChainEnds, LocatedInferError> {
    let (head, rest) = elts.split_at_mut(1);
    let ty = emit_value_read(&mut head[0], ctx)?;
    // A generalized type is instantiated by what reaches it: the morphism before it, or at the
    // head the chain's own input.
    let ty = match (&prev_cod, head_input) {
        (Some((prev, _)), _) => ctx.instantiate_generalized(&ty, prev),
        (None, Some(input)) => ctx.instantiate_generalized(&ty, input),
        (None, None) => ty,
    };
    // A part the input does not fix stays generic through the rest of the chain: the
    // morphism is read at its body, and the chain's type is generic in it as well
    // (`emit_compose`).
    let ty = ctx.open_generic(ty);
    let (dom, cod) = ctx.as_function(&ty, &|| "this expression".to_string())?;
    // The morphism's binders, under the type `let`s its type holds.
    let shaped = ty.lets_distributed();
    let binders = shaped.sum_binders();
    if let Some((prev, prev_binders)) = prev_cod {
        ctx.require_sub_under(&prev, &prev_binders, &dom, &binders, &|| {
            format!("Compose[{i}]")
        })?;
    }
    let cod = crate::ccl::subst::open_codomain_in(ctx.solver(), &shaped, &cod);
    let own = match shaped.lets_distributed().peel_refinements() {
        Type::Fun { binder, .. } => binder.whole().cloned(),
        _ => None,
    };
    let here = own.clone().map(|b| (b, dom.clone()));
    if rest.is_empty() {
        return Ok(ChainEnds {
            first_dom: dom,
            cod,
            binders: vec![here],
            last_ty: ty,
        });
    }
    // A type names only the binders of the terms around it and its own
    // (`src/ccl/design/ir.md`, "Every stored type is well-scoped"), so the morphisms after this
    // one are typed outside its binder.
    let ends = compose_chain(rest, i + 1, Some((cod.clone(), binders)), None, ctx)?;
    let mut all = vec![here];
    all.extend(ends.binders);
    Ok(ChainEnds {
        first_dom: dom,
        cod: ends.cod,
        binders: all,
        last_ty: ends.last_ty,
    })
}

pub(super) fn emit_compose<C: Typing>(
    elts: &mut [Expr],
    recorded: &Type,
    node_id: NodeId,
    stamped: Option<&Type>,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    assert!(elts.len() >= 2, "Compose requires at least two elements");
    let recorded_binder = match recorded.former() {
        Type::Fun { binder, .. } => binder.whole().cloned(),
        _ => None,
    };
    let ChainEnds {
        first_dom,
        cod,
        binders,
        last_ty,
    } = compose_chain(elts, 0, None, recorded.domain().as_ref(), ctx)?;
    // The chain's kind **rides its own type**, like a lambda's (`emit_lambda`).
    // It is not the head morphism's: a head can be a re-indexing rather than a
    // decision — `id ≫ xs` and `.0 ≫ xs` denote the collection `xs` re-addressed,
    // not the compute function `id`/`.0` — so reading the head would flatten every
    // multi-generator comprehension's columns to compute functions. A rewrite that
    // rebuilds a chain carries the original node's type across, which is what puts
    // the right kind here to read.
    //
    // A chain lowered fresh has no function type yet; its kind arrives as the `data_fun`
    // annotation lowering stamps on the node, which `emit_node` applies to this
    // result. The value here is only the placeholder that stamp overwrites — it is
    // not the answer, and `emit_node` asserts that an answer exists.
    let fun_kind = match recorded.former() {
        Type::Fun { fun_kind, .. } => fun_kind.clone(),
        _ => FunKind::Compute,
    };
    // **The chain's type is a function of its input alone.** Its codomain was opened at the
    // positions the chain names, so each one it reads is written as the chain's input
    // carried there: `𝑥ᵢ ↦ 𝑘 ▷ 𝑒₀ ≫ … ≫ 𝑒ᵢ₋₁` (`src/ccl/design/type-inference.md`, "A chain
    // names each position"). A codomain not resolved yet reads them inside a variable, and
    // the discharge suspends on it.
    let position =
        crate::ccl::ccl_utils::chain_input_binder(elts, recorded_binder.as_ref(), &binders);
    let _g = crate::ccl::provenance::enter(
        node_id,
        "infer.dependent_chain",
        crate::ccl::provenance::Nature::Machinery,
    );
    let read = binders.iter().any(Option::is_some);
    // The last morphism is read at its input by dependent application
    // ([`Typing::apply`]): its codomain is still a variable minted outside its own binder,
    // and the application relates the morphism's Pi to the one it is applied as, by binder
    // correspondence, wherever the codomain's content arrives from. The positions before it
    // are discharged by substitution: the variables after them were minted inside their
    // scopes, so a substitution reaching one suspends on it.
    let last = elts.len() - 1;
    let cod = match &binders[last] {
        Some((x, item)) if *x != position => {
            let read = crate::ccl::ccl_utils::read_at_position(
                ctx.solver(),
                &elts[..last],
                &position,
                &first_dom,
                item,
            );
            let at = crate::ccl::ccl_utils::predicate_term(ctx.solver(), &read);
            ctx.scoped(&position, &first_dom, |ctx| {
                ctx.apply(&last_ty, item, &at, None, None, &|| {
                    "this expression".to_string()
                })
            })?
        }
        _ => cod,
    };
    let cod = crate::ccl::ccl_utils::over_input(
        ctx.solver(),
        elts,
        &binders[..last],
        &position,
        &first_dom,
        cod,
    );
    let names_position = crate::ccl::subst::type_free_vars(&cod).contains(&position)
        || (read && crate::ccl::subst::type_contains_infer(&cod));
    // A sum's binders are what its domain is under, and the chain's domain is its head's, so
    // the binders are the head's. The recorded kind can name others: a head read through a
    // variable that stood for it, as `Iterable::elements`'s result stands for a collection the
    // call is then removed from, was resolved with binders of its own.
    let fun_kind = match (&fun_kind, elts[0].ty.former()) {
        (
            FunKind::Data(Some(recorded_ws)),
            Type::Fun {
                fun_kind: head @ FunKind::Data(Some(head_ws)),
                ..
            },
        ) => {
            // Both name the sum the head is, so they bind the same witnesses position for
            // position; only the recorded ids can be stale.
            debug_assert_eq!(
                recorded_ws.len(),
                head_ws.len(),
                "a chain's recorded funkind and its head's name one sum, so they bind as many \
                 witnesses"
            );
            if recorded_ws
                .iter()
                .zip(head_ws.iter())
                .any(|(r, h)| r.id() != h.id())
            {
                head.clone()
            } else {
                fun_kind
            }
        }
        _ => fun_kind,
    };
    // Construction closes: the reference to the input goes back to the index form every
    // stored type is in.
    // A chain does what each of its morphisms does: a collection where it is built, a
    // function when it is called. Its kind is the stamp lowering put on it, where it has one,
    // as `emit_node` applies to this result.
    let parts: Vec<Type> = elts.iter().map(|e| e.ty.clone()).collect();
    let capabilities = ctx.composed_capabilities(stamped.unwrap_or(recorded), &parts);
    let chain = if names_position {
        Type::pi_kinded_in(ctx.solver(), position, first_dom, cod, fun_kind)
            .with_capabilities(capabilities)
    } else {
        Type::Fun {
            binder: FunBinder::None,
            fun_kind,
            domain: Box::new(first_dom),
            codomain: Box::new(cod),
            capabilities,
        }
    };
    Ok(ctx.requantify_opened(chain))
}

/// The body domain of a transaction writer: `Tuple(slot_0, …, slot_{n-1}, item)` — the
/// read-set snapshot slots followed by the iteration item, matching the body lambda's
/// `let s_i = p.i … let item = p.n` destructuring. The drive's row also carries the item's source
/// position after the item, for the writer to copy into its proposal
/// (`src/interpreter/design-operators.md`, "Ready transaction decisions"). The body reads no position,
/// and a tuple's width is part of its type, so the domain lists only what the body reads.
fn transaction_body_domain(slots: impl IntoIterator<Item = Type>, item: Type) -> Type {
    let mut dom: BTreeMap<FieldKey, Type> = BTreeMap::new();
    for (i, slot) in slots.into_iter().enumerate() {
        dom.insert(FieldKey::Index(i), slot);
    }
    let item_index = dom.len();
    dom.insert(FieldKey::Index(item_index), item);
    product(dom)
}

/// The history of each `__to_<defer>` tap a writer's decision carries: the tap's value at each
/// position of `domain`, in the order the decision lists them. A
/// transaction's tap is read keyed by the item it was committed for, so with `domain` the
/// commit clock `Txn` its positions are the domain of the writer's `source` instead
/// (`src/ccl/design/mutability.md`, "Replies ride their transaction").
///
/// The body is `(𝑝 : (slot₀, …, item)) ⇒ decision`, its codomain stored closed over `𝑝`; a
/// nested writer's body takes `(𝑝 : ((enclosing, position), (slot₀, …, item)))`. A tap whose
/// value reads `𝑝` reads the item or the enclosing value, a fed row whose keys depend on a
/// loop's position, and its history is keyed by the position: `(𝑘 : domain) ⤇ tap` with the
/// item read as `𝑘 ▷ source`, or `𝑘 ▷ (𝑒 ▷ source)` under the enclosing value `𝑒` the caller
/// names (`src/ccl/design/type-inference.md`, "A history's value may depend on its
/// position"). A tap reading a slot, the value a variable held entering the position, would
/// read the history that holds it, and is refused.
///
/// The terms the history types hold are minted for the `Transact` at `node_id`, whose type
/// carries them into the tree.
pub(super) fn writer_tap_histories(
    solver: &mut Solver,
    domain: &Type,
    body_ty: &Type,
    source: &Expr,
    enclosing: Option<(&Name, &Type)>,
    node_id: NodeId,
) -> Vec<(Label, Type)> {
    let Type::Fun {
        binder,
        domain: body_dom,
        codomain,
        ..
    } = body_ty.peel_refinements()
    else {
        return Vec::new();
    };
    let codom = crate::ccl::subst::open_codomain_in(solver, body_ty, codomain);
    let codom = codom.lets_distributed();
    let Type::Record(fields) = codom.peel_refinements() else {
        return Vec::new();
    };
    let _g = crate::ccl::provenance::enter(
        node_id,
        "check.writer_tap_history",
        crate::ccl::provenance::Nature::Machinery,
    );
    let var = |n: &Name, t: &Type| Expr::var(n).with_ty(t.clone());
    let applied =
        |argument: Expr, function: Expr, t: Type| Expr::apply(argument, function).with_ty(t);
    fields
        .iter()
        .filter(|(f, _)| crate::ccl::ccl_utils::is_decision_tap(f))
        .map(|(f, t)| {
            let item_domain;
            let domain = if domain.is_txn() {
                item_domain = source
                    .ty
                    .domain()
                    .expect("a writer's source is a collection");
                &item_domain
            } else {
                domain
            };
            let Some(p) = binder
                .whole()
                .filter(|p| crate::ccl::subst::type_free_vars(t).contains(*p))
            else {
                return (f.clone(), crate::ccl::ccl_utils::history_ty(domain, t));
            };
            let slots_ty = match (enclosing, body_dom.peel_refinements()) {
                (None, slots) => slots.clone(),
                (Some(_), Type::Tuple(parts)) if parts.len() == 2 => parts[1].clone(),
                (_, other) => panic!(
                    "a nested writer's body takes its `(enclosing, position)` pair and its \
                     slots, got {other}"
                ),
            };
            let slots_ty = slots_ty.lets_distributed();
            let Type::Tuple(slots) = slots_ty.peel_refinements() else {
                panic!("a writer body takes the tuple of its slots and its item: {slots_ty}")
            };
            let item_ty = slots.last().expect("a writer body takes its item").clone();
            let position = Name::fresh("__pos");
            let at = var(&position, domain);
            let item = match enclosing {
                None => applied(at.duplicate(), source.clone_preserving_ids(), item_ty),
                Some((e, e_ty)) => {
                    let family = source
                        .ty
                        .codomain()
                        .expect("a nested writer's source is a family of collections");
                    let row = applied(var(e, e_ty), source.clone_preserving_ids(), family);
                    applied(at.duplicate(), row, item_ty)
                }
            };
            // Each slot before the item is the value a variable held entering the position.
            let unread: Vec<Name> = (1..slots.len()).map(|_| Name::fresh("__slot")).collect();
            let slot_terms: Vec<Expr> = unread
                .iter()
                .zip(slots.iter())
                .map(|(n, t)| var(n, t))
                .chain([item])
                .collect();
            // A nested parameter's projections are rewritten a level at a time, through a
            // name for each half, so a read reaches only the component it projects.
            let mut t = t.clone();
            let halves: Vec<Name> = match enclosing {
                None => {
                    crate::ccl::subst::rewrite_pairing_projections(p, &slot_terms, &mut t);
                    Vec::new()
                }
                Some((e, e_ty)) => {
                    let body_dom = body_dom.lets_distributed();
                    let Type::Tuple(pair_parts) = body_dom.peel_refinements() else {
                        unreachable!("matched a pair above")
                    };
                    let halves = vec![Name::fresh("__pair"), Name::fresh("__slots")];
                    let half_terms: Vec<Expr> = halves
                        .iter()
                        .zip(pair_parts.iter())
                        .map(|(n, t)| var(n, t))
                        .collect();
                    crate::ccl::subst::rewrite_pairing_projections(p, &half_terms, &mut t);
                    crate::ccl::subst::rewrite_pairing_projections(
                        &halves[0],
                        &[var(e, e_ty), at],
                        &mut t,
                    );
                    crate::ccl::subst::rewrite_pairing_projections(&halves[1], &slot_terms, &mut t);
                    halves
                }
            };
            let free = crate::ccl::subst::type_free_vars(&t);
            assert!(
                !free.contains(p) && unread.iter().chain(&halves).all(|n| !free.contains(n)),
                "a tap whose value depends on a variable its writer writes is not supported yet: \
                 the tap's history would read the history that holds it, got {t}"
            );
            (
                f.clone(),
                Type::pi_kinded_in(solver, position, domain.clone(), t, FunKind::Data(None)),
            )
        })
        .collect()
}

/// Type one transaction writer against the mutable variable's per-key value types.
///
/// `key_types` maps each mutable variable key to the type of one committed value. The body
/// is ``Fun(Tuple(snap_{k₀}, …, snap_{k_{r-1}}, item), {writes: {w₀: {`fired{new_{w₀}} |
/// `idle}, …}, __to_<defer>*})``, where snapshot position `i` is `read_keys[i]`'s value type
/// and each `new_j <: write_keys[j]`'s value type. Any extra `__to_<defer>` fields ride the
/// decision as width-subtyped taps.
fn emit_transact_writer<C: Typing>(
    writer: &mut WriterSite,
    key_types: &HashMap<Name, Type>,
    parameter: Option<&Type>,
    ctx: &mut C,
) -> Result<(), LocatedInferError> {
    let s_ty = ctx.subexpr(&mut writer.source)?;
    // A nested writer's body takes the `(enclosing, position)` pair, which an item read at the
    // pair reads by its halves: the source's enclosing binder is the pair's first and the
    // collection's own key its second.
    let pair = parameter.map(|p| (Name::fresh("__pair"), p));
    let body = writer.body.node_id();
    let half = |ctx: &mut C, i: usize| -> Option<std::rc::Rc<Expr>> {
        let (pair, p) = pair.as_ref()?;
        // The reads are minted for the writer's body, whose input they type.
        let _g = crate::ccl::provenance::enter(
            body,
            "infer.nested_writer_pair",
            crate::ccl::provenance::Nature::Machinery,
        );
        let whole = Expr::var(pair.clone()).with_ty((*p).clone());
        let ty = match (i, p.peel_refinements()) {
            (0, _) => enclosing_component(p),
            (_, Type::DepTuple(parts)) => {
                let first =
                    std::rc::Rc::new(projected(whole.duplicate(), 0, enclosing_component(p)));
                crate::ccl::subst::open_tuple_components(
                    ctx.solver(),
                    parts,
                    |_, _| crate::ccl::subst::Mapping::Discharge(std::rc::Rc::clone(&first)),
                    crate::ccl::Ids::Fresh,
                )
                .pop()
                .unwrap_or_else(|| unreachable!("the pair has two components"))
            }
            (_, Type::Tuple(parts)) => parts[1].clone(),
            _ => panic!("a nested `Transact`'s parameter is the (enclosing, position) pair: {p}"),
        };
        Some(std::rc::Rc::new(projected(whole, i, ty)))
    };
    // A nested `Transact`'s components are lifted pointwise over its enclosing context,
    // so the source is an iteration source under that context: peel the context function
    // and the iteration source is what a top-level `Transact`'s is.
    let s_ty = match parameter {
        // A source generic in the enclosing rows' domain is read at the enclosing value the
        // parameter states (`src/ccl/design/type-parameters.md`, "Generalized types").
        Some(p) => {
            let s_ty = ctx.instantiate_generalized(&s_ty, &enclosing_component(p));
            let codomain = ctx
                .as_function(&s_ty, &|| "the transaction's source".to_string())?
                .1;
            match (s_ty.former(), half(ctx, 0)) {
                (
                    Type::Fun {
                        binder: FunBinder::Whole(e),
                        ..
                    },
                    Some(first),
                ) => crate::ccl::subst::discharge_codomain_in(ctx.solver(), e, &first, &codomain),
                _ => codomain,
            }
        }
        None => s_ty,
    };
    let (_d, item) = ctx.as_function(&s_ty, &|| "the transaction's source".to_string())?;
    let item = match (s_ty.former(), half(ctx, 1)) {
        (
            Type::Fun {
                binder: FunBinder::Whole(k),
                ..
            },
            Some(second),
        ) => crate::ccl::subst::discharge_codomain_in(ctx.solver(), k, &second, &item),
        _ => item,
    };

    let mut snaps: Vec<Type> = Vec::with_capacity(writer.read_keys.len());
    for rk in &writer.read_keys {
        let snap = key_types.get(rk).cloned().ok_or_else(|| {
            ctx.raise(InferError::Unsupported(format!(
                "read key {rk} is not a mutable variable key"
            )))
        })?;
        snaps.push(snap);
    }
    let body_dom = transaction_body_domain(snaps, item);

    // One fresh `new_j` per write key, bounded above by `write_keys[j]`'s value
    // type. They become the `writes: {k_j: new_j…}` field of the decision
    // codomain below. The write set is keyed by the variable written, so a slot
    // carries which variable it belongs to all the way to the store — see
    // `src/ccl/design/mutability.md`.
    let mut new_tys: Vec<Type> = Vec::with_capacity(writer.write_keys.len());
    let mut news: Vec<(Type, Type)> = Vec::with_capacity(writer.write_keys.len());
    for wk in &writer.write_keys {
        let new = ctx.fresh();
        let bound = key_types.get(wk).cloned().ok_or_else(|| {
            ctx.raise(InferError::Unsupported(format!(
                "write key {wk} is not a mutable variable key"
            )))
        })?;
        new_tys.push(new.clone());
        news.push((new, bound));
    }
    // Decision codomain: the record carrying at least `writes: {k_j: {`fired{new_j} | `idle}…}`
    // — the body's real decision width-subtypes to it (its `__to_<defer>` taps are extra
    // fields). A writer that only reads writes nothing, and its `writes` is `unit`.
    let mut payload: BTreeMap<FieldKey, Type> = BTreeMap::new();
    payload.insert(
        FieldKey::Name(crate::ccl::F_WRITES),
        Type::record(
            writer
                .write_keys
                .iter()
                .map(|wk| wk.field_key())
                .zip(
                    new_tys
                        .into_iter()
                        .map(crate::ccl::ccl_utils::tap_variant_ty),
                )
                .collect(),
        ),
    );
    let decision_codom = product(payload);

    let body_ty = ctx.subexpr(&mut writer.body)?;
    // A nested writer's body takes the pair `lambda_elim` merged its binders into
    // alongside the slots, which is the term as elimination leaves it.
    let expected = match &pair {
        Some((pair, p)) => fun(
            Type::dep_tuple_in(
                ctx.solver(),
                vec![(Some(pair.clone()), (*p).clone()), (None, body_dom)],
            ),
            decision_codom,
        ),
        None => fun(body_dom, decision_codom),
    };
    ctx.require_sub(&body_ty, &expected, &|| {
        "the transaction's body".to_string()
    })?;
    for (new, contrib) in news {
        ctx.require_sub(&new, &contrib, &|| "a write in the transaction".to_string())?;
    }
    Ok(())
}

/// Type a [`TypedExprNode::Transact`] (Check-pass rule).
///
/// The node denotes the mutable variable **record** `{key: ⟦key⟧}` — each key's read type
/// `Fun(domain, α)` (the value's history over the mutable variable's sequencing domain),
/// what a variable projection `__hist.key` yields; a trailing read samples it at its
/// final `α` via `final_read(history)`. The init is the value before the
/// first position, so it bounds the codomain `α` (`init <: α`), not the whole collection.
/// There is no recurrence *fixpoint* over a step type — the mutable variable↔writer cycle
/// is realized operationally at op-conversion — so no `σ <: α` constraint, just
/// each writer's per-key mutable variable round-trip.
///
/// `Transact` is born by `planning::plan_loops` after inference, so this
/// rule runs only in the Check pass; it never mints constraints that must
/// coalesce.
pub(super) fn emit_transact<C: Typing>(
    keys: &mut [TransactKey],
    writers: &mut [WriterSite],
    domain: &Type,
    parameter: Option<&Type>,
    node_id: NodeId,
    ctx: &mut C,
) -> Result<Type, LocatedInferError> {
    use std::collections::HashMap;
    // A parameter generic in the enclosing rows' domain is read at its body, as the node is
    // (`src/ccl/design/type-parameters.md`, "Generalized types").
    let parameter = parameter.map(crate::ccl::generalize::body);
    // A nested `Transact`'s histories run over each enclosing position's own domain, the
    // parameter's position component, which reads the enclosing value by the parameter's name.
    let (enclosing, domain) = match parameter {
        Some(p) => {
            let (name, position) = nested_parameter_parts(ctx.solver(), p);
            (name.unwrap_or_else(|| Name::fresh("__enclosing")), position)
        }
        None => (Name::fresh("__enclosing"), domain.clone()),
    };
    let domain = &domain;
    let mut fields: Vec<(Label, Type)> = Vec::with_capacity(keys.len());
    // key Name → the type of one committed value (a writer's snapshot / write
    // bound) — the codomain of the key's history.
    let mut key_types: HashMap<Name, Type> = HashMap::with_capacity(keys.len());
    for k in keys.iter_mut() {
        // The history-record field is the value's history `Fun(domain, α)` over
        // the mutable variable's sequencing domain; `final_read` reads it back at the
        // final `α`.
        let value_ty = ctx.fresh();
        let read_ty = crate::ccl::ccl_utils::history_ty(domain, &value_ty);
        let init_ty = ctx.subexpr(&mut k.init)?;
        // The seed is one contribution to the mutable variable's value type, same as on the
        // `MutWrite` path, and flows in verbatim. A root cell's writes
        // reach this variable too — each `with begin(): flag := True` is an ordinary
        // `MutWrite` against it — so `flag := False` written `True` joins to `Bool`
        // rather than claiming `False`.
        // A nested `Transact`'s seed is where the inner loop starts at each enclosing
        // position — the enclosing accumulator — so it is a morphism of the enclosing
        // position rather than a closed value, and not of the position the loop runs over.
        let seeded = match parameter {
            Some(p) => fun(enclosing_component(p), value_ty.clone()),
            None => value_ty.clone(),
        };
        ctx.require_sub(&init_ty, &seeded, &|| {
            "the variable's initial value".to_string()
        })?;
        fields.push((k.name.field_key(), read_ty));
        key_types.insert(k.name.clone(), value_ty);
    }
    for w in writers.iter_mut() {
        emit_transact_writer(w, &key_types, parameter, ctx)?;
        // A `__to_<defer>` field on the writer's decision record becomes a
        // virtual mutable variable key the consumer reads as `__hist.__to_…`, keyed by the
        // writer's item for a transaction and by the loop's position for an induction.
        let enclosing_value = parameter.map(|p| (&enclosing, enclosing_component(p)));
        fields.extend(writer_tap_histories(
            ctx.solver(),
            domain,
            &w.body.ty,
            &w.source,
            enclosing_value.as_ref().map(|(e, t)| (*e, t)),
            node_id,
        ));
    }
    // A nested `Transact` is one history record per enclosing position, so it is a function of the
    // enclosing half of its `(enclosing, position)` parameter.
    // Its fields can read the enclosing value, a fed row filtered by the enclosing loop's
    // variable, and the function then names it.
    Ok(match parameter {
        None => Type::Record(fields),
        Some(p) => {
            let record = Type::Record(fields);
            Type::fun_over_in(
                ctx.solver(),
                enclosing,
                enclosing_component(p),
                record,
                FunKind::Compute,
            )
        }
    })
}

/// The name a nested `Transact`'s `(enclosing, position)` parameter gives its enclosing value,
/// if the position reads it, and the position's domain, reading it by that name.
fn nested_parameter_parts(solver: &mut Solver, parameter: &Type) -> (Option<Name>, Type) {
    match parameter.lets_distributed().peel_refinements() {
        Type::Tuple(parts) => (None, parts[1].clone()),
        Type::DepTuple(parts) => {
            let enclosing = parts[0]
                .0
                .clone()
                .unwrap_or_else(|| Name::fresh("__enclosing"));
            let position = crate::ccl::subst::open_tuple_components(
                solver,
                parts,
                |_, _| crate::ccl::subst::Mapping::Rename(enclosing.clone()),
                crate::ccl::Ids::Fresh,
            )
            .pop()
            .unwrap_or_else(|| unreachable!("the pair has two components"));
            (Some(enclosing), position)
        }
        _ => {
            panic!("a nested `Transact`'s parameter is the (enclosing, position) pair: {parameter}")
        }
    }
}

/// `whole ▷ .i`, typed `ty`: a component of a tuple read in a type.
fn projected(whole: Expr, i: usize, ty: Type) -> Expr {
    let proj = Expr::proj_index(i).with_ty(Type::fun(whole.ty.clone(), ty.clone()));
    Expr::apply(whole, proj).with_ty(ty)
}

/// The enclosing half of a nested `Transact`'s `(enclosing, position)` parameter.
fn enclosing_component(parameter: &Type) -> Type {
    match parameter.lets_distributed().peel_refinements() {
        Type::Tuple(parts) => parts[0].clone(),
        // The inner positions depend on the enclosing value, an inner source filtered by the
        // outer loop's variable; the enclosing component reads nothing before it.
        Type::DepTuple(parts) => parts[0].1.clone(),
        _ => {
            panic!("a nested `Transact`'s parameter is the (enclosing, position) pair: {parameter}")
        }
    }
}

/// Are `paths` the paths of a projected source: each non-empty, strictly increasing, and none
/// inside another? Projection pruning mints them so, and the reader moves each leaf out of the
/// source's value once.
pub(super) fn paths_are_canonical(paths: &[Vec<ProjKey>]) -> bool {
    paths.iter().all(|path| !path.is_empty())
        && paths.windows(2).all(|pair| pair[0] < pair[1])
        && paths
            .iter()
            .enumerate()
            .all(|(i, path)| paths[..i].iter().all(|earlier| !path.starts_with(earlier)))
}

/// The type of a source read for `paths`: the registered `Fun(DataSource(𝑆), 𝑉)` with 𝑉
/// replaced by the type at the end of the one path, or by the tuple of the types at the ends of
/// several. An empty list is the registered type. The error is the key a path steps through
/// that the type it steps from does not carry, with that type.
pub(super) fn projected_source_type(
    solver: &mut Solver,
    registered: &Type,
    paths: &[Vec<ProjKey>],
) -> Result<Type, (FieldKey, Type)> {
    if paths.is_empty() {
        return Ok(registered.clone());
    }
    let Type::Fun {
        domain, codomain, ..
    } = registered
    else {
        unreachable!("a registered source type is `Fun(DataSource(𝑆), 𝑉)`, got {registered}")
    };
    let mut leaves = Vec::new();
    for path in paths {
        let mut ty = (**codomain).clone();
        for key in path {
            ty = field_of(&ty, key)?;
        }
        leaves.push(ty);
    }
    let value = match leaves.as_slice() {
        [only] => only.clone(),
        _ => Type::Tuple(leaves),
    };
    Ok(Type::fun_like_in(
        solver,
        registered,
        (**domain).clone(),
        value,
    ))
}

/// The type of the field `key` of a tuple or a record of type `ty`.
fn field_of(ty: &Type, key: &ProjKey) -> Result<Type, (FieldKey, Type)> {
    let shape = ty.lets_distributed();
    let found = shape.product_field(key).map(|(_, field)| field);
    found.cloned().ok_or_else(|| {
        let key = match key {
            ProjKey::Index(i) => FieldKey::Index(*i),
            ProjKey::Field(name) => FieldKey::Name(name.clone()),
        };
        (key, ty.clone())
    })
}

/// The node a statement sequence ends in, which it returns: past each `let`, mutable variable
/// declaration and statement.
fn returned_node(e: &Expr) -> NodeId {
    match &e.node {
        TypedExprNode::Let { body, .. }
        | TypedExprNode::MutDecl { body, .. }
        | TypedExprNode::ExprStmt { body, .. } => returned_node(body),
        _ => e.node_id(),
    }
}

#[cfg(test)]
mod review_tests {
    use super::*;
    use crate::ccl::capabilities::{Capabilities, Repr};
    use crate::ccl::{BinOpKind, CompareKind, Lit, TypedExpr};
    use std::rc::Rc;

    #[rstest::rstest]
    #[case::unrestricted("forall (E <: Effect) (Int => Int causes E) => Int causes E", false)]
    #[case::excluded(
        "forall (E <: Effect except AffectWorld) (Int => Int causes E) => Int causes E",
        true
    )]
    fn a_callback_supplies_the_result_effect_of_its_own_instance(
        #[case] annotation: &str,
        #[case] rejected: bool,
    ) {
        use crate::ccl::capabilities::{
            Blame, CapabilityCheckpoint, CapabilitySet, exceeded_uppers,
        };
        use crate::ccl::infer::solver::constrain::{ConstrainCache, constrain_subtype};
        use crate::ccl::infer_var::Telescope;

        let Type::Poly(declared) = crate::ccl::lower::test_helpers::lower_type(annotation) else {
            panic!("expected a polymorphic signature");
        };
        let scheme = PolyScheme::from_poly(0, declared.as_ref().clone());
        let mut ctx = InferCtx::new(Solver::new(), Default::default(), NodeId::fresh());
        let checkpoint = CapabilityCheckpoint::of(ctx.solver());
        let instantiate = |ctx: &mut InferCtx| {
            let site = NodeId::fresh();
            let scheme_use = scheme.at_use(
                ctx.solver(),
                0,
                &Telescope::empty(),
                site.into(),
                &[],
                Default::default(),
            );
            let Type::Fun {
                domain,
                capabilities,
                ..
            } = check_instance(scheme_use, &"apply", site, None, None, ctx).unwrap()
            else {
                panic!("expected a function instance");
            };
            (domain, capabilities)
        };
        let (domain, result) = instantiate(&mut ctx);
        let (other_domain, other_result) = instantiate(&mut ctx);
        let int = Type::Base(BaseType::Int);
        let pure = Type::fun(int.clone(), int);
        let effectful = pure
            .clone()
            .with_capabilities(Capabilities::known(CapabilitySet {
                causes: [Effect::AffectWorld].into(),
                ..Default::default()
            }));
        for (callback, domain) in [(&effectful, domain), (&pure, other_domain)] {
            constrain_subtype(ctx.solver(), callback, &domain, &mut ConstrainCache::new()).unwrap();
        }
        assert_eq!(
            result.set_in(ctx.solver()).causes,
            [Effect::AffectWorld].into()
        );
        assert!(other_result.set_in(ctx.solver()).causes.is_empty());
        let exceeded = exceeded_uppers(ctx.solver(), checkpoint);
        if rejected {
            assert!(
                matches!(exceeded.as_slice(), [error] if matches!(error.blame, Blame::Bound(_)))
            );
        } else {
            assert!(exceeded.is_empty());
        }
    }

    #[test]
    fn an_output_barrier_preserves_a_variable_chosen_outside_its_hidden_scope() {
        use crate::ccl::infer_var::{InferVar, Telescope};
        let solver = &mut Solver::new();
        let hidden = Name::fresh("snapshot");
        let barrier = Type::BarrierHole([hidden.clone()].into());
        let outside = Telescope::empty();
        let inside = outside.extended(hidden);
        let argument = Type::Infer(InferVar::fresh_in(solver, 1, &outside));
        let local = Type::Infer(InferVar::fresh_in(solver, 1, &inside));
        assert_eq!(complete_annotation(solver, &barrier, &argument), argument);
        assert_eq!(complete_annotation(solver, &barrier, &local), barrier);
    }

    /// Finding 2: [`emit_bare_predicate`]'s transform is parameterized by
    /// `domain`, which is not part of the memo key. `emit_cast` passes a *fresh*
    /// inference variable per cast node, so two occurrences of one shared
    /// predicate `Rc` are typed against two different domains — and the memo
    /// makes the second one emit nothing at all, leaving its domain with none of
    /// the constraints the predicate imposes on `REFINEMENT_BINDER`.
    #[test]
    fn each_occurrence_constrains_its_own_domain() {
        // `__elem > 0` — using the element binder is what makes the predicate
        // constrain the domain it is typed against.
        let shared = crate::ccl::ty::HeldTerm::new(TypedExpr::binop(
            TypedExpr::var(Name::elem()),
            BinOpKind::Compare(CompareKind::Greater),
            TypedExpr::lit(Lit::int(0)),
        ));
        let mut r1 = Refinement::sharing(&shared);
        let mut r2 = Refinement::sharing(&shared);

        // Our stack seeds the blame cursor at construction; this unit test has no
        // enclosing tree, so the predicate term itself is the root to blame.
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), shared.node_id());
        ctx.instances = Rc::new(crate::ccl::lower::std_instances());
        let d1 = ctx.fresh();
        let d2 = ctx.fresh();
        emit_bare_predicate(&mut r1, &d1, &mut ctx).expect("first occurrence types");
        emit_bare_predicate(&mut r2, &d2, &mut ctx).expect("second occurrence types");

        let bound_count = |t: &Type| {
            let Type::Infer(v) = t else {
                panic!("fresh() yields a variable");
            };
            let b = v.bounds(&ctx.solver);
            b.lower().len() + b.upper().len()
        };
        assert!(
            bound_count(&d1) > 0,
            "sanity: typing `__elem > 0` at `d1` constrains `d1`",
        );
        assert!(
            bound_count(&d2) > 0,
            "the second occurrence's domain must be constrained by the predicate \
             too — the memo hit skipped emission and left `d2` unbounded",
        );
    }

    /// Whether a node's slot holds the empty set rather than a capability variable.
    fn holds_empty_set(slot: &Capabilities) -> bool {
        slot.known_set().is_some_and(|set| set.is_empty())
    }

    /// A node nothing flows into holds the empty set and no capability variable: a literal under
    /// a comparison records nothing, receives no call's edge and has no child holding a variable,
    /// and the comparison over them, the root, holds none either, so the top level does nothing.
    #[test]
    fn a_node_nothing_reaches_holds_no_capability_variable() {
        let mut expr = TypedExpr::binop(
            TypedExpr::lit(Lit::int(1)),
            BinOpKind::Compare(CompareKind::Greater),
            TypedExpr::lit(Lit::int(0)),
        );
        let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), expr.node_id());
        ctx.instances = Rc::new(crate::ccl::lower::std_instances());
        emit_node(&mut expr, &mut ctx).expect("`1 > 0` types");
        let empty =
            |e: &Expr| holds_empty_set(&e.capabilities) && holds_empty_set(&e.own_capabilities);
        assert!(
            empty(&expr),
            "the comparison holds the empty set, not a variable"
        );
        let mut children = 0;
        expr.walk_children(|child| {
            children += 1;
            assert!(
                empty(child),
                "a literal holds the empty set, not a variable"
            );
        });
        assert_eq!(children, 2);
        assert!(ctx.top_level_capabilities().is_empty());
    }

    /// A mutable variable's mention records reading it while it is under emission, on its own
    /// variables, and a mention no position reads holds none: a declaration reads its body `x`,
    /// and `await_final` takes the variable whose final value it awaits.
    #[test]
    fn a_mention_holds_a_variable_only_where_a_position_reads_it() {
        let emitted = |body: TypedExpr| {
            let mut expr = TypedExpr::mut_decl(
                "x",
                crate::ccl::Occurrence::mint(),
                Type::mutable(Type::default_txn_for_tests(), Type::Base(BaseType::Int)),
                TypedExpr::lit(Lit::int(0)),
                body,
            );
            let mut ctx = InferCtx::new(Solver::new(), HashMap::new(), expr.node_id());
            ctx.instances = Rc::new(crate::ccl::lower::std_instances());
            // A root cell is run-owned: the root scope binds it, as a run does.
            ctx.enter_run_owned(&expr);
            emit_node(&mut expr, &mut ctx).expect("the declaration types");
            let TypedExprNode::MutDecl { body, .. } = expr.node else {
                unreachable!("a declaration stays one")
            };
            *body
        };
        let read = emitted(TypedExpr::var("x"));
        for slot in [&read.capabilities, &read.own_capabilities] {
            assert!(
                matches!(slot.repr(), Repr::Var(_)),
                "a mention a position reads holds its variables"
            );
        }
        let awaited = emitted(TypedExpr::apply(
            TypedExpr::var("x"),
            TypedExpr::builtin(crate::ccl::Builtin::AwaitFinal),
        ));
        let TypedExprNode::Apply { argument, .. } = &awaited.node else {
            unreachable!("an application stays one")
        };
        assert!(
            holds_empty_set(&argument.capabilities) && holds_empty_set(&argument.own_capabilities),
            "a mention no position reads holds the empty set"
        );
    }
}
