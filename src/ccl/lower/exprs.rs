//! Per-[`ChlExpr`] expression lowering: binary / comparison / boolean
//! operators, function calls (aggregates, `groupby`, sources, general
//! application), unary ops, feeds, defines, and literal constants.

use crate::ccl::Occurrence;
use std::rc::Rc;

use super::*;
use crate::ccl::Duplicate;
use crate::{
    ccl::{
        AggregateKind, ArithmeticKind, BaseType, BinOpKind, BindingTransparency, Builtin,
        CompareKind, Expr, Lit, LogicKind, Name, Refinement, Type, TypedExprNode, UnaryOpKind,
        ccl_utils::{make_cast, refined_data_fun},
        uniquify,
    },
    chl_parser::ast::{
        AssignTarget, AugOp, BinOp as ChlBinOp, BindingTransparency as ChlTransparency, BoolOp,
        CmpOp, Expr as ChlExpr, Lit as ChlLit, Span, Spanned, UnaryOp,
    },
    chl_parser::{self, SurfaceBuiltin},
};

pub(super) fn lower_constant(constant: &ChlLit) -> Result<Expr, LoweringError> {
    let lit = match constant {
        ChlLit::Int(n) => Lit::Int(n.clone()),
        ChlLit::String(s) => Lit::String(s.clone()),
        ChlLit::Bool(b) => Lit::Bool(*b),
    };
    Ok(Expr::lit(lit))
}

/// Lower a CHL function call.
///
/// The callee's name resolves through [`SurfaceBuiltin::from_name`], before scope is
/// consulted, so a user binding does not shadow a builtin here. Each
/// [`SurfaceBuiltinKind::Function`](chl_parser::SurfaceBuiltinKind::Function) builtin lowers in
/// its own arm; a call of the wrong arity is refused rather than lowered as an ordinary call. A
/// call to a registered source lowers to [`TypedExprNode::Source`], and any other name lowers
/// as an application of the variable it names, to the unit for a call with no arguments.
///
/// A callee that is an expression rather than a name — `(r.f)(x)`, a field of a
/// record — is ordinary application of the function value it evaluates to
/// ([`lower_expression_call`]).
pub(super) fn lower_call(
    func: &Spanned<ChlExpr>,
    args: &[Spanned<ChlExpr>],
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let name = match &func.node {
        ChlExpr::Name(id) => id.as_str(),
        ChlExpr::Qualified(q) if nominal::names_a_type_member(q) => {
            if let Some(trait_) = ctx.trait_of_member(q)? {
                return Err(traits::refuse_trait_member(&trait_, q, func.span));
            }
            return nominal::lower_member_call(q, func.span, args, ctx);
        }
        ChlExpr::Qualified(q) if traits::reads_named_requirement(q, ctx) => {
            let instance = traits::named_requirement(q, ctx)?;
            return traits::lower_instance_member_call(&instance, &q.name, func.span, args, ctx);
        }
        ChlExpr::Summon {
            trait_type,
            function,
        } => {
            // The instance `summon(T)` names is the requirement it places, at the types `T`
            // writes, a hole where it writes `_`.
            let instance = lower_trait_type(&trait_type.node, trait_type.span, ctx)?;
            return traits::lower_instance_member_call(&instance, function, func.span, args, ctx);
        }
        // A member of another module is a named callee
        // (`docs/chl-spec.md`, "9.6 Qualified references").
        ChlExpr::Qualified(q) => {
            let Some(member) = ctx.member(q, func.span)? else {
                return Ok(Expr::error());
            };
            return lower_application(member.name.raw(), func.span, args, ctx);
        }
        _ => return lower_expression_call(func, args, ctx),
    };

    let builtin = SurfaceBuiltin::from_name(name);
    match builtin {
        // groupby(c: I ⤇ A, key: A → K) lowers to a data function over this site's key
        // domain — [`lower_groupby`] builds the shape and says why it has two layers. The
        // key domain it returns is unused here, the surface call having no second position
        // over the same keys.
        Some(b @ SurfaceBuiltin::Groupby) => {
            if !b.arity().accepts(args.len()) {
                return Err(LoweringError::unsupported(
                    func.span,
                    format!("groupby requires {}", b.arity()),
                ));
            }
            let collection = lower_expr(&args[0], ctx)?;
            // The expansion copies the key function into the key domain and the groups'
            // refinement.
            let key_fn = ctx.with_copied_term(|ctx| lower_expr(&args[1], ctx))?;
            Ok(bind_grouped(
                collection,
                func.span,
                ctx,
                |collection, ctx| lower_groupby(collection, key_fn, true, func.span, ctx).0,
            ))
        }
        // set(xs) is a re-keying constructor ([`lower_rekeyed`];
        // `src/ccl/design/collections.md`, "Constructor lowering: runtime `groupby` now,
        // constant-folding later"): group the elements by identity — so this site's key
        // domain is the distinct elements — then collapse every group to the trivial
        // `unit` codomain. The result is `{K | __elem ▷ (𝑚 ▷ collection_contains)} ⤇
        // unit`, which injects into `Set(K)`.
        //
        // `Drain` absorbs a key's duplicates into the one `unit` a `Set(K) = Map(K,
        // unit)` holds, so a repeated element is set semantics rather than the fault
        // `map`'s `Sole` raises.
        Some(b @ SurfaceBuiltin::Set) => {
            if !b.arity().accepts(args.len()) {
                return Err(LoweringError::unsupported(
                    func.span,
                    format!("set requires {}", b.arity()),
                ));
            }
            let elements = lower_expr(&args[0], ctx)?;
            // Identity key as a λ rather than `Builtin::Id`, whose `∀α. α ⇒ α` would
            // leave the key morphism's codomain unpinned — α unifies with the shared key
            // and nothing else fixes it. A monomorphic lambda's parameter takes the
            // element type from the collection.
            let sc = "lower.set";
            let key_var = ctx.tag_machinery(Expr::var("__set_key"), func.span, sc);
            let id_key = ctx.tag_machinery(
                Expr::lambda("__set_key", Occurrence::mint(), Type::Hole, key_var),
                func.span,
                sc,
            );
            Ok(lower_rekeyed(
                elements,
                id_key,
                "__set_g",
                |group, span, ctx| {
                    ctx.tag_machinery(Expr::aggregate(group, AggregateKind::Drain), span, sc)
                },
                func.span,
                sc,
                ctx,
            ))
        }
        // map(kvs) is the other re-keying constructor: group the 2-tuples by their
        // first component — so this site's key domain is the distinct keys — and
        // collapse each group to that key's one value, `.1` of its one entry. The
        // result is `{K | __elem ▷ (𝑚 ▷ collection_contains)} ⤇ V`, which injects
        // into `Map(K, V)`.
        //
        // The collapse is `Sole` rather than a merge, so a repeated key faults instead
        // of silently picking a winner: a map literal's keys are distinct
        // (`docs/chl-spec.md`, "3.11 List, tuple, record literals"), and a mutable map
        // resolves repeats by its own merge law instead.
        Some(b @ SurfaceBuiltin::Map) => {
            if !b.arity().accepts(args.len()) {
                return Err(LoweringError::unsupported(
                    func.span,
                    format!("map requires {}", b.arity()),
                ));
            }
            let entries = lower_expr(&args[0], ctx)?;
            // The key morphism is the first projection, written as a λ for the same
            // reason `set`'s identity is: a bare `Proj` would leave the key type to be
            // pinned from outside. Its parameter is declared a pair: an entry is a key and a
            // value, and the projections alone would read only an open tuple, which a wider
            // entry fits and an empty literal leaves at no width. The declaration stands in
            // for `map`'s own parameter type (`src/ccl/design/collections.md`, "A map's entry
            // is declared a pair by lowering [Interim]").
            let sc = "lower.map";
            let kv_var = ctx.tag_machinery(Expr::var("__map_kv"), func.span, sc);
            let key_proj = ctx.tag_machinery(Expr::proj_index(0), func.span, sc);
            let key_read = ctx.tag_machinery(Expr::apply(kv_var, key_proj), func.span, sc);
            let fst_key = ctx.tag_machinery(
                Expr::lambda_declared(
                    "__map_kv",
                    Occurrence::mint(),
                    Type::Hole,
                    crate::ccl::Annotation::new(
                        Type::tuple(vec![Type::Hole, Type::Hole]),
                        Occurrence::mint(),
                    ),
                    key_read,
                ),
                func.span,
                sc,
            );
            Ok(lower_rekeyed(
                entries,
                fst_key,
                "__map_g",
                |group, span, ctx| {
                    let sole =
                        ctx.tag_machinery(Expr::aggregate(group, AggregateKind::Sole), span, sc);
                    let val_proj = ctx.tag_machinery(Expr::proj_index(1), span, sc);
                    ctx.tag_machinery(Expr::apply(sole, val_proj), span, sc)
                },
                func.span,
                sc,
                ctx,
            ))
        }
        Some(b @ (SurfaceBuiltin::Sum | SurfaceBuiltin::Max | SurfaceBuiltin::Min)) => {
            if !b.arity().accepts(args.len()) {
                return Err(LoweringError::unsupported(
                    func.span,
                    format!("aggregate functions require {}", b.arity()),
                ));
            }
            let kind = match b {
                SurfaceBuiltin::Sum => AggregateKind::Sum,
                SurfaceBuiltin::Max => AggregateKind::Max,
                SurfaceBuiltin::Min => AggregateKind::Min,
                _ => unreachable!("the arm matched sum, max, or min"),
            };
            let input = lower_expr(&args[0], ctx)?;
            Ok(Expr::aggregate(input, kind))
        }
        // `await_final(x)` — the terminal read of a root cell: `x`'s
        // final committed value once its whole commit history completes (CHL spec,
        // "`await_final`"). Lowers to `x ▷ await_final` — the place applied to the
        // reducing builtin; `transact_phase` replaces it with `final_or_default`
        // over the mutable variable's history binding.
        //
        // The argument is resolved **by name**, like a write's target and unlike an
        // ordinary call argument: `await_final` reduces the mutable variable's history rather
        // than consuming a value, so the operand is a place position and never goes
        // through the value-reading `lower_expr` (whose gate on reads outside a
        // transaction would reject the very read this is).
        Some(SurfaceBuiltin::AwaitFinal) => {
            // The slice pattern below states await_final's arity.
            const _: () = assert!(matches!(
                SurfaceBuiltin::AwaitFinal.arity(),
                chl_parser::Arity::Exact(1)
            ));
            let [arg] = args else {
                return Err(LoweringError::unsupported(
                    func.span,
                    format!(
                        "await_final requires {}",
                        SurfaceBuiltin::AwaitFinal.arity()
                    ),
                ));
            };
            // Another module's public mutable variable is named through its qualifier, and its
            // history type is checked where the await's scheme is instantiated.
            if let ChlExpr::Qualified(q) = &arg.node {
                if ctx.in_tx_body {
                    return Err(LoweringError::unsupported(
                        func.span,
                        "await_final inside a `with begin():` block would wait on the commit \
                         history that transaction extends; a transaction reads a variable bare, \
                         as a snapshot",
                    ));
                }
                let Some(member) = ctx.member(q, arg.span)? else {
                    return Ok(Expr::error());
                };
                let mut_var = ctx.tag_image(Expr::var(member.name.raw()), arg.span);
                let await_fn = ctx.tag_image(Expr::builtin(Builtin::AwaitFinal), func.span);
                return Ok(Expr::apply(mut_var, await_fn));
            }
            let ChlExpr::Name(id) = &arg.node else {
                return Err(LoweringError::unsupported(
                    arg.span,
                    "await_final takes a root cell by name",
                ));
            };
            let name = id.as_str();
            if ctx.unreadable.contains(name) && !ctx.root_cells.contains(name) {
                return Err(LoweringError::parse_hole(arg.span));
            }
            if !ctx.is_root_cell(name) {
                return Err(LoweringError::unsupported(
                    arg.span,
                    format!(
                        "`{name}` is not declared as a root cell, so it has no commit history to \
                         await. `await_final` applies to a `{name}: Cell(V) := …` declaration; an \
                         induction accumulator's final value is read by naming it after its loop"
                    ),
                ));
            }
            // Inside a `with begin():` block the await would be a read of the very
            // history that transaction extends — a transaction waiting on its own
            // completion. The snapshot read (a bare `x`) is the only mutable variable read a
            // transaction has.
            if ctx.in_tx_body {
                return Err(LoweringError::unsupported(
                    func.span,
                    format!(
                        "await_final(`{name}`) inside a `with begin():` block would wait on the \
                         commit history that transaction extends; a transaction reads `{name}` \
                         bare, as a snapshot"
                    ),
                ));
            }
            // The *linearity* rule — the await consumes the mutable variable, so no
            // later read or write may name it, and no mutable variable may be awaited
            // twice — is not checkable here: `lower_stmts_inner` builds its statement
            // chain right-to-left, so lowering visits the tail before the statements
            // it follows. It is `transact_phase::check_await_final_linearity`, on the
            // typed tree whose continuation spine runs in source order and where
            // mutable variable identity is exact. A later `with begin():` block is
            // only rejected by it if that block names the awaited mutable variable;
            // blocks over other mutable variables are ordinary.
            let mut_var = ctx.tag_image(Expr::var(name.to_string()), arg.span);
            let await_fn = ctx.tag_image(Expr::builtin(Builtin::AwaitFinal), func.span);
            Ok(Expr::apply(mut_var, await_fn))
        }
        Some(SurfaceBuiltin::Ref) => {
            let [arg] = args else {
                return Err(LoweringError::unsupported(
                    func.span,
                    "`ref` takes one root cell",
                ));
            };
            let ChlExpr::Name(name) = &arg.node else {
                return Err(LoweringError::unsupported(
                    arg.span,
                    "`ref` takes a root cell by name",
                ));
            };
            require_root_cell(name, arg.span, ctx)?;
            let decl = Rc::clone(&ctx.ref_decl.0);
            let cell = ctx.tag_image(Expr::var(name.to_string()), arg.span);
            let make_ref = ctx.tag_image(Expr::builtin(Builtin::CellRef(decl)), func.span);
            Ok(Expr::apply(cell, make_ref))
        }
        // `box(x)` — the only way into a dependent sum
        // (`src/ccl/design/type-inference.md`, "Only a term builds a sum"). Subtyping has
        // no `𝑇 <: Σ` rule, so this is what a program writes when two collections meet
        // at a join and it wants both alternatives kept rather than one of them lost.
        Some(b @ SurfaceBuiltin::Box) => {
            if !b.arity().accepts(args.len()) {
                return Err(LoweringError::unsupported(
                    func.span,
                    format!("`box` takes {}", b.arity()),
                ));
            }
            let inner = lower_expr(&args[0], ctx)?;
            // The `Apply` root is tagged by the caller; the operator node it applies is
            // minted here, so this rule records it. An unrecorded mint is a lineage leak
            // at the lowering boundary (`src/ccl/design/provenance.md`, "The recorder"),
            // which is how a type-level-only `box` passed every test while failing to
            // compile.
            let op = ctx.tag_machinery(Expr::builtin(Builtin::Box), func.span, "lower.box");
            Ok(Expr::apply(inner, op))
        }
        // `empty_map()` — the collection with no entries ([`Builtin::EmptyMap`], which
        // carries why it is a sum rather than something `box` lifts).
        //
        // Both holes are the use site's to fill: `Map(𝐾, 𝑉)` and `Set(𝐾)` are this one
        // type, the latter at a `unit` codomain, so one term serves both annotations.
        Some(b @ SurfaceBuiltin::EmptyMap) => {
            if !b.arity().accepts(args.len()) {
                return Err(LoweringError::unsupported(
                    func.span,
                    format!(
                        "`empty_map` takes {}; its key and value types come from the annotation \
                         on what it seeds",
                        b.arity()
                    ),
                ));
            }
            Ok(Expr::builtin(Builtin::EmptyMap).with_ty(Type::map_of(Type::Hole, Type::Hole)))
        }
        // An instance stands only before `::`, where the parser reads `summon(T)::f`
        // (`docs/chl-spec.md`, "Summoning an instance").
        Some(SurfaceBuiltin::Summon) => Err(LoweringError::unsupported(
            func.span,
            "`summon(T)` is an instance, which stands only before `::`: read a function from \
             it, as `summon(T)::f`",
        )),
        // A transaction marker or a sink declaration is recognized by the statement that
        // holds it, and a source by its registration rather than by this table. Called
        // anywhere else, each of these lowers as an ordinary call.
        Some(SurfaceBuiltin::Begin | SurfaceBuiltin::TestSink) | None => {
            if ctx.named_sources.contains(name) {
                return Ok(Expr::new(TypedExprNode::Source(
                    name.to_string(),
                    Vec::new(),
                )));
            }
            // `defer()` was how a program introduced a feed before declarations replaced it.
            if args.is_empty() && name == "defer" {
                return Err(LoweringError::unsupported(
                    func.span,
                    "`defer()` no longer introduces a feed: declare one with no value, \
                     `x: Feed(T)`, or `x: Feed(_)` to infer its value type",
                ));
            }
            lower_application(Name::raw(name), func.span, args, ctx)
        }
    }
}

/// Lower a call whose callee is an expression rather than a name.
///
/// Three callee shapes are accepted: a field (`(r.f)(x)`), a call (`add(1)(2)`), and a
/// lambda (`(\x -> x + 1)(41)`). Any other callee expression, such as `(f if c else g)(x)`
/// or `fs[i](x)`, is refused here. An accepted callee may still reach a function chosen
/// from run-time data, as `pick(c)(5)` does when `pick` returns `inc if c else dbl`; the
/// inliner leaves that call unresolved, and `inline::check_calls_resolved` refuses it
/// (`src/ccl/design/optimization.md`, "Functions held in products").
///
/// A borrow is written `&x` at the call whatever the callee is, so a function reached
/// through a field takes its arguments as a named one does.
fn lower_expression_call(
    func: &Spanned<ChlExpr>,
    args: &[Spanned<ChlExpr>],
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    match &func.node {
        ChlExpr::Attribute { .. } | ChlExpr::Call { .. } | ChlExpr::Lambda { .. } => {}
        _ => {
            return Err(LoweringError::unsupported(
                func.span,
                "a called expression must be a name, a field (`(r.f)(x)`), a call \
                 (`f(x)(y)`), or a lambda",
            ));
        }
    }
    if matches!(func.node, ChlExpr::Lambda { .. }) {
        // `(\x -> e)(a)` is `f = \x -> e; f(a)`: binding the lambda makes it a
        // let-bound compute function, which the inliner substitutes and beta-reduces.
        // Left in call position, the lambda would reach `lambda_elim` unreduced.
        let callee_name = ctx.fresh_callee_name();
        let lambda = lower_expr(func, ctx)?;
        let call = apply_to_args(args, func.span, ctx, |ctx| {
            Ok(ctx.tag_machinery(
                Expr::var(callee_name.clone()),
                func.span,
                "lower.lambda_call",
            ))
        })?;
        // The call is no longer the expression's root, which `lower_expr` tags, so
        // it is recorded here.
        let call = ctx.tag_machinery(call, func.span, "lower.lambda_call");
        let bound = Expr::let_bind(callee_name, Occurrence::mint(), lambda, call);
        return Ok(ctx.tag_machinery(bound, func.span, "lower.lambda_call"));
    }
    apply_to_args(args, func.span, ctx, |ctx| {
        let mut callee = lower_expr(func, ctx)?;
        // A field callee is a call of the function the field holds: inlining reaches that
        // function's body through this place (`crate::ccl::site`).
        if let ChlExpr::Attribute { attr_span, .. } = &func.node {
            callee.site = Some(ctx.places.site(*attr_span));
        }
        Ok(callee)
    })
}

/// Apply the callee `callee` builds to a call's arguments: `f(a)` → `a ▷ f`, and any other
/// number as their argument list ([`TypedExprNode::Arguments`]), `f(a, b, …)` →
/// `args(a, b, …) ▷ f` and `f()` → `args() ▷ f`. The arguments lower first.
///
/// The list pairs with a lambda's parameter list ([`lower_lambda`]), and a tuple passed as one
/// argument, `f((a, b))`, is not one. An argument lowers through [`lower_call_arg`]: a value
/// through `lower_expr`, where the gate on transactional reads outside a transaction applies, and
/// an explicit `&` operand as the place it lends, which bypasses the gate.
pub(super) fn apply_to_args(
    args: &[Spanned<ChlExpr>],
    call_span: Span,
    ctx: &mut LoweringContext,
    callee: impl FnOnce(&mut LoweringContext) -> Result<Expr, LoweringError>,
) -> Result<Expr, LoweringError> {
    match args {
        [] => {
            let none = ctx.tag_machinery(Expr::arguments(Vec::new()), call_span, "lower.call_unit");
            Ok(Expr::apply(none, callee(ctx)?))
        }
        [arg] => {
            let arg = lower_call_arg(arg, ctx)?;
            Ok(Expr::apply(arg, callee(ctx)?))
        }
        _ => {
            let lowered: Result<Vec<_>, _> = args.iter().map(|a| lower_call_arg(a, ctx)).collect();
            // The list is manufactured packing: the source call writes its arguments only.
            let args_span = args[0].span.join(args[args.len() - 1].span);
            let list = ctx.tag_machinery(Expr::arguments(lowered?), args_span, "lower.call_tuple");
            Ok(Expr::apply(list, callee(ctx)?))
        }
    }
}

/// The function `callee` names, written at `func_span`, applied to `args`
/// ([`apply_to_args`]). The callee images the function the user named.
pub(super) fn lower_application(
    callee: Name,
    func_span: Span,
    args: &[Spanned<ChlExpr>],
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let site = ctx.places.site(func_span);
    apply_to_args(args, func_span, ctx, |ctx| {
        let mut callee = ctx.reference(callee, func_span);
        // The call's place, which inlining extends the sites of the body it copies here with.
        callee.site = Some(site);
        Ok(ctx.tag_image(callee, func_span))
    })
}

/// A lowered term that lowering places at more than one position.
///
/// [`MintedTerm::mint`] mints its binders before any copy is taken ("Mint before copy",
/// `crate::ccl::uniquify`). A copy of a raw term would mint binders of its own at the program's
/// `uniquify`, while a refinement nested in the term is one `Rc` that every copy shares and that
/// pass rebuilds once, against the first copy's binders; the other copies' refinement would name
/// a binder they do not have. A copy of the minted term renames the binders it introduces,
/// nested refinements included, so every copy binds names of its own.
struct MintedTerm(Expr);

impl MintedTerm {
    fn mint(term: Expr) -> Self {
        Self(uniquify::run(term))
    }

    /// A copy to place.
    ///
    /// The copy's expression nodes are attributed by `tag_predicate`'s sweep where they
    /// land in a predicate. Its occurrences are recorded as copies of the term's, so a
    /// binder the term writes, the `x` of a key `\x -> x.k`, resolves to its name in the
    /// copy too.
    fn copy(&self) -> Expr {
        fn record(original: &Expr, copy: &Expr) {
            let mut originals = Vec::new();
            original.walk_occurrences(|o, _| originals.push(o.id()));
            let mut copies = Vec::new();
            copy.walk_occurrences(|o, _| copies.push(o.id()));
            for (origin, produced) in originals.into_iter().zip(copies) {
                crate::ccl::provenance::lowering_copy(origin, produced);
            }
            let mut children = Vec::new();
            original.walk_children(|c| children.push(c));
            let mut copied = Vec::new();
            copy.walk_children(|c| copied.push(c));
            for (o, c) in children.into_iter().zip(copied) {
                record(o, c);
            }
        }
        let mut copy = self.0.duplicate();
        record(&self.0, &copy);
        crate::ccl::scope::freshen_bound_names(&mut copy, crate::ccl::Ids::Fresh);
        copy
    }

    /// The term itself, for its last placement.
    fn into_inner(self) -> Expr {
        self.0
    }
}

/// `let __anf = collection in build(__anf)`, or `build(collection)` where the collection is a
/// variable or the group-by stands in a term copied into a type
/// ([`LoweringContext::in_copied_term`]): a group-by's collection bound once, so the copies
/// of it its expansion places in the key domain, in the groups' refinement and in the groups are
/// one variable. The binder is an A-normalization temp, which that pass floats ahead of the
/// statement as it floats its own, so the binding scopes over every use of the group-by's value.
/// Every pass keeps a variable as it stands, so the copies stay one term, and the site's domain is
/// its own (`src/ccl/design/collections.md`, "A group-by's collection is bound once").
fn bind_grouped(
    collection: Expr,
    span: Span,
    ctx: &mut LoweringContext,
    build: impl FnOnce(Expr, &mut LoweringContext) -> Expr,
) -> Expr {
    // A variable is one term wherever it is copied already. Any other term is copied before the
    // passes that rewrite it, a comprehension before its encoding mints binders, so each copy
    // would be rewritten apart. Inside a term a later pass copies into a type, the binding would
    // stand inside a refinement predicate, where A-normalization never floats it: the group-by
    // is written out there, as it is in every copy of that term.
    if matches!(collection.node, TypedExprNode::Var(_))
        || ctx.in_copied_term > 0
        || ctx.in_refinement_predicate
    {
        return build(collection, ctx);
    }
    let sc = "lower.groupby_collection";
    let name = Name::anf_temp();
    let read = ctx.tag_machinery(Expr::var(name.clone()), span, sc);
    let body = build(read, ctx);
    ctx.tag_machinery(
        Expr::let_bind(name, Occurrence::mint(), collection, body),
        span,
        sc,
    )
}

/// Lower group-by and return its present-key domain for re-keying callers.
/// Reuse the returned domain: it shares both the key-type hole and the predicate allocation.
/// `collection` is the variable [`bind_grouped`] binds the group-by's collection to.
/// See `src/ccl/design/collections.md`, "`groupby`'s exact type".
fn lower_groupby(
    collection: Expr,
    key_fn: Expr,
    unbox: bool,
    span: Span,
    ctx: &mut LoweringContext,
) -> (Expr, Type) {
    // Both operands are placed in the key domain and in the partition. A `groupby` the program
    // writes reads its collection through `unbox`, as a comprehension reads its source: a
    // group's domain is a refinement of the collection's positions, which for a sum are its
    // witness, and the read names that witness through the bound collection rather than leaving
    // it free. A re-keying constructor groups its argument's `elements`, which is no sum.
    let collection = if unbox {
        let unbox = ctx.tag_machinery(Expr::builtin(Builtin::Unbox), span, "lower.groupby");
        ctx.tag_machinery(Expr::apply(collection, unbox), span, "lower.groupby")
    } else {
        collection
    };
    let collection = MintedTerm::mint(collection);
    let key_fn = MintedTerm::mint(key_fn);
    let key_domain = {
        let key = ctx.fresh_shared_hole();
        present_key_domain(&collection, &key_fn, key, span, ctx)
    };
    // `bare_pred` (and the `collection` clone inside it) lives in the cast target's
    // refinement predicate — a type slot outside the `walk_children` domain, swept by
    // `tag_predicate` below because `collect_tree_ids` reaches refinement predicates and
    // the lowering fold therefore has to explain them. The `collection` clone is what
    // makes that load-bearing here: `duplicate` freshens, so the copy does not alias an
    // already-tagged main-tree id. Everything on the main tree below is recorded — an
    // unrecorded lowering mint is a `Leak::Unrecorded` at the boundary.
    let bare_pred = Expr::binop(
        Expr::apply(
            Expr::apply(Expr::var(Name::elem()), collection.copy()),
            key_fn.into_inner(),
        ),
        BinOpKind::Compare(CompareKind::Equals),
        Expr::var("__gb_k"),
    );
    let gb = "lower.groupby";
    let inner_var = ctx.tag_machinery(Expr::var("__gb_i"), span, gb);
    let inner_body = ctx.tag_machinery(Expr::apply(inner_var, collection.into_inner()), span, gb);
    // The group is a **collection** — the members sharing one key — so the lambda under
    // the cast carries the same `Data` stamp the outer function does. The cast target's
    // `Data` alone is not enough: a cast re-views its value at the target's kind, so an
    // unstamped lambda underneath is a second, contradictory answer about what this
    // function is, and it is the one elimination reads when it point-frees the group.
    let unrefined_inner = ctx.tag_machinery(
        Expr::lambda("__gb_i", Occurrence::mint(), Type::Hole, inner_body)
            .with_user_annotation(Type::data_fun(Type::Hole, Type::Hole)),
        span,
        gb,
    );
    ctx.tag_predicate(&bare_pred, span, "lower.groupby_key_pred");
    let target_ty = refined_data_fun(
        Type::Hole,
        bare_pred,
        Type::Hole,
        crate::ccl::ty::FunKind::fresh_data(),
    );
    let inner = ctx.tag_machinery(make_cast(unrefined_inner, target_ty), span, gb);

    // The function is a collection because the `data_fun` annotation says so, which
    // `emit_node` stamps onto the function type `emit_lambda` builds — one already carrying
    // this binder and its domain.
    let keyed = ctx.tag_machinery(
        Expr::lambda("__gb_k", Occurrence::mint(), key_domain.clone(), inner)
            .with_user_annotation(Type::data_fun(Type::Hole, Type::Hole)),
        span,
        gb,
    );
    (keyed, key_domain)
}

/// Re-key elements and collapse each group without changing its present-key domain.
/// `collapse` must consume the group so planning can assign its source an iteration site.
/// The eta-expanded read keeps the dependent key binder scoped; bare composition would
/// expose it in the collapse parameter. Both the domain and data-function stamps are required.
/// See `src/ccl/design/collections.md`,
/// "Constructor lowering: runtime `groupby` now, constant-folding later".
fn lower_rekeyed(
    elements: Expr,
    key_fn: Expr,
    group_binder: &'static str,
    collapse: impl FnOnce(Expr, Span, &mut LoweringContext) -> Expr,
    span: Span,
    sc: &'static str,
    ctx: &mut LoweringContext,
) -> Expr {
    bind_grouped(elements, span, ctx, |elements, ctx| {
        rekeyed(elements, key_fn, group_binder, collapse, span, sc, ctx)
    })
}

/// [`lower_rekeyed`] over `elements`, the variable [`bind_grouped`] binds the collection to.
fn rekeyed(
    elements: Expr,
    key_fn: Expr,
    group_binder: &'static str,
    collapse: impl FnOnce(Expr, Span, &mut LoweringContext) -> Expr,
    span: Span,
    sc: &'static str,
    ctx: &mut LoweringContext,
) -> Expr {
    let (keyed, key_domain) = lower_groupby(elements, key_fn, false, span, ctx);

    let group_var = ctx.tag_machinery(Expr::var(group_binder), span, sc);
    let collapsed = collapse(group_var, span, ctx);
    let collapse_fn = ctx.tag_machinery(
        Expr::lambda(group_binder, Occurrence::mint(), Type::Hole, collapsed),
        span,
        sc,
    );

    let idx_var = ctx.tag_machinery(Expr::var("__iter_record"), span, sc);
    let read = ctx.tag_machinery(Expr::apply(idx_var, keyed), span, sc);
    let iter_record = ctx.tag_machinery(Expr::apply(read, collapse_fn), span, sc);
    ctx.tag_machinery(
        Expr::lambda("__iter_record", Occurrence::mint(), key_domain, iter_record)
            .with_user_annotation(Type::data_fun(Type::Hole, Type::Hole)),
        span,
        sc,
    )
}

/// Construct the present-key refinement, sharing `key` between its base and the
/// key morphism's codomain. The caller supplies a `SharedHole`; a one-way builtin bound
/// would not equate the types. The result must be available during constraint emission.
/// Without the shared hole, the base receives only a lower bound, admitting `Map(String, _)`
/// over `Int` keys.
/// See `src/ccl/design/collections.md`, "The key domain is the key morphism's image".
fn present_key_domain(
    collection: &MintedTerm,
    key_fn: &MintedTerm,
    key: Type,
    span: Span,
    ctx: &mut LoweringContext,
) -> Type {
    // The composition retains the collection's data domain. Its codomain must share the
    // refinement base, not merely constrain that base through builtin application.
    let morphism = Expr::compose(vec![collection.copy(), key_fn.copy()])
        .with_user_annotation(Type::data_fun(Type::Hole, key.clone()));
    let characteristic = Expr::apply(morphism, Expr::builtin(Builtin::CollectionContains));
    // The domain's nodes are minted here and live in a type slot, outside the
    // `walk_children` domain the lowering fold covers — so the fold cannot explain
    // them and they reach the boundary as `Leak::Unrecorded`. Sweeping the predicate
    // is what records them, exactly as the group predicate is swept in [`lower_groupby`].
    let predicate = Expr::apply(Expr::var(Name::elem()), characteristic);
    ctx.tag_predicate(&predicate, span, "lower.present_key_domain");
    Type::refined_one(key, Refinement::born(Rc::new(predicate)))
}

/// `collection ▷ Indexable::values`, the key-to-value function of `collection`, lowered from the
/// source at `at`. A subscript reads it, and `std::keys` takes its keys.
pub(super) fn indexable_values(collection: Expr, at: Span, ctx: &mut LoweringContext) -> Expr {
    let trait_ = ctx.std_trait(crate::ccl::infer::solver::traits::StdTrait::Indexable);
    let values = ctx.tag_machinery(
        Expr::new(TypedExprNode::TraitFn {
            operands: (0..trait_.arity()).map(|_| Type::Hole).collect(),
            assoc: Vec::new(),
            trait_,
            function: "values".into(),
            obligation: Default::default(),
        }),
        at,
        "lower.indexable_values",
    );
    ctx.tag_machinery(
        Expr::apply(collection, values),
        at,
        "lower.indexable_values",
    )
}

/// Lower `target[index]` as a checked lookup of the collection's values.
/// See `docs/chl-spec.md`, "3.9 Subscript and attribute access".
pub(super) fn lower_subscript(
    target: &Spanned<ChlExpr>,
    index: &Spanned<ChlExpr>,
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let collection = lower_expr(target, ctx)?;
    let key = lower_expr(index, ctx)?;
    checked_lookup(collection, target.span, key, span, ctx)
}

/// The checked lookup `collection[key]`, of the collection's values: `collection`, lowered
/// at `at`, and `key`, both already lowered.
pub(super) fn checked_lookup(
    collection: Expr,
    at: Span,
    key: Expr,
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let collection = indexable_values(collection, at, ctx);
    // Pair collection and key so point-free conversion can treat lookup as a morphism
    // from a zip. Record both manufactured nodes; the caller tags the Apply root.
    // See `src/ccl/design/provenance.md`, "The recorder".
    // The lookup answers `std`'s `Option`, which inference reads off the stamp
    // (`emit_lookup_checked`). A module the prelude reaches lowers after `std`.
    let option = ctx.std_option.clone().ok_or_else(|| {
        LoweringError::internal(
            span,
            "a checked lookup answers `std`'s `Option`, and this module lowers \
             before `std`: a std module that writes `c[k]` imports `std`",
        )
    })?;
    let answer = Type::fun(Type::Hole, Type::Nominal(option, vec![Type::Hole]));
    let op = ctx.tag_machinery(
        Expr::builtin(Builtin::LookupChecked).with_ty(answer),
        span,
        "lower.lookup_checked",
    );
    let pair = ctx.tag_machinery(
        Expr::tuple(vec![collection, key]),
        span,
        "lower.lookup_checked.pair",
    );
    Ok(Expr::apply(pair, op))
}

/// Preserve an explicit borrow's operand; ordinary arguments use value lowering.
pub(super) fn lower_call_arg(
    arg: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    if !arg.node.is_borrowed_path() {
        return lower_expr(arg, ctx);
    }
    let place = lower_place(
        arg,
        ctx,
        true,
        "`&` lends a place, a place variable or a path from one such as `s.items` or `xs[i]`, and a call or an operation yields a value",
        lower_expr,
        lower_expr,
    )?;
    Ok(ctx.tag_image(Expr::borrow(place), arg.span))
}

fn require_root_cell(name: &str, span: Span, ctx: &LoweringContext) -> Result<(), LoweringError> {
    if ctx.is_root_cell(name) {
        Ok(())
    } else {
        Err(LoweringError::unsupported(
            span,
            format!("`{name}` must name a root cell to take its reference"),
        ))
    }
}

/// Lower a name and its syntactic projections as a place, without lowering the
/// projections as applications of value functions.
pub(super) fn lower_place(
    expr: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
    allow_borrow: bool,
    invalid_root: &str,
    lower_key: fn(&Spanned<ChlExpr>, &mut LoweringContext) -> Result<Expr, LoweringError>,
    lower_reference: fn(&Spanned<ChlExpr>, &mut LoweringContext) -> Result<Expr, LoweringError>,
) -> Result<crate::ccl::place::Place, LoweringError> {
    use crate::ccl::place::{Place, Projection};
    match &expr.node {
        ChlExpr::Name(id) => Ok(Place::whole(id.as_str(), ctx.occurrence_at(expr.span))),
        ChlExpr::UnaryOp {
            op: UnaryOp::Deref,
            operand,
        } => Ok(Place::reference(
            lower_reference(operand, ctx)?,
            Rc::clone(&ctx.ref_decl.0),
            ctx.occurrence_at(expr.span),
        )),
        ChlExpr::Borrow(place) if allow_borrow => {
            lower_place(place, ctx, false, invalid_root, lower_key, lower_reference)
        }
        ChlExpr::Attribute {
            target,
            attr,
            attr_span,
            attr_qualifier,
        } => {
            let mut place = lower_place(
                target,
                ctx,
                allow_borrow,
                invalid_root,
                lower_key,
                lower_reference,
            )?;
            place.path.push(Projection::Field {
                key: ctx.projection_key(attr_qualifier, attr, *attr_span)?,
                occurrence: ctx.occurrence_at(*attr_span),
            });
            Ok(place)
        }
        ChlExpr::Subscript { target, index, .. } => {
            let mut place = lower_place(
                target,
                ctx,
                allow_borrow,
                invalid_root,
                lower_key,
                lower_reference,
            )?;
            place
                .path
                .push(Projection::Index(Box::new(lower_key(index, ctx)?)));
            Ok(place)
        }
        // `c[k]!` names the entry `c[k]` reads: the `!` is a spelling of the path, which
        // `check_write_spelling` checks, and not a step of it.
        ChlExpr::Unwrap(operand) if matches!(operand.node, ChlExpr::Subscript { .. }) => {
            lower_place(
                operand,
                ctx,
                allow_borrow,
                invalid_root,
                lower_key,
                lower_reference,
            )
        }
        _ => Err(LoweringError::unsupported(expr.span, invalid_root)),
    }
}

pub(super) fn lower_write_place(
    path: &Spanned<ChlExpr>,
    form: chl_parser::ast::WriteForm,
    ctx: &mut LoweringContext,
) -> Result<crate::ccl::place::Place, LoweringError> {
    chl_parser::ast::check_write_spelling(path, form)
        .map_err(|(span, message)| LoweringError::unsupported(span, message))?;
    lower_place(
        path,
        ctx,
        false,
        "a projected write must name a place variable or a path from one, not a computed value",
        lower_expr,
        lower_expr,
    )
}

pub(super) fn lower_binop(
    left: &Spanned<ChlExpr>,
    op: ChlBinOp,
    right: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let left_expr = lower_expr(left, ctx)?;
    let right_expr = lower_expr(right, ctx)?;
    // Copair lowers to a dedicated N-ary CCL node — it denotes a
    // value-level collection merge rather than a scalar binary op.
    // The parser produces 2-ary trees; `simplify` flattens nested
    // `a ++ b ++ c` into a single N-ary `Copair` later.
    if op == ChlBinOp::CollectionUnion {
        return Ok(Expr::copair(vec![left_expr, right_expr]));
    }
    let kind = chl_binop_to_ccl(op);
    if op == ChlBinOp::Pow {
        return Ok(pow_with_checked_exponent(
            left_expr, right_expr, right.span, ctx,
        ));
    }
    Ok(Expr::binop(left_expr, kind, right_expr))
}

/// `a ** b` with the exponent carrying a **non-negative annotation**.
///
/// `**` requires a non-negative exponent: a reciprocal has no integer value, so rather than
/// give `a ** -n` one, the exponent has to carry `{Int | __elem >= 0}` and a program that
/// cannot show it is rejected where it is written.
///
fn pow_with_checked_exponent(
    base: Expr,
    mut exponent: Expr,
    span: Span,
    ctx: &mut LoweringContext,
) -> Expr {
    const LABEL: &str = "lower.pow_exponent";
    let predicate = Expr::binop(
        Expr::var(Name::elem()),
        BinOpKind::Compare(CompareKind::GreaterOrEq),
        Expr::lit(Lit::int(0)),
    );
    // Every node of the predicate, before it is sealed into a type slot where the tree walk
    // no longer reaches it.
    ctx.tag_predicate(&predicate, span, LABEL);
    // The node's own annotation, not a binding's: a binder would put a `Let` inside any
    // refinement predicate a `**` is written in, where the demand belongs to the operand.
    exponent.user_annotation = Some(Type::refined_one(
        Type::Base(BaseType::Int),
        Refinement::born(Rc::new(predicate)),
    ));
    ctx.tag_machinery(
        Expr::binop(base, BinOpKind::Arithmetic(ArithmeticKind::Pow), exponent),
        span,
        LABEL,
    )
}

/// Map a CHL [`ChlBinOp`] to its CCL [`BinOpKind`] counterpart.
///
/// The mapping mirrors the variant set on `chl_ast::BinOp`, which only
/// enumerates the operators CHL accepts (`/`, `%`, `>>`, `~` are
/// rejected at parse time and never appear here). `LogicalAnd/Or/Xor` map
/// to CCL boolean logic — CHL reuses the `&`/`|`/`^` tokens for logical
/// (not bitwise) operations. `Copair` is excluded: it lowers
/// to a dedicated [`TypedExprNode::Copair`] node, not a
/// [`BinOpKind`], and is handled directly in [`lower_binop`].
fn chl_binop_to_ccl(op: ChlBinOp) -> BinOpKind {
    match op {
        ChlBinOp::Add => BinOpKind::Arithmetic(ArithmeticKind::Add),
        ChlBinOp::AddRefined => BinOpKind::Arithmetic(ArithmeticKind::AddRefined),
        ChlBinOp::Sub => BinOpKind::Arithmetic(ArithmeticKind::Sub),
        ChlBinOp::SubRefined => BinOpKind::Arithmetic(ArithmeticKind::SubRefined),
        ChlBinOp::Mul => BinOpKind::Arithmetic(ArithmeticKind::Mul),
        ChlBinOp::MulRefined => BinOpKind::Arithmetic(ArithmeticKind::MulRefined),
        ChlBinOp::FloorDiv => BinOpKind::Arithmetic(ArithmeticKind::FloorDiv),
        ChlBinOp::Pow => BinOpKind::Arithmetic(ArithmeticKind::Pow),
        ChlBinOp::LogicalAnd => BinOpKind::BoolLogic(LogicKind::And),
        ChlBinOp::LogicalOr => BinOpKind::BoolLogic(LogicKind::Or),
        ChlBinOp::LogicalXor => BinOpKind::BoolLogic(LogicKind::Xor),
        ChlBinOp::CollectionUnion => unreachable!(
            "ChlBinOp::CollectionUnion is handled directly in lower_binop and never reaches this function"
        ),
    }
}

/// Map a CHL [`ChlTransparency`] to its CCL [`BindingTransparency`] counterpart
/// — `x = e` binds transparently, `x ^= e` opaquely.
pub(super) fn binding_transparency(transparency: ChlTransparency) -> BindingTransparency {
    match transparency {
        ChlTransparency::Transparent => BindingTransparency::Transparent,
        ChlTransparency::Opaque => BindingTransparency::Opaque,
    }
}

/// Lower an augmented assignment `name op= value` to the equivalent
/// `name op value` binary operation. The caller has already extracted the
/// target name via [`extract_name_target`] and passes the statement's span as
/// `stmt_span` — the manufactured read (`Var(name)`) and arithmetic (`BinOp`)
/// implied by `op=` have no expression of their own in the source, so they
/// carry the statement span as machinery.
pub(super) fn lower_aug_binop(
    target_name: &str,
    op: AugOp,
    right_expr: Expr,
    stmt_span: Span,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let left_expr = ctx.tag_machinery(
        Expr::var(target_name.to_string()),
        stmt_span,
        "lower.aug_binop",
    );
    Ok(aug_binop(left_expr, op, right_expr, stmt_span, ctx))
}

fn aug_binop(
    left_expr: Expr,
    op: AugOp,
    right_expr: Expr,
    stmt_span: Span,
    ctx: &mut LoweringContext,
) -> Expr {
    let kind = match op {
        AugOp::Add => BinOpKind::Arithmetic(ArithmeticKind::Add),
        AugOp::Sub => BinOpKind::Arithmetic(ArithmeticKind::Sub),
        AugOp::Mul => BinOpKind::Arithmetic(ArithmeticKind::Mul),
        AugOp::FloorDiv => BinOpKind::Arithmetic(ArithmeticKind::FloorDiv),
    };
    ctx.tag_machinery(
        Expr::binop(left_expr, kind, right_expr),
        stmt_span,
        "lower.aug_binop",
    )
}

/// A compound write `p op= e` is `p := p! op e`: it reads the place it writes, through the
/// checked read the spelling `p!` names (`docs/chl-spec.md`, "Projected writes"). The
/// reference operand and each index are bound once, for the read and the write
/// ([`bind_place_operands`]).
pub(super) fn lower_projected_aug_write(
    path: &Spanned<ChlExpr>,
    op: AugOp,
    rhs: Expr,
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let mut place = lower_write_place(path, chl_parser::ast::WriteForm::Compound, ctx)?;
    place.reads_entry = true;
    let bindings = bind_place_operands(&mut place, span, ctx);
    let read = checked_place_read(&place, place.path.len(), span, ctx)?;
    let value = aug_binop(read, op, rhs, span, ctx);
    let write = ctx.tag_image(Expr::mut_write_place(place, value), span);
    Ok(bind_around(write, bindings, span, ctx))
}

/// A write whose path continues past an index, `c[k]!.x := e` or `c[k]![j] := e`, reads the
/// entry each such index names: the `!` on it is a read's, and states that the key is present
/// (`docs/chl-spec.md`, "Projected writes"). The read of the path up to its last such index is
/// bound beside the write, so inference proves its `!`s as it proves any read's, from the facts
/// in scope at the write. The write's place then selects entries the read showed present. The
/// reference operand and each index are bound once, for the read and the write
/// ([`bind_place_operands`]).
///
/// `write` builds the write from its place, so any write through a place takes the same proof.
/// A path with no index before its last step reads nothing and is written as it stands.
pub(super) fn lower_place_write(
    mut place: crate::ccl::place::Place,
    span: Span,
    ctx: &mut LoweringContext,
    write: impl FnOnce(crate::ccl::place::Place) -> Expr,
) -> Result<Expr, LoweringError> {
    use crate::ccl::place::Projection;
    let read_steps = place.path[..place.path.len().saturating_sub(1)]
        .iter()
        .rposition(|step| matches!(step, Projection::Index(_)))
        .map(|last| last + 1);
    let Some(read_steps) = read_steps else {
        return Ok(ctx.tag_image(write(place), span));
    };
    let bindings = bind_place_operands(&mut place, span, ctx);
    let present = checked_place_read(&place, read_steps, span, ctx)?;
    let write = ctx.tag_image(write(place), span);
    let occurrence = ctx.occurrence_at(span);
    let write = ctx.tag_machinery(
        Expr::let_bind(Name::anf_temp(), occurrence, present, write),
        span,
        "lower.place_present",
    );
    Ok(bind_around(write, bindings, span, ctx))
}

/// Replace the reference operand and each index operand of `place` with a fresh binder, and
/// answer the bindings in evaluation order. The bindings are A-normalization's own, so they stay
/// operands of the write beside its right-hand side ([`crate::ccl::infer::check_places`]).
fn bind_place_operands(
    place: &mut crate::ccl::place::Place,
    span: Span,
    ctx: &mut LoweringContext,
) -> Vec<(Name, Expr)> {
    let mut bindings = Vec::new();
    for key in place.operands_mut() {
        let name = Name::anf_temp();
        let init = std::mem::replace(
            key,
            ctx.tag_machinery(Expr::var(&name), span, "lower.place_key"),
        );
        bindings.push((name, init));
    }
    bindings
}

/// `write` under `bindings`, the first outermost.
fn bind_around(
    mut write: Expr,
    bindings: Vec<(Name, Expr)>,
    span: Span,
    ctx: &mut LoweringContext,
) -> Expr {
    for (name, init) in bindings.into_iter().rev() {
        let occurrence = ctx.occurrence_at(span);
        write = ctx.tag_machinery(
            Expr::let_bind(name, occurrence, init, write),
            span,
            "lower.place_key",
        );
    }
    write
}

/// The read of the first `steps` steps of `place`, whose operands [`bind_place_operands`]
/// bound: each field a projection, and each index the checked lookup `c[k]` unwrapped by `!`,
/// as the source `c[k]!` lowers.
fn checked_place_read(
    place: &crate::ccl::place::Place,
    steps: usize,
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    use crate::ccl::place::{PlaceRoot, Projection};
    const LABEL: &str = "lower.place_read";
    let bound = |operand: &Expr| {
        let TypedExprNode::Var(name) = &operand.node else {
            unreachable!("bind_place_operands binds every operand of the place");
        };
        Expr::var(name)
    };
    let root = match &place.root {
        PlaceRoot::Binding(name) => Expr::var(name),
        PlaceRoot::Reference { operand, decl } => Expr::apply(
            bound(operand),
            Expr::builtin(Builtin::CellDeref(decl.clone())),
        ),
    };
    let mut read = ctx.tag_machinery_tree(root, span, LABEL);
    for step in &place.path[..steps] {
        read = match step {
            Projection::Field { key, .. } => ctx.tag_machinery_tree(
                crate::ccl::place::select_field(read, key.clone()),
                span,
                LABEL,
            ),
            Projection::Index(key) => {
                let key = ctx.tag_machinery_tree(bound(key), span, LABEL);
                let lookup = checked_lookup(read, span, key, span, ctx)?;
                let lookup = ctx.tag_machinery(lookup, span, LABEL);
                nominal::unwrap_option(lookup, span, ctx)?
            }
        };
    }
    Ok(read)
}

pub(super) fn lower_feed(
    target: &Spanned<ChlExpr>,
    value: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let Some(name) = feed_target(target, ctx)? else {
        return Ok(Expr::error());
    };
    let occurrence = ctx.occurrence_at(feed_target_span(target));
    let site = ctx.places.site(target.span);
    Ok(Expr::feed_at(
        name,
        occurrence,
        lower_expr(value, ctx)?,
        Some(site),
    ))
}

/// Where a feed target writes the name it feeds: the whole target for a name, and the
/// member's own segment for another module's, `events` in `a::events`.
pub(super) fn feed_target_span(target: &Spanned<ChlExpr>) -> Span {
    match &target.node {
        ChlExpr::Qualified(q) => q.name.span,
        _ => target.span,
    }
}

/// The feed `target` names: a name, or another module's member, `a::events`
/// (`docs/chl-spec.md`, "9.9 Running"), or `None` when that module has errors of
/// its own. `x << v` is an expression form, so the target is parsed as an
/// `Expr` rather than an `AssignTarget`. Any other form is refused: a place is part of no
/// value, so a component or a call's result names no feed (`docs/chl-spec.md`, "Places and
/// values").
pub(super) fn feed_target(
    target: &Spanned<ChlExpr>,
    ctx: &LoweringContext,
) -> Result<Option<Name>, LoweringError> {
    match &target.node {
        ChlExpr::Name(id) => Ok(Some(Name::from(id.as_str()))),
        ChlExpr::Qualified(q) => Ok(ctx.member(q, target.span)?.map(|member| member.name.raw())),
        _ => Err(LoweringError::unsupported(
            target.span,
            "`<<` appends to a feed named by itself, `out`, or as another module's member, \
             `m::events`: a feed is part of no value, so no component or call result is one",
        )),
    }
}

pub(super) fn lower_define(
    target: &Spanned<AssignTarget>,
    value: Expr,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let name = extract_name_target(target, "feed definition")?;
    let occurrence = ctx.occurrence_at(target.span);
    Ok(Expr::define(name, occurrence, value))
}

/// Lower a CHL unary expression to a CCL [`TypedExprNode::UnaryOp`](crate::ccl::TypedExprNode::UnaryOp).
///
/// - `Neg` (`-x`) lowers to [`UnaryOpKind::Neg`].
/// - `Not` (`not x`) lowers to [`UnaryOpKind::Not`].
///
/// The CHL parser already rejects `+x` and `~x`, so they need no special
/// handling here.
pub(super) fn lower_unaryop(
    op: UnaryOp,
    operand: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let kind = match op {
        UnaryOp::Neg => UnaryOpKind::Neg,
        UnaryOp::Not => UnaryOpKind::Not,
        UnaryOp::NotRefined => UnaryOpKind::NotRefined,
        UnaryOp::Deref => {
            let decl = Rc::clone(&ctx.ref_decl.0);
            let value = lower_expr(operand, ctx)?;
            let deref = ctx.tag_image(Expr::builtin(Builtin::CellDeref(decl)), operand.span);
            return Ok(Expr::apply(value, deref));
        }
    };
    let inner = lower_expr(operand, ctx)?;
    // Constant-fold `-Int(n)` to `Lit(Int(-n))`. Downstream stages
    // (`operator_conversion`'s list-literal path in particular) only accept
    // concrete literals as list elements; without this fold, programs like
    // `[-1, 2, -3, 4]` fall out of the supported subset.
    if let UnaryOpKind::Neg = kind
        && let TypedExprNode::Lit(Lit::Int(n)) = &inner.node
    {
        return Ok(Expr::lit(Lit::Int(-n)));
    }
    Ok(Expr::unary(kind, inner))
}

/// Lower a CHL comparison expression to a CCL [`TypedExprNode::BinOp`](crate::ccl::TypedExprNode::BinOp) chain.
///
/// CHL comparison expressions may chain multiple operators, e.g. `a < b < c`
/// desugars to `a < b and b < c`. Each consecutive pair of operands is compared
/// with its corresponding operator and the results are combined with logical AND.
pub(super) fn lower_compare(
    span: Span,
    left: &Spanned<ChlExpr>,
    ops: &[CmpOp],
    comparators: &[Spanned<ChlExpr>],
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    // Lower all operands up-front. For a chain of n ops there are n+1 operands:
    // left, comparators[0], comparators[1], …
    let mut operands: Vec<MintedTerm> = Vec::with_capacity(comparators.len() + 1);
    let mut operand_spans: Vec<Span> = Vec::with_capacity(comparators.len() + 1);
    // A membership stands alone in its chain, which the parser holds to.
    if let [op] = ops
        && op.is_membership()
    {
        return lower_membership(left, *op == CmpOp::NotIn, &comparators[0], span, ctx);
    }
    debug_assert!(
        !ops.iter().any(|op| op.is_membership()),
        "the parser refuses a membership that shares a chain"
    );
    operands.push(MintedTerm::mint(lower_expr(left, ctx)?));
    operand_spans.push(left.span);
    for comp in comparators {
        operands.push(MintedTerm::mint(lower_expr(comp, ctx)?));
        operand_spans.push(comp.span);
    }

    // Build one BinOp per (op, adjacent-operand-pair). Each middle operand is
    // placed in two pairs, and no placement is privileged, so every placement is a
    // freshened copy taken inside a lowering copy sink: each re-minted node lands
    // as a `Copy` step mirroring the original operand's (Source) image, which is
    // the attribution wanted for a duplicated operand.
    let operand = |i: usize| {
        use crate::ccl::provenance::copy_frame;
        let _frame = copy_frame("lower.compare_operand");
        operands[i].copy()
    };
    let mut comparisons: Vec<Expr> = Vec::with_capacity(ops.len());
    for (i, op) in ops.iter().enumerate() {
        let kind = match op {
            CmpOp::Eq => CompareKind::Equals,
            CmpOp::EqRefined => CompareKind::EqualsRefined,
            CmpOp::NotEq => CompareKind::NotEquals,
            CmpOp::Lt => CompareKind::Less,
            CmpOp::LtRefined => CompareKind::LessRefined,
            CmpOp::LtE => CompareKind::LessOrEq,
            CmpOp::LtERefined => CompareKind::LessOrEqRefined,
            CmpOp::Gt => CompareKind::Greater,
            CmpOp::GtRefined => CompareKind::GreaterRefined,
            CmpOp::GtE => CompareKind::GreaterOrEq,
            CmpOp::GtERefined => CompareKind::GreaterOrEqRefined,
            CmpOp::In | CmpOp::NotIn => unreachable!("a membership stands alone in its chain"),
        };
        // Operand `i` is this pair's left side and, for `i > 0`, was pair `i-1`'s
        // right side; operand `i+1` is this pair's right side and may be the next
        // pair's left. Every placement freshens and is recorded, so which use
        // comes first does not matter here.
        let lhs = operand(i);
        let rhs = operand(i + 1);
        // Each pair comparison images its `<op>` in the chain, spanning its two
        // operands. It is *not* `Nature::Source` — a chained comparison is one of
        // the cost cases of the structural rule (see `tag_source`): only the
        // whole chain's root is an expression root, so the pair comparisons carry
        // the `"lower.image"` label at `Nature::Machinery`.
        let pair_span = operand_spans[i].join(operand_spans[i + 1]);
        comparisons.push(ctx.tag_image(Expr::binop(lhs, BinOpKind::Compare(kind), rhs), pair_span));
    }

    // Single comparison: return it directly.
    // Chained comparisons: fold with logical AND. CHL's chained-comparison
    // semantics match Python's (`a < b < c` ≡ `a < b and b < c`). The AND glue
    // is manufactured — the user wrote no `and` (the outermost glue node is
    // the whole compare expression's image, re-tagged by `lower_expr`).
    let chain_span = operand_spans[0].join(operand_spans[operand_spans.len() - 1]);
    Ok(comparisons
        .into_iter()
        .reduce(|acc, cmp| {
            ctx.tag_machinery(
                Expr::binop(acc, BinOpKind::BoolLogic(LogicKind::And), cmp),
                chain_span,
                "lower.compare_chain",
            )
        })
        .expect("ops is non-empty"))
}

/// `element in collection`, or `element not in collection` where `negated`, written at `span`:
/// whether some item that iterating `collection` yields equals `element` (`docs/chl-spec.md`,
/// "Membership expressions \[Decided\]").
///
/// It counts the equal items: `Sum([1 for 𝑥 in 𝑐 if 𝑥 == 𝑒]) > 0`, and `== 0` for `not in`. The
/// loop walks `Iterable::elements(𝑐)`, so membership tests what iteration binds, and the
/// comparison places `Equatable` on the item type. The count is an aggregate, so the answer
/// waits for the final collection.
fn lower_membership(
    element: &Spanned<ChlExpr>,
    negated: bool,
    collection: &Spanned<ChlExpr>,
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    const LABEL: &str = "lower.membership";
    let count = count_items(
        collection,
        |item, ctx| {
            let key = lower_expr(element, ctx)?;
            let equal = Expr::binop(item, BinOpKind::Compare(CompareKind::Equals), key);
            Ok(Some(ctx.tag_machinery(equal, span, LABEL)))
        },
        span,
        LABEL,
        ctx,
    )?;
    let count = ctx.tag_machinery(count, span, LABEL);
    let zero = ctx.tag_machinery(Expr::lit(Lit::int(0)), span, LABEL);
    let compare = if negated {
        CompareKind::Equals
    } else {
        CompareKind::Greater
    };
    Ok(Expr::binop(count, BinOpKind::Compare(compare), zero))
}

/// Lower a CHL boolean operator expression to a left-folded [`TypedExprNode::BinOp`](crate::ccl::TypedExprNode::BinOp) chain.
///
/// `BoolOp` carries a list of two or more operands sharing a single
/// operator (`and` / `or`). For example, `a and b and c` becomes
/// `(a and b) and c` — two nested [`BinOpKind::BoolLogic`] nodes.
pub(super) fn lower_boolop(
    bool_span: Span,
    op: BoolOp,
    operands: &[Spanned<ChlExpr>],
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    if operands.len() < 2 {
        return Err(LoweringError::unsupported(
            bool_span,
            "boolean operator must have at least two operands",
        ));
    }
    let kind = match op {
        BoolOp::And => BinOpKind::BoolLogic(LogicKind::And),
        BoolOp::AndRefined => BinOpKind::BoolLogic(LogicKind::AndRefined),
        BoolOp::Or => BinOpKind::BoolLogic(LogicKind::Or),
        BoolOp::OrRefined => BinOpKind::BoolLogic(LogicKind::OrRefined),
    };
    // Fold left-to-right: `a and b and c` → `(a and b) and c`. Each folded
    // BinOp images (a prefix of) the operator chain the user wrote, so the
    // intermediates are direct images at the whole expression's span (the
    // outermost is re-tagged identically by `lower_expr`).
    let mut acc = lower_expr(&operands[0], ctx)?;
    for value in &operands[1..] {
        let rhs = lower_expr(value, ctx)?;
        acc = ctx.tag_image(Expr::binop(acc, kind, rhs), bool_span);
    }
    Ok(acc)
}

#[cfg(test)]
mod tests {
    use super::super::test_helpers::*;
    use super::super::*;
    use crate::ccl::symbolic::symbolic;
    use rstest::rstest;

    // -----------------------------------------------------------------------
    // Single-expression tests
    // -----------------------------------------------------------------------

    #[rstest]
    // Literals
    #[case("2", "2")]
    #[case(r#""hi""#, r#""hi""#)]
    #[case("True", "true")]
    // `()` is the unit value — CHL's only spelling for it.
    #[case("()", "unit")]
    // Variable
    #[case("x", "x")]
    // Arithmetic
    #[case("2 + 3", "2 + 3")]
    #[case("4 * 5", "4 * 5")]
    #[case("4 - 5", "4 - 5")]
    #[case("7 // 2", "7 // 2")]
    // Nested binop: `1 + 2 * 3` parses as `1 + (2 * 3)` — * tighter, no parens needed
    #[case("1 + 2 * 3", "1 + 2 * 3")]
    // List literals
    #[case("[]", "[]")]
    #[case("[1, 2]", "[1, 2]")]
    // Comparisons
    #[case("x == 1", "x == 1")]
    #[case("x != 1", "x != 1")]
    #[case("x < 1", "x < 1")]
    #[case("x <= 1", "x <= 1")]
    #[case("x > 1", "x > 1")]
    #[case("x >= 1", "x >= 1")]
    // Chained comparison: `1 < x < 10` → `(1 < x) and (x < 10)`
    #[case("1 < x < 10", "1 < x and x < 10")]
    // Boolean operators
    #[case("x and y", "x and y")]
    #[case("x or y", "x or y")]
    // Three operands fold left: `a and b and c` → `(a and b) and c`
    #[case("a and b and c", "a and b and c")]
    #[case("a or b or c", "a or b or c")]
    // Mixed: `x == 1 and y == 2`
    #[case("x == 1 and y == 2", "x == 1 and y == 2")]
    // Lambdas: one lambda over the parameter list, each parameter a named binder.
    #[case("\\x -> x + 1", "λ x → x + 1")]
    #[case("\\x, y -> x + y", "λ (x, y) → x + y")]
    #[case("\\x, y -> \\a, b -> x + a", "λ (x, y) → λ (a, b) → x + a")]
    fn test_lower_expr(#[case] code: &str, #[case] expected: &str) {
        let expr = parse_expr(code);
        let ccl = lower_expr(&expr, &mut std_context()).expect("lowering failed");
        assert_eq!(symbolic(&ccl), expected);
    }

    /// Regression: a chained comparison shares each middle operand between two
    /// adjacent pairs. A bare clone would put the same `NodeId`s in the tree
    /// twice, tripping `assert_unique_node_ids` at the `"post-lowering"`
    /// boundary. The second use is freshened inside a lowering copy sink; the tree must be
    /// duplicate-free, and the lowering fold must explain every node with no leak
    /// (the freshened copy resolves as a `Copy` mirroring its origin's image).
    #[test]
    fn chained_compare_freshens_shared_operands() {
        use crate::ccl::context::{check_unique_node_ids, collect_tree_ids};
        use crate::ccl::provenance::{LoweringSession, fold_lowering};

        let expr = parse_expr("1 < x < 3");
        let mut ctx = std_context();
        let session = LoweringSession::install();
        let ccl = lower_expr(&expr, &mut ctx).expect("lowering failed");
        let log = session.into_log();

        // The same tripwire the pipeline runs at every pass boundary — this test
        // is the crafted program for the class it guards.
        check_unique_node_ids(&ccl, "chained-compare lowering");
        let seen = collect_tree_ids(&ccl);
        // The lowering fold explains every tree node (the freshened
        // middle-operand copy included) with no leak — the successor to the
        // retired per-node coverage check.
        let (projection, leaks) = fold_lowering(&log, &seen);
        assert!(leaks.is_empty(), "lowering fold is leak-free: {leaks:?}");
        for id in &seen {
            assert!(
                projection.contains_key(id),
                "tree node {id:?} missing from the folded lowering projection"
            );
        }
    }

    // -----------------------------------------------------------------------
    // Aggregate expression tests
    // -----------------------------------------------------------------------

    #[rstest]
    // sum over a list literal
    #[case("sum([1, 2, 3])", "Sum([1, 2, 3])")]
    // max over a list literal
    #[case("max([1, 2])", "Max([1, 2])")]
    // sum over a variable (the input expression is itself a CCL expression)
    #[case("sum(xs)", "Sum(xs)")]
    // max over a variable
    #[case("max(xs)", "Max(xs)")]
    // sum over a list comprehension — input becomes a lambda
    #[case(
        "sum([x for x in [10, 20]])",
        "Sum([x for x in [10, 20] ▷ Iterable::elements])"
    )]
    // max over a list comprehension with a body expression
    #[case(
        "max([x + 1 for x in [10, 20]])",
        "Max([x + 1 for x in [10, 20] ▷ Iterable::elements])"
    )]
    fn test_lower_aggregate(#[case] code: &str, #[case] expected: &str) {
        let expr = parse_expr(code);
        let ccl = lower_expr(&expr, &mut std_context()).expect("lowering failed");
        assert_eq!(symbolic(&ccl), expected);
    }

    // -----------------------------------------------------------------------
    // GroupBy tests
    // -----------------------------------------------------------------------

    #[rstest]
    // Variable collection and inline key lambda. The outer binder's domain is
    // membership in what the key morphism `xs ▷ unbox ≫ key` produces, and the `data_fun`
    // annotation on the lambda (not rendered here) is what makes it a collection.
    #[case(
        "groupby(xs, \\x -> x)",
        "λ __gb_k : {_#0 | __elem ▷ ((xs ▷ unbox ≫ (λ x → x)) ▷ collection_contains)} → cast(({_ | __elem ▷ (xs ▷ unbox) ▷ (λ x → x) == __gb_k} ⤇ _), λ __gb_i → __gb_i ▷ (xs ▷ unbox))"
    )]
    // List literal collection with a more complex key
    #[case(
        "groupby([1, 2, 3], \\x -> x // 2)",
        "let __anf = [1, 2, 3]\nin λ __gb_k : {_#0 | __elem ▷ ((__anf ▷ unbox ≫ (λ x → x // 2)) ▷ collection_contains)} → cast(({_ | __elem ▷ (__anf ▷ unbox) ▷ (λ x → x // 2) == __gb_k} ⤇ _), λ __gb_i → __gb_i ▷ (__anf ▷ unbox))"
    )]
    // Key is a variable reference (pre-defined function)
    #[case(
        "groupby(xs, key_fn)",
        "λ __gb_k : {_#0 | __elem ▷ ((xs ▷ unbox ≫ key_fn) ▷ collection_contains)} → cast(({_ | __elem ▷ (xs ▷ unbox) ▷ key_fn == __gb_k} ⤇ _), λ __gb_i → __gb_i ▷ (xs ▷ unbox))"
    )]
    // Keyed aggregation
    #[case(
        "[sum(x) for x in groupby(xs, key_fn)]",
        "[Sum(x) for x in (λ __gb_k : {_#0 | __elem ▷ ((xs ▷ unbox ≫ key_fn) ▷ collection_contains)} → cast(({_ | __elem ▷ (xs ▷ unbox) ▷ key_fn == __gb_k} ⤇ _), λ __gb_i → __gb_i ▷ (xs ▷ unbox))) ▷ Iterable::elements]"
    )]
    fn test_lower_groupby(#[case] code: &str, #[case] expected: &str) {
        let expr = parse_expr(code);
        let mut ctx = std_context();
        let ccl = lower_expr(&expr, &mut ctx).expect("lowering failed");
        assert_eq!(symbolic(&ccl), expected);
    }

    /// `groupby` with the wrong number of arguments returns `LoweringError::Unsupported`.
    #[test]
    fn test_lower_groupby_wrong_arity() {
        let one_arg = parse_expr("groupby(xs)");
        assert!(matches!(
            lower_expr(&one_arg, &mut std_context()),
            Err(LoweringError::Unsupported { .. })
        ));
        let three_args = parse_expr("groupby(xs, f, extra)");
        assert!(matches!(
            lower_expr(&three_args, &mut std_context()),
            Err(LoweringError::Unsupported { .. })
        ));
    }

    /// A context holding the places of `expr`, as a module's lowering names them before it
    /// lowers a call ([`crate::ccl::site::Naming`]).
    fn placing(expr: &Spanned<ChlExpr>) -> LoweringContext {
        let mut ctx = std_context();
        let stmt = Spanned::new(expr.span, chl_parser::ast::Stmt::Expr(expr.clone()));
        ctx.places.add_module(&[], std::slice::from_ref(&stmt));
        ctx
    }

    /// A single-argument call to an unknown (non-builtin, non-source) name lowers
    /// to an `Apply` node — general function application.
    #[test]
    fn test_lower_unknown_function_single_arg() {
        let expr = parse_expr("foo(x)");
        let ccl = lower_expr(&expr, &mut placing(&expr)).expect("expected lowering to succeed");
        // foo(x) == x ▷ foo in pipeline notation
        assert_eq!(symbolic(&ccl), "x ▷ foo");
    }

    /// A zero-argument call to a name that is no source passes it the empty argument list.
    #[test]
    fn test_lower_unknown_zero_arg_passes_the_empty_list() {
        let expr = parse_expr("foo()");
        let ccl = lower_expr(&expr, &mut placing(&expr)).expect("expected lowering to succeed");
        assert_eq!(symbolic(&ccl), "args() ▷ foo");
    }

    // -----------------------------------------------------------------------
    // Source lowering tests
    // -----------------------------------------------------------------------

    /// A zero-argument call whose name is registered lowers to `Expr::Source`.
    #[test]
    fn test_lower_registered_source_becomes_source_node() {
        let mut ctx = std_context();
        ctx.register_source("mystream", stub_source("mystream"));
        let expr = parse_expr("mystream()");
        let ccl = lower_expr(&expr, &mut ctx).expect("lowering failed");
        assert_eq!(symbolic(&ccl), "source(mystream)");
    }

    /// The table's kind column holds lowering's recognizers: called in expression position at
    /// its table arity, exactly the `Function` rows lower in their own arm of `lower_call` and
    /// the `Qualifier` row is refused there, and every other row takes the fallthrough. With every spelling registered as a source, the
    /// fallthrough is observable as a `source(…)` node, because it consults the registry before
    /// anything else.
    #[test]
    fn only_function_rows_lower_in_their_own_arm() {
        use chl_parser::builtins::SURFACE_BUILTINS;
        use chl_parser::{Arity, SurfaceBuiltinKind};

        for row in SURFACE_BUILTINS {
            let mut ctx = std_context();
            for other in SURFACE_BUILTINS {
                ctx.register_source(other.spelling, stub_source(other.spelling));
            }
            let n = match row.arity {
                Arity::Exact(n) => n,
                Arity::Any => 0,
            };
            let args = vec!["x"; n].join(", ");
            let expr = parse_expr(&format!("{}({args})", row.spelling));
            let fell_through = lower_expr(&expr, &mut ctx)
                .is_ok_and(|ccl| symbolic(&ccl) == format!("source({})", row.spelling));
            assert_eq!(
                fell_through,
                !matches!(
                    row.kind,
                    SurfaceBuiltinKind::Function | SurfaceBuiltinKind::Qualifier
                ),
                "`{}` is a {:?} row",
                row.spelling,
                row.kind
            );
        }
    }

    /// A registered source name used as a non-call expression (plain variable)
    /// lowers to `Expr::Var`, not `Expr::Source` — the call syntax is required.
    #[test]
    fn test_lower_source_name_without_call_is_var() {
        let mut ctx = std_context();
        ctx.register_source("mystream", stub_source("mystream"));
        let expr = parse_expr("mystream");
        let ccl = lower_expr(&expr, &mut ctx).expect("lowering failed");
        assert_eq!(symbolic(&ccl), "mystream");
    }

    // -----------------------------------------------------------------------
    // if-expression (ternary) tests
    // -----------------------------------------------------------------------

    #[rstest]
    // Ternary: `body if test else orelse` → `{ test → body; true → orelse }`
    #[case("1 if x else 0", "{ x → 1; true → 0 }")]
    #[case("\"yes\" if flag else \"no\"", "{ flag → \"yes\"; true → \"no\" }")]
    fn test_lower_if_expr(#[case] code: &str, #[case] expected: &str) {
        let expr = parse_expr(code);
        let ccl = lower_expr(&expr, &mut std_context()).expect("lowering failed");
        assert_eq!(symbolic(&ccl), expected);
    }
}
