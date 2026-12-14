//! Lowering the `requires` and `causes` clauses of a `def` or a written function type
//! to the [`CapabilityClause`] that [`Type::Fun`](crate::ccl::Type::Fun) carries into inference
//! (`docs/chl-spec.md`, "Writing requirements and effects").
//!
//! A `requires` clause holds trait requirements beside context requirements. The trait ones
//! are a polymorphic definition's, lowered with its type parameters
//! (`super::stmts::lower_named_requirements`); the rest are what a call's context supplies.
//! A name in `Write(x)`, `Append(x)` or `Read(x)` is lowered raw, and `uniquify` resolves it
//! against the scope the clause is written in.

use crate::ccl::infer::solver::Closed;
use chl_parser::ast::{
    Clause, Expr as ChlExpr, Lit as ChlLit, Requirement as ChlRequirement, Span, Spanned,
    TraitType, UnaryOp, is_type_name,
};

use super::modules::QualifierKind;
use super::stmts::{lower_type_expr, under_requirement_binders};
use super::{LoweringContext, LoweringError};
use crate::ccl::capabilities::{
    Capability, CapabilityClause, CapabilitySet, ClauseParam, Effect, Every, Family, Owner, Raised,
    Requirement, pruned,
};
use crate::ccl::infer::solver::traits::Trait;
use crate::ccl::provenance::NodeId;
use crate::ccl::{Name, Type};

/// Whether a `requires` item names a context trait or a parameter bounded by `Context`, or
/// is `_`, rather than a trait instance search answers.
pub(super) fn is_context_item(item: &Spanned<ChlRequirement>, ctx: &LoweringContext) -> bool {
    match &item.node {
        ChlRequirement::OrderableIfRequiredBy { .. } => true,
        ChlRequirement::Trait { ty, .. } => {
            ty.name == "_"
                || ty.instance.is_some()
                || ty.name == "Context"
                || Trait::context_named(&ty.name).is_some()
                || ctx.clause_param(&ty.name, item.span).is_some()
        }
        ChlRequirement::Forall { .. } => is_quantified_ordering(&item.node),
        ChlRequirement::Bound { .. } | ChlRequirement::Subtype { .. } => false,
    }
}

fn is_quantified_ordering(item: &ChlRequirement) -> bool {
    match item {
        ChlRequirement::OrderableIfRequiredBy { .. } => true,
        ChlRequirement::Forall { requirements, .. } => requirements
            .iter()
            .all(|item| is_quantified_ordering(&item.node)),
        _ => false,
    }
}

/// One clause item, lowered.
enum Lowered<T> {
    Capability(T),
    Param(ClauseParam),
    /// `_`.
    Hole,
    /// A top: `Effect` or `Context`, every capability of the clause's direction, or a family's,
    /// `Write(*)`, or a run's, `WriteCell(inv::*)`.
    Every(Every),
}

/// Where a pair of clauses is written: what a clause without `only` admits beyond its items.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Site {
    /// A `def`: a clause without `only` is a lower bound.
    Def,
    /// A written function type: each clause is exact, and only `_` admits more.
    Type,
}

/// The clauses `requires` (its context items) and `causes` state at `site`. A `requires`
/// clause's trait requirements are not read here.
///
/// A `def` with neither clause written states nothing, `None`. A function type with neither
/// requires nothing and causes nothing, exactly, and `written_at` is where it is written.
#[expect(
    clippy::mutable_key_type,
    reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
              and a trait hashes and orders by its module path and name"
)]
pub(super) fn lower_clauses(
    requires: &Clause<ChlRequirement>,
    causes: &Clause<TraitType>,
    site: Site,
    written_at: Span,
    ctx: &mut LoweringContext,
) -> Result<Option<CapabilityClause>, LoweringError> {
    let at = match (requires.span, causes.span) {
        (None, None) if site == Site::Def => return Ok(None),
        (None, None) => written_at,
        (Some(r), Some(c)) => r.join(c),
        (Some(at), None) | (None, Some(at)) => at,
    };
    let mut set = CapabilitySet::default();
    let mut hole_requires = false;
    for item in &requires.items {
        if !is_context_item(item, ctx) {
            continue;
        }
        for (span, lowered) in context_requirements(item, ctx)? {
            match lowered {
                Lowered::Capability(r) => {
                    if r.transaction_realm()
                        .is_some_and(|realm| matches!(realm, Type::SharedHole(_)))
                    {
                        refuse_hole_in_signature(span, ctx)?;
                    }
                    set.requires.insert(r);
                }
                Lowered::Param(p) => {
                    set.params.insert(p);
                }
                Lowered::Hole => {
                    refuse_hole_in_signature(span, ctx)?;
                    hole_requires = true;
                }
                Lowered::Every(top) => set.add_every(top),
            }
        }
    }
    let mut hole_causes = false;
    for item in &causes.items {
        for (span, lowered) in capabilities(item, ctx)? {
            match lowered {
                Lowered::Capability(e) => {
                    set.causes.insert(e);
                }
                Lowered::Param(p) => {
                    set.params.insert(p);
                }
                Lowered::Hole => {
                    refuse_hole_in_signature(span, ctx)?;
                    hole_causes = true;
                }
                Lowered::Every(top) => set.add_every(top),
            }
        }
    }
    // A top or a clause variable in parentheses takes its own `except` away, from it alone.
    for (item, own) in &requires.scoped {
        let lowered = is_context_item(item, ctx)
            .then(|| context_requirements(item, ctx))
            .transpose()?
            .ok_or_else(|| not_scoped(item.span))?;
        let own = own
            .iter()
            .map(|e| requirement_taken(e, ctx))
            .collect::<Result<Vec<_>, LoweringError>>()?;
        scope(&mut set, lowered, own.concat(), item.span)?;
    }
    for (item, own) in &causes.scoped {
        let lowered = capabilities(item, ctx)?;
        let own = own
            .iter()
            .map(|e| effect_taken(e, ctx))
            .collect::<Result<Vec<_>, LoweringError>>()?;
        scope(&mut set, lowered, own.concat(), item.span)?;
    }
    // `except` takes capabilities out of the clause's variables and its tops, so a clause with
    // neither has nothing for it to take from, and an item no top of a clause without variables
    // holds any of takes nothing.
    let mut except = std::collections::BTreeSet::new();
    let has_params =
        |of_causes: bool, set: &CapabilitySet| set.params.iter().any(|p| p.of_causes == of_causes);
    let takes_from = |of_causes: bool, set: &CapabilitySet| {
        has_params(of_causes, set) || set.tops_of(of_causes).next().is_some()
    };
    if let Some(first) = requires.except.first() {
        if !takes_from(false, &set) {
            return Err(nothing_to_take(first.span));
        }
        for item in &requires.except {
            for (span, taken) in requirement_taken(item, ctx)? {
                if !has_params(false, &set) && !set.tops_of(false).any(|t| t.overlaps(&taken)) {
                    return Err(takes_nothing(span, &taken));
                }
                except.insert(taken);
            }
        }
    }
    if let Some(first) = causes.except.first() {
        if !takes_from(true, &set) {
            return Err(nothing_to_take(first.span));
        }
        for item in &causes.except {
            for (span, taken) in effect_taken(item, ctx)? {
                if !has_params(true, &set) && !set.tops_of(true).any(|t| t.overlaps(&taken)) {
                    return Err(takes_nothing(span, &taken));
                }
                except.insert(taken);
            }
        }
    }
    let tops = std::mem::take(&mut set.tops);
    for t in tops {
        let taken = except
            .iter()
            .filter(|i| i.of_causes() == t.of_causes)
            .cloned();
        let less = t.less(&mut Closed::default(), taken);
        if less.is_taken(&mut Closed::default()) {
            let items = if t.of_causes {
                causes.except.iter().map(|e| e.span).collect::<Vec<_>>()
            } else {
                requires.except.iter().map(|e| e.span).collect()
            };
            let span = items
                .iter()
                .copied()
                .reduce(Span::join)
                .expect("a top loses all it holds only to an `except`");
            return Err(takes_everything(span, &t));
        }
        set.add_every(less);
    }
    set.params = std::mem::take(&mut set.params)
        .into_iter()
        .map(|p| {
            let taken = except.iter().filter(|i| i.of_causes() == p.of_causes);
            ClauseParam {
                except: pruned(
                    &mut Closed::default(),
                    p.except.iter().chain(taken).cloned(),
                ),
                ..p
            }
        })
        .collect();
    let open_requires = bound(requires, hole_requires, site)?;
    let open_causes = bound(causes, hole_causes, site)?;
    Ok(Some(CapabilityClause {
        set,
        open_requires,
        open_causes,
        at: Some(at),
        check_input: false,
        of_def: site == Site::Def,
        of_instance: None,
    }))
}

/// What a clause variable's bound takes away, `except RunTransaction` in
/// `E <: Effect except RunTransaction`: capabilities of the bound's direction
/// (`docs/chl-spec.md`, "Kinds and bounds").
#[expect(
    clippy::mutable_key_type,
    reason = "a `Capability` reaches a `Type` only through its requirement's trait declaration, \
              and a trait hashes and orders by its module path and name"
)]
pub(super) fn bound_except(
    items: &[Spanned<TraitType>],
    of_causes: bool,
    ctx: &mut LoweringContext,
) -> Result<std::collections::BTreeSet<Capability>, LoweringError> {
    let mut out = std::collections::BTreeSet::new();
    for item in items {
        let taken = if of_causes {
            effect_taken(item, ctx)?
        } else {
            let requirement = Spanned::new(
                item.span,
                ChlRequirement::Trait {
                    binder: None,
                    ty: item.node.clone(),
                },
            );
            requirement_taken(&requirement, ctx)?
        };
        out.extend(taken.into_iter().map(|(_, item)| item));
    }
    Ok(out)
}

/// What one `except` item of a `requires` clause takes away, each capability its list names
/// where it is written: a requirement, or `Read(*)`.
fn requirement_taken(
    item: &Spanned<ChlRequirement>,
    ctx: &mut LoweringContext,
) -> Result<Vec<(Span, Capability)>, LoweringError> {
    if !is_context_item(item, ctx) {
        return Err(not_taken(item.span));
    }
    context_requirements(item, ctx)?
        .into_iter()
        .map(|(span, lowered)| match lowered {
            Lowered::Capability(r) => Ok((span, Capability::Requires(r))),
            Lowered::Every(top) if top.family.is_some() => Ok((span, Capability::Every(top))),
            _ => Err(not_taken(span)),
        })
        .collect()
}

/// What one `except` item of a `causes` clause takes away, each capability its list names
/// where it is written: an effect, or a family's top.
fn effect_taken(
    item: &Spanned<TraitType>,
    ctx: &mut LoweringContext,
) -> Result<Vec<(Span, Capability)>, LoweringError> {
    capabilities(item, ctx)?
        .into_iter()
        .map(|(span, lowered)| match lowered {
            Lowered::Capability(e) => Ok((span, Capability::Causes(e))),
            Lowered::Every(top) if top.family.is_some() => Ok((span, Capability::Every(top))),
            _ => Err(not_taken(span)),
        })
        .collect()
}

/// Hold `lowered`, a parenthesized item of the clause `of_causes` gives, written at `span`, less
/// `own`, its own `except`: the tops a list names, which must hold some of each between them,
/// or a clause variable.
fn scope<T>(
    set: &mut CapabilitySet,
    lowered: Vec<(Span, Lowered<T>)>,
    own: Vec<(Span, Capability)>,
    span: Span,
) -> Result<(), LoweringError> {
    let mut tops = Vec::new();
    for (_, item) in lowered {
        match item {
            Lowered::Every(top) => tops.push(top),
            Lowered::Param(p) => {
                set.params.insert(ClauseParam {
                    except: pruned(
                        &mut Closed::default(),
                        p.except
                            .iter()
                            .cloned()
                            .chain(own.iter().map(|(_, i)| i.clone())),
                    ),
                    ..p
                });
            }
            Lowered::Capability(_) | Lowered::Hole => return Err(not_scoped(span)),
        }
    }
    if tops.is_empty() {
        return Ok(());
    }
    if let Some((at, taken)) = own
        .iter()
        .find(|(_, taken)| !tops.iter().any(|t| t.overlaps(taken)))
    {
        return Err(takes_nothing(*at, taken));
    }
    for top in tops {
        let less = top.less(&mut Closed::default(), own.iter().map(|(_, i)| i.clone()));
        if less.is_taken(&mut Closed::default()) {
            return Err(takes_everything(span, &top));
        }
        set.add_every(less);
    }
    Ok(())
}

/// A parenthesized clause item that is neither a top nor a clause variable.
fn not_scoped(span: Span) -> LoweringError {
    LoweringError::unsupported(
        span,
        "parentheses give a top or a clause variable an `except` of its own, as \
         `(Write(*) except Write(x))` does",
    )
}

/// An `except` in a clause holding neither a clause variable nor a top.
fn nothing_to_take(span: Span) -> LoweringError {
    LoweringError::unsupported(
        span,
        "`except` takes capabilities out of a clause's variables and its tops, such as `Effect` or \
         `Write(*)`, and this clause holds none of them",
    )
}

/// An `except` item that is not one capability or a family's top.
fn not_taken(span: Span) -> LoweringError {
    LoweringError::unsupported(
        span,
        "`except` takes capabilities away, such as `RunTransaction` or `Write(*)`, not a clause \
         variable, `Effect`, `Context` or `_`",
    )
}

/// An `except` that takes away all of `top`, written at `span`, which then holds nothing.
fn takes_everything(span: Span, top: &Every) -> LoweringError {
    let top = Capability::Every(top.clone());
    LoweringError::unsupported(
        span,
        format!("this `except` takes away all of `{top}`, so it holds nothing: leave `{top}` out"),
    )
}

/// An `except` item no top of its clause holds any of, in a clause without variables.
fn takes_nothing(span: Span, taken: &Capability) -> LoweringError {
    LoweringError::unsupported(
        span,
        format!("`except {taken}` takes nothing away: no top of this clause holds any of it"),
    )
}

/// The run `arg`, `inv::*`, holds the state of, or `None` for an argument that names none:
/// a run, a Module-typed parameter or a member bound to a module, by how this module spells
/// it, or `Module::*` in a Module type's entry, the module the type describes.
fn owner(arg: &Spanned<ChlExpr>, ctx: &LoweringContext) -> Result<Option<Owner>, LoweringError> {
    let ChlExpr::Qualified(q) = &arg.node else {
        return Ok(None);
    };
    if q.name.node != "*" {
        return Ok(None);
    }
    if let [module] = q.qualifier.as_slice()
        && module.node == "Module"
    {
        return if ctx.in_module_type > 0 {
            Ok(Some(Owner::Module))
        } else {
            Err(LoweringError::unsupported(
                arg.span,
                "`Module::*` is the state of the module a Module type describes, so it stands in \
                 an entry of a `Module{…}` type",
            ))
        };
    }
    let [run] = q.qualifier.as_slice() else {
        return Err(LoweringError::unsupported(
            arg.span,
            "a run's state is written through the name of the run or of a Module-typed \
             parameter, `inv::*`; reaching a run through a member bound to a module is not \
             supported yet",
        ));
    };
    let qualifier = ctx.qualifier_path(&q.qualifier, arg.span)?;
    if !matches!(
        qualifier.kind,
        QualifierKind::Run | QualifierKind::Parameter
    ) {
        return Err(LoweringError::unsupported(
            arg.span,
            format!(
                "`{}::*` is the state of a run, so `{}` names a run or a Module-typed parameter",
                run.node, run.node
            ),
        ));
    }
    Ok(Some(Owner::Qualifier(run.node.clone())))
}

/// Whether `arg` is `*`, which makes `Write(*)` a family's top.
fn is_every(arg: &Spanned<ChlExpr>) -> bool {
    matches!(&arg.node, ChlExpr::Name(n) if n == "*")
}

/// The capabilities that take a variable, a run's state or a raised type, and so a list of them.
const LISTED: [&str; 6] = ["Read", "ReadCell", "Write", "WriteCell", "Append", "Raise"];

/// `item`, one item for each capability its list names: `WriteCell(stock, orders)` is
/// `WriteCell(stock)` and `WriteCell(orders)`, each written at its argument
/// (`docs/chl-spec.md`, "Writing requirements and effects"). An argument `_`, which in a clause
/// is a hole, is an error, since a top is written `*`.
fn listed(item: &Spanned<TraitType>) -> Result<Vec<Spanned<TraitType>>, LoweringError> {
    let ty = &item.node;
    if !ty.qualifier.is_empty() || !LISTED.contains(&ty.name.as_str()) {
        return Ok(vec![item.clone()]);
    }
    for arg in &ty.args {
        let top = match &arg.node {
            ChlExpr::Name(n) if n == "_" => "*".to_string(),
            ChlExpr::Qualified(q) if q.name.node == "_" => {
                let path: Vec<&str> = q.qualifier.iter().map(|s| s.node.as_str()).collect();
                format!("{}::*", path.join("::"))
            }
            _ => continue,
        };
        return Err(LoweringError::unsupported(
            arg.span,
            format!(
                "`_` in a clause is a hole that inference fills, so a top is written with `*`: \
                 `{}({top})`",
                ty.name
            ),
        ));
    }
    if ty.args.len() < 2 {
        return Ok(vec![item.clone()]);
    }
    Ok(ty
        .args
        .iter()
        .map(|arg| {
            Spanned::new(
                arg.span,
                TraitType {
                    args: vec![arg.clone()],
                    ..ty.clone()
                },
            )
        })
        .collect())
}

/// `lowered`, what one list names, each where it is written, unless it names a top beside a
/// capability the top holds, which is an error.
fn unlisted<T>(
    lowered: Vec<(Span, Lowered<T>)>,
    item: impl Fn(&T) -> Capability,
) -> Result<Vec<(Span, Lowered<T>)>, LoweringError> {
    for (i, (_, top)) in lowered.iter().enumerate() {
        let Lowered::Every(top) = top else {
            continue;
        };
        for (j, (span, other)) in lowered.iter().enumerate() {
            let held = match other {
                Lowered::Capability(x) => item(x),
                Lowered::Every(other) => Capability::Every(other.clone()),
                Lowered::Param(_) | Lowered::Hole => continue,
            };
            if i != j && top.holds(&mut Closed::default(), &held) {
                return Err(LoweringError::unsupported(
                    *span,
                    format!(
                        "`{}` holds `{held}`, so this list names it twice",
                        Capability::Every(top.clone())
                    ),
                ));
            }
        }
    }
    Ok(lowered)
}

/// The context requirements or the parameter `item` names, one for each capability its list
/// names ([`listed`]).
fn context_requirements(
    item: &Spanned<ChlRequirement>,
    ctx: &mut LoweringContext,
) -> Result<Vec<(Span, Lowered<Requirement>)>, LoweringError> {
    if matches!(&item.node, ChlRequirement::Forall { .. }) {
        let mut orderings = Vec::new();
        collect_quantified_ordering(item, &mut Vec::new(), &mut orderings, ctx)?;
        return Ok(orderings);
    }
    let ChlRequirement::Trait { binder, ty } = &item.node else {
        return Ok(vec![(item.span, context_requirement(item, ctx)?)]);
    };
    let lowered = listed(&Spanned::new(item.span, ty.clone()))?
        .into_iter()
        .map(|piece| {
            let requirement = Spanned::new(
                piece.span,
                ChlRequirement::Trait {
                    binder: binder.clone(),
                    ty: piece.node,
                },
            );
            Ok((piece.span, context_requirement(&requirement, ctx)?))
        })
        .collect::<Result<Vec<_>, LoweringError>>()?;
    unlisted(lowered, |r| Capability::Requires(r.clone()))
}

fn collect_quantified_ordering(
    item: &Spanned<ChlRequirement>,
    scope: &mut Vec<(Name, Type)>,
    out: &mut Vec<(Span, Lowered<Requirement>)>,
    ctx: &mut LoweringContext,
) -> Result<(), LoweringError> {
    match &item.node {
        ChlRequirement::OrderableIfRequiredBy { positions, effects } => {
            let order = lower_quantified_ordering(positions, effects, item.span, scope, ctx)?;
            out.push((item.span, Lowered::Capability(order)));
            Ok(())
        }
        ChlRequirement::Forall {
            binders,
            requirements,
        } => {
            if let Some((name, _)) = binders.iter().find(|(name, _)| is_type_name(&name.node)) {
                return Err(LoweringError::unsupported(
                    name.span,
                    "a quantified ordering requirement binds values; write a lower-case name",
                ));
            }
            under_requirement_binders(binders, scope, &mut Vec::new(), ctx, |scope, _, ctx| {
                for item in requirements {
                    collect_quantified_ordering(item, scope, out, ctx)?;
                }
                Ok(())
            })
        }
        _ => unreachable!("a quantified context clause contains only ordering requirements"),
    }
}

/// The capabilities or the parameter `item` names, one for each capability its list names
/// ([`listed`]).
fn capabilities(
    item: &Spanned<TraitType>,
    ctx: &mut LoweringContext,
) -> Result<Vec<(Span, Lowered<Effect>)>, LoweringError> {
    let lowered = listed(item)?
        .iter()
        .map(|piece| Ok((piece.span, effect(piece, ctx)?)))
        .collect::<Result<Vec<_>, LoweringError>>()?;
    unlisted(lowered, |e| Capability::Causes(e.clone()))
}

/// The first item of the clauses `requires` and `causes` that names a variable, with its span:
/// `WriteCell(s)` in `causes RunTransaction, WriteCell(s)`.
pub(super) fn item_naming_a_variable(
    requires: &Clause<ChlRequirement>,
    causes: &Clause<TraitType>,
    ctx: &mut LoweringContext,
) -> Result<Option<(Span, Capability)>, LoweringError> {
    for item in &requires.items {
        if !is_context_item(item, ctx) {
            continue;
        }
        for (span, lowered) in context_requirements(item, ctx)? {
            if let Lowered::Capability(r) = lowered {
                let item = Capability::Requires(r);
                if item.variable().is_some() {
                    return Ok(Some((span, item)));
                }
            }
        }
    }
    for item in &causes.items {
        for (span, lowered) in capabilities(item, ctx)? {
            if let Lowered::Capability(e) = lowered {
                let item = Capability::Causes(e);
                if item.variable().is_some() {
                    return Ok(Some((span, item)));
                }
            }
        }
    }
    Ok(None)
}

/// Refuse a `_` at `span` in a trait function's signature, whose clauses are exact: inference
/// fills a hole per call, so what the instance does would reach no call's type.
fn refuse_hole_in_signature(span: Span, ctx: &LoweringContext) -> Result<(), LoweringError> {
    match &ctx.in_signature {
        Some(function) => Err(LoweringError::unsupported(
            span,
            format!(
                "`_` in the signature of `{function}`: a trait's signature states its                  capabilities exactly, and one polymorphic in its effects names a bounded                  variable, of the trait or of the function, which a signature cannot declare yet"
            ),
        )),
        None => Ok(()),
    }
}

/// Whether `clause` admits what inference adds, given whether it lists `_`.
fn bound<T>(clause: &Clause<T>, hole: bool, site: Site) -> Result<bool, LoweringError> {
    match clause.only {
        Some(only) if hole => Err(LoweringError::unsupported(
            only,
            "`only` makes a clause an upper bound, and `_` leaves it open to what inference \
             adds; write one of them",
        )),
        Some(only) if site == Site::Type && !clause.items.is_empty() => {
            Err(LoweringError::unsupported(
                only,
                "a function type's clauses are exact, so `only` belongs to a `def`",
            ))
        }
        Some(_) => Ok(false),
        None => Ok(hole || site == Site::Def),
    }
}

/// The context requirement or the parameter `item` names.
fn context_requirement(
    item: &Spanned<ChlRequirement>,
    ctx: &mut LoweringContext,
) -> Result<Lowered<Requirement>, LoweringError> {
    if let ChlRequirement::OrderableIfRequiredBy { positions, effects } = &item.node {
        return ordering_requirement(lower_type_expr(positions, ctx)?, effects, item.span, ctx)
            .map(Lowered::Capability);
    }
    let ChlRequirement::Trait { binder, ty } = &item.node else {
        unreachable!("a bound is no context requirement");
    };
    if let Some(binder) = binder {
        return Err(LoweringError::unsupported(
            binder.span,
            format!(
                "a context requirement binds no instance: `{}` is supplied by its context",
                ty.name
            ),
        ));
    }
    if let Some(param) = associated(ty, ctx)? {
        return clause_param(param, false, ty, item.span, ctx);
    }
    if let Some(param) = ctx.clause_param(&ty.name, item.span) {
        return clause_param(param, false, ty, item.span, ctx);
    }
    match (ty.name.as_str(), ty.args.as_slice()) {
        ("_", []) => Ok(Lowered::Hole),
        ("Context", []) => Ok(Lowered::Every(Every::of_direction(false))),
        ("Read", [x]) if is_every(x) => Ok(Lowered::Every(Family::Read.top())),
        ("ReadCell", [x]) if is_every(x) => Ok(Lowered::Every(Family::ReadCell.top())),
        ("ReadCell", [x]) if let Some(owner) = owner(x, ctx)? => {
            Ok(Lowered::Every(Family::ReadCell.owned_top(owner)))
        }
        ("ObserveWorld", []) => Ok(Lowered::Capability(Requirement::observe_world())),
        ("Read", [x]) => Ok(Lowered::Capability(Requirement::read(variable(
            x, "Read", ctx,
        )?))),
        ("ReadCell", [x]) => Ok(Lowered::Capability(Requirement::read_cell_region(region(
            x, &ty.name, ctx,
        )?))),
        ("Transaction", []) => Ok(Lowered::Capability(Requirement::transaction_in(
            &ctx.default_realm(ty.name_span)?,
        ))),
        ("Transaction", [realm]) if is_every(realm) => {
            Ok(Lowered::Every(Family::Transaction.top()))
        }
        ("Transaction", [realm]) => {
            let ty = lower_type_expr(realm, ctx)?;
            match ty {
                Type::Nominal(..) | Type::Param(_) => {
                    Ok(Lowered::Capability(Requirement::transaction_in(&ty)))
                }
                // A `_` realm is inferred as any `_` type is, one variable wherever inference
                // reads the clause (`docs/chl-spec.md`, "Inferred realms").
                Type::Hole => Ok(Lowered::Capability(Requirement::transaction_in(
                    &ctx.fresh_shared_hole(),
                ))),
                _ => Err(LoweringError::unsupported(
                    realm.span,
                    "a transaction requirement takes a realm type",
                )),
            }
        }
        (name, _) => Err(arity(item.span, name)),
    }
}

pub(super) fn lower_quantified_ordering(
    positions: &Spanned<chl_parser::ast::Expr>,
    effects: &Clause<TraitType>,
    span: Span,
    scope: &[(Name, Type)],
    ctx: &mut LoweringContext,
) -> Result<Requirement, LoweringError> {
    let positions = lower_type_expr(positions, ctx)?;
    let positions = Type::family(&mut Closed::default(), scope.to_vec(), positions);
    ordering_requirement(positions, effects, span, ctx)
}

fn ordering_requirement(
    positions: Type,
    effects: &Clause<TraitType>,
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<Requirement, LoweringError> {
    let mut written = lower_clauses(&Clause::default(), effects, Site::Type, span, ctx)?
        .expect("a written requirement has an effect clause");
    written.open_requires = true;
    let capabilities = crate::ccl::capabilities::Capabilities::from_clause(written);
    let capabilities = if let Type::Family { binders, .. } = &positions {
        capabilities.restate_keys(&|name| {
            let bound = binders
                .iter()
                .rev()
                .position(|(binder, _)| binder.as_ref() == Some(name));
            Some(crate::ccl::place::EvaluatedKey::Value(bound.map_or_else(
                || name.clone(),
                |index| Name::pi_bound(index as u32, name),
            )))
        })
    } else {
        capabilities
    };
    Ok(Requirement::written_orderable_if_required_by(
        positions,
        capabilities,
    ))
}

/// The effect or the parameter `item` names.
fn effect(
    item: &Spanned<TraitType>,
    ctx: &mut LoweringContext,
) -> Result<Lowered<Effect>, LoweringError> {
    let ty = &item.node;
    if let Some(param) = associated(ty, ctx)? {
        return clause_param(param, true, ty, item.span, ctx);
    }
    if let Some(param) = ctx.clause_param(&ty.name, item.span) {
        return clause_param(param, true, ty, item.span, ctx);
    }
    match (ty.name.as_str(), ty.args.as_slice()) {
        ("_", []) => Ok(Lowered::Hole),
        ("Effect", []) => Ok(Lowered::Every(Every::of_direction(true))),
        ("Write", [x]) if is_every(x) => Ok(Lowered::Every(Family::Write.top())),
        ("WriteCell", [x]) if is_every(x) => Ok(Lowered::Every(Family::WriteCell.top())),
        ("WriteCell", [x]) if let Some(owner) = owner(x, ctx)? => {
            Ok(Lowered::Every(Family::WriteCell.owned_top(owner)))
        }
        ("Append", [f]) if is_every(f) => Ok(Lowered::Every(Family::Append.top())),
        ("Raise", [t]) if is_every(t) => Ok(Lowered::Every(Family::Raise.top())),
        ("Write", [x]) => Ok(Lowered::Capability(Effect::Write(
            variable(x, "Write", ctx)?.into(),
        ))),
        ("WriteCell", [x]) => Ok(Lowered::Capability(Effect::WriteCell(region(
            x, &ty.name, ctx,
        )?))),
        ("Append", [f]) => Ok(Lowered::Capability(Effect::Append(variable(
            f, "Append", ctx,
        )?))),
        ("RunTransaction", []) => Ok(Lowered::Capability(Effect::RunTransaction)),
        ("AffectWorld", []) => Ok(Lowered::Capability(Effect::AffectWorld)),
        // The clause item stands for a `raise` the function may perform, so it is the site
        // an exception it states is raised at.
        ("Raise", [t]) => Ok(Lowered::Capability(Effect::Raise(Raised::at(
            NodeId::fresh(),
            lower_type_expr(t, ctx)?,
        )))),
        (
            "Write" | "WriteCell" | "Append" | "RunTransaction" | "AffectWorld" | "Raise"
            | "Effect" | "_",
            _,
        ) => Err(arity(item.span, &ty.name)),
        (name, _) => Err(LoweringError::unsupported(
            ty.name_span,
            format!(
                "`{name}` is not an effect; a `causes` clause lists `Write(x)`, `WriteCell(x)`, \
                 `Append(f)`, `RunTransaction`, `AffectWorld`, `Raise(T)`, the tops `Effect`, \
                 `Write(*)`, `WriteCell(*)`, `Append(*)` and `Raise(*)`, `_`, and a type \
                 parameter bounded by `Effect`"
            ),
        )),
    }
}

/// The parameter a requirement in scope gives the associated effect type `ty` names, `s::Writes`,
/// or `None` for an item no requirement qualifies.
fn associated(ty: &TraitType, ctx: &LoweringContext) -> Result<Option<ClauseParam>, LoweringError> {
    let Some(instance) = &ty.instance else {
        return Ok(None);
    };
    let Some(requirement) = ctx.named_requirement(&instance.node) else {
        return Err(LoweringError::unsupported(
            instance.span,
            format!(
                "`{}` names no requirement in scope; `{}::{}` is an associated effect type of \
                 the instance a `requires` clause names",
                instance.node, instance.node, ty.name
            ),
        ));
    };
    let found = requirement.effect_assoc.iter().find(|(id, _)| {
        requirement
            .trait_
            .effect_assocs
            .iter()
            .any(|p| p.param.id == *id && p.param.spelling == ty.name)
    });
    match found {
        Some((_, param)) => Ok(Some(param.clone())),
        None => Err(LoweringError::unsupported(
            ty.name_span,
            format!(
                "`{}` declares no associated type `{}` bounded by `Effect` or `Context`",
                requirement.trait_, ty.name
            ),
        )),
    }
}

/// `param` as an item of the clause that `in_causes` says it stands in.
fn clause_param<T>(
    param: ClauseParam,
    in_causes: bool,
    ty: &TraitType,
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<Lowered<T>, LoweringError> {
    if param.of_causes != in_causes {
        let (bound, clause) = if param.of_causes {
            ("Effect", "causes")
        } else {
            ("Context", "requires")
        };
        return Err(LoweringError::unsupported(
            ty.name_span,
            format!(
                "`{}` is bounded by `{bound}`, so it stands in a `{clause}` clause",
                ty.name
            ),
        ));
    }
    apply_clause_param(param, &ty.args, span, ctx).map(Lowered::Param)
}

pub(super) fn apply_clause_param(
    mut param: ClauseParam,
    args: &[Spanned<ChlExpr>],
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<ClauseParam, LoweringError> {
    if args.len() != param.param.arity {
        return Err(LoweringError::unsupported(
            span,
            if param.param.arity == 0 {
                format!(
                    "`{}` is a type parameter and takes no argument",
                    param.param.spelling
                )
            } else {
                format!(
                    "`{}` takes {} family argument{}",
                    param.param.spelling,
                    param.param.arity,
                    if param.param.arity == 1 { "" } else { "s" }
                )
            },
        ));
    }
    param.arguments = args
        .iter()
        .map(|argument| {
            if matches!(&argument.node, ChlExpr::Name(name) if name == "_") {
                return Ok(None);
            }
            let term = clause_key(argument, ctx)?;
            crate::ccl::place::EvaluatedKey::of(&term)
                .map(Some)
                .ok_or_else(|| {
                    LoweringError::unsupported(
                        argument.span,
                        "a clause family argument must name an immutable value or be a literal",
                    )
                })
        })
        .collect::<Result<_, _>>()?;
    Ok(param)
}

/// The variable `arg` names, raw: `uniquify` resolves it where the clause is written. Another
/// module's member, `inv::count`, is named as a reference to it is.
fn variable(
    arg: &Spanned<ChlExpr>,
    item: &str,
    ctx: &LoweringContext,
) -> Result<Name, LoweringError> {
    match &arg.node {
        ChlExpr::Name(name) => Ok(Name::raw(name.clone())),
        ChlExpr::Qualified(q) => Ok(match ctx.member(q, arg.span)? {
            Some(member) => member.name.raw(),
            None => Name::raw(q.name.node.clone()),
        }),
        _ => Err(LoweringError::unsupported(
            arg.span,
            format!("`{item}` takes the name of a variable"),
        )),
    }
}

/// Lower the place expression shared with projected writes and loans. Written keys must
/// identify an exact region even when the clause is an upper bound or exclusion.
fn region(
    arg: &Spanned<ChlExpr>,
    item: &str,
    ctx: &mut LoweringContext,
) -> Result<crate::ccl::place::Footprint, LoweringError> {
    if matches!(arg.node, ChlExpr::Name(_) | ChlExpr::Qualified(_)) {
        return Ok(variable(arg, item, ctx)?.into());
    }
    let path = super::exprs::lower_place(
        arg,
        ctx,
        false,
        "a cell capability takes a place expression",
        clause_key,
    )?;
    Ok(path.footprint())
}

/// Key names in a clause are references in the signature's scope, without performing
/// value reads in the enclosing expression scope.
fn clause_key(
    arg: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<crate::ccl::Expr, LoweringError> {
    match &arg.node {
        ChlExpr::Name(n) if n != "_" && n != "*" => Ok(crate::ccl::Expr::var(variable(
            arg,
            "a cell capability key",
            ctx,
        )?)),
        ChlExpr::Qualified(_) => Ok(crate::ccl::Expr::var(variable(
            arg,
            "a cell capability key",
            ctx,
        )?)),
        ChlExpr::Lit(lit) => super::exprs::lower_constant(lit),
        ChlExpr::UnaryOp {
            op: UnaryOp::Neg,
            operand,
        } if matches!(operand.node, ChlExpr::Lit(ChlLit::Int(_))) => {
            super::exprs::lower_unaryop(UnaryOp::Neg, operand, ctx)
        }
        _ => Err(LoweringError::unsupported(
            arg.span,
            "a written cell capability key must be a literal or an immutable value name",
        )),
    }
}

fn arity(span: Span, name: &str) -> LoweringError {
    let expected = match name {
        "_" | "ObserveWorld" | "RunTransaction" | "AffectWorld" | "Effect" | "Context" => {
            "no argument"
        }
        "Raise" => "one type",
        "Transaction" => "no argument or one realm",
        "ReadCell" | "WriteCell" => "one place",
        _ => "one variable",
    };
    LoweringError::unsupported(span, format!("`{name}` takes {expected}"))
}
