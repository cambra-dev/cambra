//! Coalesce: materialize a [`CompactGraph`] back into a concrete
//! [`crate::ccl::Type`].
//!
//! The final step of the `compact` → `simplify` → `coalesce` pipeline. It
//! counts the concrete structural contributions remaining at each polarity
//! position and reads off a single `Type` (or raises a [`CoalesceError`] on a
//! primitive collision / under-determined shape / residual cycle).

use crate::ccl::infer::solver::Solver;
use std::collections::BTreeMap;

use crate::ccl::chl_print::Writer;
use crate::ccl::{InferVar, InferVarId, Type};

use super::compact::{CompactGraph, CompactType, CompactVariant};
use crate::ccl::FieldKey;

// ---------------------------------------------------------------------------
// Coalesce errors
// ---------------------------------------------------------------------------

/// Errors raised by [`coalesce_compact`].
///
/// These are reported back to the caller and ultimately mapped onto
/// [`crate::ccl::infer::InferError`].
#[derive(Debug, Clone)]
pub enum CoalesceError {
    /// A variable's bounds at a positive position (or the upper bounds at
    /// a negative position) included multiple incompatible structural
    /// types — e.g. `Int` and `String` both flowing into the same value.
    /// The solver rejects this rather than inventing an anonymous (untagged)
    /// sum from the collision — a genuinely tagged `Variant` is a single
    /// shape and never triggers this.
    ///
    /// Two products that share no field are the same conflict read one level
    /// down: a positive merge intersects field sets, so the merged product has
    /// no fields, and there is no zero-field product for it to be. Unit is a
    /// *base* type, which a product reaches only through an operation that says
    /// so (`docs/chl-spec.md`, "6.6 The empty product is unit"), so answering
    /// `Unit` would drop every field with nothing in the program marking the
    /// loss. `details` names the empty field set rather than the operands, which
    /// the merge has already consumed by the time the position materializes.
    IncompatibleBounds {
        /// `true` = positive polarity (lower bounds forming a union);
        /// `false` = negative polarity (upper bounds forming an intersection).
        polarity: bool,
        /// The position that failed.
        position: FailedPosition,
        /// Pretty representation of the conflicting bounds.
        details: String,
    },
    /// Two closed tuples of different widths met at one position. Neither is a subtype of
    /// the other and they have no join (`docs/chl-spec.md`, "Tuple width"). It is
    /// [`IncompatibleBounds`](Self::IncompatibleBounds) with the fact that matters kept, the
    /// widths, which a caller says as the tuples' own and not as a collision of untagged sums.
    TupleWidthConflict {
        /// The position that failed.
        position: FailedPosition,
        /// The widths found to have no merge, as `a 2-tuple and a 3-tuple`.
        widths: String,
    },
    /// A variable carried a **kinding** constraint (`α :: 𝐾`) that its resolved type
    /// does not satisfy: a computed collection annotated `List(𝑉)` whose domain turned
    /// out to be a data source, say, so it cannot supply the length witness a `List`
    /// ranges over.
    ///
    /// Raised here rather than at constraint emission because membership is a predicate
    /// on a *shape*, and the shape is what a variable does not have until it resolves.
    KindMismatch {
        /// What the position resolved to.
        resolved: Box<Type>,
        /// The type kind it was required to inhabit.
        type_kind: crate::ccl::ty::TypeKind,
    },
    /// A record-shaped variable still had open width at coalesce time —
    /// no closing equality constraint pinned its full set of fields.
    /// Mirrors today's `UnresolvedPartial` error so existing callers see
    /// the same error semantics.
    UnresolvedPartial {
        /// Whether the open record is index-keyed (tuple) or name-keyed
        /// (record), for diagnostic clarity.
        kind: PartialKind,
        /// Pretty representation of the partial fields.
        details: String,
        /// The position that failed.
        position: FailedPosition,
    },
    /// A recursive (cyclic) type was inferred. The solver deliberately
    /// rejects these per the plan's R2 review note; they would otherwise
    /// silently arise from programs like `λx. x x`.
    RecursiveType {
        /// Pretty representation of the cycle entry point.
        details: String,
    },
    /// A collection's domain, or a function's parameter, names a binder the type leaves the
    /// scope of as the join over every value it takes, and the join does not exist there
    /// ([`super::compact::JoinViolation`]).
    NoJoinOverBinder {
        /// The joined binders the domain's refinement names.
        binders: Vec<crate::ccl::Name>,
        /// The domain's refinement naming them.
        refinement: crate::ccl::Refinement,
        /// Where the refinement stands.
        position: super::compact::JoinedPosition,
        /// The construct whose values the join is of.
        site: crate::ccl::subst::JoinSite,
    },
    /// A data function carrying >= 2 candidate domains (a conditional collection) met a compute
    /// function at a positive join, so collapsing to the ordinary meet would
    /// drop domains. Reported loudly rather than silently losing data (no
    /// current program produces this shape). See `design/type-inference.md`,
    /// "4.6 Data vs compute functions".
    DomainJoinConflict {
        /// The domains that have no common answer, in the order they were met.
        ///
        /// The domains rather than a rendering of them: a caller decides how to say it, and
        /// the one thing it must be able to say is *which* domains — a merged position is
        /// neither of the two a conditional's arms were written over, so reporting the
        /// position names a domain that appears nowhere in the source.
        domains: Vec<Type>,
        /// The position that failed.
        position: FailedPosition,
    },
    /// A single function slot whose kind resolved contradictorily: one kind
    /// variable at [`crate::ccl::ty::KindPin::Conflict`].
    ///
    /// The two kinds are incomparable, so an edge between them is a rejection
    /// wherever it is drawn; this is the coalesce-time face of
    /// [`super::constrain::ConstrainError::KindMismatch`], for the case where the
    /// violation only becomes provable once the variable's pins are all in
    /// (a kind-polymorphic parameter used as a collection at one site and as a
    /// compute function at another). See `src/ccl/design/type-inference.md`,
    /// "4.6 Data vs compute functions".
    KindConflict {
        /// Pretty representation of the offending function slot.
        details: String,
        /// The position that failed.
        position: FailedPosition,
    },
    /// A witness reference materialized with no binder over it.
    ///
    /// A [`Type::WitnessRef`] is a leaf, so a materialized type that carries a free one
    /// means nothing and every consumer downstream compares it against real domains.
    /// Reported here because this is where the close happens: a sum whose body names a
    /// binder it does not bind, or two indices meeting at one position, are both decided
    /// at this materialization and nowhere earlier.
    WitnessScope {
        /// What the position was materializing, and which binder had no scope.
        details: String,
    },
}

/// The position a [`CoalesceError`] failed at, as what identifies its defect: the inference
/// variables merged there and where its concrete contributions were born.
#[derive(Debug, Clone)]
pub struct FailedPosition {
    pub vars: Vec<InferVarId>,
    pub origins: super::compact::ContributionOrigins,
}

impl FailedPosition {
    fn of(ct: &CompactType) -> Self {
        FailedPosition {
            vars: ct.vars.iter().copied().collect(),
            origins: ct.origins.clone(),
        }
    }
}

impl CoalesceError {
    /// The position the error failed at, for an error raised at one.
    pub fn position(&self) -> Option<&FailedPosition> {
        match self {
            CoalesceError::IncompatibleBounds { position, .. }
            | CoalesceError::TupleWidthConflict { position, .. }
            | CoalesceError::UnresolvedPartial { position, .. }
            | CoalesceError::DomainJoinConflict { position, .. }
            | CoalesceError::KindConflict { position, .. } => Some(position),
            _ => None,
        }
    }
}

/// Distinguishes a partial tuple (Index keys) from a partial record
/// (Name keys) for [`CoalesceError::UnresolvedPartial`] diagnostics.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PartialKind {
    /// Index-keyed; would coalesce to `Type::Tuple` if dense and closed.
    Tuple,
    /// Name-keyed; would coalesce to `Type::Record` if closed.
    Record,
}

// ---------------------------------------------------------------------------
// Coalesce: CompactGraph → ccl::Type
// ---------------------------------------------------------------------------

/// Relate the type parameters contributing at one position, to each other and to the
/// concrete contributions beside them, through their bounds
/// (`src/ccl/design/type-parameters.md`, "Subtyping with a type parameter"). `None`
/// when no parameter meets another contribution there.
///
/// Atoms are otherwise incomparable, so a parameter beside another contribution would
/// collide. A bound orders them:
///
/// - **Two parameters a bound chain relates.** Under `𝑈 <: 𝑇` the join of `𝑇` and `𝑈`
///   is `𝑇` and the meet `𝑈`, so the other one is dropped.
/// - A meet keeps `𝑃` alone when a bound on its chain passes [`CompactType::is_below`]
///   against the remaining contributions. This absorption check has additional requirements
///   for a semantic subtype interpretation; see `formal/design.md`, "Rust absorption checks".
/// - **Otherwise a parameter is widened to its bound**, and the position merges as
///   one without it would: a value of a bounded parameter's type is a value of its
///   bound's type. `𝑇 ∨ {at: Int}` under `𝑇 <: {at: Int, sku: String}` is
///   `{at: Int}`. An unbounded parameter has nothing to widen to and still collides,
///   as two parameters with no common bound do.
///
/// Widening at a meet is what reading the values at a negative position needs (the
/// opposite-polarity fallback, as a projection's domain reads the record flowing in),
/// and it never hides an error the program has: a position holding a parameter lies
/// in a definition checked alone, whose types are dropped
/// ([`typecheck_discarded_definition`](crate::ccl::infer::solve)), and every value
/// that reaches a parameter's position was related to it through its bound when the
/// edge was drawn.
/// Refuse a join of an unbounded type parameter with a variable of a lower level, one
/// standing for a type chosen outside the parameter's definition: no such type is the
/// parameter, since a parameter never reaches a variable below its level
/// (`levels::placement`), and an unbounded parameter has no bound to widen to
/// (`docs/chl-spec.md`, "Type parameters"). Seen when the definition is checked alone,
/// where the enclosing definition's variables are still flexible.
///
/// Read off the compacted term before simplification, which removes a variable that
/// occurs at one polarity only, as the outer one at a join does.
pub fn refuse_param_joined_with_outer_variable(
    solver: &mut Solver,
    graph: &CompactGraph,
) -> Result<(), CoalesceError> {
    fn go(solver: &mut Solver, ct: &CompactType, polarity: bool) -> Result<(), CoalesceError> {
        if polarity && let Some(err) = param_beside_an_outer_variable(solver, ct) {
            return Err(err);
        }
        for field in ct.rec.iter().flat_map(|fields| fields.values()) {
            go(solver, field, polarity)?;
        }
        for component in ct.dep_tuple.iter().flat_map(|d| &d.components) {
            go(solver, component, polarity)?;
        }
        if let Some(family) = &ct.family {
            for domain in &family.domains {
                go(solver, domain, polarity)?;
            }
            go(solver, &family.body, polarity)?;
        }
        for payload in ct.var.iter().flat_map(|tags| tags.tags.values()) {
            go(solver, payload, polarity)?;
        }
        if let Some(fun) = &ct.fun {
            go(solver, &fun.domain, !polarity)?;
            go(solver, &fun.codomain, polarity)?;
        }
        if let Some(history) = &ct.history_slot {
            go(solver, &history.value, polarity)?;
            go(solver, &history.domain, polarity)?;
        }
        for (decl, args) in &ct.nominal {
            for (arg, v) in args.iter().zip(decl.sided_variances()) {
                go(solver, arg, v.polarity(polarity))?;
            }
        }
        Ok(())
    }
    go(solver, &graph.term, true)
}

fn param_beside_an_outer_variable(solver: &mut Solver, ct: &CompactType) -> Option<CoalesceError> {
    let param = ct.atoms.iter().find_map(|a| match a {
        super::compact::AtomKey::Param(p) if p.bound.is_none() => Some(p),
        _ => None,
    })?;
    let outer = ct.vars.iter().any(|id| {
        solver
            .lookup(id)
            .is_some_and(|v| v.level(solver) < param.level())
    });
    outer.then(|| CoalesceError::IncompatibleBounds {
        polarity: true,
        position: FailedPosition::of(ct),
        details: format!(
            "{} | a type chosen outside `{}`'s definition",
            param.spelling, param.spelling
        ),
    })
}

fn relate_params_by_bounds(
    solver: &mut Solver,
    ct: &CompactType,
    polarity: bool,
) -> Option<CompactType> {
    use super::compact::AtomKey;
    use crate::ccl::ty::TypeParam;
    use std::rc::Rc;

    /// The bound on the values of the family `atom` applies, at the application's terms, where
    /// `atom` is an application of a bounded family.
    fn family_bound(solver: &mut Solver, atom: &AtomKey) -> Option<Type> {
        let AtomKey::Family(c) = atom else {
            return None;
        };
        let Type::FamilyApp(app) = c.ty() else {
            return None;
        };
        let applied = crate::ccl::subst::family_bound_at(solver, app)?;
        // A binder name nothing reads is a spelling, which `is_below` and a merge compare; the
        // bound's is its own.
        Some(match applied {
            Type::Fun {
                binder: crate::ccl::FunBinder::Whole(b),
                fun_kind,
                domain,
                codomain,
                capabilities,
            } if !crate::ccl::subst::codomain_depends_on(&b, &codomain) => Type::Fun {
                binder: crate::ccl::FunBinder::None,
                fun_kind,
                domain,
                codomain,
                capabilities,
            },
            other => other,
        })
    }

    // **A family application meets its bound as itself**, as a parameter does below: where the
    // bound on the family's values, applied at the application's terms, is below the rest of
    // the position, the meet is the application (`docs/chl-spec.md`, "Family parameters").
    if !polarity && ct.shapes() >= 2 {
        let bounded: Vec<(&AtomKey, Type)> = ct
            .atoms
            .iter()
            .filter_map(|a| family_bound(solver, a).map(|b| (a, b)))
            .collect();
        if let [(atom, unnamed)] = bounded.as_slice() {
            let mut rest = ct.clone();
            rest.atoms.remove(*atom);
            let bound = super::compact::compact_type(solver, unnamed);
            if rest.denotes_a_type()
                && bound.rec_vars.is_empty()
                && bound.term.denotes_a_type()
                && bound.term.is_below(solver, &rest)
            {
                return Some(CompactType {
                    vars: ct.vars.clone(),
                    kinds: ct.kinds.clone(),
                    refinements: ct.refinements.clone(),
                    atoms: std::iter::once((*atom).clone()).collect(),
                    ..CompactType::default()
                });
            }
        }
    }

    fn params(ct: &CompactType) -> Vec<Rc<TypeParam>> {
        ct.atoms
            .iter()
            .filter_map(|a| match a {
                AtomKey::Param(p) => Some(Rc::clone(p)),
                _ => None,
            })
            .collect()
    }
    /// The bounds up `p`'s chain, nearest first.
    fn chain(p: &TypeParam) -> Vec<&Type> {
        let mut out = Vec::new();
        let mut next = p.bound.as_ref();
        while let Some(b) = next {
            out.push(b);
            next = match b {
                Type::Param(q) => q.bound.as_ref(),
                _ => None,
            };
        }
        out
    }
    // The same declared edges order a join, a meet and the operand of a trait.
    fn ordered(solver: &Solver, polarity: bool, a: &Rc<TypeParam>, b: &Rc<TypeParam>) -> bool {
        let (low, high) = if polarity { (a, b) } else { (b, a) };
        low == high || solver.stated_param_supertypes(low).contains(&high.id)
    }

    // **Otherwise a family application is widened to its bound**, at either polarity, as a
    // parameter is below: values of a family at two different terms, or one beside another
    // type, have no common type but the bound on the family's values (`docs/chl-spec.md`,
    // "Family parameters", "Type parameters").
    let mut joined = None;
    if ct.shapes() >= 2 {
        let mut at = ct.clone();
        let mut changed = false;
        while at.shapes() >= 2 {
            let Some((atom, bound)) = at.atoms.iter().find_map(|a| {
                family_bound(solver, a)
                    .map(|b| (a.clone(), super::compact::compact_type(solver, &b)))
            }) else {
                break;
            };
            if !bound.rec_vars.is_empty() {
                break;
            }
            at.atoms.remove(&atom);
            at = CompactType::merge(solver, polarity, at, bound.term);
            changed = true;
        }
        joined = changed.then_some(at);
    }
    let ct = joined.as_ref().unwrap_or(ct);

    // **A parameter stated above every contribution is their join**, at a positive position:
    // the least parameter of the run whose `requires` clause states each contribution below it,
    // `A <: 𝑃, Int <: 𝑃`, makes the join of `A` and `Int@1` `𝑃`. A parameter stated below every
    // demand at a negative position is their meet, the greatest such
    // (`src/ccl/design/type-parameters.md`, "Subtyping with a type parameter").
    if ct.shapes() >= 2
        && let Some(p) = stated_beside(solver, ct, polarity)
    {
        return Some(CompactType {
            vars: ct.vars.clone(),
            origins: ct.origins.clone(),
            kinds: ct.kinds.clone(),
            atoms: std::iter::once(AtomKey::Param(p)).collect(),
            ..CompactType::default()
        });
    }
    /// At a positive position, the least of the run's parameters that states each of `ct`'s
    /// contributions below it: each parameter contribution is a lower bound or below one, and the
    /// rest is below one lower bound. At a negative position, dually, the greatest that states
    /// each demand above it. `None` where no parameter does, or no one of them is least.
    fn stated_beside(
        solver: &mut Solver,
        ct: &CompactType,
        polarity: bool,
    ) -> Option<Rc<TypeParam>> {
        fn stated(p: &TypeParam, polarity: bool) -> &[(Type, Option<chl_parser::ast::Span>)] {
            if polarity { &p.lower } else { &p.upper }
        }
        let stated_params = solver.stated_params.clone();
        let mut covering: Vec<Rc<TypeParam>> = Vec::new();
        for p in stated_params {
            if stated(&p, polarity).is_empty() || covering.contains(&p) {
                continue;
            }
            let mut rest = ct.clone();
            rest.vars.clear();
            let params_covered = params(ct).into_iter().all(|q| {
                rest.atoms.remove(&AtomKey::Param(Rc::clone(&q)));
                ordered(solver, polarity, &q, &p)
            });
            if !params_covered {
                continue;
            }
            // Up to refinements: a join keeps only the refinements every contribution carries,
            // so the literal `0` beside a parameter reads as `Int` here. Each value reaching the
            // position was related to the parameter's lower bounds when its edge was drawn.
            let rest_covered = rest.shapes() == 0 || {
                rest.refinements = None;
                rest.denotes_a_type()
                    && stated(&p, polarity).iter().any(|(t, _)| {
                        let bare = crate::ccl::ccl_utils::strip_refinements_in(solver, t);
                        let t = super::compact::compact_type(solver, &bare);
                        t.rec_vars.is_empty()
                            && t.term.denotes_a_type()
                            && if polarity {
                                rest.is_below(solver, &t.term)
                            } else {
                                t.term.is_below(solver, &rest)
                            }
                    })
            };
            if rest_covered {
                covering.push(p);
            }
        }
        // The join is the least covering parameter, the meet the greatest.
        covering.iter().find_map(|p| {
            covering
                .iter()
                .all(|q| ordered(solver, polarity, p, q))
                .then(|| Rc::clone(p))
        })
    }

    if params(ct).is_empty() || ct.shapes() < 2 {
        return joined;
    }
    let mut ct = ct.clone();
    while ct.shapes() >= 2 {
        let ps = params(&ct);
        // A parameter a bound chain puts below another here: the join keeps the
        // higher one, the meet the lower.
        let dominated = ps.iter().find(|q| {
            ps.iter()
                .any(|p| p != *q && ordered(solver, polarity, q, p))
        });
        if let Some(q) = dominated {
            ct.atoms.remove(&AtomKey::Param(Rc::clone(q)));
            continue;
        }
        if !polarity && let [p] = ps.as_slice() {
            let mut rest = ct.clone();
            rest.atoms.remove(&AtomKey::Param(Rc::clone(p)));
            let meets_as_p = rest.denotes_a_type()
                && chain(p).into_iter().any(|b| {
                    let bound = super::compact::compact_type(solver, b);
                    bound.rec_vars.is_empty()
                        && bound.term.denotes_a_type()
                        && bound.term.is_below(solver, &rest)
                });
            if meets_as_p {
                ct = CompactType {
                    vars: ct.vars.clone(),
                    origins: ct.origins.clone(),
                    kinds: ct.kinds.clone(),
                    refinements: ct.refinements.clone(),
                    atoms: std::iter::once(AtomKey::Param(Rc::clone(p))).collect(),
                    ..CompactType::default()
                };
                break;
            }
        }
        let Some((p, bound)) = ps.iter().find_map(|p| {
            p.bound
                .as_ref()
                .map(|b| (p, super::compact::compact_type(solver, b)))
        }) else {
            break;
        };
        if !bound.rec_vars.is_empty() {
            break;
        }
        ct.atoms.remove(&AtomKey::Param(Rc::clone(p)));
        ct = CompactType::merge(solver, polarity, ct, bound.term);
    }
    Some(ct)
}

/// Materialize a CompactType into `ccl::Type`.
///
/// Incompatible concrete contributions at one position produce `IncompatibleBounds`.
/// A concrete shape replaces the variable contributions at that position.
///
/// With no concrete contribution, the least variable id is looked up in the active arena.
/// A successful lookup returns that variable, including its bounds and scope. Otherwise
/// the position gets a fresh unresolved inference variable. Retained variables still reach
/// their original bound graphs; materialization does not detach a polymorphic scheme.
pub fn coalesce_compact(solver: &mut Solver, graph: &CompactGraph) -> Result<Type, CoalesceError> {
    let ty = coalesce_compact_term(solver, graph)?;
    Ok(graph.lets.over(ty))
}

#[derive(Clone, Copy, Default)]
struct MaterializeScope<'a> {
    witnesses: &'a [crate::ccl::ty::Witness],
    witness_aliases: &'a [(crate::ccl::ty::WitnessId, crate::ccl::ty::WitnessId)],
}

/// Materialize the term under the graph's free type definitions. Each type taken
/// out of the term must carry the definitions it reads.
pub(super) fn coalesce_compact_term(
    solver: &mut Solver,
    graph: &CompactGraph,
) -> Result<Type, CoalesceError> {
    if !graph.rec_vars.is_empty() {
        return Err(CoalesceError::RecursiveType {
            details: format!("{} recursive variable(s) in graph", graph.rec_vars.len()),
        });
    }
    if let Some(violation) = graph.join_violations.first() {
        return Err(CoalesceError::NoJoinOverBinder {
            binders: violation.binders.clone(),
            refinement: violation.refinement.clone(),
            position: violation.position,
            site: violation.site,
        });
    }
    coalesce_position(solver, &graph.term, true)
}

/// [`coalesce_compact`] of one position at `polarity`, outside any binder.
///
/// For a caller that rewrites a [`CompactGraph`] position by position and needs to
/// know what one materializes to (`super::display`), and for the differential oracle, which
/// materializes a merged bound at the polarity it merged at.
pub fn coalesce_position(
    solver: &mut Solver,
    ct: &CompactType,
    polarity: bool,
) -> Result<Type, CoalesceError> {
    coalesce_compact_go(solver, ct, polarity, MaterializeScope::default())
}

/// A binder as the output spells it: the name its position answers to, over what the
/// position turned out to range over.
///
/// Materialization is where both can be answered. Every contribution to the position has
/// arrived, so the kind's children resolve like any other position; and the name is minted
/// once per position ([`crate::ccl::ty::FunKindVar::binder_ids`]), so every occurrence comes
/// back as one name with nothing rewritten. A binder that was already settled is already its
/// own answer.
fn settle(
    solver: &mut Solver,
    w: &super::compact::CompactWitness,
    polarity: bool,
    scope: MaterializeScope<'_>,
) -> Result<crate::ccl::ty::Witness, CoalesceError> {
    Ok(crate::ccl::ty::Witness::bound_to(
        w.id.bound(),
        coalesce_type_kind(solver, &w.type_kind, polarity, scope)?,
    ))
}

/// A binder's kind with its children materialized — the way back from
/// [`CompactTypeKind`](super::compact::CompactTypeKind).
///
/// The children are candidate *domains*, so they materialize contravariantly, exactly as the
/// function's own domain does.
fn coalesce_type_kind(
    solver: &mut Solver,
    type_kind: &super::compact::CompactTypeKind,
    polarity: bool,
    scope: MaterializeScope<'_>,
) -> Result<crate::ccl::ty::TypeKind, CoalesceError> {
    use super::compact::CompactTypeKind;
    match type_kind {
        CompactTypeKind::Enumerated(candidates) => {
            // Deduplicated **after** materializing, not before: a kind's candidates are a
            // set, and two that were spelled as distinct variables are one candidate once
            // the variables answer. Comparing the spellings is what let a two-candidate kind
            // survive a conditional whose arms turned out to be over one domain.
            let mut out: Vec<Type> = Vec::new();
            for c in candidates {
                let t = coalesce_compact_go(solver, c, polarity, scope)?;
                if !out.contains(&t) {
                    out.push(t);
                }
            }
            // **The candidates are a set, so their order is canonical rather than
            // arrival's.** Candidates kept in the order their arms were recorded makes
            // the type a function of which constraint arrived first: the same conditional
            // materializes as `Σ (σ : [A, B]). …` or `Σ (σ : [B, A]). …`, and `Type`
            // compares candidates positionally, so those are two types. Sorted by rendering,
            // the same key planning uses to order a refinement set. Found by
            // `tests/it/constraint_order_fuzz.rs`.
            out.sort_by_cached_key(|t| t.to_string());
            Ok(crate::ccl::ty::TypeKind::Enumerated(out))
        }
        CompactTypeKind::SubtypesOf(bound) => Ok(crate::ccl::ty::TypeKind::SubtypesOf(Box::new(
            coalesce_compact_go(solver, bound, polarity, scope)?,
        ))),
        CompactTypeKind::UIntRanges => Ok(crate::ccl::ty::TypeKind::UIntRanges),
        CompactTypeKind::Type => Ok(crate::ccl::ty::TypeKind::Type),
    }
}

/// Settle a scalar position where `UInt` and ranges meet, by `0..𝑚 <: 0..𝑛 <: UInt` for
/// `𝑚 ≤ 𝑛`: the atoms form a chain, so a join keeps its greatest member and a meet its least.
/// A data domain's atoms are alternatives rather than bounds ([`super::compact::denoted_domains`])
/// and never reach here.
fn absorb_uint_ranges(atoms: &mut Vec<Type>, polarity: bool) {
    // A range ranks by its bound, and `UInt` above every range.
    let rank = |a: &Type| match a {
        Type::UIntRange(n) => Some(u128::from(*n)),
        Type::Base(crate::ccl::BaseType::UInt) => Some(u128::MAX),
        _ => None,
    };
    let chain = atoms.iter().filter_map(rank);
    let Some(keep) = (if polarity { chain.max() } else { chain.min() }) else {
        return;
    };
    atoms.retain(|a| rank(a).is_none_or(|r| r == keep));
}

/// `ct` materialized, holding the type `let`s that stand around it
/// ([`super::compact::CompactType::lets`]).
fn coalesce_compact_go(
    solver: &mut Solver,
    ct: &CompactType,
    polarity: bool,
    scope: MaterializeScope<'_>,
) -> Result<Type, CoalesceError> {
    let ty = coalesce_compact_shape(solver, ct, polarity, scope)?;
    Ok(ct.lets.wrap(ty))
}

/// `ct` materialized without the type `let`s around it ([`coalesce_compact_go`]).
fn coalesce_compact_shape(
    solver: &mut Solver,
    ct: &CompactType,
    polarity: bool,
    scope: MaterializeScope<'_>,
) -> Result<Type, CoalesceError> {
    let related = relate_params_by_bounds(solver, ct, polarity);
    let ct = related.as_ref().unwrap_or(ct);
    // Count concrete (non-variable) contributions to pick the output
    // type. With multiple distinct contributions, we would need
    // a Union/Intersection — we error instead.
    let mut atoms: Vec<Type> = Vec::new();
    // **A witness reference materializes only under its binder, and only alone.**
    //
    // Out of scope, it is a leaf naming nothing, and every consumer downstream compares it
    // against real domains. Beside another witness, the position is two indices at once —
    // and picking one of them, however the choice is made, answers with one index where two
    // arrived and strands the other's occurrences, since nothing here renames them.
    let mut seen: Vec<crate::ccl::ty::WitnessId> = Vec::new();
    for a in &ct.atoms {
        match a {
            // **A binder in scope names the index it recorded.** An occurrence spelled with
            // any of a position's aliases denotes that position, so it materializes as the
            // position's name — which is what leaves one name where several derivations of
            // one index arrived, with nothing renamed after the fact.
            super::compact::AtomKey::Witness(w) => seen.push(*w),
            other => atoms.push(other.to_type()),
        }
    }
    absorb_uint_ranges(&mut atoms, polarity);
    if !seen.is_empty() {
        // Resolve each name against the binders and aliases in scope. Several names of
        // one position materialize as its canonical name.
        let mut bound = seen.iter().filter_map(|x| {
            if scope.witnesses.iter().any(|b| b.id() == x) {
                Some(*x)
            } else {
                scope
                    .witness_aliases
                    .iter()
                    .rev()
                    .find_map(|(from, to)| (from == x).then_some(*to))
            }
        });
        let resolved = match bound.next() {
            // Two binders **both in scope** is the real thing this rejects: one position
            // required to be two domains at once, which no rename reconciles.
            Some(first) => {
                if let Some(other) = bound.find(|o| *o != first) {
                    return Err(CoalesceError::WitnessScope {
                        details: format!(
                            "{first:?} and {other:?} are both in scope at one position"
                        ),
                    });
                }
                first
            }
            // **Nothing here is bound yet**, so this walk cannot say which index the
            // position denotes — coalesce runs bottom-up, and what binds a node's type is
            // decided above it. So one name rides through, and the tree-level escape check
            // reports it if nothing ever binds it (`check_scope_valid`, the check the design
            // gives this job precisely because a per-type check cannot do it).
            //
            // Rejecting here instead treats "this walk cannot tell yet" as "the program is
            // wrong". Measured: every position reaching this arm holds names none of which
            // are bound, and no position in the suite ever holds two names that *are* — so
            // the pair being reported was never the conflict the report claimed.
            //
            // The least id, for an answer that does not depend on which contribution the
            // lattice happened to store first (`tests/it/constraint_order_fuzz.rs`).
            None => *seen.iter().min().expect("seen is non-empty"),
        };
        atoms.push(Type::WitnessRef(resolved));
    }
    let mut shapes: Vec<Type> = Vec::new();

    if let Some(rec) = &ct.rec {
        shapes.push(materialize_record(
            solver,
            rec,
            ct.width.as_ref(),
            polarity,
            &FailedPosition::of(ct),
            scope,
        )?);
    }
    // A dependent tuple's components arrive closed against the binders before them, so the
    // tuple is the telescope of their materializations, or the plain tuple where no component
    // reads an earlier one (`Type::dep_tuple`). A dependent tuple materializing to the plain
    // tuple the position also holds is that tuple, not a second shape.
    if let Some(dep) = &ct.dep_tuple {
        let mut components = Vec::with_capacity(dep.components.len());
        for (name, c) in dep.names.iter().zip(&dep.components) {
            components.push((
                name.clone(),
                coalesce_compact_go(solver, c, polarity, scope)?,
            ));
        }
        let tuple = Type::dep_tuple_in(solver, components);
        if !shapes.contains(&tuple) {
            shapes.push(tuple);
        }
    }
    // A family's body arrives closed against its binders, so the family is its
    // materialized parts as they stand.
    if let Some(family) = &ct.family {
        let mut binders = Vec::with_capacity(family.domains.len());
        for (name, d) in family.names.iter().zip(&family.domains) {
            binders.push((
                name.clone(),
                coalesce_compact_go(solver, d, polarity, scope)?,
            ));
        }
        let body = coalesce_compact_go(solver, &family.body, polarity, scope)?;
        shapes.push(Type::Family {
            binders,
            body: Box::new(body),
        });
    }
    if let Some(var) = &ct.var {
        shapes.push(materialize_variant(solver, var, polarity, scope)?);
    }
    if let Some(cf) = &ct.fun {
        use crate::ccl::ty::KindPin;
        // Two functions whose transactions are in different realms have no join, as two
        // applications at different arguments of an invariant parameter have none: a context
        // supplies one transaction (`docs/chl-spec.md`, "Inferred realms").
        if let Some((a, b)) = crate::ccl::capabilities::disagreeing_supplied_once(&cf.capabilities)
        {
            return Err(CoalesceError::IncompatibleBounds {
                polarity,
                position: FailedPosition::of(ct),
                details: format!(
                    "functions requiring `{a}` and `{b}`, where a context supplies one \
                     transaction"
                ),
            });
        }
        // A witness scopes over later witness ranges and both parts of the function.
        // Record the names from merged slots as each position takes its place in scope.
        let mut inner_scope = scope.witnesses.to_vec();
        let outer_count = inner_scope.len();
        let mut aliases = scope.witness_aliases.to_vec();
        for w in &cf.binders {
            let preceding = MaterializeScope {
                witnesses: &inner_scope,
                witness_aliases: &aliases,
            };
            inner_scope.push(settle(solver, w, !polarity, preceding)?);
            if let Some(names) = &w.aliases {
                aliases.extend(names.iter().map(|&name| (name, w.id)));
            }
        }
        let binders = &inner_scope[outer_count..];
        let scope = MaterializeScope {
            witnesses: &inner_scope,
            witness_aliases: &aliases,
        };
        // Materialize the codomain (covariant), with the type `let`s standing in it.
        let c = coalesce_compact_go(solver, &cf.codomain, polarity, scope)?;
        // The domain, materialized contravariantly. At a `Data` position the atoms are
        // *alternatives* — one candidate each (see `denoted_domains`) — and a
        // `DomainJoinConflict` reads them the same way, since naming both is the whole content
        // of its diagnostic. Everywhere else they are a collision, which
        // `coalesce_compact_go` reports.
        let candidates: Vec<Type> = if (cf.kind.is_data() || cf.domains_disagree)
            && let Some(ds) = super::compact::denoted_domains(&cf.domain)
        {
            ds
        } else {
            vec![coalesce_compact_go(solver, &cf.domain, !polarity, scope)?]
        };
        // A call compares its argument against this binder. Even a constant codomain
        // needs the written name when the argument varies with the key. A resolved
        // type only needs the binder when the codomain reads it.
        debug_assert!(
            !cf.binder.is_none() || !crate::ccl::subst::references_enclosing_function(&c),
            "an index is only ever assigned pointing at a *named* function, so an \
             unnamed function's codomain cannot reference it",
        );
        let kept_name = if crate::ccl::subst::binder_reads(&cf.binder, &c)
            || cf
                .capabilities
                .names()
                .iter()
                .any(|n| n.pi_bound_index() == Some(0))
        {
            cf.binder.clone()
        } else {
            cf.binder.unread()
        };
        // **Several domains at a data position are the conflict wherever they met.** Two
        // function slots merging record it in `domains_disagree`; a domain variable meeting
        // several collections does not pass through that merge. A consumer's parameter is
        // the shape: each collection reaching it bounds its domain from above, and the
        // bounds meet at the variable.
        let domains_disagree = cf.domains_disagree || (cf.kind.is_data() && candidates.len() > 1);
        let type_kind = crate::ccl::ty::TypeKind::Enumerated(candidates);
        match cf.kind {
            // Each conflict reports the fact it is: the arms dispatch on `cf.kind` and
            // `cf.domains_disagree`, not on the candidate count.
            KindPin::Conflict => {
                assert!(
                    !matches!(&type_kind, crate::ccl::ty::TypeKind::Enumerated(ds) if ds.is_empty()),
                    "a kind naming candidates reaches materialization with at least one"
                );
                return Err(CoalesceError::KindConflict {
                    details: format!("a compute function over {type_kind}"),
                    position: FailedPosition::of(ct),
                });
            }
            _ if domains_disagree => {
                assert!(
                    !matches!(&type_kind, crate::ccl::ty::TypeKind::Enumerated(ds) if ds.is_empty()),
                    "a kind naming candidates reaches materialization with at least one"
                );
                // The **operands** where a merge kept them. A contravariant meet unions a
                // record's fields, so two domains that disagreed on their key sets leave as
                // one and the position no longer holds either of the two the program wrote;
                // `kind` would name the union. Where nothing was combined the position's own
                // candidates are the conflicting domains and say it directly.
                let domains = match &cf.combined {
                    Some(combined) => {
                        // An operand that is itself a negative merge of two filters names the
                        // two the program wrote rather than their union
                        // ([`CompactType::met_refinements`]).
                        let (a, b) = combined.pair();
                        let mut domains: Vec<Type> = Vec::new();
                        for operand in [a, b] {
                            let written: Vec<CompactType> = match &operand.met_refinements {
                                Some(met) => {
                                    let (x, y) = met.pair();
                                    [x, y]
                                        .into_iter()
                                        .map(|set| CompactType {
                                            refinements: Some(set.clone()),
                                            met_refinements: None,
                                            ..operand.clone()
                                        })
                                        .collect()
                                }
                                None => vec![operand.clone()],
                            };
                            for w in written {
                                let ty = coalesce_compact_go(solver, &w, !polarity, scope)?;
                                if !domains.contains(&ty) {
                                    domains.push(ty);
                                }
                            }
                        }
                        domains
                    }
                    None => match &type_kind {
                        crate::ccl::ty::TypeKind::Enumerated(ds) => ds.clone(),
                        _ => Vec::new(),
                    },
                };
                return Err(CoalesceError::DomainJoinConflict {
                    domains,
                    position: FailedPosition::of(ct),
                });
            }
            // Nothing pinned this kind, so the compute-function default applies — the
            // same shape as `Compute`, decided here rather than at the merge, where
            // "unrequired" still had to stay distinct from "required to be a
            // compute function" (`KindPin::Unpinned`).
            KindPin::Unpinned | KindPin::Compute => {
                // A compute function's domain is an ordinary parameter type. A domain that
                // names no candidates arises only from a sum's body, which is always `Data`,
                // and `CompactTypeKind::merge` produces one only from another, so a compute
                // slot never carries a sum's domain.
                let crate::ccl::ty::TypeKind::Enumerated(domains) = &type_kind else {
                    unreachable!("a compute function slot's domain kind names no candidates")
                };
                let [sole] = domains.as_slice() else {
                    unreachable!("a compute function slot carries several candidate domains")
                };
                shapes.push(Type::Fun {
                    binder: kept_name,
                    fun_kind: crate::ccl::ty::FunKind::Compute,
                    domain: Box::new(sole.clone()),
                    codomain: Box::new(c),
                    capabilities: crate::ccl::capabilities::Capabilities::known(
                        (*cf.capabilities).clone(),
                    ),
                });
            }
            KindPin::Data | KindPin::Plain | KindPin::Sum(_) => {
                use crate::ccl::FunKind;
                // **A data function's domain is one domain.** A consumed sum *names* its
                // witness rather than putting a sum where a domain belongs, and a join
                // forms no sum at all — that is `box`'s job. Several candidates here are
                // collections over distinct domains meeting at one position, as two
                // arguments do at a parameter whose domain is one type parameter, which is
                // the conflict the join reports. A sum materializes from the Σ slot beside
                // this one, never by reading a second candidate off the domain.
                let crate::ccl::ty::TypeKind::Enumerated(domains) = &type_kind else {
                    unreachable!("a data function slot's domain kind names no candidates")
                };
                if domains.len() > 1 {
                    return Err(CoalesceError::DomainJoinConflict {
                        domains: domains.clone(),
                        position: FailedPosition::of(ct),
                    });
                }
                // **A binder's name is the binder's**, minted on the kind variable
                // ([`crate::ccl::ty::FunKindVar::binder_ids`]) and never read back off the
                // domain: the domain *refers* to the binder, so taking a name from it inverts
                // which of the two is the fact. Edge correspondences and merged-slot aliases
                // determine which witness each occurrence denotes.
                // **The binders close the function.** They settled above, so the parts
                // already name them; a plain collection has none and comes back as it is.
                let fun_kind = if !binders.is_empty() {
                    FunKind::Data(Some(std::rc::Rc::new(binders.to_vec())))
                } else {
                    FunKind::Data(None)
                };
                shapes.push(Type::Fun {
                    binder: kept_name,
                    fun_kind,
                    domain: Box::new(domains[0].clone()),
                    codomain: Box::new(c),
                    capabilities: crate::ccl::capabilities::Capabilities::none(),
                });
            }
        }
    }
    if let Some(history) = &ct.history_slot {
        // Both children materialize at the same polarity (invariant — both
        // directions were resolved at constraint time). The `kind` rides through
        // from compaction so a feed rebuilds as a feed, a mutable variable as a mutable variable.
        // The value compacted under the function's binder, so it is already in the closed form
        // the function stores. The binder stays only where the value reads it, as a
        // function's does.
        let value = coalesce_compact_go(solver, &history.value, polarity, scope)?;
        let function = Type::Fun {
            binder: history
                .name
                .clone()
                .filter(|b| crate::ccl::subst::codomain_depends_on(b, &value))
                .into(),
            fun_kind: crate::ccl::ty::FunKind::Data(None),
            domain: Box::new(coalesce_compact_go(
                solver,
                &history.domain,
                polarity,
                scope,
            )?),
            codomain: Box::new(value),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        shapes.push(Type::history_over(function, history.kind));
    }
    // Two applications whose arguments at an invariant parameter differ have no join.
    if let Some((decl, a, b)) = &ct.nominal_conflict {
        let w = Writer::default();
        return Err(CoalesceError::IncompatibleBounds {
            polarity,
            position: FailedPosition::of(ct),
            details: format!(
                "two `{}` values at different arguments of an invariant parameter: {} and {}",
                decl.name,
                w.ty(&coalesce_compact_go(solver, a, polarity, scope)?),
                w.ty(&coalesce_compact_go(solver, b, polarity, scope)?),
            ),
        });
    }
    // Each declaration is one shape, so two at one position fall to the conflict below. A
    // bipolar argument's two sides are coalesced at their own polarities and joined back
    // into one argument (`nominal::split`).
    for (decl, args) in &ct.nominal {
        let mut sides = args.iter().zip(decl.sided_variances());
        let mut slots = Vec::with_capacity(decl.params().len());
        for v in &decl.body().variances {
            let mut next = || {
                let (arg, side) = sides.next().expect("one side per sided variance");
                coalesce_compact_go(solver, arg, side.polarity(polarity), scope)
            };
            slots.push(match v {
                crate::ccl::nominal::Variance::Bipolar => {
                    let input = next()?;
                    crate::ccl::nominal::split(input, next()?)
                }
                _ => next()?,
            });
        }
        shapes.push(Type::Nominal(decl.clone(), slots));
    }
    let mut all = Vec::new();
    all.append(&mut atoms);
    all.append(&mut shapes);

    let inner = match all.len() {
        0 => {
            // **A position with variables keeps one of them.** No concrete contribution
            // is two situations, and only one is an error. A *parameter's* domain has
            // none because the caller supplies it, and generalization is what carries
            // that: quantifying the variable is only possible if the variable survives,
            // with its level, its telescope and whatever was recorded against it. Minting
            // a scope-free placeholder instead discards all three — the kinding edge
            // included — and severs every use site from the definition, since a level-0
            // variable is shared rather than freshened.
            //
            // With no variables either, the position genuinely stands for nothing, and the
            // placeholder is the error slot `check_fully_typed` reports as
            // `UnresolvedInfer`.
            match ct.vars.iter().min().and_then(|id| solver.lookup(id)) {
                Some(v) => Type::Infer(v),
                None => Type::Infer(InferVar::fresh(solver, 0)),
            }
        }
        1 => all.remove(0),
        _ => {
            // Multiple incompatible contributions. Reject.
            //
            // NB: a positive-polarity union relaxation for heterogeneous scalar
            // `Case` arms (`1 if c else "x"` → `Int | String`) is *not* done
            // here: it is indistinguishable at coalesce from a binop-operand
            // join (`1 + true`), which must stay a hard error. A sound version
            // needs strict scalar consumers (binops, …) to impose concrete
            // bounds so the union is rejected at *their* site; that is deferred
            // past the conditional-collection foundation. Collection arms still join losslessly — that happens in
            // the `fun` slot above (`CompactFun::merge`), not through atoms.
            let w = Writer::default();
            let pretty = all.iter().map(|t| w.ty(t)).collect::<Vec<_>>().join(" | ");
            return Err(CoalesceError::IncompatibleBounds {
                polarity,
                position: FailedPosition::of(ct),
                details: pretty,
            });
        }
    };

    // Re-attach the refinements carried at this position.
    // A position with no refinement contribution materializes as the bare type: `None`
    // and an empty set both mean "no refinements hold here".
    let out = Type::refined(inner, ct.refinements.clone().unwrap_or_default());
    // **The kinding constraints this position gathered are memberships still to decide.** A
    // membership is decided once its type is a type, and its predicates too: the materialization
    // that keeps this position collects it, and decides it after the predicates are coalesced,
    // with the scope they read ([`collecting_memberships`]). A resolution kept for no tree — a
    // display, a specialization key — decides none.
    //
    // A position that materializes as a **variable** has not become a type yet and has no
    // membership to decide: the requirement stays on the variable, which every position it
    // reaches carries.
    if !matches!(out.former(), Type::Infer(_)) {
        for k in &ct.kinds {
            record_membership(solver, &out, k, scope.witnesses, FailedPosition::of(ct));
        }
    }
    Ok(out)
}

/// How a position's polarity reads in a diagnostic.
fn polarity_word(polarity: bool) -> &'static str {
    if polarity { "produced" } else { "required" }
}

/// Materialize a variant contribution into [`Type::Variant`], preserving tag
/// order by name (BTreeMap iterates in key order, so output is stable).
/// Payloads coalesce at the same polarity as the outer (covariant depth).
///
/// The [`Openness`] rides through unchanged. It reaches here only from a
/// *demand* — the arm set of a `match` with a `case _:` — which is what makes a
/// diagnostic naming that demand render it as the partial arm set it is
/// (``{`a{Int} | …}``) rather than as an exact sum the scrutinee failed to be.
fn materialize_variant(
    solver: &mut Solver,
    variant: &CompactVariant,
    polarity: bool,
    scope: MaterializeScope<'_>,
) -> Result<Type, CoalesceError> {
    let mut out = Vec::with_capacity(variant.tags.len());
    for (k, v) in &variant.tags {
        out.push((k.clone(), coalesce_compact_go(solver, v, polarity, scope)?));
    }
    Ok(Type::Variant(out, variant.openness))
}

fn materialize_record(
    solver: &mut Solver,
    rec: &BTreeMap<FieldKey, CompactType>,
    width: Option<&super::compact::TupleWidth>,
    polarity: bool,
    position: &FailedPosition,
    scope: MaterializeScope<'_>,
) -> Result<Type, CoalesceError> {
    // No zero-field product exists, and `Unit` is not one: it is a base type, and
    // a product reaches it only through an operation that says so
    // (`docs/chl-spec.md`, "6.6 The empty product is unit"). Answering `Unit` here
    // would be the silent arrival that section rules out. A positive merge
    // intersects field sets, so an empty map is what products sharing no field
    // merge to — bounds with no common shape, which is what
    // `IncompatibleBounds` already says.
    if rec.is_empty() {
        return Err(CoalesceError::IncompatibleBounds {
            polarity,
            position: position.clone(),
            details: format!("{} products sharing no field", polarity_word(polarity)),
        });
    }
    let all_index = rec.keys().all(|k| matches!(k, FieldKey::Index(_)));
    let all_name = rec.keys().all(|k| matches!(k, FieldKey::Name(_)));

    if all_index {
        use super::compact::TupleWidth;
        // Tuple positions are dense: a tuple contribution lists `0..𝑛`, and the merges
        // intersect or union prefixes, which are prefixes.
        debug_assert!(
            rec.keys()
                .enumerate()
                .all(|(pos, k)| *k == FieldKey::Index(pos)),
            "tuple positions are a dense prefix: {:?}",
            rec.keys().collect::<Vec<_>>()
        );
        let mut out = Vec::with_capacity(rec.len());
        for v in rec.values() {
            out.push(coalesce_compact_go(solver, v, polarity, scope)?);
        }
        let out = crate::ccl::subst::tuple_of_components(
            solver,
            out.into_iter().map(|t| (None, t)).collect(),
            crate::ccl::Ids::Fresh,
        );
        match width {
            Some(TupleWidth::Exactly(n)) => {
                debug_assert_eq!(*n, out.len(), "a closed tuple lists all its positions");
                Ok(Type::Tuple(out))
            }
            Some(TupleWidth::AtLeast { listed, .. }) => {
                debug_assert_eq!(*listed, out.len(), "an open tuple lists its prefix");
                Ok(Type::OpenTuple(out))
            }
            Some(conflict @ TupleWidth::Conflict(_)) => Err(CoalesceError::TupleWidthConflict {
                position: position.clone(),
                widths: conflict.to_string(),
            }),
            None => unreachable!("an index-keyed product carries its tuple width"),
        }
    } else if all_name {
        let mut out = Vec::with_capacity(rec.len());
        for (k, v) in rec {
            let name = match k {
                FieldKey::Name(s) => s.clone(),
                _ => unreachable!(),
            };
            out.push((name, coalesce_compact_go(solver, v, polarity, scope)?));
        }
        // We don't have a way to distinguish open vs closed name-keyed
        // records at this layer (no field-count invariant analogous
        // to dense indices). For now, emit Record always — the
        // existing path's Record/PartialRecord distinction is driven
        // by lowering, which already differentiates field-set-known
        // sites from projection sites.
        Ok(Type::Record(out))
    } else {
        Err(CoalesceError::UnresolvedPartial {
            position: position.clone(),
            kind: PartialKind::Record,
            details: rec
                .keys()
                .map(|k| format!("`.{k}`"))
                .collect::<Vec<_>>()
                .join(", "),
        })
    }
}

/// A membership a materialization decides: `found` is the type a position resolved to, `kind`
/// the kind it was required to belong to, and `witnesses` the binders enclosing the position,
/// which classify a witness reference there.
pub(crate) struct PendingMembership {
    pub found: Type,
    pub kind: crate::ccl::ty::TypeKind,
    pub witnesses: Vec<crate::ccl::ty::Witness>,
    /// The position, which fails as a [`CoalesceError::KindMismatch`] where `found` is not in
    /// `kind`.
    pub position: FailedPosition,
}

impl PendingMembership {
    pub(crate) fn same_membership(&self, other: &Self) -> bool {
        self.found == other.found && self.kind == other.kind && self.witnesses == other.witnesses
    }
}

/// Run `f`, a materialization, collecting the memberships its positions require: one list per
/// materialization in progress, innermost last, in the solver's `pending_memberships`.
pub(crate) fn collecting_memberships<R>(
    solver: &mut Solver,
    f: impl FnOnce(&mut Solver) -> R,
) -> (R, Vec<PendingMembership>) {
    solver.pending_memberships.push(Vec::new());
    // A materialization reads the graph ([`Solver::read`]).
    let out = solver.read(f);
    let pending = solver
        .pending_memberships
        .pop()
        .expect("the list pushed above");
    (out, pending)
}

fn record_membership(
    solver: &mut Solver,
    found: &Type,
    kind: &crate::ccl::ty::TypeKind,
    witnesses: &[crate::ccl::ty::Witness],
    position: FailedPosition,
) {
    if let Some(top) = solver.pending_memberships.last_mut() {
        top.push(PendingMembership {
            found: found.clone(),
            kind: kind.clone(),
            witnesses: witnesses.to_vec(),
            position,
        });
    }
}

#[cfg(test)]
mod tests {
    // `ConstrainCache` keys on `(Type, Type)`; its interior mutability is
    // identity-by-`uid` and never inspected by `Hash`/`Eq`, so the lint's
    // hazard does not apply (see `constrain`'s module-level note).
    #![allow(clippy::mutable_key_type)]

    use std::collections::BTreeMap;
    use std::rc::Rc;

    use super::*;
    use crate::ccl::infer::solver::compact::{CompactGraph, CompactType};
    use crate::ccl::infer::solver::test_helpers::{record, refined, variant};
    use crate::ccl::infer::solver::{
        ConstrainCache, compact_type, constrain_subtype, fresh_var, fun, prim, simplify_type,
    };
    use crate::ccl::{BaseType, Bound, FieldKey, Type};

    #[test]
    fn coalesce_primitive_round_trips() {
        let solver = &mut Solver::new();
        let s = prim(BaseType::Int);
        assert_eq!(
            {
                let c = compact_type(solver, &s);
                coalesce_compact(solver, &c)
            }
            .unwrap(),
            Type::Base(BaseType::Int)
        );
    }

    #[test]
    fn coalesce_uintranges_sigma_round_trips() {
        let solver = &mut Solver::new();
        // A `List` Σ compacts into the `fun` slot with a domain naming no candidates — the
        // kind rides through verbatim, only the codomain compacts — so
        // compact → coalesce re-forms the identical type. Contrast the
        // conditional-collection Σ, whose candidates join the lattice.
        let list_ty = Type::list_of(Type::Base(BaseType::Int));
        let t = {
            let c = compact_type(solver, &list_ty);
            coalesce_compact(solver, &c)
        }
        .unwrap();
        assert_eq!(t, list_ty);
    }

    #[test]
    fn coalesce_collection_sigma_round_trips() {
        let solver = &mut Solver::new();
        // A `Collection` (`TypeKind::Type`) Σ rides through exactly as the `List` Σ above
        // does — the kind inert, only the codomain compacted — so the ⊤ of the kind order
        // needs no carrier of its own to survive the round trip.
        let coll = Type::collection_of(Type::Base(BaseType::Int));
        let t = {
            let c = compact_type(solver, &coll);
            coalesce_compact(solver, &c)
        }
        .unwrap();
        assert_eq!(t, coll);
    }

    #[test]
    fn coalesce_function_preserves_shape() {
        let solver = &mut Solver::new();
        let s = fun(prim(BaseType::Int), prim(BaseType::Bool));
        let t = {
            let c = compact_type(solver, &s);
            coalesce_compact(solver, &c)
        }
        .unwrap();
        assert_eq!(
            t,
            Type::Fun {
                binder: crate::ccl::FunBinder::None,
                fun_kind: crate::ccl::ty::FunKind::Compute,
                domain: Box::new(Type::Base(BaseType::Int)),
                codomain: Box::new(Type::Base(BaseType::Bool)),
                capabilities: crate::ccl::capabilities::Capabilities::none(),
            }
        );
    }

    #[test]
    fn coalesce_single_data_domain_is_plain_data_fun() {
        let solver = &mut Solver::new();
        use crate::ccl::infer::solver::compact::{CompactFun, KindPin};
        // One surviving domain collapses to a plain `Data` fun (idempotence:
        // `xs if c else xs` types as `xs`).
        let graph = CompactGraph {
            term: CompactType {
                fun: Some(CompactFun {
                    binders: Vec::new(),
                    capabilities: Default::default(),
                    binder: crate::ccl::FunBinder::None,
                    kind: KindPin::Data,
                    domains_disagree: false,
                    domain: Box::new(compact_type(solver, &Type::UIntRange(2)).term),
                    combined: None,
                    codomain: Box::new(compact_type(solver, &prim(BaseType::Int)).term),
                }),
                ..Default::default()
            },
            rec_vars: BTreeMap::new(),
            join_violations: Vec::new(),
            lets: Default::default(),
        };
        assert_eq!(
            coalesce_compact(solver, &graph).unwrap(),
            Type::Fun {
                binder: crate::ccl::FunBinder::None,
                fun_kind: crate::ccl::ty::FunKind::Data(None),
                domain: Box::new(Type::UIntRange(2)),
                codomain: Box::new(Type::Base(BaseType::Int)),
                capabilities: crate::ccl::capabilities::Capabilities::none(),
            }
        );
    }

    #[test]
    fn coalesce_domain_join_conflict_errs() {
        let solver = &mut Solver::new();
        use crate::ccl::infer::solver::compact::{CompactFun, KindPin};
        // Two domains with no common answer is a loud coalesce error, never a silent
        // domain drop — and it reports as a *domain* conflict, which is the fact it is.
        // The kind collision (`KindPin::Conflict`, a collection demanded of a compute
        // function) is a different fact, so it carries its own variant rather than
        // being told apart from this one by the shape of the merged kind.
        let graph = CompactGraph {
            term: CompactType {
                fun: Some(CompactFun {
                    binders: Vec::new(),
                    capabilities: Default::default(),
                    binder: crate::ccl::FunBinder::None,
                    kind: KindPin::Plain,
                    domains_disagree: true,
                    // Two domains at one position: a `fun` slot holds one domain, so a
                    // second one arriving there is the conflict.
                    domain: Box::new({
                        let two = compact_type(solver, &Type::UIntRange(2));
                        let three = compact_type(solver, &Type::UIntRange(3));
                        CompactType::merge(solver, true, two.term, three.term)
                    }),
                    combined: None,
                    codomain: Box::new(compact_type(solver, &prim(BaseType::Int)).term),
                }),
                ..Default::default()
            },
            rec_vars: BTreeMap::new(),
            join_violations: Vec::new(),
            lets: Default::default(),
        };
        assert!(matches!(
            coalesce_compact(solver, &graph),
            Err(CoalesceError::DomainJoinConflict { domains, .. })
                if domains == [Type::UIntRange(2), Type::UIntRange(3)]
        ));
    }

    #[test]
    fn coalesce_single_domain_conflict_is_a_kind_conflict() {
        let solver = &mut Solver::new();
        use crate::ccl::infer::solver::compact::{CompactFun, KindPin};
        // A `Conflict` over a *single* domain is one function slot demanded as a
        // data domain while being a compute function — the coalesce-time face
        // of a kind conflict, reported as `KindConflict` rather
        // than the multi-domain `DomainJoinConflict`.
        let graph = CompactGraph {
            term: CompactType {
                fun: Some(CompactFun {
                    binders: Vec::new(),
                    capabilities: Default::default(),
                    binder: crate::ccl::FunBinder::None,
                    kind: KindPin::Conflict,
                    domains_disagree: false,
                    domain: Box::new(compact_type(solver, &prim(BaseType::Int)).term),
                    combined: None,
                    codomain: Box::new(compact_type(solver, &prim(BaseType::Int)).term),
                }),
                ..Default::default()
            },
            rec_vars: BTreeMap::new(),
            join_violations: Vec::new(),
            lets: Default::default(),
        };
        assert!(matches!(
            coalesce_compact(solver, &graph),
            Err(CoalesceError::KindConflict { .. })
        ));
    }

    #[test]
    fn coalesce_dense_index_record_becomes_tuple() {
        let solver = &mut Solver::new();
        let r = record(&[
            (FieldKey::Index(0), prim(BaseType::Int)),
            (FieldKey::Index(1), prim(BaseType::String)),
        ]);
        let t = {
            let c = compact_type(solver, &r);
            coalesce_compact(solver, &c)
        }
        .unwrap();
        assert_eq!(
            t,
            Type::Tuple(vec![
                Type::Base(BaseType::Int),
                Type::Base(BaseType::String)
            ])
        );
    }

    #[test]
    fn coalesce_named_record_becomes_record() {
        let solver = &mut Solver::new();
        let r = record(&[
            (FieldKey::Name("x".into()), prim(BaseType::Int)),
            (FieldKey::Name("y".into()), prim(BaseType::Bool)),
        ]);
        let t = {
            let c = compact_type(solver, &r);
            coalesce_compact(solver, &c)
        }
        .unwrap();
        assert_eq!(
            t,
            Type::Record(vec![
                ("x".into(), Type::Base(BaseType::Int)),
                ("y".into(), Type::Base(BaseType::Bool))
            ])
        );
    }

    /// Two closed tuples of different widths have no join: the positive merge is a
    /// conflict, never their common prefix (`docs/chl-spec.md`, "Tuple width").
    #[test]
    fn a_join_of_two_tuple_widths_is_incompatible() {
        let solver = &mut Solver::new();
        let v = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        let int = || prim(BaseType::Int);
        constrain_subtype(solver, &Type::Tuple(vec![int(), int()]), &v, &mut cache).unwrap();
        constrain_subtype(
            solver,
            &Type::Tuple(vec![int(), int(), int()]),
            &v,
            &mut cache,
        )
        .unwrap();
        let err = {
            let c = compact_type(solver, &v);
            coalesce_compact(solver, &c)
        }
        .unwrap_err();
        assert!(
            matches!(&err, CoalesceError::TupleWidthConflict { widths, .. }
                if widths == "a 2-tuple and a 3-tuple"),
            "{err:?}"
        );
    }

    /// A projection's open demand meets the closed argument at a parameter: the
    /// parameter reads the argument's width.
    #[test]
    fn an_open_demand_meets_a_closed_tuple_at_its_width() {
        let solver = &mut Solver::new();
        let v = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        let int = || prim(BaseType::Int);
        let wide = Type::Tuple(vec![int(), prim(BaseType::String), int()]);
        constrain_subtype(solver, &wide, &v, &mut cache).unwrap();
        constrain_subtype(solver, &v, &Type::OpenTuple(vec![int()]), &mut cache).unwrap();
        let param = fun(v, int());
        assert_eq!(
            {
                let c = compact_type(solver, &param);
                coalesce_compact(solver, &c)
            }
            .unwrap(),
            fun(wide, int())
        );
    }

    /// An open demand nothing closes stays open: its width was never fixed.
    #[test]
    fn an_open_demand_alone_stays_open() {
        let solver = &mut Solver::new();
        let v = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        let open = Type::OpenTuple(vec![prim(BaseType::Int)]);
        constrain_subtype(solver, &v, &open, &mut cache).unwrap();
        let param = fun(v, prim(BaseType::Int));
        assert_eq!(
            {
                let c = compact_type(solver, &param);
                coalesce_compact(solver, &c)
            }
            .unwrap(),
            fun(open, prim(BaseType::Int))
        );
    }

    #[test]
    fn coalesce_var_with_one_lower_bound_at_positive_position() {
        let solver = &mut Solver::new();
        // α : lower=[Int]. At positive, coalesces to Int.
        let v = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &prim(BaseType::Int), &v, &mut cache).unwrap();
        assert_eq!(
            {
                let c = compact_type(solver, &v);
                coalesce_compact(solver, &c)
            }
            .unwrap(),
            Type::Base(BaseType::Int)
        );
    }

    #[test]
    fn coalesce_var_with_one_upper_bound_at_negative_position() {
        let solver = &mut Solver::new();
        // α : upper=[Int]. compact_type at default polarity (positive
        // top-level) walks a Var's lower bounds; the opposite-polarity
        // fallback in compact_go pulls in upper bounds when lowers are
        // empty, so this still resolves to Int. Will tighten once
        // simplify_type lands.
        let v = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &v, &prim(BaseType::Int), &mut cache).unwrap();
        assert_eq!(
            {
                let c = compact_type(solver, &v);
                coalesce_compact(solver, &c)
            }
            .unwrap(),
            Type::Base(BaseType::Int)
        );
    }

    #[test]
    fn coalesce_var_with_no_bounds_emits_infer() {
        let solver = &mut Solver::new();
        let v = fresh_var(solver, 0);
        match {
            let c = compact_type(solver, &v);
            coalesce_compact(solver, &c)
        }
        .unwrap()
        {
            Type::Infer(_) => {}
            other => panic!("expected Type::Infer, got {:?}", other),
        }
    }

    #[test]
    fn coalesce_var_with_incompatible_lowers_fails() {
        let solver = &mut Solver::new();
        // α : lower=[Int, String]. The solver rejects unions — both
        // primitives flow into the atom set, and coalesce_compact
        // emits IncompatibleBounds when more than one concrete
        // contribution survives.
        let v = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        constrain_subtype(solver, &prim(BaseType::Int), &v, &mut cache).unwrap();
        constrain_subtype(solver, &prim(BaseType::String), &v, &mut cache).unwrap();
        assert!(matches!(
            {
                let c = compact_type(solver, &v);
                coalesce_compact(solver, &c)
            },
            Err(CoalesceError::IncompatibleBounds { .. })
        ));
    }

    #[test]
    fn coalesce_self_referential_var_emits_infer() {
        let solver = &mut Solver::new();
        // α with α directly in its own lower bounds. compact_type's
        // `parents` filter treats this as a spurious cycle (no
        // structural intermediary), drops the bound, and
        // returns a CompactType containing just the variable. With no
        // concrete contributions, coalesce_compact emits Type::Infer.
        //
        // Real recursive bounds (α reachable from itself through a
        // structural intermediary, e.g. `α <: Fun(α, _)`) flow through
        // compact_type's structural recursion — a `Function` boundary
        // resets `parents` to empty, so re-encountering α at the same
        // polarity inside the Fun body triggers the
        // placeholder/RecursiveType path. One-way constraint emission
        // produces no such cycles today (even `λx. x x` types cleanly);
        // the path is defensive.
        let v = fresh_var(solver, 0);
        if let Type::Infer(state) = &v {
            state
                .bounds_mut(solver)
                .lower_mut()
                .push(Bound::conc(v.clone()));
        }
        match {
            let c = compact_type(solver, &v);
            coalesce_compact(solver, &c)
        }
        .unwrap()
        {
            Type::Infer(_) => {}
            other => panic!("expected Type::Infer for spurious self-cycle, got {other:?}"),
        }
    }

    #[test]
    fn distinct_refinements_survive_simplification() {
        let solver = &mut Solver::new();
        // A record carrying two *different* refinements at two field
        // positions must round-trip through compact → simplify → coalesce
        // with both refinements intact (they are positional, not folded into a
        // variable identity, so co-occurrence analysis cannot merge them).
        let (p, q) = (1, 2);
        let ty = Type::Record(vec![
            ("a".into(), refined(prim(BaseType::Int), p)),
            ("b".into(), refined(prim(BaseType::Int), q)),
        ]);
        let out = {
            let c = simplify_type(compact_type(solver, &ty));
            coalesce_compact(solver, &c)
        }
        .unwrap();
        assert_eq!(out, ty);
    }

    #[test]
    fn refinements_meeting_at_one_variable_do_not_depend_on_arrival_order() {
        let solver = &mut Solver::new();
        // Two refined upper bounds meet at one variable. As nested layers the
        // result was `{{Int | q} | p}` or `{{Int | p} | q}` by which arrived
        // first; subtyping was indifferent either way (deficit matching compares
        // refinements as a set), but `Type`'s equality was not, and structural
        // equality is load-bearing where a type is an *identity*: the
        // trivial-equality short-circuit, cache keys, and the
        // recorded-vs-recomputed walls. One unordered set makes the two orders
        // build the same type, so this asserts plain equality rather than
        // equality after a canonical sort.
        let mut coalesce_with_order = |first: &Type, second: &Type| {
            let v = fresh_var(solver, 0);
            constrain_subtype(solver, &v, first, &mut ConstrainCache::new()).unwrap();
            constrain_subtype(solver, &v, second, &mut ConstrainCache::new()).unwrap();
            {
                let c = simplify_type(compact_type(solver, &v));
                coalesce_compact(solver, &c)
            }
            .unwrap()
        };
        let (p, q) = (
            refined(prim(BaseType::Int), 1),
            refined(prim(BaseType::Int), 2),
        );
        let a = coalesce_with_order(&p, &q);
        let b = coalesce_with_order(&q, &p);
        assert_eq!(a, b, "refinements must not depend on arrival order");
        // Both survived: the meet of two refined upper bounds carries each
        // side's restriction, so this is a two-member set and not one order
        // winning.
        assert_eq!(
            a.refinements().len(),
            2,
            "expected both refinements, got {a}"
        );
        // Rendering is order-stable too, so a diagnostic cannot leak the order.
        assert_eq!(format!("{a}"), format!("{b}"));
    }

    #[test]
    fn var_constrained_to_refined_coalesces_refined() {
        let solver = &mut Solver::new();
        // A fresh var equated to a refined type (both bounds) must coalesce
        // *carrying* the refinement, not drop it to the bare base. Solver-level
        // property: a refinement survives an equality bound, whichever caller
        // constrains a variable from both sides.
        let p = 1;
        let v = fresh_var(solver, 0);
        let refined_int = refined(prim(BaseType::Int), p);
        let mut cache = ConstrainCache::new();
        // v ⟺ {Int | p}
        constrain_subtype(solver, &v, &refined_int, &mut cache).unwrap();
        constrain_subtype(solver, &refined_int, &v, &mut cache).unwrap();
        let out = {
            let c = simplify_type(compact_type(solver, &v));
            coalesce_compact(solver, &c)
        }
        .unwrap();
        assert_eq!(
            out, refined_int,
            "var equated to {{Int|p}} lost its refinement"
        );
    }

    #[test]
    fn apply_index_var_coalesces_refined() {
        let solver = &mut Solver::new();
        // Solver-level refinement-propagation property: an index var `v` equated
        // (both bounds) with the domain `dom` of a function shape that is
        // itself equated with `{d | p} ⇒ cod` (d ⟺ Int). The refinement `p` must
        // propagate through the var⇄var equality chain onto `v`'s coalesced
        // type, `{Int | p}` — refinements ride the lattice; they must not be
        // dropped at var merges.
        let p = 1;
        let d = fresh_var(solver, 0);
        let cod = fresh_var(solver, 0);
        let dom = fresh_var(solver, 0);
        let cap = fresh_var(solver, 0);
        let v = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        // d ⟺ Int
        constrain_subtype(solver, &d, &prim(BaseType::Int), &mut cache).unwrap();
        constrain_subtype(solver, &prim(BaseType::Int), &d, &mut cache).unwrap();
        // fn = {d|p} ⇒ cod
        let fn_ty = fun(refined(d.clone(), p), cod.clone());
        // as_function_eq: fn ⟺ dom ⇒ cap
        let shape = fun(dom.clone(), cap.clone());
        constrain_subtype(solver, &fn_ty, &shape, &mut cache).unwrap();
        constrain_subtype(solver, &shape, &fn_ty, &mut cache).unwrap();
        // constrain_argument(v, dom): two-way
        constrain_subtype(solver, &v, &dom, &mut cache).unwrap();
        constrain_subtype(solver, &dom, &v, &mut cache).unwrap();
        let out = {
            let c = simplify_type(compact_type(solver, &v));
            coalesce_compact(solver, &c)
        }
        .unwrap();
        assert_eq!(
            out,
            refined(prim(BaseType::Int), p),
            "Apply index var lost its refinement"
        );
    }

    /// Coalesce a variant `Type` into `Type::Variant` with preserved tags.
    #[test]
    fn coalesce_variant_roundtrips_to_type_variant() {
        let solver = &mut Solver::new();
        let v = variant([
            ("Some", prim(BaseType::Int)),
            ("None", prim(BaseType::Unit)),
        ]);
        let scheme = simplify_type(compact_type(solver, &v));
        let ty = coalesce_compact(solver, &scheme).expect("coalesce ok");
        match ty {
            Type::Variant(tags, _) => {
                let names: Vec<String> = tags.iter().map(|(n, _)| n.to_string()).collect();
                // BTreeMap iteration order is by FieldKey key — Name tags
                // sort lexicographically.
                assert_eq!(names, vec!["None", "Some"]);
            }
            other => panic!("expected Variant, got {other}"),
        }
    }

    // ---- Type parameters at one position (`relate_params_by_bounds`) ----

    fn field(name: &str, ty: Type) -> (FieldKey, Type) {
        (FieldKey::Name(name.into()), ty)
    }

    /// The position where `parts` all contribute, at `polarity`.
    fn position(solver: &mut Solver, polarity: bool, parts: &[Type]) -> CompactType {
        let mut out: Option<CompactType> = None;
        for t in parts {
            let term = compact_type(solver, t).term;
            out = Some(match out {
                Some(prev) => CompactType::merge(solver, polarity, prev, term),
                None => term,
            });
        }
        out.expect("at least one contribution")
    }

    /// A bounded parameter joined with a wider record widens to its bound.
    #[test]
    fn a_join_widens_a_bounded_parameter_to_its_bound() {
        let solver = &mut Solver::new();
        let t = crate::ccl::ty::TypeParam::opened(
            "T",
            1,
            Some(record(&[
                field("at", prim(BaseType::Int)),
                field("sku", prim(BaseType::Int)),
            ])),
            None,
        );
        let at = record(&[field("at", prim(BaseType::Int))]);
        let ct = position(solver, true, &[Type::Param(t), at.clone()]);
        assert_eq!(
            coalesce_compact_go(solver, &ct, true, MaterializeScope::default()).unwrap(),
            at
        );
    }

    /// Under `U <: T`, the join of the two is `T` and the meet `U`.
    #[test]
    fn a_bound_chain_orders_two_parameters() {
        let solver = &mut Solver::new();
        let t = crate::ccl::ty::TypeParam::opened("T", 1, None, None);
        let u = crate::ccl::ty::TypeParam::opened("U", 1, Some(Type::Param(Rc::clone(&t))), None);
        let parts = [Type::Param(Rc::clone(&t)), Type::Param(Rc::clone(&u))];
        assert_eq!(
            {
                let at = position(solver, true, &parts);
                coalesce_compact_go(solver, &at, true, MaterializeScope::default())
            }
            .unwrap(),
            Type::Param(t)
        );
        assert_eq!(
            {
                let at = position(solver, false, &parts);
                coalesce_compact_go(solver, &at, false, MaterializeScope::default())
            }
            .unwrap(),
            Type::Param(u)
        );
    }

    /// The meet of a parameter and a type its bound is below is the parameter.
    #[test]
    fn a_meet_keeps_a_parameter_whose_bound_is_below() {
        let solver = &mut Solver::new();
        let t = crate::ccl::ty::TypeParam::opened(
            "T",
            1,
            Some(record(&[
                field("at", prim(BaseType::Int)),
                field("sku", prim(BaseType::Int)),
            ])),
            None,
        );
        let at = record(&[field("at", prim(BaseType::Int))]);
        let ct = position(solver, false, &[Type::Param(Rc::clone(&t)), at]);
        assert_eq!(
            coalesce_compact_go(solver, &ct, false, MaterializeScope::default()).unwrap(),
            Type::Param(t)
        );
    }

    /// `UInt` and ranges meeting settle by `0..𝑚 <: 0..𝑛 <: UInt` for `𝑚 ≤ 𝑛`: the meet is the
    /// narrowest range and the join the widest member.
    #[test]
    fn uint_and_ranges_settle_by_inclusion() {
        let solver = &mut Solver::new();
        let uint = prim(BaseType::UInt);
        let (narrow, wide) = (Type::UIntRange(3), Type::UIntRange(4));
        let mut settle = |polarity: bool, atoms: &[Type]| {
            {
                let at = position(solver, polarity, atoms);
                coalesce_compact_go(solver, &at, polarity, MaterializeScope::default())
            }
            .unwrap()
        };
        assert_eq!(settle(false, &[uint.clone(), narrow.clone()]), narrow);
        assert_eq!(settle(true, &[uint.clone(), narrow.clone()]), uint);
        assert_eq!(settle(false, &[wide.clone(), narrow.clone()]), narrow);
        assert_eq!(settle(true, &[narrow.clone(), wide.clone()]), wide);
        assert_eq!(
            settle(false, &[wide.clone(), uint.clone(), narrow.clone()]),
            narrow
        );
        assert_eq!(settle(true, &[wide, uint.clone(), narrow]), uint);
    }

    /// An unbounded parameter has no common type with anything else.
    #[test]
    fn an_unbounded_parameter_beside_a_type_collides() {
        let solver = &mut Solver::new();
        let t = crate::ccl::ty::TypeParam::opened("T", 1, None, None);
        let ct = position(solver, true, &[Type::Param(t), prim(BaseType::Int)]);
        assert!(matches!(
            coalesce_compact_go(solver, &ct, true, MaterializeScope::default()),
            Err(CoalesceError::IncompatibleBounds { .. })
        ));
    }
}
