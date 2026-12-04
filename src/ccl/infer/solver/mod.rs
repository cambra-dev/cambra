//! The constraint solver at the core of Cambra's inference algorithm.
//!
//! The solver operates **directly on [`crate::ccl::Type`]** — there is no
//! separate internal type representation. An inference variable is a
//! [`Type::Infer`] carrying a mutable [`crate::ccl::InferVar`] (lower/upper
//! bound lists); `constrain_subtype` mutates those bounds in place, and the
//! `compact`/`simplify`/`coalesce` pipeline resolves a bound graph back into
//! a concrete `Type`. The only intermediate is the internal `CompactType`
//! used by simplification.
//!
//! # Refinements
//!
//! Refinements ride the lattice natively, as a **set** per position. A
//! refined type `{T | S}` carries a set `S` of [`Refinement`](crate::ccl::Refinement)
//! refinements (matched by structural predicate equality — see
//! [`Refinement`](crate::ccl::Refinement)'s `PartialEq`). Where structural
//! matching leaves a deficit, [`smt`] decides the entailment semantically over
//! the linear-integer-arithmetic fragment. Subtyping is
//! superset-on-refinements, structurally identical to record width-subtyping
//! (`{T | p, q} <: {T | p}`, and `{T | p} <: T`); a refinement set therefore
//! merges with the same polarity rule as `rec` (positive ⇒ intersect,
//! negative ⇒ union) and is preserved verbatim through simplification
//! (refinements are positional, never folded into a variable's identity, so
//! co-occurrence merging cannot move or drop them). A refinement is
//! *required*, so `constrain_subtype` is strict in the other
//! direction: an unrefined value does **not** flow into a refined position
//! (`T ⊀ {T | p}`). Acquiring a refinement is an explicit operation — the
//! interpreter compiles a refinement on a *collection domain* to a runtime
//! `Restrict`/`Filter` at the iteration boundary (the `Iterate`/`Restrict`
//! arms of [`crate::interpreter::operator_conversion`], where `extent_of`
//! strips the domain refinement into a `Restrict`); it is not modelled as
//! subsumption here. The predicate `Expr` of each refinement lives in
//! [`crate::ccl::Refinement`] and is inferred/coalesced like any other
//! sub-tree.
//!
//! # Reference
//!
//! Cambra's solver is originally based on Parreaux, "The Simple Essence of
//! Algebraic Subtyping" (ICFP 2020), extended here with Pi types and
//! refinements.

use crate::ccl::{BaseType, InferVar, Level, Type};

pub mod barrier;
pub mod coalesce;
pub mod compact;
mod component_walk;
pub mod constrain;
pub(crate) mod containment;
pub mod display;
pub mod held;
pub mod scheme;
pub mod simplify_type;
pub mod smt;
pub mod spec_key;
pub mod state;
pub mod traits;
pub mod var;

// Re-export every symbol that external modules reach through the
// `crate::ccl::infer::solver::…` path (chiefly the inference engine), so the
// directory split is path-transparent.
pub use coalesce::{CoalesceError, coalesce_compact};
pub use compact::{
    CompactGraph, CompactType, compact_type, compact_type_for_display, compact_type_polarity_only,
};
pub use constrain::{
    ConstrainCache, ConstrainError, Derivation, ExtrudeCache, constrain_subtype,
    constrain_subtype_in, constrain_subtype_under_in, extrude,
};
pub use scheme::{
    FreshenCache, FreshenLevel, PolyScheme, freshen_above, freshen_expr_type_slots,
    seed_chan_dom_pairings,
};
pub use simplify_type::simplify_type;
pub use spec_key::{SpecKey, spec_key};
pub use state::{Closed, Solver, Vars};

/// The level of `ty` — the maximum scope level of any inference variable
/// occurring inside it. Leaves and `Hole` are level 0; `Refinement` defers
/// to its inner type (refinements are lattice-blind). Used by `extrude` and by
/// let-generalization (`infer::context::should_generalize`, which generalizes
/// a binding when its type's level exceeds the binding level).
pub fn type_level(solver: &Solver, ty: &Type) -> Level {
    level_of(solver, ty, false)
}

/// The level [`constrain::extrude`] compares with its target: [`type_level`], and the level of
/// each funkind variable and capability variable a function type in `ty` holds where
/// [`type_level`] reads its domain and codomain. Each of those crosses a level boundary through
/// a proxy, as an inference variable does. [`type_level`] leaves them out: a function's kind
/// decides nothing about whether a definition is polymorphic, and `should_generalize` reads a
/// capability variable only at an input (`capabilities::input_capability_level`).
pub(crate) fn extrusion_level(solver: &Solver, ty: &Type) -> Level {
    level_of(solver, ty, true)
}

/// [`type_level`], counting each function type's funkind and capability variables where
/// `parts`.
fn level_of(solver: &Solver, ty: &Type, parts: bool) -> Level {
    match ty {
        Type::Infer(v) => v.level(solver),
        // A bounded annotation's level is its bound's: the variable it becomes is
        // minted at the *use* level by `normalize_annotation`, so the bound is all
        // there is to report here.
        Type::BoundedHole(t) => level_of(solver, t, parts),
        // An output annotation's barrier is minted at the level it is normalized at.
        Type::BarrierHole(_) => 0,
        Type::Fun {
            fun_kind,
            domain: d,
            codomain: c,
            capabilities,
            ..
        } => {
            let own = if parts {
                let kind = match fun_kind {
                    crate::ccl::ty::FunKind::Var(kind) => kind.level(solver),
                    _ => 0,
                };
                let capabilities = match capabilities.repr() {
                    crate::ccl::capabilities::Repr::Var(v) => v.level(solver),
                    _ => 0,
                };
                kind.max(capabilities)
            } else {
                0
            };
            fun_kind
                .witnesses()
                .iter()
                .flat_map(|w| w.types())
                .map(|t| level_of(solver, t, parts))
                .fold(own, Level::max)
                .max(level_of(solver, d, parts))
                .max(level_of(solver, c, parts))
        }
        Type::Tuple(ts) | Type::OpenTuple(ts) | Type::Nominal(_, ts) => ts
            .iter()
            .map(|t| level_of(solver, t, parts))
            .max()
            .unwrap_or(0),
        Type::Split { input, output } => {
            level_of(solver, input, parts).max(level_of(solver, output, parts))
        }
        Type::DepTuple(cs) => cs
            .iter()
            .map(|(_, t)| level_of(solver, t, parts))
            .max()
            .unwrap_or(0),
        Type::Family { binders, body } => binders
            .iter()
            .map(|(_, t)| level_of(solver, t, parts))
            .max()
            .unwrap_or(0)
            .max(level_of(solver, body, parts)),
        Type::Record(fs) => fs
            .iter()
            .map(|(_, t)| level_of(solver, t, parts))
            .max()
            .unwrap_or(0),
        Type::Variant(tags, _) => tags
            .iter()
            .map(|(_, t)| level_of(solver, t, parts))
            .max()
            .unwrap_or(0),
        Type::Refinement(inner, _) => level_of(solver, inner, parts),
        // Combine both children like `Fun` (domain + codomain): a later
        // increment's per-call-site domain generalization depends on the
        // `domain`'s level surfacing here, so a fresh domain var pins the
        // level of the enclosing `Mut`.
        Type::History { function, .. } => level_of(solver, function, parts),
        // A channel domain stores its introduction level, but deliberately
        // reports 0 here: `type_level` drives extrusion and bound-recording
        // level scoping, and a rigid atom must flow through bounds to
        // lower-level consumers *unchanged* — that flow is exactly how a
        // channel's readers come to reference it. The stored level's one
        // consumer is `freshen_above`'s `ChanDom` arm (quantification at
        // instantiation), which reads it directly and is exempted from the
        // `type_level` short-circuit.
        Type::ChanDom(..) => 0,
        // The witness's type children and the body carry the sum's inference
        // A witness reference is a leaf (level 0) — naming its binder gives it no
        // solver content.
        Type::WitnessRef(_) | Type::WitnessProjection(_) => 0,
        // An application of a family parameter is at its parameter's level, as the parameter
        // is; a generalized family's is the outermost.
        Type::FamilyApp(app) => app.param.level(),
        // Unlike a channel domain, a type parameter reports the level it was opened
        // at: it must not flow to a lower-level variable, and reporting its level is
        // what routes such an edge to the escape check
        // (`src/ccl/design/type-parameters.md`, "Levels").
        Type::Param(param) => param.level(),
        Type::Poly(poly) => poly
            .types()
            .map(|t| level_of(solver, t, parts))
            .max()
            .unwrap_or(0),
        Type::Base(_)
        | Type::UIntRange(_)
        | Type::DataSource(_)
        | Type::Undetermined(_)
        | Type::Txn
        | Type::Hole
        | Type::SharedHole(_) => 0,
    }
}

/// Construct a fresh inference variable at the given level, as a [`Type`]
/// for direct use in constraint emission.
pub fn fresh_var(solver: &mut Solver, level: Level) -> Type {
    Type::Infer(InferVar::fresh(solver, level))
}

/// Wrap a [`BaseType`] as a primitive [`Type`].
pub fn prim(b: BaseType) -> Type {
    Type::Base(b)
}

/// Build a function [`Type`] from domain and codomain.
pub fn fun(d: Type, c: Type) -> Type {
    Type::Fun {
        binder: crate::ccl::FunBinder::None,
        fun_kind: crate::ccl::ty::FunKind::Compute,
        domain: Box::new(d),
        codomain: Box::new(c),
        capabilities: crate::ccl::capabilities::Capabilities::none(),
    }
}

/// Shared test-only constructors used by more than one submodule's tests.
#[cfg(test)]
pub(crate) mod test_helpers {
    use std::rc::Rc;

    use super::Solver;

    use crate::ccl::{FieldKey, Refinement, Type};

    /// `depth` diamonds sharing one scalar leaf, with `edge` on each side's path to the next.
    pub(crate) fn diamond_bound_graph(
        solver: &mut Solver,
        depth: usize,
        leaf: Type,
        edge: &crate::ccl::subst::Subst,
    ) -> (Type, usize) {
        use crate::ccl::Bound;
        let mut root = super::fresh_var(solver, 0);
        let Type::Infer(bottom) = &root else {
            unreachable!()
        };
        bottom
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(leaf));
        for _ in 0..depth {
            let top = super::fresh_var(solver, 0);
            let Type::Infer(parent) = &top else {
                unreachable!()
            };
            for _ in 0..2 {
                let side = super::fresh_var(solver, 0);
                let (Type::Infer(v), Type::Infer(below)) = (&side, &root) else {
                    unreachable!()
                };
                v.bounds_mut(solver)
                    .lower_mut()
                    .push(Bound::suspended_on(below, edge.clone()));
                parent
                    .bounds_mut(solver)
                    .lower_mut()
                    .push(Bound::conc(side));
            }
            root = top;
        }
        (root, 3 * depth + 1)
    }

    /// The dependent refinement `__elem == <name>` — a predicate referencing an
    /// enclosing Pi binder by (raw) name, the mid-solve form.
    pub(crate) fn dep_pred(name: &str) -> Rc<crate::ccl::TypedExpr> {
        use crate::ccl::{BinOpKind, CompareKind, Name, TypedExpr};
        Rc::new(TypedExpr::binop(
            TypedExpr::var(Name::elem()),
            BinOpKind::Compare(CompareKind::Equals),
            TypedExpr::var(Name::raw(name)),
        ))
    }

    /// Build a `Type` from `FieldKey`-keyed fields: all-`Name` → `Record`,
    /// otherwise a dense `Tuple` (the only product shapes `ccl::Type` has).
    /// Sparse-`Index` inputs have no `Type` form — tests that need them
    /// build the `CompactType` directly.
    ///
    /// No fields → `Unit`, matching the real `product` constructor: the empty
    /// product has one representation and it is not `Tuple([])`.
    pub(crate) fn record(fields: &[(FieldKey, Type)]) -> Type {
        if fields.is_empty() {
            return Type::Base(crate::ccl::BaseType::Unit);
        }
        if fields.iter().all(|(k, _)| matches!(k, FieldKey::Name(_))) {
            Type::Record(
                fields
                    .iter()
                    .map(|(k, t)| match k {
                        FieldKey::Name(n) => (n.clone(), t.clone()),
                        _ => unreachable!(),
                    })
                    .collect(),
            )
        } else {
            Type::Tuple(fields.iter().map(|(_, t)| t.clone()).collect())
        }
    }

    /// Build `{base | __elem == marker}`. Refinements compare by structural
    /// predicate equality (see [`Refinement`]'s `PartialEq`), so equal markers
    /// match and distinct markers stay distinct.
    ///
    /// The marker rides a predicate rather than sitting in the slot bare because
    /// the semantic fallback for a deficit reads a predicate as a formula
    /// (`super::smt::smt_sub`), where a term that is not a proposition is a
    /// misencoding. Distinct markers denote disjoint singletons, so a deficit
    /// between two of them is a mismatch semantically as well as structurally.
    pub(crate) fn refined(base: Type, marker: i64) -> Type {
        use crate::ccl::{BinOpKind, CompareKind, Lit, Name, TypedExpr};
        let predicate = TypedExpr::binop(
            TypedExpr::var(Name::elem()),
            BinOpKind::Compare(CompareKind::Equals),
            TypedExpr::lit(Lit::Int(marker)),
        );
        Type::refined_one(base, Refinement::born(Rc::new(predicate)))
    }

    /// Helper: build a `Type::Variant({tag: payload, ...})` with named
    /// (`FieldKey::Name`) tags.
    pub(crate) fn variant<const N: usize>(tags: [(&str, Type); N]) -> Type {
        Type::variant(
            tags.into_iter()
                .map(|(k, v)| (FieldKey::Name(k.into()), v))
                .collect(),
        )
    }
}

#[cfg(test)]
mod tests {
    // `ConstrainCache` keys on `(Type, Type)`; its interior mutability is
    // identity-by-`uid` and never inspected by `Hash`/`Eq`, so the lint's
    // hazard does not apply (see `constrain`'s module-level note).
    #![allow(clippy::mutable_key_type)]

    use std::rc::Rc;

    use super::*;
    use crate::ccl::{BaseType, InferVar, Type};

    #[test]
    fn fresh_var_has_no_bounds() {
        let solver = &mut Solver::new();
        let v = InferVar::fresh(solver, 0);
        let s = v.bounds(solver);
        assert!(s.lower().is_empty());
        assert!(s.upper().is_empty());
        assert_eq!(v.level(solver), 0);
    }

    /// Mutually constrained variables (`?a <: ?b` and `?b <: ?a`) hold each other only
    /// through the solver's tables, so dropping the solver releases both.
    #[test]
    fn mutually_constrained_vars_are_released_with_the_solver() {
        let mut owned = Solver::new();
        let solver = &mut owned;
        use std::rc::Weak;

        let a = fresh_var(solver, 0);
        let b = fresh_var(solver, 0);
        let mut cache = ConstrainCache::new();
        // ?a <: ?b and ?b <: ?a — the ordinary "spurious cycle" the solver
        // tolerates; nothing recursive or exotic is required.
        constrain_subtype(solver, &a, &b, &mut cache).unwrap();
        constrain_subtype(solver, &b, &a, &mut cache).unwrap();

        let (wa, wb): (Weak<InferVar>, Weak<InferVar>) = match (&a, &b) {
            (Type::Infer(va), Type::Infer(vb)) => (Rc::downgrade(va), Rc::downgrade(vb)),
            _ => unreachable!("fresh_var yields Type::Infer"),
        };

        // Drop every external strong handle. The cache also holds `Type`
        // clones (its keys are `(Type, Type)`), so it must go too — it is
        // dropped at the end of a real constraint-emission pass anyway.
        drop(cache);
        drop(a);
        drop(b);

        drop(owned);

        assert!(
            wa.upgrade().is_none() && wb.upgrade().is_none(),
            "expected the Rc cycle to be reclaimed; both inference vars leaked"
        );
    }

    #[test]
    fn level_of_compound_is_max_of_components() {
        let solver = &mut Solver::new();
        let v0 = fresh_var(solver, 0);
        let v1 = fresh_var(solver, 1);
        let f = fun(v0, v1);
        assert_eq!(type_level(solver, &f), 1);
    }

    #[test]
    fn primitives_have_level_zero() {
        let solver = &mut Solver::new();
        let p = prim(BaseType::Int);
        assert_eq!(type_level(solver, &p), 0);
    }
}
