//! A function slot's operands at materialization (`src/ccl/design/type-inference.md`, "A
//! function slot keeps its operands").
//!
//! At a negative slot that is not a collection's, a call's argument lies in some operands'
//! domains, and the codomain the call gets is what those operands' codomains state. Each
//! operand's codomain is therefore **conditioned** on its own domain ([`conditioned_operand`]): a
//! refinement `𝑝` of it becomes `not 𝑔 or 𝑝`, where `𝑔` is what the domain states about the
//! argument ([`binder_facts`]). The conditioned codomains meet, and the result is read under the
//! merged domain's facts ([`under_facts`]): a condition every argument satisfies drops, so
//! operands whose domains state the same facts materialize as their codomains' meet.
//!
//! The model is `formal/CclFormal/Coalesce.lean`, "A function slot's operands" and "Reading a
//! codomain under its binder's facts".

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::ccl::infer::solver::Solver;
use crate::ccl::infer::solver::compact::{AtomKey, CompactType, FunOperand, range_bound};
use crate::ccl::infer::solver::rows::{self, Row};
use crate::ccl::nominal::Variance;
use crate::ccl::ops::{CompareKind, Lit, UnaryOpKind};
use crate::ccl::provenance::{self, NodeId};
use crate::ccl::subst::Subst;
use crate::ccl::ty::{FunBinder, KindPin, RefinementSet};
use crate::ccl::{
    BaseType, BinOpKind, Duplicate, FieldKey, LogicKind, Name, ProjKey, Refinement, Type,
    TypedExpr, TypedExprNode,
};

/// What `ct` states about its value, read at its root: its refinements, the bounds of its widest
/// range atom ([`widest_bound`]), and for a product each position's and field's description
/// read at its path beside what its rows give ([`rows::rows_beside`]). The compacted counterpart
/// of the description a materialized type gives (`rows.rs`, `type_description`).
pub(super) fn description(solver: &mut Solver, ct: &CompactType) -> Vec<Refinement> {
    let mut out: Vec<Refinement> = ct.refinements.iter().flatten().cloned().collect();
    let anchor = out.first().map(|r| r.predicate.node_id());
    out.extend(widest_bound(solver, &ct.atoms, anchor));
    if let Some(record) = &ct.rec {
        let mut fields = Vec::new();
        for (key, v) in &record.fields {
            // A tuple's position `𝑘` is compacted under the `𝑘` positions before it
            // (`compact_go`), which the lift undoes.
            let lower = match key {
                FieldKey::Index(i) => u32::try_from(*i).expect("a tuple's width fits u32"),
                FieldKey::Name(_) => 0,
            };
            for r in description(solver, v) {
                fields.push(rows::lift(solver, &r, std::slice::from_ref(key), lower));
            }
        }
        let keep = |p: &[FieldKey]| rows::fields_have_path(&record.fields, p);
        let beside = rows::rows_beside(&keep, &fields, &record.rows);
        out.extend(fields);
        out.extend(beside);
    }
    out
}

/// The bounds of the widest atom of the `Int` chain among `atoms`, where that atom is a range: a
/// position's range leaf is that atom at a positive position and a narrower one at a negative
/// one, so its values satisfy these bounds at either. None where `Int` is among the atoms.
#[expect(
    clippy::mutable_key_type,
    reason = "`AtomKey::Witness` holds a `RefCell` kind; ordering reads its id alone"
)]
fn widest_bound(
    solver: &mut Solver,
    atoms: &BTreeSet<AtomKey>,
    anchor: Option<NodeId>,
) -> Vec<Refinement> {
    if atoms.contains(&AtomKey::Prim(BaseType::Int)) {
        return Vec::new();
    }
    atoms
        .iter()
        .filter_map(|a| match a {
            AtomKey::UIntRange(n) => Some(*n),
            _ => None,
        })
        .max()
        .map(|n| range_bound(solver, n, anchor).to_vec())
        .unwrap_or_default()
}

/// The bounds of every range atom among `atoms`.
#[expect(
    clippy::mutable_key_type,
    reason = "`AtomKey::Witness` holds a `RefCell` kind; ordering reads its id alone"
)]
fn range_bounds(
    solver: &mut Solver,
    atoms: &BTreeSet<AtomKey>,
    anchor: Option<NodeId>,
) -> Vec<Refinement> {
    let mut out = Vec::new();
    for a in atoms {
        if let AtomKey::UIntRange(n) = a {
            out.extend(range_bound(solver, *n, anchor));
        }
    }
    out
}

/// `binder` with a name for its input and for each parameter it leaves unnamed, so that a
/// codomain conditioned on its domain's facts can read them ([`binder_facts`]). Materialization
/// drops the names again where the codomain reads none (`FunBinder::unread`).
pub(super) fn named(binder: &FunBinder) -> FunBinder {
    match binder {
        FunBinder::None => FunBinder::Whole(Name::fresh("x")),
        FunBinder::Whole(_) => binder.clone(),
        FunBinder::Parameters(ps) => FunBinder::Parameters(
            ps.iter()
                .enumerate()
                .map(|(j, p)| {
                    Some(
                        p.clone()
                            .unwrap_or_else(|| Name::fresh(format!("x{j}").as_str())),
                    )
                })
                .collect(),
        ),
    }
}

/// What the domain `d` states about its function's argument, read in the codomain's frame: its
/// [`description`] with the element read as the input `binder` names. `binder` names the input,
/// or each parameter of a parameter list ([`named`]).
pub(super) fn binder_facts(
    solver: &mut Solver,
    binder: &FunBinder,
    d: &CompactType,
) -> Vec<Refinement> {
    description(solver, d)
        .iter()
        .map(|r| at_binder(solver, binder, r))
        .collect()
}

/// `r`, a predicate about a function's argument read at the argument, read in the codomain's
/// frame: each binder reference is one crossing further out, and the element is the input
/// `binder` names. A parameter list's input is the tuple of its parameters, so a read of its
/// position `𝑗` reads parameter `𝑗`.
fn at_binder(solver: &mut Solver, binder: &FunBinder, r: &Refinement) -> Refinement {
    let _f = provenance::enter(
        r.predicate.node_id(),
        "infer.binder_fact",
        provenance::Nature::Machinery,
    );
    let shifted = crate::ccl::subst::shift_pi_binders_in_expr(solver, &r.predicate, 1);
    let ty = rows::elem_type(&r.predicate).unwrap_or(Type::Hole);
    let input = match binder {
        FunBinder::Whole(n) => TypedExpr::new(TypedExprNode::Var(Name::pi_bound(0, n))).with_ty(ty),
        FunBinder::Parameters(ps) => {
            let components: Vec<TypedExpr> = ps
                .iter()
                .enumerate()
                .map(|(j, p)| {
                    let p = p
                        .as_ref()
                        .expect("the binder names every parameter (`named`)");
                    let ty = match &ty {
                        Type::Tuple(ts) => ts.get(j).cloned(),
                        _ => None,
                    }
                    .or_else(|| position_type(&r.predicate, j))
                    .unwrap_or(Type::Hole);
                    let j = u32::try_from(j).expect("a parameter list's length fits u32");
                    TypedExpr::new(TypedExprNode::Var(Name::pi_component(0, j, p))).with_ty(ty)
                })
                .collect();
            TypedExpr::new(TypedExprNode::Tuple(components)).with_ty(ty)
        }
        FunBinder::None => unreachable!("the binder names the input (`named`)"),
    };
    let at = Subst::discharge(Name::elem(), input).apply_expr_in(solver, &shifted);
    let at = match binder {
        FunBinder::Parameters(_) => projections_reduced(at),
        _ => at,
    };
    Refinement::born(Rc::new(at))
}

/// The type `e` reads its element's position `j` at: the type of a projection `__elem.j`. A
/// predicate lifted to a tuple's position types the projection and leaves the element untyped
/// ([`rows::lift`]).
fn position_type(e: &TypedExpr, j: usize) -> Option<Type> {
    if let TypedExprNode::Apply { argument, function } = &e.node
        && let TypedExprNode::Proj(ProjKey::Index(k)) = &function.node
        && *k == j
        && matches!(&argument.node, TypedExprNode::Var(n) if n.is_elem())
        && !matches!(e.ty, Type::Hole)
    {
        return Some(e.ty.clone());
    }
    let mut found = None;
    e.walk_children(|c| {
        if found.is_none() {
            found = position_type(c, j);
        }
    });
    found
}

/// `e` with each projection of a tuple literal read as the projected item.
fn projections_reduced(mut e: TypedExpr) -> TypedExpr {
    e.map_children(projections_reduced);
    if let TypedExprNode::Apply { argument, function } = &mut e.node
        && let TypedExprNode::Proj(ProjKey::Index(j)) = &function.node
        && let TypedExprNode::Tuple(items) = &mut argument.node
        && *j < items.len()
    {
        return items.swap_remove(*j);
    }
    e
}

/// `𝑝` where `𝑔` holds, and true elsewhere: `not 𝑔 or 𝑝`.
fn implies(g: &TypedExpr, p: &Refinement) -> Refinement {
    let _f = provenance::enter(
        p.predicate.node_id(),
        "infer.condition",
        provenance::Nature::Machinery,
    );
    let bool_ty = Type::Base(BaseType::Bool);
    let not_g = TypedExpr::new(TypedExprNode::UnaryOp(
        UnaryOpKind::Not,
        Box::new(g.duplicate()),
        Default::default(),
    ))
    .with_ty(bool_ty.clone());
    let either = TypedExpr::binop(
        not_g,
        BinOpKind::BoolLogic(LogicKind::Or),
        p.predicate.duplicate(),
    )
    .with_ty(bool_ty);
    Refinement::born(Rc::new(either))
}

/// `g` read inside one more binder.
fn weakened(solver: &mut Solver, g: &TypedExpr, by: u32) -> TypedExpr {
    if by == 0 {
        return g.clone_preserving_ids();
    }
    let _f = provenance::enter(
        g.node_id(),
        "infer.condition",
        provenance::Nature::Machinery,
    );
    let by = i32::try_from(by).expect("a binder distance fits i32");
    crate::ccl::subst::shift_pi_binders_in_expr(solver, g, by)
}

/// The conjunction of `ps`, `and`-folded to the right; `ps` is nonempty.
fn and_all(ps: &[Refinement]) -> TypedExpr {
    let (last, init) = ps
        .split_last()
        .expect("a conjunction of at least one predicate");
    let _f = provenance::enter(
        last.predicate.node_id(),
        "infer.condition",
        provenance::Nature::Machinery,
    );
    init.iter()
        .rev()
        .fold(last.predicate.duplicate(), |acc, p| {
            TypedExpr::binop(
                p.predicate.duplicate(),
                BinOpKind::BoolLogic(LogicKind::And),
                acc,
            )
            .with_ty(Type::Base(BaseType::Bool))
        })
}

/// A domain restricted to where `g` holds: `g` joins its refinements.
fn restricted_to(g: &TypedExpr, mut d: CompactType) -> CompactType {
    if let Some(set) = d.refinements.take() {
        let _f = provenance::enter(
            g.node_id(),
            "infer.condition",
            provenance::Nature::Machinery,
        );
        let mut out = RefinementSet::one(Refinement::born(Rc::new(g.duplicate())));
        for r in set.iter() {
            out.insert(r.clone());
        }
        d.refinements = Some(out);
    }
    d
}

/// Whether a function slot's kind makes it a collection, whose domain is the data.
fn is_data(kind: &KindPin) -> bool {
    kind.is_data()
}

/// A negative position constraining its value where `g` holds and nowhere else. Each refinement
/// `𝑝` becomes `not 𝑔 or 𝑝`. A range atom is released to `Int` beside its bounds, conditioned the
/// same way, because a range leaf has no spelling for a condition. Positions, fields and arms are
/// conditioned in turn, and a dependent tuple's component `𝑘` under the `𝑘` components before
/// it. A function's codomain is conditioned under its binder, and a `compute` function's domain is
/// restricted to `g` ([`restricted_to`]); a nominal type's arguments follow their variance in the
/// same way.
///
/// What has no spelling for a condition is kept as it is, so there the result constrains more
/// than `g` names: a collection's domain, which is the data; a nominal argument at an invariant
/// parameter; a history's value and domain; and a family.
pub(super) fn conditioned(solver: &mut Solver, g: &TypedExpr, mut ct: CompactType) -> CompactType {
    debug_assert!(
        ct.pending_join.is_none(),
        "a position is conditioned after compaction has built its joins"
    );
    if let Some(set) = ct.refinements.take() {
        let anchor = set.iter().next().map(|r| r.predicate.node_id());
        let mut ps: Vec<Refinement> = set.iter().cloned().collect();
        ps.extend(range_bounds(solver, &ct.atoms, anchor));
        ct.refinements = Some(ps.iter().map(|p| implies(g, p)).collect());
    }
    ct.atoms = std::mem::take(&mut ct.atoms)
        .into_iter()
        .map(|a| match a {
            AtomKey::UIntRange(_) => AtomKey::Prim(BaseType::Int),
            a => a,
        })
        .collect();
    if let Some(record) = &mut ct.rec {
        for (key, v) in record.fields.iter_mut() {
            // A tuple's position `𝑘` is compacted under the `𝑘` positions before it
            // (`compact_go`), so `g` reaches it `𝑘` crossings further out.
            let g = match key {
                FieldKey::Index(k) => weakened(
                    solver,
                    g,
                    u32::try_from(*k).expect("a tuple's width fits u32"),
                ),
                FieldKey::Name(_) => g.clone_preserving_ids(),
            };
            *v = conditioned(solver, &g, std::mem::take(v));
        }
        record.rows = record
            .rows
            .iter()
            .map(|row| row.iter().map(|p| implies(g, p)).collect::<Row>())
            .collect();
    }
    if let Some(var) = &mut ct.var {
        for v in var.tags.values_mut() {
            *v = conditioned(solver, g, std::mem::take(v));
        }
    }
    if let Some(cf) = ct.fun.take() {
        let data = is_data(&cf.kind);
        let inner = weakened(solver, g, 1);
        let operands = cf.operands.map(|o| FunOperand {
            domain: if data {
                o.domain
            } else {
                restricted_to(g, o.domain)
            },
            codomain: conditioned(solver, &inner, o.codomain),
        });
        ct.fun = Some(crate::ccl::infer::solver::compact::CompactFun { operands, ..cf });
    }
    let nominal = std::mem::take(&mut ct.nominal);
    for (decl, args) in nominal {
        let args = args
            .into_iter()
            .zip(decl.sided_variances())
            .map(|(arg, v)| match v {
                Variance::Covariant => conditioned(solver, g, arg),
                Variance::Contravariant => restricted_to(g, arg),
                Variance::Invariant => arg,
                Variance::Bipolar => {
                    unreachable!("a bipolar parameter's argument is held as its two sides")
                }
            })
            .collect();
        ct.nominal.insert(decl, args);
    }
    ct
}

/// An operand's codomain conditioned on its domain's facts ([`binder_facts`]), and as it is where
/// the domain states nothing. `binder` names the input ([`named`]).
pub(super) fn conditioned_operand(
    solver: &mut Solver,
    binder: &FunBinder,
    o: &FunOperand,
) -> CompactType {
    let facts = binder_facts(solver, binder, &o.domain);
    if facts.is_empty() {
        return o.codomain.clone();
    }
    let g = and_all(&facts);
    conditioned(solver, &g, o.codomain.clone())
}

/// Facts about the binders around a type, each in disjunctive normal form, read as a
/// [`under_facts`] reading needs them.
struct Facts(Vec<Vec<Row>>);

impl Facts {
    fn new(facts: &[Refinement]) -> Self {
        Facts(facts.iter().map(|f| rows::dnf(&f.predicate)).collect())
    }

    /// The facts read one crossing further in, as a function's codomain reads them.
    fn weakened(&self, solver: &mut Solver) -> Self {
        Facts(
            self.0
                .iter()
                .map(|f| {
                    f.iter()
                        .map(|d| {
                            d.iter()
                                .map(|a| {
                                    let shifted = crate::ccl::subst::shift_pi_binders_to_compare(
                                        solver,
                                        &a.predicate,
                                        1,
                                    );
                                    Refinement::born(Rc::new(shifted))
                                })
                                .collect()
                        })
                        .collect()
                })
                .collect(),
        )
    }

    /// Whether one of the facts entails `q` propositionally: each of its disjuncts contains one
    /// of `q`'s.
    fn discharge(&self, q: &TypedExpr) -> bool {
        if self.0.is_empty() {
            return false;
        }
        let demanded = rows::dnf(q);
        self.0.iter().any(|f| {
            f.iter()
                .all(|h| demanded.iter().any(|d| rows::row_within(d, h)))
        })
    }
}

/// A predicate as facts leave it.
enum Read {
    /// The facts settle it to this truth value.
    Settled(bool),
    /// What remains of it.
    Rest(Box<TypedExpr>),
}

/// `e` read with every part one of `facts` entails taken as true, where it stands under `and`,
/// `or` and `not`. Any other predicate is an atom, read as itself.
fn read(facts: &Facts, mut e: TypedExpr) -> Read {
    if facts.discharge(&e) {
        return Read::Settled(true);
    }
    match &mut e.node {
        TypedExprNode::BinOp {
            left,
            op: BinOpKind::BoolLogic(op @ (LogicKind::And | LogicKind::Or)),
            right,
            ..
        } => {
            // The truth value that settles the connective whichever the other side is: `false`
            // for `and`, `true` for `or`.
            let absorbing = *op == LogicKind::Or;
            let l = read(facts, std::mem::take(&mut **left));
            let r = read(facts, std::mem::take(&mut **right));
            match (l, r) {
                (Read::Settled(a), Read::Settled(b)) => {
                    Read::Settled(if a == absorbing || b == absorbing {
                        absorbing
                    } else {
                        !absorbing
                    })
                }
                (Read::Settled(b), rest) | (rest, Read::Settled(b)) => {
                    if b == absorbing {
                        Read::Settled(absorbing)
                    } else {
                        rest
                    }
                }
                (Read::Rest(a), Read::Rest(b)) => {
                    **left = *a;
                    **right = *b;
                    Read::Rest(Box::new(e))
                }
            }
        }
        TypedExprNode::UnaryOp(UnaryOpKind::Not, inner, _) => {
            match read(facts, std::mem::take(&mut **inner)) {
                Read::Settled(b) => Read::Settled(!b),
                Read::Rest(a) => {
                    **inner = *a;
                    Read::Rest(Box::new(e))
                }
            }
        }
        _ => Read::Rest(Box::new(e)),
    }
}

/// Whether `e` is the lower bound `__elem >= 0` of a range.
fn is_ge_zero(e: &TypedExpr) -> bool {
    matches!(
        &e.node,
        TypedExprNode::BinOp {
            left,
            op: BinOpKind::Compare(CompareKind::GreaterOrEq),
            right,
            ..
        } if matches!(&left.node, TypedExprNode::Var(n) if *n == Name::elem())
            && matches!(&right.node, TypedExprNode::Lit(Lit::Int(z)) if z.to_i64() == Some(0))
    )
}

/// The `𝑛` of a range's upper bound `__elem < 𝑛`.
fn range_limit(e: &TypedExpr) -> Option<u64> {
    match &e.node {
        TypedExprNode::BinOp {
            left,
            op: BinOpKind::Compare(CompareKind::Less),
            right,
            ..
        } if matches!(&left.node, TypedExprNode::Var(n) if *n == Name::elem()) => {
            match &right.node {
                TypedExprNode::Lit(Lit::Int(n)) => n.to_u64(),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Whether reading `p` left one of a range's bounds that `p` was not as written: a bound a
/// discharged condition released.
fn freed_bound(p: &Refinement, r: &Read) -> bool {
    match r {
        Read::Rest(q) => {
            Refinement::born(Rc::new((**q).clone_preserving_ids())) != *p
                && (is_ge_zero(q) || range_limit(q).is_some())
        }
        Read::Settled(_) => false,
    }
}

/// A refinement as the facts leave it: dropped where they settle it true, kept as written where
/// they settle it false, and otherwise what remains of it.
fn settled(p: Refinement, r: Read) -> Option<Refinement> {
    match r {
        Read::Settled(true) => None,
        Read::Settled(false) => Some(p),
        Read::Rest(q) => Some(Refinement::born(Rc::new(*q))),
    }
}

/// A refinement layer over `base` read under the facts. Where the facts free both of a range's
/// bounds at a leaf of the `Int` chain, the leaf becomes the narrowest range they and the leaf
/// name, and the freed bounds leave the refinements.
fn refined_under(facts: &Facts, base: Type, ps: &RefinementSet) -> Type {
    let read: Vec<(Refinement, Read)> = ps
        .iter()
        .map(|p| (p.clone(), read(facts, p.predicate.clone_preserving_ids())))
        .collect();
    let freed: Vec<bool> = read.iter().map(|(p, r)| freed_bound(p, r)).collect();
    let limit = read
        .iter()
        .zip(&freed)
        .filter(|(_, f)| **f)
        .filter_map(|((_, r), _)| match r {
            Read::Rest(q) => range_limit(q),
            Read::Settled(_) => None,
        })
        .min();
    let frees_floor = read
        .iter()
        .zip(&freed)
        .any(|((_, r), f)| *f && matches!(r, Read::Rest(q) if is_ge_zero(q)));
    let chain_limit = match &base {
        Type::Base(BaseType::Int) => Some(None),
        Type::UIntRange(m) => Some(Some(*m)),
        _ => None,
    };
    match (chain_limit, limit, frees_floor) {
        (Some(leaf), Some(n), true) => {
            let narrowed = Type::UIntRange(leaf.map_or(n, |m| m.min(n)));
            let kept: RefinementSet = read
                .into_iter()
                .zip(freed)
                .filter(|(_, f)| !f)
                .filter_map(|((p, r), _)| settled(p, r))
                .collect();
            Type::refined(narrowed, kept)
        }
        _ => {
            let kept: RefinementSet = read
                .into_iter()
                .filter_map(|(p, r)| settled(p, r))
                .collect();
            Type::refined(base, kept)
        }
    }
}

/// A materialized type read under `facts`, predicates about the binders around it: each
/// refinement layer by [`refined_under`], and a function's codomain under the facts read one
/// binder further out. Positions, fields and arms are read in turn, a dependent tuple's component
/// `𝑘` under the facts read `𝑘` binders further out. Every other type is kept as it is, which
/// reads it under no facts.
pub(super) fn under_facts(solver: &mut Solver, facts: &[Refinement], t: Type) -> Type {
    go(solver, &Facts::new(facts), t)
}

fn go(solver: &mut Solver, facts: &Facts, t: Type) -> Type {
    match t {
        Type::Refinement(base, ps) => {
            let base = go(solver, facts, *base);
            refined_under(facts, base, &ps)
        }
        Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            capabilities,
        } => {
            let domain = Box::new(go(solver, facts, *domain));
            let inner = facts.weakened(solver);
            let codomain = Box::new(go(solver, &inner, *codomain));
            Type::Fun {
                binder,
                fun_kind,
                domain,
                codomain,
                capabilities,
            }
        }
        Type::Tuple(ts) => Type::Tuple(ts.into_iter().map(|t| go(solver, facts, t)).collect()),
        Type::OpenTuple(ts) => {
            Type::OpenTuple(ts.into_iter().map(|t| go(solver, facts, t)).collect())
        }
        // Component `𝑘` stands under the `𝑘` components before it, so it reads the facts `𝑘`
        // crossings further out.
        Type::DepTuple(cs) => {
            let mut components = Vec::with_capacity(cs.len());
            let mut further: Option<Facts> = None;
            for (name, t) in cs {
                let at = further.as_ref().unwrap_or(facts);
                let next = at.weakened(solver);
                components.push((name, go(solver, at, t)));
                further = Some(next);
            }
            Type::DepTuple(components)
        }
        Type::Record(fs) => Type::Record(
            fs.into_iter()
                .map(|(n, t)| (n, go(solver, facts, t)))
                .collect(),
        ),
        Type::Variant(tags, openness) => Type::Variant(
            tags.into_iter()
                .map(|(k, t)| (k, go(solver, facts, t)))
                .collect(),
            openness,
        ),
        other => other,
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use super::under_facts;
    use crate::ccl::infer::solver::Solver;
    use crate::ccl::ops::{CompareKind, Lit};
    use crate::ccl::{BaseType, BinOpKind, Name, Refinement, Type, TypedExpr};

    /// The refinement `π𝑖 >= 0`, about the binder `𝑖` crossings out, spelled `binder`.
    fn binder_nonnegative(index: u32, binder: &str) -> Refinement {
        Refinement::born(Rc::new(TypedExpr::binop(
            TypedExpr::var(Name::pi_bound(index, &Name::raw(binder))),
            BinOpKind::Compare(CompareKind::GreaterOrEq),
            TypedExpr::lit(Lit::int(0)),
        )))
    }

    /// A dependent tuple's component `𝑘` reads the facts `𝑘` crossings further out: the fact
    /// about `x` settles `x`'s refinement in both components, and component 1's refinement about
    /// component 0 stays.
    #[test]
    fn dep_tuple_component_reads_facts_under_earlier_components() {
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let t = Type::DepTuple(vec![
            (
                Some(Name::raw("a")),
                Type::refined_one(int.clone(), binder_nonnegative(0, "x")),
            ),
            (
                Some(Name::raw("b")),
                Type::refined(
                    int.clone(),
                    [binder_nonnegative(1, "x"), binder_nonnegative(0, "a")]
                        .into_iter()
                        .collect(),
                ),
            ),
        ]);
        let read = under_facts(solver, &[binder_nonnegative(0, "x")], t);
        assert_eq!(
            read,
            Type::DepTuple(vec![
                (Some(Name::raw("a")), int.clone()),
                (
                    Some(Name::raw("b")),
                    Type::refined_one(int, binder_nonnegative(0, "a")),
                ),
            ])
        );
    }
}
