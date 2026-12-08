//! A product's rows: the description of each value a product's type was joined from, read at
//! the product's paths (`src/ccl/design/type-inference.md`, "A product records its
//! contributions' descriptions").
//!
//! A **path** runs from a product's root through its positions and fields, and stops at every
//! type that is not a product. A refinement of the value at a path reads at the root through the
//! path: `__elem > 0` on field `a` reads `__elem.a > 0` at the root ([`lift`]). A **row** is one
//! contribution's whole description so read, a conjunction: its own refinements, its positions'
//! and fields' refinements, and the bounds of its range leaves. A product's rows read as their
//! disjunction.
//!
//! A merge restricts and combines rows ([`merge_rows`]): a positive merge keeps each side's rows
//! with every conjunct reading a path the merged product lacks counted as `True`, and appends
//! them; a negative merge pairs them. Rows compare by containment with each conjunct an atom
//! ([`rows_equiv`]). Materialization reads them beside the description the product's materialized
//! positions and fields already give ([`rows_refinements`]).
//!
//! The model is `formal/CclFormal/Formula.lean`, "Rows", and `formal/CclFormal/Merge.lean`,
//! "The rows of a product".

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::ccl::infer::solver::Solver;
use crate::ccl::infer::solver::compact::{CompactType, range_bound};
use crate::ccl::subst::Subst;
use crate::ccl::{
    BaseType, BinOpKind, Duplicate, FieldKey, Ids, LogicKind, Name, ProjKey, Refinement, Type,
    TypedExpr, TypedExprNode,
};

/// A path from a product's root through its positions and fields.
pub(crate) type Path = Vec<FieldKey>;

/// One contribution's description of a product, read at the product's paths: a conjunction.
pub(crate) type Row = Vec<Refinement>;

/// The path `e` reads the element `elem` refinements out at, where `e` is a chain of
/// projections from that element: `__elem` is the root, `__elem.a.0` the path `[a, 0]`.
fn as_path(e: &TypedExpr, elem: u32) -> Option<Path> {
    match &e.node {
        TypedExprNode::Var(n) if n.elem_index() == Some(elem) => Some(Vec::new()),
        TypedExprNode::Apply { function, argument } => match &function.node {
            TypedExprNode::Proj(key) => {
                let mut path = as_path(argument, elem)?;
                path.push(match key {
                    ProjKey::Index(i) => FieldKey::Index(*i),
                    ProjKey::Field(f) => FieldKey::Name(f.clone()),
                });
                Some(path)
            }
            _ => None,
        },
        _ => None,
    }
}

/// The paths at which `e` reads the element of the refinement whose predicate holds it: each
/// maximal chain of projections from the element, and the root where the element is read whole.
/// A type inside `e` reads that element one refinement further out, through its refinements'
/// predicates (`src/ccl/design/type-inference.md`, "A refinement's element is referenced by
/// index").
pub(crate) fn read_paths(e: &TypedExpr) -> Vec<Path> {
    let mut out = Vec::new();
    expr_reads(e, 0, &mut out);
    out
}

fn expr_reads(e: &TypedExpr, elem: u32, out: &mut Vec<Path>) {
    if let Some(path) = as_path(e, elem) {
        out.push(path);
        return;
    }
    e.walk_type_slots(|t| type_reads(t, elem + 1, out));
    e.walk_children(|c| expr_reads(c, elem, out));
}

fn type_reads(t: &Type, elem: u32, out: &mut Vec<Path>) {
    for r in t.refinements() {
        expr_reads(&r.predicate, elem, out);
    }
    t.walk_children(|c| type_reads(c, elem, out));
}

/// Whether every path `r` reads is one `keep` holds.
fn reads_only(r: &TypedExpr, keep: &dyn Fn(&[FieldKey]) -> bool) -> bool {
    read_paths(r).iter().all(|p| keep(p))
}

/// The operands of `e` if it is the connective `op`.
fn connective(e: &TypedExpr, op: LogicKind) -> Option<(&TypedExpr, &TypedExpr)> {
    match &e.node {
        TypedExprNode::BinOp {
            left,
            op: BinOpKind::BoolLogic(o),
            right,
            ..
        } if *o == op => Some((left, right)),
        _ => None,
    }
}

fn connect(a: TypedExpr, op: LogicKind, b: TypedExpr) -> TypedExpr {
    TypedExpr::binop(a, BinOpKind::BoolLogic(op), b).with_ty(Type::Base(BaseType::Bool))
}

/// `e` with every atom reading a path outside `keep` counted as `True`, read through `and` and
/// `or`; `None` where all of `e` counts as `True`. An `e` the restriction leaves whole is
/// returned as it is.
fn restrict(e: &Rc<TypedExpr>, keep: &dyn Fn(&[FieldKey]) -> bool) -> Option<Rc<TypedExpr>> {
    fn go(e: &TypedExpr, keep: &dyn Fn(&[FieldKey]) -> bool) -> Option<Result<(), TypedExpr>> {
        // `Ok(())` keeps `e` whole; `Err(t)` replaces it with `t`.
        if let Some((a, b)) = connective(e, LogicKind::And) {
            return match (go(a, keep), go(b, keep)) {
                (Some(Ok(())), Some(Ok(()))) => Some(Ok(())),
                (None, r) => Some(Err(rebuilt(b, r?))),
                (l, None) => Some(Err(rebuilt(a, l?))),
                (Some(l), Some(r)) => {
                    Some(Err(connect(rebuilt(a, l), LogicKind::And, rebuilt(b, r))))
                }
            };
        }
        if let Some((a, b)) = connective(e, LogicKind::Or) {
            return match (go(a, keep)?, go(b, keep)?) {
                (Ok(()), Ok(())) => Some(Ok(())),
                (l, r) => Some(Err(connect(rebuilt(a, l), LogicKind::Or, rebuilt(b, r)))),
            };
        }
        reads_only(e, keep).then_some(Ok(()))
    }
    fn rebuilt(e: &TypedExpr, r: Result<(), TypedExpr>) -> TypedExpr {
        match r {
            Ok(()) => e.duplicate(),
            Err(t) => t,
        }
    }
    let _f = crate::ccl::provenance::enter(
        e.node_id(),
        "infer.restrict_row",
        crate::ccl::provenance::Nature::Machinery,
    );
    match go(e, keep)? {
        Ok(()) => Some(Rc::clone(e)),
        Err(t) => Some(Rc::new(t)),
    }
}

/// `row` read through the paths of the product tree whose record slot holds `fields`. A
/// predicate reads a path its product lacks only where it projects a value that is no product;
/// restricting a row as it is recorded keeps every row reading only its product's own tree,
/// which a merge's restriction to the merged tree relies on ([`merge_rows`]).
pub(crate) fn within_tree(row: &Row, fields: &BTreeMap<FieldKey, CompactType>) -> Row {
    restrict_row(row, &|p| fields_have_path(fields, p))
}

/// `row` read through the paths `keep` holds, without duplicates.
fn restrict_row(row: &Row, keep: &dyn Fn(&[FieldKey]) -> bool) -> Row {
    let mut out: Row = Vec::with_capacity(row.len());
    for r in row {
        let Some(p) = restrict(&r.predicate, keep) else {
            continue;
        };
        let kept = if Rc::ptr_eq(&p, &r.predicate) {
            r.clone()
        } else {
            Refinement::born(p)
        };
        if !out.contains(&kept) {
            out.push(kept);
        }
    }
    out
}

/// Whether every conjunct of `r` is one of `of`'s: `of` implies `r`.
fn row_within(r: &Row, of: &Row) -> bool {
    r.iter().all(|c| of.contains(c))
}

/// The rows no other row is contained in. A row containing another implies it, so the
/// disjunction keeps its truth.
pub(crate) fn minimal_rows(rows: Vec<Row>) -> Vec<Row> {
    let mut out: Vec<Row> = Vec::with_capacity(rows.len());
    for r in rows {
        if out.iter().any(|kept| row_within(kept, &r)) {
            continue;
        }
        out.retain(|kept| !row_within(&r, kept));
        out.push(r);
    }
    out
}

/// The pairwise concatenations of two lists of rows: their conjunction.
fn conj_prod(a: &[Row], b: &[Row]) -> Vec<Row> {
    let mut out = Vec::with_capacity(a.len() * b.len());
    for x in a {
        for y in b {
            let mut row = x.clone();
            for c in y {
                if !row.contains(c) {
                    row.push(c.clone());
                }
            }
            out.push(row);
        }
    }
    out
}

/// The rows of a merge of two products. A positive merge keeps a value of either side, read at
/// the paths `keep` holds, the merged product's: each side's rows restricted to them, appended.
/// A negative merge keeps a value of both: the rows paired. A negative merge's tree holds both
/// sides', so it restricts nothing.
///
/// The model restricts each side's rows to the paths both its own tree and the merged tree hold
/// (`formal/CclFormal/Merge.lean`, "The rows of a product"). A side's rows read only its own
/// tree, so restricting to the merged tree alone restricts them alike.
pub(crate) fn merge_rows(
    pol: bool,
    keep: &dyn Fn(&[FieldKey]) -> bool,
    a: &[Row],
    b: &[Row],
) -> Vec<Row> {
    if pol {
        minimal_rows(
            a.iter()
                .chain(b)
                .map(|row| restrict_row(row, keep))
                .collect(),
        )
    } else {
        minimal_rows(conj_prod(a, b))
    }
}

/// Every row of `a` contains a row of `b`, each conjunct an atom: `a`'s disjunction implies
/// `b`'s.
fn rows_entail(a: &[Row], b: &[Row]) -> bool {
    a.iter().all(|h| b.iter().any(|d| row_within(d, h)))
}

/// Rows entail each other, each conjunct an atom.
pub(crate) fn rows_equiv(a: &[Row], b: &[Row]) -> bool {
    rows_entail(a, b) && rows_entail(b, a)
}

/// Whether `path` is a path of the product tree whose record slot holds `fields`: the root, or
/// a key of it followed by a path of that key's payload.
pub(crate) fn fields_have_path(
    fields: &BTreeMap<FieldKey, CompactType>,
    path: &[FieldKey],
) -> bool {
    match path.split_first() {
        None => true,
        Some((k, rest)) => fields.get(k).is_some_and(|ct| match &ct.rec {
            Some(record) => fields_have_path(&record.fields, rest),
            None => rest.is_empty(),
        }),
    }
}

/// `__elem` read through `path`, typed `ty`, the type of the value at the path: a read of the
/// element it replaces keeps its type. `node` builds each node: [`TypedExpr::new`] for a term
/// that reaches a tree, [`TypedExpr::throwaway`] for one that does not.
fn path_term(path: &[FieldKey], ty: Type, node: fn(TypedExprNode) -> TypedExpr) -> TypedExpr {
    path.iter()
        .fold(node(TypedExprNode::Var(Name::elem())), |at, k| {
            node(TypedExprNode::Apply {
                argument: Box::new(at),
                function: Box::new(node(TypedExprNode::Proj(match k {
                    FieldKey::Index(i) => ProjKey::Index(*i),
                    FieldKey::Name(n) => ProjKey::Field(n.clone()),
                }))),
            })
        })
        .with_ty(ty)
}

/// The type a read of `e`'s element carries, where one does.
fn elem_type(e: &TypedExpr) -> Option<Type> {
    if let TypedExprNode::Var(n) = &e.node
        && n.is_elem()
        && !matches!(e.ty, Type::Hole)
    {
        return Some(e.ty.clone());
    }
    let mut found = None;
    e.walk_children(|c| {
        if found.is_none() {
            found = elem_type(c);
        }
    });
    found
}

/// `r`, a refinement of the value at `path` stated `lower` crossings further in than the
/// product, read at the product's root: its element reads the root through `path`, and its
/// references to enclosing binders lose the `lower` crossings. A tuple's position `𝑘` is
/// compacted under the `𝑘` positions before it, as a dependent tuple's component is
/// (`weaken_pi_binders` in `compact_go`), which `lower` undoes.
pub(crate) fn lift(
    solver: &mut Solver,
    r: &Refinement,
    path: &[FieldKey],
    lower: u32,
) -> Refinement {
    if path.is_empty() && lower == 0 {
        return r.clone();
    }
    let key = (r.predicate_id(), path.to_vec(), lower);
    if let Some((_, lifted)) = solver.lifted_refinements.get(&key) {
        return lifted.clone();
    }
    let lifted = {
        let _f = crate::ccl::provenance::enter(
            r.predicate.node_id(),
            "infer.lift_to_path",
            crate::ccl::provenance::Nature::Machinery,
        );
        let ty = elem_type(&r.predicate).unwrap_or(Type::Hole);
        let at = Subst::discharge(Name::elem(), path_term(path, ty, TypedExpr::new))
            .apply_expr_in(solver, &r.predicate);
        let at = if lower == 0 {
            at
        } else {
            crate::ccl::subst::shift_pi_binders_in_expr(
                solver,
                &at,
                -i32::try_from(lower).expect("a tuple's width fits i32"),
            )
        };
        Refinement::born(Rc::new(at))
    };
    solver
        .lifted_refinements
        .insert(key, (Rc::clone(&r.predicate), lifted.clone()));
    lifted
}

/// [`lift`] at `lower` 0 for a comparison or a solver query, whose result reaches no tree. It
/// mints no id and records nothing: its nodes keep their origins' ids, as
/// [`normal_form_in`](crate::ccl::ccl_utils::normal_form_in)'s result does, and its path reads
/// are throwaway nodes. It stays out of the memo [`lift`] keeps, whose results reach trees.
pub(crate) fn lift_to_compare(
    solver: &mut Solver,
    r: &Refinement,
    path: &[FieldKey],
) -> Refinement {
    if path.is_empty() {
        return r.clone();
    }
    let ty = elem_type(&r.predicate).unwrap_or(Type::Hole);
    let at = Subst::discharge(Name::elem(), path_term(path, ty, TypedExpr::throwaway))
        .copying(Ids::Kept)
        .apply_expr_in(solver, &r.predicate);
    Refinement::born(Rc::new(at))
}

/// The bound of the range `0..𝑛` at `path`, read at the root. `anchor` names the minted
/// predicates where the solver has not built the range's bound yet ([`range_bound`]).
pub(crate) fn range_bound_at(
    solver: &mut Solver,
    n: u64,
    path: &[FieldKey],
    anchor: Option<crate::ccl::provenance::NodeId>,
) -> [Refinement; 2] {
    let [lo, hi] = range_bound(solver, n, anchor);
    [lift(solver, &lo, path, 0), lift(solver, &hi, path, 0)]
}

/// [`range_bound_at`] for a comparison or a solver query ([`lift_to_compare`]).
pub(crate) fn range_bound_to_compare(
    solver: &mut Solver,
    n: u64,
    path: &[FieldKey],
) -> [Refinement; 2] {
    let [lo, hi] = super::compact::range_bound_to_compare(n);
    [
        lift_to_compare(solver, &lo, path),
        lift_to_compare(solver, &hi, path),
    ]
}

/// The row a product's own compaction records: each position's and field's description read
/// at the product's paths. A position or field holding a variable contributes nothing: the
/// variable's bounds bring their own rows. `stands_for_a_variable` says which keys hold one.
/// `lowers` gives the crossings each key's payload was compacted under beyond the product's.
pub(crate) fn row_of_fields(
    solver: &mut Solver,
    fields: &BTreeMap<FieldKey, CompactType>,
    stands_for_a_variable: &dyn Fn(&FieldKey) -> bool,
    lowers: &dyn Fn(&FieldKey) -> u32,
) -> Row {
    let mut row: Row = Vec::new();
    let push = |row: &mut Row, r: Refinement| {
        if !row.contains(&r) {
            row.push(r);
        }
    };
    // Any predicate the product holds names the bounds of its range leaves.
    let anchor = fields.values().find_map(first_predicate);
    for (key, ct) in fields {
        if stands_for_a_variable(key) {
            continue;
        }
        let lower = lowers(key);
        let path = [key.clone()];
        for r in ct.refinements.iter().flat_map(|set| set.iter()) {
            let lifted = lift(solver, r, &path, lower);
            push(&mut row, lifted);
        }
        for a in &ct.atoms {
            if let crate::ccl::infer::solver::compact::AtomKey::UIntRange(n) = a {
                for b in range_bound_at(solver, *n, &path, anchor) {
                    push(&mut row, b);
                }
            }
        }
        if let Some(record) = &ct.rec {
            // A payload compacted directly from a product has one row; one that merged
            // several reads as their disjunction.
            let own: Vec<Refinement> = match record.rows.as_slice() {
                [only] => only.clone(),
                rows => rows_predicate(rows).into_iter().collect(),
            };
            for r in &own {
                let lifted = lift(solver, r, &path, lower);
                push(&mut row, lifted);
            }
        }
    }
    row
}

/// The node of some predicate `ct` holds, at it or below it.
fn first_predicate(ct: &CompactType) -> Option<crate::ccl::provenance::NodeId> {
    ct.refinements
        .iter()
        .flat_map(|set| set.iter())
        .next()
        .map(|r| r.predicate.node_id())
        .or_else(|| {
            ct.rec.as_ref().and_then(|record| {
                record
                    .rows
                    .iter()
                    .flatten()
                    .next()
                    .map(|r| r.predicate.node_id())
                    .or_else(|| record.fields.values().find_map(first_predicate))
            })
        })
}

/// Rows as one predicate, the `or` of each row's `and`; `None` for no rows or an empty row,
/// which hold of every value.
pub(crate) fn rows_predicate(rows: &[Row]) -> Option<Refinement> {
    if rows.is_empty() || rows.iter().any(Vec::is_empty) {
        return None;
    }
    if let [only] = rows
        && let [one] = only.as_slice()
    {
        return Some(one.clone());
    }
    let _f = crate::ccl::provenance::enter(
        rows[0][0].predicate.node_id(),
        "infer.rows_predicate",
        crate::ccl::provenance::Nature::Machinery,
    );
    let and = |row: &Row| {
        row.iter()
            .map(|c| c.predicate.duplicate())
            .reduce(|a, b| connect(a, LogicKind::And, b))
            .expect("a row read as a predicate is nonempty")
    };
    let either = rows
        .iter()
        .map(and)
        .reduce(|a, b| connect(a, LogicKind::Or, b))
        .expect("rows read as a predicate are nonempty");
    Some(Refinement::born(Rc::new(either)))
}

/// Whether `path` is a path of `ty`'s product tree: the root, or a position or field followed by
/// a path of its type. Paths stop at every type that is not a product.
fn type_has_path(ty: &Type, path: &[FieldKey]) -> bool {
    let Some((k, rest)) = path.split_first() else {
        return true;
    };
    match (ty.peel_refinements(), k) {
        (Type::Tuple(ts) | Type::OpenTuple(ts), FieldKey::Index(i)) => {
            ts.get(*i).is_some_and(|t| type_has_path(t, rest))
        }
        (Type::Record(fs), FieldKey::Name(n)) => fs
            .iter()
            .find(|(f, _)| f == n)
            .is_some_and(|(_, t)| type_has_path(t, rest)),
        _ => false,
    }
}

/// The description `ty`'s positions and fields give it, read at the root: every refinement in
/// its product tree, and the bound of each of its range leaves. A materialized product's
/// positions cross no binders, so nothing is lowered.
fn type_description(
    solver: &mut Solver,
    ty: &Type,
    path: &mut Path,
    anchor: Option<crate::ccl::provenance::NodeId>,
    out: &mut Vec<Refinement>,
) {
    for r in ty.refinements() {
        let lifted = lift(solver, r, path, 0);
        if !out.contains(&lifted) {
            out.push(lifted);
        }
    }
    match ty.peel_refinements() {
        Type::Tuple(ts) | Type::OpenTuple(ts) => {
            for (i, t) in ts.iter().enumerate() {
                path.push(FieldKey::Index(i));
                type_description(solver, t, path, anchor, out);
                path.pop();
            }
        }
        Type::Record(fs) => {
            for (n, t) in fs {
                path.push(FieldKey::Name(n.clone()));
                type_description(solver, t, path, anchor, out);
                path.pop();
            }
        }
        Type::UIntRange(n) => {
            for b in range_bound_at(solver, *n, path, anchor) {
                if !out.contains(&b) {
                    out.push(b);
                }
            }
        }
        _ => {}
    }
}

/// A predicate's disjunctive normal form: its disjuncts, each a list of atoms. `and` and `or`
/// are its connectives; every other predicate is an atom.
fn dnf(e: &TypedExpr) -> Vec<Vec<Refinement>> {
    if let Some((a, b)) = connective(e, LogicKind::And) {
        return conj_prod(&dnf(a), &dnf(b));
    }
    if let Some((a, b)) = connective(e, LogicKind::Or) {
        let mut out = dnf(a);
        out.extend(dnf(b));
        return out;
    }
    vec![vec![Refinement::born(Rc::new(e.clone_preserving_ids()))]]
}

/// A conjunction's disjunctive normal form.
fn dnf_all<'a>(ps: impl IntoIterator<Item = &'a TypedExpr>) -> Vec<Vec<Refinement>> {
    ps.into_iter()
        .fold(vec![Vec::new()], |acc, p| conj_prod(&acc, &dnf(p)))
}

/// Whether `held` entails `rows` whatever truth its atoms take: each disjunct of `held`
/// contains a disjunct of `rows`. The connectives are monotone, so this is propositional
/// entailment exactly.
fn prop_entails(held: &[Refinement], rows: &[Row]) -> bool {
    let demanded: Vec<Vec<Refinement>> = rows
        .iter()
        .flat_map(|row| dnf_all(row.iter().map(|r| &*r.predicate)))
        .collect();
    dnf_all(held.iter().map(|r| &*r.predicate))
        .iter()
        .all(|h| demanded.iter().any(|d| row_within(d, h)))
}

/// The refinements a product's rows give it beside the description its materialized positions
/// and fields give (`bare`): the rows read through `bare`'s paths, without the conjuncts that
/// description already holds. None where a row is left holding nothing, or where the
/// description already entails the rows; one row's conjuncts where one row is left; and
/// otherwise the rows' disjunction (`formal/CclFormal/Formula.lean`, `rowsRefinements`).
pub(crate) fn rows_refinements(solver: &mut Solver, bare: &Type, rows: &[Row]) -> Vec<Refinement> {
    let anchor = rows.iter().flatten().next().map(|r| r.predicate.node_id());
    let mut described = Vec::new();
    type_description(solver, bare, &mut Vec::new(), anchor, &mut described);
    let keep = |p: &[FieldKey]| type_has_path(bare, p);
    let restricted: Vec<Row> = rows
        .iter()
        .map(|row| {
            restrict_row(row, &keep)
                .into_iter()
                .filter(|c| !described.contains(c))
                .collect()
        })
        .collect();
    let rows = minimal_rows(restricted);
    if rows.is_empty() || rows.iter().any(Vec::is_empty) || prop_entails(&described, &rows) {
        return Vec::new();
    }
    match rows.as_slice() {
        [only] => only.clone(),
        _ => rows_predicate(&rows).into_iter().collect(),
    }
}
