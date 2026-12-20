//! The splice: each write of a source cell, literal once inlining has run, preceded by the
//! maintenance of the views over the cell. The module docs of [`super`] state where it runs and
//! why.

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::ccl::place::{PlaceRoot, Projection, WriteKind};
use crate::ccl::provenance::{self, Located, Nature};
use crate::ccl::{Duplicate, Expr, Ids, Name, TypedBinding, TypedExprNode};

/// The label the nodes the splice mints are recorded under.
const LABEL: &str = "materialize.splice";

/// The maintenance of one source cell for one view: the functions an entry write, a whole
/// write and a removal call before the write, and an entry write and a removal after it.
struct Maintenance {
    cell: Name,
    put: Expr,
    whole: Expr,
    remove: Expr,
    put_after: Expr,
    remove_after: Expr,
}

/// The components of a maintenance binding, as [`parts`] reads them.
struct Parts<'e> {
    put: &'e Expr,
    whole: &'e Expr,
    remove: &'e Expr,
    put_after: &'e Expr,
    remove_after: &'e Expr,
    cell: Name,
}

thread_local! {
    /// While inlining runs, each hidden cell and the cells it is maintained from
    /// ([`Maintained`]).
    static MAINTAINED: std::cell::RefCell<HashMap<Name, Vec<Name>>> = Default::default();
}

/// The cells `hidden` is maintained from, while [`Maintained`] is entered: a write of one is a
/// write of `hidden` once the splice has run, so inlining moves no read of `hidden` past it.
pub(crate) fn maintained_from(hidden: &Name) -> Vec<Name> {
    MAINTAINED.with(|m| m.borrow().get(hidden).cloned().unwrap_or_default())
}

/// The hidden cells of a program and the cells each is maintained from, recorded for the
/// inlining that runs before the splice and cleared when dropped.
pub(crate) struct Maintained(());

impl Maintained {
    pub(crate) fn enter(expr: &Expr) -> Self {
        let cells: HashSet<Name> = if holds_maintenance(expr) {
            crate::ccl::place::root_cells(expr).into_keys().collect()
        } else {
            HashSet::new()
        };
        let splicer = Splicer {
            cells,
            maintained: BTreeSet::new(),
            active: Vec::new(),
            in_function: 0,
        };
        let mut sources: HashMap<Name, Vec<Name>> = HashMap::new();
        fn go(e: &Expr, sources: &mut HashMap<Name, Vec<Name>>) {
            if let TypedExprNode::Let {
                binding,
                bound_expr,
                ..
            } = &e.node
                && binding.name.is_maintenance()
            {
                let parts = parts(bound_expr);
                for hidden in [parts.put, parts.put_after]
                    .into_iter()
                    .flat_map(written_cells)
                {
                    sources.entry(hidden).or_default().push(parts.cell.clone());
                }
            }
            e.walk_children(|c| go(c, sources));
        }
        if !splicer.cells.is_empty() {
            go(expr, &mut sources);
        }
        MAINTAINED.with(|m| *m.borrow_mut() = sources);
        Maintained(())
    }
}

impl Drop for Maintained {
    fn drop(&mut self) {
        MAINTAINED.with(|m| m.borrow_mut().clear());
    }
}

/// Precede each write of a cell a materialized view reads with the view's maintenance, and drop
/// the maintenance bindings. A program with no materialized view is returned as it is.
pub(crate) fn splice(expr: Expr) -> Result<Expr, Located<String>> {
    if !holds_maintenance(&expr) {
        return Ok(expr);
    }
    let cells: HashSet<Name> = crate::ccl::place::root_cells(&expr).into_keys().collect();
    let mut splicer = Splicer {
        cells,
        maintained: BTreeSet::new(),
        active: Vec::new(),
        in_function: 0,
    };
    splicer.collect_maintained(&expr);
    Ok(splicer.go(expr)?.0)
}

fn holds_maintenance(e: &Expr) -> bool {
    match &e.node {
        TypedExprNode::Let { binding, .. } if binding.name.is_maintenance() => true,
        _ => e.any_child(holds_maintenance),
    }
}

struct Splicer {
    /// Every cell of the program.
    cells: HashSet<Name>,
    /// Every cell some view maintains.
    maintained: BTreeSet<Name>,
    /// The maintenance in scope, innermost last.
    active: Vec<Maintenance>,
    /// How many lambdas the walk is inside.
    in_function: usize,
}

impl Splicer {
    fn collect_maintained(&mut self, e: &Expr) {
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } = &e.node
            && binding.name.is_maintenance()
        {
            self.maintained.insert(parts(bound_expr).cell);
        }
        e.walk_children(|c| self.collect_maintained(c));
    }

    /// `e` spliced, and whether anything below it changed.
    fn go(&mut self, e: Expr) -> Result<(Expr, bool), Located<String>> {
        let mut e = e;
        match &mut e.node {
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } if binding.name.is_maintenance() => {
                let parts = parts(bound_expr);
                self.active.push(Maintenance {
                    cell: parts.cell,
                    put: parts.put.clone_preserving_ids(),
                    whole: parts.whole.clone_preserving_ids(),
                    remove: parts.remove.clone_preserving_ids(),
                    put_after: parts.put_after.clone_preserving_ids(),
                    remove_after: parts.remove_after.clone_preserving_ids(),
                });
                let body = std::mem::take(&mut **body);
                let out = self.go(body);
                self.active.pop();
                return Ok((out?.0, true));
            }
            TypedExprNode::ExprStmt { expr, body } => {
                if let TypedExprNode::MutWrite { place, .. } = &expr.node
                    && let PlaceRoot::Binding(cell) = &place.root
                    && self.maintained.contains(cell)
                {
                    let cell = cell.clone();
                    let at = expr.node_id();
                    let stmt = std::mem::take(&mut **expr);
                    let (rest, _) = self.go(std::mem::take(&mut **body))?;
                    return Ok((self.maintain(at, cell, stmt, rest)?, true));
                }
            }
            TypedExprNode::MutWrite { place, .. } => {
                if let PlaceRoot::Binding(cell) = &place.root
                    && self.maintained.contains(cell)
                {
                    // A write that is the value of its block, as the last statement of an arm
                    // is: `write; unit` denotes the same, and takes the statement path.
                    let cell = cell.clone();
                    let at = e.node_id();
                    let unit = {
                        let _g = provenance::enter(at, LABEL, Nature::Expansion);
                        crate::ccl::ccl_utils::unit_expr()
                    };
                    return Ok((self.maintain(at, cell, e, unit)?, true));
                }
            }
            TypedExprNode::Lambda { .. } => self.in_function += 1,
            _ => {}
        }
        let mut changed = false;
        let mut error = None;
        e.map_children(|child| {
            if error.is_some() {
                return child;
            }
            match self.go(child) {
                Ok((child, c)) => {
                    changed |= c;
                    child
                }
                Err(err) => {
                    error = Some(err);
                    Expr::default()
                }
            }
        });
        if matches!(e.node, TypedExprNode::Lambda { .. }) {
            self.in_function -= 1;
        }
        if let Some(err) = error {
            return Err(err);
        }
        if changed {
            e.absorb_children_capabilities();
        }
        Ok((e, changed))
    }

    /// `write; rest`, the write `stmt` of `cell`, preceded and followed by every maintenance of
    /// `cell` in scope: `let k = key in let v = value in put(k, v); …; cell[k] := v;
    /// put_after(k, v); …; rest`, or `let m = value in whole(m); …; cell := m; rest`.
    fn maintain(
        &mut self,
        at: provenance::NodeId,
        cell: Name,
        stmt: Expr,
        rest: Expr,
    ) -> Result<Expr, Located<String>> {
        let refuse = |why: String| Err(Located::new(why, at));
        if self.in_function > 0 {
            return refuse(format!(
                "a materialized view reads `{cell}`, and this write of it is inside a function \
                 the program keeps; materialization does not support it yet"
            ));
        }
        let of_cell: Vec<&Maintenance> = self.active.iter().filter(|m| m.cell == cell).collect();
        if of_cell.is_empty() {
            return refuse(format!(
                "a materialized view reads `{cell}`, and this write of it comes before the \
                 view's cells are declared, which is right below the last name the view's \
                 sums read; move the write below that name"
            ));
        }
        let _g = provenance::enter(at, LABEL, Nature::Expansion);
        let mut write = stmt;
        let TypedExprNode::MutWrite { place, value, kind } = &mut write.node else {
            unreachable!("the caller matched a write")
        };
        // A removal's value is `unit`, and its entry change is `⟨old ↦ ⊥⟩`.
        let removes = *kind == WriteKind::Remove;
        if place.reads_entry || place.path.len() > 1 {
            return refuse(format!(
                "a materialized view reads `{cell}`, and this write replaces part of an entry \
                 of it; materialization does not support it yet"
            ));
        }
        let written = Name::fresh("__view_written");
        // A mutable variable written as the value is read there: the binding holds the read.
        let written_read = Expr::var(written.clone()).with_ty(value.ty.read_value_type().clone());
        let mut binders: Vec<(Name, Expr)> = Vec::new();
        let mut calls: Vec<Expr> = Vec::new();
        let mut after: Vec<Expr> = Vec::new();
        match place.path.first_mut() {
            None => {
                for m in &of_cell {
                    calls.push(call(&m.whole, vec![written_read.duplicate()]));
                }
            }
            Some(Projection::Index(key)) => {
                let key_name = Name::fresh("__view_key");
                let key_read =
                    Expr::var(key_name.clone()).with_ty(key.ty.read_value_type().clone());
                for m in &of_cell {
                    let (before, following) = if removes {
                        (&m.remove, &m.remove_after)
                    } else {
                        (&m.put, &m.put_after)
                    };
                    let mut arguments = vec![key_read.duplicate()];
                    if !removes {
                        arguments.push(written_read.duplicate());
                    }
                    calls.push(call(
                        before,
                        arguments.iter().map(Expr::duplicate).collect(),
                    ));
                    let following = call(following, arguments);
                    // Maintenance after the write only where a part re-enters.
                    if !matches!(following.node, TypedExprNode::Lit(crate::ccl::Lit::Unit)) {
                        after.push(following);
                    }
                }
                let key_expr = std::mem::replace(&mut **key, key_read);
                binders.push((key_name, key_expr));
            }
            Some(Projection::Field { .. }) => {
                return refuse(format!(
                    "a materialized view reads `{cell}`, and this write replaces a field of it; \
                     materialization does not support it yet"
                ));
            }
        }
        if !removes {
            let value = std::mem::replace(&mut **value, written_read);
            binders.push((written, value));
        }
        let write = write.absorbing_children_capabilities();
        let mut out = rest;
        for call in after.into_iter().rev() {
            out = Expr::expr_stmt(call, out);
        }
        let mut out = Expr::expr_stmt(write, out);
        for call in calls.into_iter().rev() {
            out = Expr::expr_stmt(call, out);
        }
        for (name, bound) in binders.into_iter().rev() {
            let binding = TypedBinding::new_unannotated(name, crate::ccl::Occurrence::mint());
            out = let_in(binding, bound, out);
        }
        Ok(out)
    }
}

/// The body of a copy of `function`, its parameters bound to `arguments`.
fn call(function: &Expr, arguments: Vec<Expr>) -> Expr {
    let mut copy = function.duplicate();
    crate::ccl::scope::freshen_bound_names(&mut copy, Ids::Fresh);
    let TypedExprNode::Lambda { params, body } = copy.node else {
        unreachable!("a maintenance is a pair of lambdas")
    };
    assert_eq!(params.len(), arguments.len(), "a maintenance's arity");
    let body = params
        .into_iter()
        .zip(arguments)
        .fold(*body, |body, (param, argument)| {
            crate::ccl::inline::substitute_argument(body, param, argument)
        });
    // Inlining substituted the changes' bindings, which exposes tests the derivation knows.
    super::tidy::tidy(body)
}

/// `let binding = bound in body`.
fn let_in(mut binding: TypedBinding, bound: Expr, body: Expr) -> Expr {
    if matches!(binding.ty, crate::ccl::Type::Hole) {
        binding.ty = bound.ty.read_value_type().clone();
    }
    binding.user_annotation = None;
    let ty = body.ty.clone();
    Expr::new(TypedExprNode::Let {
        binding,
        bound_expr: Box::new(bound),
        body: Box::new(body),
    })
    .with_ty(ty)
    .absorbing_children_capabilities()
}

/// The `(put, whole, remove, put_after, remove_after, cell)` a maintenance binds: the functions
/// an entry write, a whole write and a removal call before the write, those an entry write and a
/// removal call after it, and the cell whose writes they maintain.
fn parts(bound: &Expr) -> Parts<'_> {
    let TypedExprNode::Tuple(parts) = &bound.node else {
        unreachable!("a maintenance binds a tuple")
    };
    let [put, whole, remove, put_after, remove_after, cell] = parts.as_slice() else {
        unreachable!("a maintenance binds six components")
    };
    let TypedExprNode::Var(cell) = &cell.node else {
        unreachable!("a maintenance names its cell")
    };
    Parts {
        put,
        whole,
        remove,
        put_after,
        remove_after,
        cell: cell.clone(),
    }
}

/// The cells `e` writes.
fn written_cells(e: &Expr) -> HashSet<Name> {
    fn go(e: &Expr, out: &mut HashSet<Name>) {
        if let TypedExprNode::MutWrite { place, .. } = &e.node
            && let PlaceRoot::Binding(name) = &place.root
        {
            out.insert(name.clone());
        }
        e.walk_children(|c| go(c, out));
    }
    let mut out = HashSet::new();
    go(e, &mut out);
    out
}
