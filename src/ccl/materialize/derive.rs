//! The derivation, on the typed tree after inlining: each materialized view's body is split into
//! parts kept in hidden cells and a residual that reads them, and the maintenance of each source
//! cell is bound under [`Name::maintenance`] for the splice. The module docs of [`super`] state
//! the rules this applies.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::ViewDecl;
use super::derivative;
use super::derivative::{
    At, Bindings, Delta, Derive, EntryChange, LookupSite, Reads, Recompute, Shared, Side, arith,
    construct_name, copy, count_view, lookup_sites,
};
use crate::ccl::nominal::NominalDecl;
use crate::ccl::ops::ArithmeticKind;
use crate::ccl::provenance::{self, Located, NodeId};
use crate::ccl::site::Site;
use crate::ccl::{
    Duplicate, Expr, FunBinder, FunKind, Name, StorageKind, Type, TypeKind, TypedBinding,
    TypedExprNode, typed,
};
use crate::chl_parser::places::{Place, PlaceKind};

/// The label the nodes the derivation mints are recorded under.
const LABEL: &str = "materialize.derive";

/// A view's binder, resolved before inference from the `let` lowering recorded.
#[derive(Clone)]
pub(crate) struct ViewBinder {
    name: Name,
    view: ViewDecl,
}

impl ViewBinder {
    /// The binder of each view in `decls`, in `expr` before inference, whose nodes are those
    /// lowering made.
    pub(crate) fn resolve(expr: &Expr, decls: &[ViewDecl]) -> Vec<ViewBinder> {
        fn go(e: &Expr, decls: &[ViewDecl], out: &mut Vec<ViewBinder>) {
            if let TypedExprNode::Let { binding, .. } = &e.node
                && let Some(view) = decls.iter().find(|v| v.def == e.node_id())
            {
                out.push(ViewBinder {
                    name: binding.name.clone(),
                    view: view.clone(),
                });
            }
            e.walk_children(|c| go(c, decls, out));
        }
        let mut out = Vec::new();
        if !decls.is_empty() {
            go(expr, decls, &mut out);
        }
        assert_eq!(
            out.len(),
            decls.len(),
            "each materialized view's `let` reaches inference with the node lowering made"
        );
        out
    }
}

/// The materialized views of a program, as inference left their bindings.
pub(crate) struct Views {
    found: Vec<(Name, ViewDecl)>,
}

impl Views {
    /// All bindings of each view a program calls, including every specialization.
    pub(crate) fn find(expr: &Expr, binders: &[ViewBinder]) -> Views {
        fn go(e: &Expr, binders: &[ViewBinder], found: &mut Vec<(Name, ViewDecl)>) {
            if let TypedExprNode::Let { binding, .. } = &e.node
                && let Some(view) = binders
                    .iter()
                    .find(|v| v.name == binding.name || binding.name.mono_source() == Some(&v.name))
            {
                found.push((binding.name.clone(), view.view.clone()));
            }
            e.walk_children(|c| go(c, binders, found));
        }
        let mut found = Vec::new();
        if !binders.is_empty() {
            go(expr, binders, &mut found);
        }
        Views { found }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.found.is_empty()
    }

    /// What the inlining before the derivation needs: it keeps each view's binding and its
    /// calls, since the derivation runs on the view's term (`src/ccl/design/incremental.md`,
    /// "Moving the derivation after inference").
    pub(crate) fn inlining(&self) -> super::ViewInlining {
        super::ViewInlining {
            kept: self.found.iter().map(|(n, _)| n.clone()).collect(),
            maintained: HashMap::new(),
        }
    }
}

/// A root cell: its history type, its initializer and its site.
struct Cell {
    history: Type,
    init: Expr,
    site: Option<Rc<Site>>,
}

/// A part of a view's body kept in a hidden cell.
struct Stored {
    /// The part, as it stands in the body.
    expr: Expr,
    /// The `let`s of the body in scope where it stands, outermost first.
    scope: Vec<(TypedBinding, Expr)>,
    /// The source cells it reads, each of which maintains it.
    cells: Vec<Name>,
    hidden: Name,
    history: Type,
    /// The group count the part's change reads, a hidden cell and its history type.
    count: Option<(Name, Type)>,
    /// Whether the part is a group count, which is written after the parts that read it.
    is_count: bool,
    /// The members' values by group and position that an aggregate of the part reads, a
    /// hidden cell and its history type: the state of `Max` and `Min`.
    members: Option<(Name, Type)>,
    /// The cells whose writes reach the part through lookups, each with the indexes that hold
    /// the positions a write reaches (`src/ccl/design/incremental.md`, "Re-entry").
    reentries: Vec<Reentry>,
}

/// A cell `cell` a part reads only by lookups at keys that positions of other cells compute. A
/// write of `cell` at `𝑠` re-enters the part's maintenance for each source position `𝑟` an index
/// holds for `𝑠`: the removal of `𝑟`'s entry before the write and its insertion after it.
struct Reentry {
    cell: Name,
    /// Each index: the source cell whose positions it holds, its hidden cell and history type.
    indexes: Vec<(Name, Name, Type)>,
}

/// Each source and key supplies one index, however many times a part reads it.
fn add_index(shared: &Shared, site: LookupSite, indexes: &mut Vec<(Name, Name, Type)>) {
    let position_ty = shared
        .position_ty(&site.source)
        .expect("a lookup site's source is a map");
    let (index, history) = shared.index(&site.source, &site.key, &position_ty);
    if !indexes.iter().any(|(_, i, _)| *i == index) {
        indexes.push((site.source, index, history));
    }
}

impl Stored {
    /// The re-entry of the part for writes of `cell`, if any.
    fn reentry(&self, cell: &Name) -> Option<&Reentry> {
        self.reentries.iter().find(|r| &r.cell == cell)
    }
}

/// What a part kept in a hidden cell needs: the hidden cell's history type, the group count
/// and the members its changes read, and the lookups through which a write of another cell
/// re-enters its maintenance.
struct Maintainable {
    history: Type,
    count: Option<(Name, Type)>,
    members: Option<(Name, Type)>,
    reentries: Vec<(Name, Vec<LookupSite>)>,
}

/// Rewrite each view of `expr`, the program after the first inlining.
pub(crate) fn derive(
    expr: Expr,
    views: &Views,
    option: Option<&Rc<NominalDecl>>,
    declared: &crate::ccl::transact_phase::entry_accesses::DeclaredReads,
) -> Result<Expr, super::Refusal> {
    if views.is_empty() {
        return Ok(expr);
    }
    let option = option.expect("a program that declares a view links `std`'s `Option`");
    let _g = provenance::enter(expr.node_id(), LABEL, provenance::Nature::Expansion);
    let mut chain = Vec::new();
    root_chain(&expr, &mut chain);
    let mut cells = HashMap::new();
    for e in &chain {
        if let TypedExprNode::MutDecl {
            storage: StorageKind::Cell,
            binding,
            init,
            ..
        } = &e.node
        {
            cells.insert(
                binding.name.clone(),
                Cell {
                    history: binding.ty.clone(),
                    init: (**init).duplicate(),
                    site: binding.site.clone(),
                },
            );
        }
    }
    let position = |name: &Name| {
        chain.iter().rposition(|e| match &e.node {
            TypedExprNode::Let { binding, .. } | TypedExprNode::MutDecl { binding, .. } => {
                &binding.name == name
            }
            _ => false,
        })
    };
    let view_names: HashSet<Name> = views.found.iter().map(|(n, _)| n.clone()).collect();
    let mut insertions: Vec<(NodeId, Vec<Insertion>)> = Vec::new();
    let mut residuals: HashMap<NodeId, Expr> = HashMap::new();
    let mut declarations = HashMap::<NodeId, NodeId>::new();
    let mut bodies = HashMap::new();
    for (name, view) in &views.found {
        let at = position(name).expect("a view is bound on the root chain");
        let TypedExprNode::Let { bound_expr, .. } = &chain[at].node else {
            unreachable!("a view is bound by a `let`")
        };
        let TypedExprNode::Lambda { body, .. } = &bound_expr.node else {
            unreachable!("a `def` binds a lambda")
        };
        // A helper may capture another cell, or another view, without that dependency
        // being visible in the declaration. A single-source replay has no snapshot of it.
        if view.deferred {
            let free = crate::ccl::ccl_utils::free_names(body);
            if free.iter().any(|n| {
                view_names.contains(n)
                    || cells.get(n).is_some_and(|cell| {
                        !cell.site.as_ref().is_some_and(|site| {
                            site.place.kind == PlaceKind::View
                                && site.place.bindings.last() == Some(&view.name)
                                && site.place.index == 0
                        })
                    })
            }) {
                return Err(super::Refusal {
                    error: Located::new(
                        "a deferred view may read only its declared source, including inside helpers".to_owned(),
                        body.node_id(),
                    ),
                    definition: view.def,
                });
            }
        }
        bodies.insert(name.clone(), (chain[at].node_id(), body.capabilities.set()));
        // A view takes no parameters or type arguments. Inference can specialize it
        // at several calls, but each binding reads the same maintained value.
        if let Some(first) = declarations.get(&view.def) {
            residuals.insert(chain[at].node_id(), residuals[first].duplicate());
            continue;
        }
        declarations.insert(view.def, chain[at].node_id());
        let mut shared = Shared {
            view: view.name.clone(),
            histories: cells
                .iter()
                .map(|(n, c)| (n.clone(), c.history.clone()))
                .collect(),
            indexes: Default::default(),
            overs: Default::default(),
            counts: Default::default(),
        };
        let mut selection = Selection {
            shared: &mut shared,
            cells: &mut cells,
            views: &view_names,
            option,
            view,
            view_node: chain[at].node_id(),
            stored: Vec::new(),
            scope: Vec::new(),
            params: Vec::new(),
            parts: RefCell::default(),
            root: body.node_id(),
            body,
        };
        let mut residual = (**body).duplicate();
        let refusal = |error| super::Refusal {
            error,
            definition: view.def,
        };
        selection.result(&mut residual).map_err(refusal)?;
        let mut stored = std::mem::take(&mut selection.stored);
        if stored.is_empty() {
            return Err(refusal(Located::new(
                format!(
                    "the materialized view `{}` reads no cell, so there is nothing to maintain",
                    view.name
                ),
                chain[at].node_id(),
            )));
        }
        let mut image_counts = Vec::new();
        // Each count of an image membership is a view of the cells its definition reads.
        for count in selection.shared.counts.borrow().iter() {
            let mut read: Vec<Name> = crate::ccl::ccl_utils::free_names(&count.definition)
                .into_iter()
                .filter(|n| selection.cells.contains_key(n))
                .collect();
            read.sort();
            read.dedup();
            let mut reentries = Vec::new();
            for cell in &read {
                if let Some(sites) = selection.reentry(&count.definition, cell, &read) {
                    let mut indexes = Vec::new();
                    for site in sites {
                        add_index(selection.shared, site, &mut indexes);
                    }
                    reentries.push(Reentry {
                        cell: cell.clone(),
                        indexes,
                    });
                }
            }
            image_counts.push(Stored {
                expr: count.definition.duplicate(),
                scope: Vec::new(),
                cells: read,
                hidden: count.hidden.clone(),
                history: count.history.clone(),
                count: Some((count.hidden.clone(), count.history.clone())),
                is_count: true,
                members: None,
                reentries,
            });
        }
        // Each index, and the count of its keys, is a view of the cell whose positions it holds.
        for index in shared.indexes.borrow().iter() {
            let history = &cells[&index.source].history;
            let Some((domain, _, _)) = history.history_parts() else {
                unreachable!("a cell's binder is a history")
            };
            let Some(key_ty) = index
                .history
                .read_value_type()
                .peel_refinements()
                .sum()
                .and_then(|w| match w.first()?.type_kind() {
                    TypeKind::LosslessSubtypesOf(k) => Some(*k),
                    _ => None,
                })
            else {
                unreachable!("an index is a map")
            };
            let int = Type::Base(crate::ccl::BaseType::Int);
            let count = (
                Name::fresh(format!("{}_count", index.hidden.base())),
                Type::mutable(domain.clone(), Type::map_of(key_ty, int)),
            );
            let Some(group_ty) = index
                .history
                .read_value_type()
                .peel_refinements()
                .codomain()
            else {
                unreachable!("an index is a map of maps")
            };
            stored.push(Stored {
                expr: index.definition(
                    history,
                    |group| typed::boxed(group, group_ty),
                    index.history.read_value_type(),
                ),
                scope: Vec::new(),
                cells: vec![index.source.clone()],
                hidden: index.hidden.clone(),
                history: index.history.clone(),
                count: Some(count.clone()),
                is_count: false,
                members: None,
                reentries: Vec::new(),
            });
            stored.push(Stored {
                expr: index.definition(
                    history,
                    |group| typed::aggregate(crate::ccl::AggregateKind::Sum, group),
                    count.1.read_value_type(),
                ),
                scope: Vec::new(),
                cells: vec![index.source.clone()],
                hidden: count.0.clone(),
                history: count.1.clone(),
                count: Some(count),
                is_count: true,
                members: None,
                reentries: Vec::new(),
            });
        }
        stored.extend(image_counts);
        let (seeds, after) = seeds(&stored, &cells, &chain);
        if after >= at {
            unreachable!("a view's seeds read only names bound above the view");
        }
        let mut decls = Vec::new();
        for (index, (kept, seed)) in stored.iter().zip(seeds).enumerate() {
            decls.push(Insertion::Hidden {
                name: kept.hidden.clone(),
                history: kept.history.clone(),
                seed,
                site: hidden_site(&cells[&kept.cells[0]], view, &kept.cells[0], index),
            });
        }
        let mut sources: Vec<&Name> = stored.iter().flat_map(|s| &s.cells).collect();
        sources.sort();
        sources.dedup();
        for cell in sources {
            let parts: Vec<&Stored> = stored.iter().filter(|s| s.cells.contains(cell)).collect();
            let mut loops = 0;
            let site = || {
                loops += 1;
                reentry_site(&cells[cell], view, cell, loops)
            };
            let site = RefCell::new(site);
            decls.push(Insertion::Maintenance(maintenance(
                cell,
                &cells,
                &parts,
                option,
                &shared,
                &|| (site.borrow_mut())(),
            )));
        }
        match insertions
            .iter_mut()
            .find(|(n, _)| *n == chain[after].node_id())
        {
            Some((_, existing)) => existing.extend(decls),
            None => insertions.push((chain[after].node_id(), decls)),
        }
        residuals.insert(chain[at].node_id(), drop_unread_cells(residual));
    }
    // Calls still state the original body's reads. Restate the reads that body
    // accounted for before inlining the replacement, preserving extra clauses.
    let mut expr = expr;
    fn restate(
        e: &mut Expr,
        bodies: &HashMap<Name, (NodeId, crate::ccl::capabilities::CapabilitySet)>,
        residuals: &HashMap<NodeId, Expr>,
        declared: &crate::ccl::transact_phase::entry_accesses::DeclaredReads,
    ) -> Result<bool, super::Refusal> {
        // Specializations share a result. Resolve a request through the residual's actual
        // read, never by the spelling or declaration order of generated cells.
        let id = e.node_id();
        if let TypedExprNode::Apply { argument, function } = &mut e.node
            && matches!(
                function.node,
                TypedExprNode::Builtin(crate::ccl::Builtin::ViewChanges)
            )
        {
            let TypedExprNode::Var(name) = &argument.node else {
                unreachable!("a change request names a declaration")
            };
            let (definition, _) = &bodies[name];
            let result = &residuals[definition];
            if let TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } = &result.node
                && matches!(&body.node,TypedExprNode::Var(read) if *read==binding.name)
                && let Some(cell) = cell_read(binding, bound_expr)
            {
                argument.node = TypedExprNode::Var(cell.clone());
                argument.ty = bound_expr.ty.clone();
                function.node = TypedExprNode::Builtin(crate::ccl::Builtin::MapTransitions);
                function.ty = Type::fun(argument.ty.clone(), e.ty.clone());
                return Ok(true);
            }
            return Err(super::Refusal {
                definition: *definition,
                error: Located::new(
                    "a transition feed requires a stored map result".to_owned(),
                    id,
                ),
            });
        }
        let mut changed = false;
        if let TypedExprNode::Apply { function, .. } = &e.node
            && let TypedExprNode::Var(name) = &function.node
            && let Some((id, original)) = bodies.get(name)
        {
            let mut own = e.own_capabilities.set();
            own.requires.retain(|r| {
                !(r.reads_cell()
                    && r.footprint().is_some_and(|region| {
                        region.path.is_empty()
                            && region.binding().is_some_and(|n| !declared.protects(n))
                    })
                    && original.requires.contains(r))
            });
            e.own_capabilities = crate::ccl::capabilities::of_parts(&[
                &crate::ccl::capabilities::Capabilities::known(own),
                &residuals[id].capabilities,
            ]);
            changed = true;
        }
        let mut result = Ok(());
        e.walk_children_mut(|child| {
            if result.is_ok() {
                result = restate(child, bodies, residuals, declared).map(|did| changed |= did);
            }
        });
        result?;
        if changed {
            e.absorb_children_capabilities();
        }
        Ok(changed)
    }
    restate(&mut expr, &bodies, &residuals, declared)?;
    Ok(rebuild(expr, &mut insertions, &mut residuals))
}

/// The statements of the root chain, outermost first.
fn root_chain<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
    out.push(e);
    match &e.node {
        TypedExprNode::Let { body, .. }
        | TypedExprNode::MutDecl { body, .. }
        | TypedExprNode::LetRec { body, .. }
        | TypedExprNode::ExprStmt { body, .. } => root_chain(body, out),
        _ => {}
    }
}

/// The site of a view's hidden cell: a place in the view's binding, spelled by the source cell
/// (`src/ccl/design/mutability.md`, "Reloading a view").
fn hidden_site(source: &Cell, view: &ViewDecl, cell: &Name, index: usize) -> Rc<Site> {
    let module = source
        .site
        .as_ref()
        .map(|s| s.place.module.clone())
        .unwrap_or_else(|| std::sync::Arc::from([]));
    Site::written(Place {
        module,
        bindings: std::sync::Arc::from([view.name.clone()]),
        kind: PlaceKind::View,
        spelling: cell.base().into(),
        index: index as u32,
    })
}

/// The site of a re-entry loop in the maintenance of writes of `cell`: a `for` place in the
/// view's binding, spelled by the cell.
fn reentry_site(source: &Cell, view: &ViewDecl, cell: &Name, index: usize) -> Rc<Site> {
    let module = source
        .site
        .as_ref()
        .map(|s| s.place.module.clone())
        .unwrap_or_else(|| std::sync::Arc::from([]));
    Site::written(Place {
        module,
        bindings: std::sync::Arc::from([view.name.clone()]),
        kind: PlaceKind::For,
        spelling: cell.base().into(),
        index: index as u32,
    })
}

/// The key and value types `K` and `V` of a cell of history type `Mut(Map(K, V))`, when `V` does
/// not depend on the key.
fn map_parts(history: &Type) -> Option<(Type, Type)> {
    map_value_parts(history.mut_value_type()?)
}

/// The key and value types `K` and `V` of `Map(K, V)`, when `V` does not depend on the key.
pub(crate) fn map_value_parts(map: &Type) -> Option<(Type, Type)> {
    let Type::Fun {
        fun_kind: FunKind::Data(Some(witnesses)),
        codomain,
        binder,
        ..
    } = map.peel_refinements()
    else {
        return None;
    };
    let [witness] = witnesses.as_slice() else {
        return None;
    };
    let TypeKind::LosslessSubtypesOf(key) = witness.type_kind() else {
        return None;
    };
    let dependent = match binder {
        FunBinder::Whole(name) => crate::ccl::subst::type_free_vars(codomain).contains(name),
        _ => false,
    };
    (!dependent).then(|| (*key, (**codomain).clone()))
}

/// The choice of what a view keeps in hidden cells (`src/ccl/design/incremental.md`, "The state
/// rule"). A part of the body that reads one cell is kept whole when its derivative under an
/// entry write of the cell needs no stored state but its own, and otherwise its children are
/// chosen among. What is not kept is the residual, which a call computes from the hidden cells.
struct Selection<'a> {
    shared: &'a mut Shared,
    cells: &'a mut HashMap<Name, Cell>,
    /// The binders of the program's views: a call of one reads state no derivative here
    /// follows, so a part that calls one is not kept.
    views: &'a HashSet<Name>,
    option: &'a Rc<NominalDecl>,
    view: &'a ViewDecl,
    view_node: NodeId,
    stored: Vec<Stored>,
    scope: Vec<(TypedBinding, Expr)>,
    /// The parameters of the lambdas around the node selected: a part that reads one is not
    /// a value of the sources alone.
    params: Vec<Name>,
    /// Each `let` of the view's body a derivative went through, and whether its change was a
    /// recompute under some write: a refusal names the bindings that derive.
    parts: RefCell<Vec<(Name, Name, bool)>>,
    /// The current result component. Its type can hide the positions of a collection,
    /// while an intermediate collection needs its consumers' types transported
    /// (`src/ccl/design/incremental.md`, "The state rule", rule 2).
    root: NodeId,
    /// The view's body as written, whose own bindings a refusal names.
    body: &'a Expr,
}

impl Selection<'_> {
    fn refuse(&self, at: NodeId, what: &str) -> Located<String> {
        Located::new(
            format!(
                "the materialized view `{}` {what}; materialization does not support it yet",
                self.view.name
            ),
            at,
        )
    }

    /// The bindings of the view's body that derive under a write of `cell` and those that do
    /// not, as a refusal states them: only the body's own bindings, which the program names.
    fn derived_parts(&self, cell: &Name) -> String {
        let parts = self.parts.borrow();
        let spine = spine_bindings(self.body);
        let named = |refused: bool| -> Vec<String> {
            spine
                .iter()
                .filter(|n| {
                    parts
                        .iter()
                        .any(|(c, p, r)| c == cell && p == *n && *r == refused)
                })
                .map(|n| format!("`{}`", n.base()))
                .collect()
        };
        let (derive, not) = (named(false), named(true));
        if derive.is_empty() && not.is_empty() {
            return String::new();
        }
        let list = |names: &[String]| match names {
            [] => "none".to_owned(),
            [one] => one.clone(),
            [init @ .., last] => format!("{} and {last}", init.join(", ")),
        };
        format!(
            "; under a write of `{}`, of the view's bindings {} derive{} and {} {}",
            cell.base(),
            list(&derive),
            if derive.len() == 1 { "s" } else { "" },
            list(&not),
            if not.len() == 1 { "does not" } else { "do not" },
        )
    }

    /// The source cells and views `e` reads, through the `let`s in scope.
    fn cells_read(&self, e: &Expr) -> Vec<Name> {
        let mut out = Vec::new();
        let mut pending: Vec<Name> = crate::ccl::ccl_utils::free_names(e).into_iter().collect();
        let mut seen = HashSet::new();
        while let Some(name) = pending.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            if self.cells.contains_key(&name) || self.views.contains(&name) {
                out.push(name);
            } else if let Some((binding, bound)) =
                self.scope.iter().rev().find(|(b, _)| b.name == name)
            {
                match cell_read(binding, bound) {
                    Some(cell) if self.cells.contains_key(cell) => out.push(cell.clone()),
                    _ => pending.extend(crate::ccl::ccl_utils::free_names(bound)),
                }
            }
        }
        out.sort();
        out.dedup();
        out
    }

    /// A closed product's components are results over the bindings they read. An inner
    /// collection may still carry positions that its consumer's type reads.
    fn result(&mut self, e: &mut Expr) -> Result<(), Located<String>> {
        let mut tail = &*e;
        let mut scope = Vec::new();
        while let TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } = &tail.node
        {
            if matches!(&body.node, TypedExprNode::Var(v) if v == &binding.name) {
                tail = bound_expr;
            } else {
                scope.push((binding, bound_expr));
                tail = body;
            }
        }
        if matches!(
            tail.node,
            TypedExprNode::Record(_) | TypedExprNode::Tuple(_)
        ) && crate::ccl::subst::type_free_vars(&e.ty).is_empty()
        {
            let mut product = tail.duplicate().with_ty(e.ty.clone());
            let scope: Vec<_> = scope
                .into_iter()
                .map(|(binding, bound)| (binding.duplicate(), (**bound).duplicate()))
                .collect();
            let mut component = |field: &mut Expr, ty: &Type| {
                // The declared result hides a boxed collection's positions. Bind each
                // component at that same type before closing it over its inputs.
                let name = Name::fresh("__view_component");
                let bound = typed::let_at(
                    &name,
                    ty.clone(),
                    std::mem::take(field),
                    typed::var(&name, ty.clone()),
                );
                *field = under_scope(&scope, bound, &|_, read| read.duplicate());
                self.result(field)
            };
            match (&mut product.node, &product.ty) {
                (TypedExprNode::Record(fields), Type::Record(types)) => {
                    for field in fields {
                        let (_, ty) = types
                            .iter()
                            .find(|(label, _)| label == field.label)
                            .expect("a result record declares its fields");
                        component(&mut field.value, ty)?;
                    }
                }
                (TypedExprNode::Tuple(fields), Type::Tuple(types)) => {
                    for (field, ty) in fields.iter_mut().zip(types) {
                        component(field, ty)?;
                    }
                }
                _ => unreachable!("a product result has a product type"),
            }
            *e = product.absorbing_children_capabilities();
            return Ok(());
        }
        if let Some(next) = self.intermediate(e)? {
            *e = next;
            return self.result(e);
        }
        self.root = e.node_id();
        self.select(e, None)
    }

    /// A group or dependent generator read by position inside a grouping can supply
    /// its entries from a hidden map. Each write to it maintains its consumer in turn.
    fn intermediate(&mut self, e: &Expr) -> Result<Option<Expr>, Located<String>> {
        fn consumes(e: &Expr, name: &Name) -> bool {
            matches!(&e.node, TypedExprNode::Lambda { params, .. }
                if params.iter().any(|p| p.ty.refinements().iter().any(|r|
                    r.membership_collection().is_some_and(|image| crate::ccl::ccl_utils::is_free(name, image)))))
                || e.any_child(|c| consumes(c, name))
        }
        // Only a producer on the path to the result needs state. A later unused
        // binding can also group the producer, without ever observing a change.
        let mut chain = Vec::new();
        let mut tail = e;
        while let TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } = &tail.node
        {
            if matches!(&body.node, TypedExprNode::Var(v) if v == &binding.name) {
                tail = bound_expr;
            } else {
                chain.push((&binding.name, bound_expr));
                tail = body;
            }
        }
        let mut needed = crate::ccl::ccl_utils::free_names(tail);
        for (name, definition) in chain.into_iter().rev() {
            if needed.contains(name) {
                needed.extend(crate::ccl::ccl_utils::free_names(definition));
            }
        }
        let mut tail = e;
        let mut scope = Vec::new();
        while let TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } = &tail.node
        {
            if matches!(&body.node, TypedExprNode::Var(v) if v == &binding.name) {
                tail = bound_expr;
                continue;
            }
            if let Type::Fun {
                domain,
                codomain,
                fun_kind: FunKind::Data(None),
                ..
            } = binding.ty.peel_refinements()
                && !crate::ccl::subst::is_dependent(&binding.ty)
                && needed.contains(&binding.name)
                && consumes(body, &binding.name)
            {
                let (definition, ty, projection) = if let [membership] = domain.refinements()
                    && membership.is_collection_membership()
                {
                    (
                        (**bound_expr).duplicate(),
                        Type::map_of(domain.peel_refinements().clone(), (**codomain).clone()),
                        None,
                    )
                } else if let Some(f) = derivative::flatten(bound_expr) {
                    let value = f
                        .pairs
                        .ty
                        .codomain()
                        .expect("the pairs have an element type");
                    (f.pairs, Type::map_of(f.key_ty, value), Some(f.map))
                } else {
                    scope.push((binding.duplicate(), (**bound_expr).duplicate()));
                    tail = body;
                    continue;
                };
                if !crate::ccl::subst::type_free_vars(&ty).is_empty() {
                    return Ok(None);
                }
                let mut grouped =
                    under_scope(&scope, typed::boxed(definition, ty.clone()), &|_, r| {
                        r.duplicate()
                    });
                // A family of groups may have its own binding. Applying it at the
                // consumer's key exposes the same member predicate as a literal family.
                expose_families(&mut grouped);
                let cells = self.cells_read(&grouped);
                if cells.is_empty() || !cells.iter().all(|n| self.cells.contains_key(n)) {
                    return Ok(None);
                }
                let Ok(state) = self.maintainable(&grouped, &cells) else {
                    return Ok(None);
                };
                self.store(&mut grouped, &cells, state)?;
                let held = self
                    .stored
                    .last()
                    .expect("the intermediate is a stored result");
                let hidden = held.hidden.clone();
                let history = held.history.clone();
                let (mut seeds, _) = seeds(std::slice::from_ref(held), self.cells, &[]);
                let init = seeds.pop().expect("one intermediate seed");
                let site = self.cells[&cells[0]].site.clone();
                self.cells.insert(
                    hidden.clone(),
                    Cell {
                        history: history.clone(),
                        init,
                        site,
                    },
                );
                self.shared
                    .histories
                    .insert(hidden.clone(), history.clone());
                let read = Name::fresh("__view_input");
                let values = typed::unbox(typed::var(&read, ty));
                let positions = values.ty.domain().expect("a collection has a domain");
                let mut consumer = (**body).duplicate();
                transport(
                    &mut consumer,
                    domain,
                    &positions,
                    &crate::ccl::ccl_utils::PredMemo::new(),
                );
                let consumer = if let Some(map) = projection {
                    let mapped = typed::data_lambda(&values, |p| {
                        typed::apply(typed::apply(p, values.duplicate()), map)
                    });
                    typed::let_(&binding.name, mapped, consumer)
                } else {
                    let env = HashMap::from([(binding.name.clone(), values)]);
                    crate::ccl::subst::Subst::discharge_env_in_place(
                        consumer,
                        &env,
                        crate::ccl::Ids::Fresh,
                    )
                };
                let value = Name::fresh("__view_result");
                let result = typed::let_at(
                    &value,
                    e.ty.clone(),
                    consumer,
                    typed::var(&value, e.ty.clone()),
                );
                let result = typed::read_root_cell(&read, &hidden, &history, result);
                return Ok(Some(under_scope(&scope, result, &|_, r| r.duplicate())));
            }
            scope.push((binding.duplicate(), (**bound_expr).duplicate()));
            tail = body;
        }
        Ok(None)
    }

    /// The store identifies a hidden cell by its name. A second aggregate needs a fresh
    /// name for each of its attached cells.
    fn attached(&self, role: &str) -> Name {
        let base = format!("{}'{role}", self.view.name);
        if self.stored.iter().any(|s| s.hidden.base() == base) {
            Name::fresh(format!("{base}{}", self.stored.len()))
        } else {
            Name::fresh(base)
        }
    }

    /// Whether a hidden cell holding `e`, which reads the source cells `cells`, can follow every
    /// entry write of each: its history type, the group count and the members its changes read,
    /// and the cells whose writes re-enter its maintenance. `Err` names the node that cannot.
    fn maintainable(&self, e: &Expr, cells: &[Name]) -> Result<Maintainable, Recompute> {
        let history = &self.cells[&cells[0]].history;
        let Some((domain, _, _)) = history.history_parts() else {
            unreachable!("a cell's binder is a history")
        };
        let value = e.ty.peel_refinements().clone();
        let int = Type::Base(crate::ccl::BaseType::Int);
        // A count has the part's type where the part's values are `Int`s, as a group's
        // aggregate is; otherwise the count's type is `Map(K, Int)` beside the part's.
        let count = map_value_parts(&value).map(|(key, _)| {
            let name = self.attached("count");
            (
                name,
                Type::mutable(domain.clone(), Type::map_of(key, int.clone())),
            )
        });
        let collection = |why: &str| Recompute {
            at: derivative::anchor(e),
            what: format!(
                "keeps {}, a collection {why}, which no hidden cell holds yet",
                construct_name(&e.node)
            ),
            reads: None,
        };
        let mut members = None;
        let mut count_used = false;
        let mut reentries = Vec::new();
        for cell in cells {
            let history = &self.cells[cell].history;
            let Some((key_ty, value_ty)) = map_parts(history) else {
                return Err(Recompute {
                    at: self.view_node,
                    what: format!(
                        "reads `{}`, which is not a map whose value type is the same at every key",
                        cell.base()
                    ),
                    reads: None,
                });
            };
            // Each phase of an entry write: the old entry's removal, then the new one's insertion.
            let mut changes = Vec::new();
            let mut used = false;
            let mut scan = None;
            for removes in [true, false] {
                let present = || {
                    Side::present(
                        typed::bool(true),
                        typed::var(&Name::fresh("__view_entry"), value_ty.clone()),
                    )
                };
                let (old, new) = if removes {
                    (present(), Side::Absent)
                } else {
                    (Side::Absent, present())
                };
                let written = EntryChange {
                    key: typed::var(&Name::fresh("__view_key"), key_ty.clone()),
                    value_ty: value_ty.clone(),
                    old,
                    new,
                };
                let (change, phase_used, scanned, lets) = delta(
                    e,
                    &self.scope,
                    cell,
                    written,
                    self.option,
                    count.clone(),
                    self.shared,
                );
                scan = scan.or(scanned);
                used |= phase_used;
                let mut parts = self.parts.borrow_mut();
                for (name, refused) in lets {
                    match parts.iter_mut().find(|(c, n, _)| c == cell && *n == name) {
                        Some((_, _, r)) => *r |= refused,
                        None => parts.push((cell.clone(), name, refused)),
                    }
                }
                changes.push(change);
            }
            // A change judged finite may still evaluate an aggregate over a whole cell at each
            // write, which costs `∞` as a recompute does.
            let followed = self
                .followed(e, cell, changes, &count, &mut members, &collection)
                .and_then(|()| match scan {
                    Some(scanned) => Err(Recompute {
                        at: derivative::anchor(e),
                        what: format!(
                            "a value that each changed position evaluates over all of `{}`",
                            scanned.base()
                        ),
                        reads: Some(Reads::Every(scanned)),
                    }),
                    None => Ok(()),
                });
            match followed {
                Ok(()) => count_used |= used,
                // A part that reads the cell only by lookups at keys other cells' positions
                // compute is maintained under its writes by re-entry.
                Err(refused) => match self.reentry(e, cell, cells) {
                    Some(sites) => reentries.push((cell.clone(), sites)),
                    None => return Err(refused),
                },
            }
        }
        let count = count.filter(|_| count_used);
        if count.is_some()
            && members.is_none()
            && !map_value_parts(&value).is_some_and(|(_, v)| {
                matches!(
                    v.peel_refinements(),
                    Type::Base(crate::ccl::BaseType::Int | crate::ccl::BaseType::Unit)
                )
            })
        {
            return Err(collection(
                "of groups whose aggregate is neither an `Int` nor `unit`, counted by",
            ));
        }
        Ok(Maintainable {
            history: Type::mutable(domain.clone(), value),
            count,
            members,
            reentries,
        })
    }

    /// Whether a hidden cell holding `e` follows `changes`, its removal's and insertion's under
    /// an entry write of `cell`: the members its aggregate keeps are recorded in `members`.
    fn followed(
        &self,
        e: &Expr,
        cell: &Name,
        changes: Vec<Delta>,
        count: &Option<(Name, Type)>,
        members: &mut Option<(Name, Type)>,
        collection: &dyn Fn(&str) -> Recompute,
    ) -> Result<(), Recompute> {
        let history = &self.cells[cell].history;
        let Some((domain, _, _)) = history.history_parts() else {
            unreachable!("a cell's binder is a history")
        };
        for change in changes {
            if let derivative::Cost::Infinite(scan) = derivative::cost(&change) {
                return Err(scan);
            }
            match change {
                Delta::Nil | Delta::Add(_) => {}
                Delta::Entry(_) | Delta::Expand(..) if count.is_some() => {}
                Delta::At(at) if count.is_some() => match at.inner {
                    Delta::Nil | Delta::Add(_) => {}
                    // The members are kept per group, by the written cell's positions.
                    Delta::Aggregate(a) => {
                        let member_key = a.members.key.ty.peel_refinements().clone();
                        let member_value = a.members.value_ty.clone();
                        let group_key = at.position.ty.peel_refinements().clone();
                        let kept = Type::map_of(group_key, Type::map_of(member_key, member_value));
                        if members.is_none() {
                            *members = Some((
                                self.attached("members"),
                                Type::mutable(domain.clone(), kept),
                            ));
                        }
                    }
                    _ => return Err(collection("whose values change inside")),
                },
                Delta::Aggregate(a) => {
                    return Err(Recompute {
                        at: derivative::anchor(e),
                        what: format!(
                            "{} over one group, which a removal of the extreme value reads whole",
                            match a.kind {
                                derivative::Reduction::One(kind) =>
                                    derivative::aggregate_name(kind),
                                derivative::Reduction::Tuple(_) => "a tuple of aggregates",
                            }
                        ),
                        reads: Some(Reads::Every(cell.clone())),
                    });
                }
                Delta::Entry(_) | Delta::At(_) | Delta::Expand(..) => {
                    return Err(collection("whose type names values of the view's body"));
                }
                Delta::Each(_) => {
                    return Err(Recompute {
                        at: derivative::anchor(e),
                        what: format!(
                            "a stored collection whose entries look `{}` up",
                            cell.base()
                        ),
                        reads: Some(Reads::IndexGroup(cell.clone())),
                    });
                }
                Delta::Recompute(_) => unreachable!("the cost judgement refuses a recompute"),
            }
        }
        Ok(())
    }

    /// The lookups through which `e` reads `cell`, where it reads `cell` only by lookups at
    /// keys that positions of the other cells of `cells` compute.
    fn reentry(&self, e: &Expr, cell: &Name, cells: &[Name]) -> Option<Vec<LookupSite>> {
        let sites = lookup_sites(e, &self.scope, cell, self.shared)?;
        (!sites.is_empty()
            && sites
                .iter()
                .all(|s| &s.source != cell && cells.contains(&s.source)))
        .then_some(sites)
    }

    /// Keep the chosen part and its attached counts and members. Each of its
    /// indexes serves the entire family when the indexed key changes.
    fn store(
        &mut self,
        e: &mut Expr,
        cells: &[Name],
        state: Maintainable,
    ) -> Result<(), Located<String>> {
        let Maintainable {
            history,
            count,
            members,
            reentries,
        } = state;
        let hidden = Name::fresh(format!("{}'{}", self.view.name, self.stored.len()));
        let read = Name::fresh("__view_read");
        let value = history.read_value_type().clone();
        let read = typed::read_root_cell(&read, &hidden, &history, typed::var(&read, value));
        let expr = std::mem::replace(e, read);
        let scope: Vec<_> = self
            .scope
            .iter()
            .map(|(b, e)| (b.duplicate(), e.duplicate()))
            .collect();
        let at = derivative::anchor(&expr);
        let copy_scope = || {
            scope
                .iter()
                .map(|(b, e)| (b.duplicate(), e.duplicate()))
                .collect::<Vec<_>>()
        };
        let mut family = Vec::new();
        if let Some((counter, counted)) = &count {
            let Some(term) = count_view(&expr, counted.read_value_type()) else {
                return Err(self.refuse(
                    derivative::anchor(&expr),
                    "keeps whether a group is present with no aggregate to count it",
                ));
            };
            family.push(Stored {
                expr: term,
                scope: copy_scope(),
                cells: cells.to_vec(),
                hidden: counter.clone(),
                history: counted.clone(),
                count: count.clone(),
                is_count: true,
                members: None,
                reentries: Vec::new(),
            });
        }
        // The members are written before the aggregate reads them back.
        if let Some((kept, kept_history)) = &members {
            let Some(term) = derivative::members_term(&expr, kept_history.read_value_type()) else {
                return Err(self.refuse(
                    derivative::anchor(&expr),
                    "keeps the members of a group whose values read the group's key",
                ));
            };
            family.push(Stored {
                expr: term,
                scope: copy_scope(),
                cells: cells.to_vec(),
                hidden: kept.clone(),
                history: kept_history.clone(),
                count: count.clone(),
                is_count: false,
                members: None,
                reentries: Vec::new(),
            });
        }
        family.push(Stored {
            expr,
            scope,
            cells: cells.to_vec(),
            hidden,
            history,
            count,
            is_count: false,
            members,
            reentries: Vec::new(),
        });
        // A write that re-enters the part re-enters its count and members with it,
        // which the part reads in the same phase.
        for (cell, _) in &reentries {
            let mut indexes: Vec<(Name, Name, Type)> = Vec::new();
            for kept in &family {
                let Some(sites) = lookup_sites(&kept.expr, &kept.scope, cell, self.shared) else {
                    return Err(self.refuse(
                        at,
                        &format!(
                            "keeps state that reads `{}` other than by lookups at \
                             keys its source's positions compute",
                            cell.base()
                        ),
                    ));
                };
                for site in sites {
                    add_index(self.shared, site, &mut indexes);
                }
            }
            for kept in &mut family {
                kept.reentries.push(Reentry {
                    cell: cell.clone(),
                    indexes: indexes
                        .iter()
                        .map(|(s, i, h)| (s.clone(), i.clone(), h.clone()))
                        .collect(),
                });
            }
        }
        self.stored.extend(family);
        Ok(())
    }

    /// Keep `e` in a hidden cell where it can be maintained, else choose among its children.
    /// `outer` is the nearest enclosing node that could not be kept, which a refusal names.
    fn select(&mut self, e: &mut Expr, outer: Option<Recompute>) -> Result<(), Located<String>> {
        let cells = self.cells_read(e);
        if cells.is_empty() {
            return Ok(());
        }
        let mut why = None;
        let free = crate::ccl::ccl_utils::free_names(e);
        let closed = !self.params.iter().any(|p| free.contains(p));
        let sources = cells.iter().all(|c| self.cells.contains_key(c));
        if closed
            && sources
            && (matches!(
                e.ty.peel_refinements(),
                Type::Base(crate::ccl::BaseType::Int)
            ) || (e.node_id() == self.root
                && map_value_parts(&e.ty).is_some()
                && crate::ccl::subst::type_free_vars(&e.ty).is_empty()))
        {
            match self.maintainable(e, &cells) {
                Ok(state) => return self.store(e, &cells, state),
                Err(recompute) => why = Some(recompute),
            }
        } else if closed
            && sources
            && let Err(recompute) = self.maintainable(e, &cells)
        {
            why = Some(recompute);
        }
        let outer = outer.or(why);
        let whole_read = match &e.node {
            TypedExprNode::Var(name) if self.cells.contains_key(name) => Some(name.clone()),
            TypedExprNode::Var(name) => self
                .scope
                .iter()
                .rev()
                .find(|(b, _)| &b.name == name)
                .and_then(|(binding, bound)| cell_read(binding, bound).cloned()),
            _ => None,
        };
        if let Some(cell) = whole_read {
            return Err(match &outer {
                Some(r) => {
                    let parts = match &r.reads {
                        Some(Reads::Every(cell) | Reads::IndexGroup(cell)) => {
                            self.derived_parts(cell)
                        }
                        None => String::new(),
                    };
                    self.refuse(r.at, &format!("{}{parts}", r.message()))
                }
                None => self.refuse(
                    e.node_id(),
                    &format!("reads the cell `{}` whole", cell.base()),
                ),
            });
        }
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } = &mut e.node
        {
            // The body first: a definiens is part of the residual only where the body, with its
            // stored parts replaced, still reads the binder. A cell read is then a scan, which
            // the body's read of the binder refuses.
            self.scope
                .push((binding.duplicate(), (**bound_expr).duplicate()));
            let result = self.select(body, outer.clone());
            self.scope.pop();
            result?;
            if !crate::ccl::ccl_utils::free_names(body).contains(&binding.name) {
                *e = std::mem::take(&mut **body);
                return Ok(());
            }
            if cell_read(binding, bound_expr).is_none() {
                self.select(bound_expr, outer)?;
            }
            *e = std::mem::take(e).absorbing_children_capabilities();
            return Ok(());
        }
        let params: Vec<Name> = match &e.node {
            TypedExprNode::Lambda { params, .. } => params.iter().map(|p| p.name.clone()).collect(),
            _ => Vec::new(),
        };
        let depth = self.params.len();
        self.params.extend(params);
        let mut result = Ok(());
        e.walk_children_mut(|child| {
            if result.is_ok() {
                result = self.select(child, outer.clone());
            }
        });
        self.params.truncate(depth);
        result?;
        *e = std::mem::take(e).absorbing_children_capabilities();
        Ok(())
    }
}

/// Inline a let-bound family of groups in its consumers. The derivative reads the
/// equality relating the family's key to each member from the applied lambda.
fn expose_families(e: &mut Expr) {
    if let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &mut e.node
    {
        if crate::ccl::subst::is_dependent(&binding.ty)
            && matches!(&bound_expr.node, TypedExprNode::Lambda { .. })
            && let Type::Fun {
                fun_kind: FunKind::Data(_),
                codomain,
                ..
            } = &binding.ty
            && matches!(
                codomain.as_ref(),
                Type::Fun {
                    fun_kind: FunKind::Data(_),
                    ..
                }
            )
        {
            expose_families(body);
            *e = crate::ccl::inline::substitute_argument(
                std::mem::take(body.as_mut()),
                binding.duplicate(),
                std::mem::take(bound_expr.as_mut()),
            );
        } else {
            expose_families(body);
        }
    }
}

/// Under a read `𝑦` of a stored grouping over `keys`, its positions are `σ₁(𝑦)`.
/// A refinement of the positions keeps the predicates besides the membership in `keys`.
fn transport(e: &mut Expr, keys: &Type, positions: &Type, memo: &crate::ccl::ccl_utils::PredMemo) {
    fn go(ty: &mut Type, keys: &Type, positions: &Type, memo: &crate::ccl::ccl_utils::PredMemo) {
        if ty.peel_refinements() == keys.peel_refinements()
            && keys
                .refinements()
                .iter()
                .all(|r| ty.refinements().contains(r))
        {
            let mut kept = crate::ccl::ty::RefinementSet::new();
            kept.extend(
                ty.refinements()
                    .iter()
                    .filter(|r| !keys.refinements().contains(r))
                    .cloned(),
            );
            *ty = Type::refined(positions.clone(), kept);
        }
        if let Type::Refinement(_, refinements) = ty {
            refinements.rewrite_each(|_, r| {
                memo.rebuild(r, &(), |p| {
                    transport(p, keys, positions, memo);
                    true
                });
            });
        }
        ty.walk_children_mut(|child| go(child, keys, positions, memo));
    }
    e.walk_type_slots_mut(|ty| go(ty, keys, positions, memo));
    e.walk_children_mut(|child| transport(child, keys, positions, memo));
    // A cast can state just its additional predicate over the bare key. It narrows
    // the lambda's transported domain, so that predicate now ranges over positions.
    if let TypedExprNode::Cast { value, target } = &mut e.node
        && matches!(value.node, TypedExprNode::Lambda { .. })
        && value
            .ty
            .domain()
            .is_some_and(|d| d.peel_refinements() == positions)
        && let Type::Fun { domain, .. } = target
        && domain.peel_refinements() == keys.peel_refinements()
    {
        **domain = Type::refined(
            positions.clone(),
            domain.refinements().iter().cloned().collect(),
        );
        e.ty = target.clone();
    }
}

/// The names the view's statements bind, in order: the `let`s reached from `body` through `let`s
/// alone, leaving out the names the compiler mints. A `let` inside a comprehension or an inlined
/// helper's body is not a statement of the view.
fn spine_bindings(body: &Expr) -> Vec<Name> {
    fn go(e: &Expr, out: &mut Vec<Name>) {
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } = &e.node
        {
            go(bound_expr, out);
            if !binding.name.base().starts_with("__") {
                out.push(binding.name.clone());
            }
            go(body, out);
        }
    }
    let mut out = Vec::new();
    go(body, &mut out);
    out
}

/// A cell whose every entry a term of `change`, or a `let` the derivative `bound`, reads, with
/// `scope` in scope: the terms the maintenance evaluates once for each position the write changes, so a read of a whole cell
/// there costs `∞` (`src/ccl/design/incremental.md`, "Cost"). A cell read only at a key, as the
/// collection of a `lookup?`, costs one entry.
fn scans_in_change(
    change: &Delta,
    bound: &[(TypedBinding, Expr)],
    scope: &[(TypedBinding, Expr)],
) -> Option<Name> {
    fn side_terms<'e>(side: &'e Side, out: &mut Vec<&'e Expr>) {
        match side {
            Side::Absent => {}
            Side::Present { guard, value } => out.extend([&**guard, &**value]),
            Side::Maybe(option) => out.push(option),
        }
    }
    fn entry_terms<'e>(entry: &'e EntryChange, out: &mut Vec<&'e Expr>) {
        out.push(&entry.key);
        side_terms(&entry.old, out);
        side_terms(&entry.new, out);
    }
    fn terms<'e>(change: &'e Delta, out: &mut Vec<&'e Expr>) {
        match change {
            Delta::Nil | Delta::Recompute(_) => {}
            Delta::Entry(entry) | Delta::Expand(entry, ..) => entry_terms(entry, out),
            Delta::Add(term) => out.push(term),
            Delta::At(at) => {
                out.extend([&at.position, &at.guard, &at.after]);
                terms(&at.inner, out);
            }
            Delta::Aggregate(a) => entry_terms(&a.members, out),
            Delta::Each(each) => {
                out.push(&each.group);
                entry_terms(&each.entry, out);
            }
        }
    }
    /// The cell an aggregate in `e` reads whole: one whose input ranges over every position of a
    /// cell, its domain `σ₁(𝑥)` unrefined, with `𝑥` a cell or a binder of a cell read. An
    /// aggregate over a group ranges over a refinement of the positions, which the group's state
    /// serves.
    fn scanned(e: &Expr, reads: &HashMap<Name, Name>) -> Option<Name> {
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } = &e.node
            && let Some(cell) = cell_read(binding, bound_expr)
        {
            let mut inner = reads.clone();
            inner.insert(binding.name.clone(), cell.clone());
            return scanned(body, &inner);
        }
        if let TypedExprNode::Aggregate { input, .. } = &e.node
            && let Some(domain) = input.ty.peel_refinements().domain()
            && let Type::WitnessProjection(p) = &domain
            && p.position == 0
            && let TypedExprNode::Var(src) = &p.term.node
        {
            if let Some(cell) = reads.get(src) {
                return Some(cell.clone());
            }
            if p.term.ty.history_parts().is_some() {
                return Some(src.clone());
            }
        }
        let mut found = None;
        e.walk_children(|c| {
            if found.is_none() {
                found = scanned(c, reads);
            }
        });
        found
    }
    let mut evaluated = Vec::new();
    terms(change, &mut evaluated);
    let mut needed: HashSet<Name> = evaluated
        .iter()
        .flat_map(|t| crate::ccl::ccl_utils::free_names_in_value(t))
        .collect();
    let mut reads = HashMap::new();
    let mut lets = Vec::new();
    // The derivative's own `let`s stand inside the scope's, and a `let` no evaluated term reads
    // is not evaluated.
    for (binding, bound) in bound.iter().rev().chain(scope.iter().rev()) {
        if let Some(cell) = cell_read(binding, bound) {
            reads.insert(binding.name.clone(), cell.clone());
        } else if needed.contains(&binding.name) {
            needed.extend(crate::ccl::ccl_utils::free_names_in_value(bound));
            lets.push(bound);
        }
    }
    evaluated
        .into_iter()
        .chain(lets)
        .find_map(|t| scanned(t, &reads))
}

/// The cell `bound` reads, when a `let` binding it is a cell read `let 𝑥 ^= 𝑐`: its definiens
/// is a mutable variable, read where the `let` stands.
fn cell_read<'e>(_binding: &TypedBinding, bound: &'e Expr) -> Option<&'e Name> {
    match &bound.node {
        TypedExprNode::Var(cell) if bound.ty.history_parts().is_some() => Some(cell),
        _ => None,
    }
}

/// The change of `e`, with `scope` in scope, under the entry write `written` of `cell`, and
/// whether it reads the group count `count`.
fn delta(
    e: &Expr,
    scope: &[(TypedBinding, Expr)],
    cell: &Name,
    written: EntryChange,
    option: &Rc<NominalDecl>,
    count: Option<(Name, Type)>,
    shared: &Shared,
) -> (Delta, bool, Option<Name>, Vec<(Name, bool)>) {
    let mut derive = Derive::new(cell, written, option, shared);
    derive.set_count(count);
    for (binding, bound) in scope {
        derive.bind(binding, bound);
    }
    let change = derive.derive(e);
    let scanned = scans_in_change(&change, derive.bound_lets(), scope);
    (
        change,
        derive.count_used(),
        scanned,
        derive.lets_derived().to_vec(),
    )
}

/// `body` under the `let`s of `scope` it reads, outermost first, with each read of a cell `𝑐`,
/// in those `let`s and in `body`, bound to `read(𝑐)` instead, then copied.
fn under_scope(
    scope: &[(TypedBinding, Expr)],
    body: Expr,
    read: &dyn Fn(&Name, &Expr) -> Expr,
) -> Expr {
    let mut needed: HashSet<Name> = crate::ccl::ccl_utils::free_names(&body)
        .into_iter()
        .collect();
    let mut kept = Vec::new();
    for (binding, bound) in scope.iter().rev() {
        if needed.contains(&binding.name) {
            needed.extend(crate::ccl::ccl_utils::free_names(bound));
            kept.push((binding, bound));
        }
    }
    let mut out = body;
    for (binding, bound) in kept {
        out = Expr::let_in(binding.duplicate(), bound.duplicate(), out)
            .absorbing_children_capabilities();
    }
    copy(&rebind_cell_reads(out, read))
}

/// `e` with each read of a cell `𝑐`, a mutable variable read where it stands, replaced by
/// `read(𝑐, read)`.
fn rebind_cell_reads(e: Expr, read: &dyn Fn(&Name, &Expr) -> Expr) -> Expr {
    if let TypedExprNode::Var(cell) = &e.node
        && e.ty.history_parts().is_some()
    {
        return read(cell, &e);
    }
    let mut e = e;
    e.map_children(|c| rebind_cell_reads(c, read));
    e.absorbing_children_capabilities()
}

/// Each stored part's seed, its value over its cell's initial value, and the position on the
/// root chain below which every name the seeds read is bound.
fn seeds(stored: &[Stored], cells: &HashMap<Name, Cell>, chain: &[&Expr]) -> (Vec<Expr>, usize) {
    let bound_at = |name: &Name| {
        chain.iter().position(|e| match &e.node {
            TypedExprNode::Let { binding, .. } | TypedExprNode::MutDecl { binding, .. } => {
                &binding.name == name
            }
            _ => false,
        })
    };
    let mut after = 0;
    let mut seeds = Vec::new();
    for kept in stored {
        let init = |cell: &Name, _: &Expr| copy(&cells[cell].init);
        let mut seed = under_scope(&kept.scope, kept.expr.duplicate(), &init);
        // A type may still read a cell, as a group key's refinement reads a looked-up cell: it
        // reads the cell's initial value, bound once.
        let mut env = HashMap::new();
        let mut inits = Vec::new();
        for cell in &kept.cells {
            let name = Name::fresh(format!("__view_init_{}", cell.base()));
            let value = cells[cell].history.read_value_type().clone();
            env.insert(cell.clone(), typed::var(&name, value));
            inits.push((name, copy(&cells[cell].init)));
        }
        seed = crate::ccl::subst::Subst::discharge_env_in_place(seed, &env, crate::ccl::Ids::Fresh);
        for (name, init) in inits.into_iter().rev() {
            seed = typed::let_(&name, init, seed);
        }
        let seed = drop_unread_lets(seed, &env);
        for name in crate::ccl::ccl_utils::free_names(&seed) {
            if let Some(at) = bound_at(&name) {
                after = after.max(at);
            }
        }
        for cell in &kept.cells {
            if let Some(at) = bound_at(cell) {
                after = after.max(at);
            }
        }
        seeds.push(seed);
    }
    (seeds, after)
}

/// `seed` without the outer `let`s of the names `env` maps to, where nothing reads them.
fn drop_unread_lets(seed: Expr, env: &HashMap<Name, Expr>) -> Expr {
    let bound: HashSet<Name> = env
        .values()
        .filter_map(|v| match &v.node {
            TypedExprNode::Var(n) => Some(n.clone()),
            _ => None,
        })
        .collect();
    match seed.node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } if bound.contains(&binding.name) => {
            let body = drop_unread_lets(*body, env);
            if crate::ccl::ccl_utils::free_names(&body).contains(&binding.name)
                || reads_in_types(&body, &binding.name)
            {
                typed::let_(&binding.name, *bound_expr, body)
            } else {
                body
            }
        }
        node => Expr { node, ..seed },
    }
}

/// Whether a type in `e` reads `name`.
fn reads_in_types(e: &Expr, name: &Name) -> bool {
    let mut found = false;
    e.walk_type_slots(|ty| found = found || crate::ccl::subst::type_free_vars(ty).contains(name));
    found || e.any_child(|c| reads_in_types(c, name))
}

/// The writes that follow the removal of `removed` at `key`, or the insertion of `inserted`,
/// written into `cell`, for `parts`: one walk over one set of bindings ([`Bindings`]).
#[expect(
    clippy::too_many_arguments,
    reason = "a phase is the written cell, its entry change, and the parts and state it moves"
)]
fn phase(
    cell: &Name,
    source: &Cell,
    parts: &[&Stored],
    key: &Name,
    removed: Option<&Name>,
    inserted: Option<&Name>,
    option: &Rc<NominalDecl>,
    shared: &Shared,
    site: &dyn Fn() -> Rc<Site>,
) -> Expr {
    let (key_ty, value_ty) = map_parts(&source.history).expect("the selection kept a map's parts");
    // The members of an aggregate are written before the aggregate reads them back, and a
    // group count after the parts that read it.
    let ordered: Vec<&Stored> = parts
        .iter()
        .filter(|p| !p.is_count)
        .chain(parts.iter().filter(|p| p.is_count))
        .copied()
        .collect();
    let present = |v: &Name| Side::present(typed::bool(true), typed::var(v, value_ty.clone()));
    let written = EntryChange {
        key: typed::var(key, key_ty.clone()),
        value_ty: value_ty.clone(),
        old: removed.map_or(Side::Absent, present),
        new: inserted.map_or(Side::Absent, present),
    };
    let mut derive = Derive::new(cell, written, option, shared);
    for part in &ordered {
        derive.set_count(part.count.clone());
        for (binding, bound) in &part.scope {
            derive.bind(binding, bound);
        }
        let change = derive.derive(&part.expr);
        follow(part, change, option, derive.bindings(), site);
    }
    copy(&derive.into_bindings().assemble())
}

/// The re-entry of the maintenance of `parts` for a write of `cell` at `key`
/// (`src/ccl/design/incremental.md`, "Re-entry"): for each source cell `𝑆` whose positions
/// compute a key at which a part looks `cell` up, and for each position `𝑟` an index of `𝑆`
/// holds for `key`, the removal of `𝑆`'s entry at `𝑟` where `removal` holds, else its insertion.
/// A later index's group skips the positions an earlier one holds. `None` where no part
/// re-enters.
///
/// ```text
/// let 𝑜₁ = 𝐼₁[key] in let 𝑜₂ = 𝐼₂[key] in
/// match 𝑜₁ { some(𝑔) → for 𝑟 in keys(𝑔) do (match 𝑆[𝑟] { some(𝑣) → phase(𝑟, 𝑣); none → () }); none → () };
/// match 𝑜₂ { some(𝑔) → for 𝑟 in keys(𝑔) do (if 𝑟 ∉ 𝑜₁ then …); none → () }
/// ```
#[expect(
    clippy::too_many_arguments,
    reason = "a re-entry is the written cell and key, the parts and cells it moves, and its site"
)]
fn reentry(
    cell: &Name,
    key: &Expr,
    removal: bool,
    parts: &[&Stored],
    cells: &HashMap<Name, Cell>,
    option: &Rc<NominalDecl>,
    shared: &Shared,
    site: &dyn Fn() -> Rc<Site>,
) -> Option<Expr> {
    let reentered: Vec<&Stored> = parts
        .iter()
        .copied()
        .filter(|p| p.reentry(cell).is_some())
        .collect();
    let mut sources: Vec<&Name> = reentered
        .iter()
        .flat_map(|p| p.reentry(cell).into_iter().flat_map(|r| &r.indexes))
        .map(|(source, _, _)| source)
        .collect();
    sources.sort();
    sources.dedup();
    if sources.is_empty() {
        return None;
    }
    let mut lets = Vec::new();
    let mut statements = Vec::new();
    for source in sources {
        let of_source = |p: &&Stored| {
            p.reentry(cell)
                .is_some_and(|r| r.indexes.iter().any(|(s, _, _)| s == source))
        };
        let family: Vec<&Stored> = reentered.iter().copied().filter(of_source).collect();
        let mut indexes: Vec<(&Name, &Type)> = Vec::new();
        for part in &family {
            for (s, index, history) in &part.reentry(cell).expect("a re-entered part").indexes {
                if s == source && !indexes.iter().any(|(i, _)| *i == index) {
                    indexes.push((index, history));
                }
            }
        }
        let held = &cells[source];
        let (position_ty, _) = map_parts(&held.history).expect("a lookup site's source is a map");
        let mut groups: Vec<(Name, Type)> = Vec::new();
        for (index, history) in indexes {
            let group = Name::fresh("__view_group");
            let lookup = typed::lookup_cell_entry(
                &Name::fresh("__view_index"),
                index,
                history,
                key.duplicate(),
                option,
            );
            let group_ty = lookup.ty.clone();
            let earlier: Vec<(Name, Type)> = groups.clone();
            let members = Name::fresh("__view_members");
            let Some(members_ty) = group_ty.option_payload().cloned() else {
                unreachable!("an entry lookup is an `Option`")
            };
            let visit = typed::for_loop(
                &Name::fresh("__view_position"),
                typed::keys(typed::var(&members, members_ty.clone())),
                Some(site()),
                |position| {
                    let at = Name::fresh("__view_key");
                    let entry = Name::fresh("__view_entry");
                    let (removed, inserted) = if removal {
                        (Some(&entry), None)
                    } else {
                        (None, Some(&entry))
                    };
                    let moved = phase(
                        source, held, &family, &at, removed, inserted, option, shared, site,
                    );
                    let read = typed::lookup_cell_entry(
                        &Name::fresh("__view_source"),
                        source,
                        &held.history,
                        typed::var(&at, position_ty.clone()),
                        option,
                    );
                    let mut visit = statement(typed::match_option(
                        read,
                        &entry,
                        moved,
                        typed::unit(),
                        option,
                    ));
                    // A position an earlier group holds was visited there.
                    for (other, other_ty) in earlier.iter().rev() {
                        let held_there = Name::fresh("__view_members");
                        let Some(other_members) = other_ty.option_payload().cloned() else {
                            unreachable!("an entry lookup is an `Option`")
                        };
                        let found = typed::lookup_checked(
                            typed::var(&held_there, other_members),
                            typed::var(&at, position_ty.clone()),
                            option,
                        );
                        let found = statement(typed::match_option(
                            found,
                            &Name::fresh("__view_n"),
                            typed::unit(),
                            copy(&visit),
                            option,
                        ));
                        visit = statement(typed::match_option(
                            typed::var(other, other_ty.clone()),
                            &held_there,
                            found,
                            visit,
                            option,
                        ));
                    }
                    typed::let_at(&at, position_ty.clone(), position, visit)
                },
            );
            statements.push(statement(typed::match_option(
                typed::var(&group, group_ty.clone()),
                &members,
                statement(visit),
                typed::unit(),
                option,
            )));
            lets.push((group.clone(), lookup));
            groups.push((group, group_ty));
        }
    }
    let mut body = statements
        .into_iter()
        .rev()
        .fold(typed::unit(), |rest, s| typed::then(s, rest));
    for (group, lookup) in lets.into_iter().rev() {
        body = typed::let_(&group, lookup, body);
    }
    Some(copy(&body))
}

/// The maintenance of `cell` for the parts that read it: `(put, whole, remove, put_after,
/// remove_after)`, as the splice calls them (`super::splice`), the last two after the write.
/// An entry write is the removal of the entry it replaces and then the insertion of the new
/// one, `⟨𝑜 ↦ 𝑛⟩ = ⟨𝑜 ↦ ⊥⟩ ; ⟨⊥ ↦ 𝑛⟩` (`src/ccl/design/incremental.md`, "Collections change by
/// entries"), so every change the walk derives is an insertion or a removal. A part that a
/// write of `cell` reaches through lookups is maintained by re-entry ([`reentry`]) instead: its
/// sources' entries are removed before the write and inserted after it.
fn maintenance(
    cell: &Name,
    cells: &HashMap<Name, Cell>,
    parts: &[&Stored],
    option: &Rc<NominalDecl>,
    shared: &Shared,
    site: &dyn Fn() -> Rc<Site>,
) -> Expr {
    let source = &cells[cell];
    let (key_ty, value_ty) = map_parts(&source.history).expect("the selection kept a map's parts");
    let direct: Vec<&Stored> = parts
        .iter()
        .copied()
        .filter(|p| p.reentry(cell).is_none())
        .collect();
    let reenter = |key: &Name, removal: bool| {
        reentry(
            cell,
            &typed::var(key, key_ty.clone()),
            removal,
            parts,
            cells,
            option,
            shared,
            site,
        )
    };
    // `λ (k, v) → reentry; match (𝑐, k) ▷ lookup? { some(𝑜) → ⟨𝑜 ↦ ⊥⟩; none → () }; ⟨⊥ ↦ v⟩`,
    // or with no `v` and no insertion for a removal.
    let entry = |value: Option<&Name>| {
        let key = Name::fresh("__view_key");
        let removed = Name::fresh("__view_removed");
        let removal = phase(
            cell,
            source,
            &direct,
            &key,
            Some(&removed),
            None,
            option,
            shared,
            site,
        );
        let lookup = typed::lookup_cell_entry(
            &Name::fresh("__view_source"),
            cell,
            &source.history,
            typed::var(&key, key_ty.clone()),
            option,
        );
        let removal = typed::match_option(lookup, &removed, removal, typed::unit(), option);
        let mut body = match value {
            Some(v) => typed::then(
                removal,
                phase(
                    cell,
                    source,
                    &direct,
                    &key,
                    None,
                    Some(v),
                    option,
                    shared,
                    site,
                ),
            ),
            None => removal,
        };
        if let Some(before) = reenter(&key, true) {
            body = typed::then(before, body);
        }
        lambda_of_key(key, value, &key_ty, &value_ty, body)
    };
    // `λ (k, v) → reentry`, after the write.
    let after = |value: Option<&Name>| {
        let key = Name::fresh("__view_key");
        let body = reenter(&key, false).unwrap_or_else(typed::unit);
        lambda_of_key(key, value, &key_ty, &value_ty, body)
    };
    let put = entry(Some(&Name::fresh("__view_value")));
    let remove = entry(None);
    let put_after = after(Some(&Name::fresh("__view_value")));
    let remove_after = after(None);
    let written = Name::fresh("__view_written");
    let map_ty = source.history.read_value_type().clone();
    let mut body = typed::unit();
    for part in parts.iter().rev() {
        // The written cell is read as the value written; another cell is read as it is.
        let read = |read: &Name, bound: &Expr| {
            if read == cell {
                typed::var(&written, map_ty.clone()).with_ty(bound.ty.read_value_type().clone())
            } else {
                bound.duplicate()
            }
        };
        let value = under_scope(&part.scope, part.expr.duplicate(), &read);
        body = typed::then(typed::write_whole(&part.hidden, &part.history, value), body);
    }
    let whole = typed::lambda(vec![(written.clone(), map_ty.clone())], body);
    // The cell itself names which writes the maintenance precedes.
    typed::tuple(vec![
        super::tidy::tidy(put),
        super::tidy::tidy(whole),
        super::tidy::tidy(remove),
        super::tidy::tidy(put_after),
        super::tidy::tidy(remove_after),
        typed::var(cell, source.history.clone()),
    ])
}

/// `λ (key, value) → body`, or `λ key → body` with no value.
fn lambda_of_key(
    key: Name,
    value: Option<&Name>,
    key_ty: &Type,
    value_ty: &Type,
    body: Expr,
) -> Expr {
    let mut params = vec![(key, key_ty.clone())];
    if let Some(v) = value {
        params.push((v.clone(), value_ty.clone()));
    }
    typed::lambda(params, body)
}

/// `write; ()`.
fn statement(write: Expr) -> Expr {
    typed::then(write, typed::unit())
}

/// Whether `guard` is the literal `true` or one of `holding`.
fn holds(guard: &Expr, holding: &[&Expr]) -> bool {
    matches!(guard.node, TypedExprNode::Lit(crate::ccl::Lit::Bool(true)))
        || holding
            .iter()
            .any(|h| crate::ccl::ty::eq_term_modulo_ty_slots(h, guard))
}

/// The statement that moves an entry by `change`, given how to put a value and how to remove
/// the entry, where the guards `holding` hold; `None` where the entry stays.
fn entry_writes(
    change: &EntryChange,
    holding: &[&Expr],
    put: &dyn Fn(Expr) -> Expr,
    remove: &dyn Fn() -> Expr,
    option: &Rc<NominalDecl>,
) -> Option<Expr> {
    let guarded = |guard: &Expr, yes: Expr, no: Expr| {
        if holds(guard, holding) {
            yes
        } else {
            statement(typed::if_else(copy(guard), yes, no))
        }
    };
    match (&change.old, &change.new) {
        (Side::Absent, Side::Absent) => None,
        (Side::Absent, Side::Present { guard, value }) => {
            Some(guarded(guard, put(copy(value)), typed::unit()))
        }
        (_, Side::Present { guard, value }) => Some(guarded(guard, put(copy(value)), remove())),
        (Side::Present { guard, .. }, Side::Absent) => {
            Some(guarded(guard, remove(), typed::unit()))
        }
        (Side::Maybe(_), Side::Absent) => Some(remove()),
        (_, Side::Maybe(o)) => {
            let value = Name::fresh("__view_value");
            Some(typed::match_option(
                copy(o),
                &value,
                put(typed::var(&value, change.value_ty.clone())),
                remove(),
                option,
            ))
        }
    }
}

/// Place the writes that move `part`'s hidden cell by `change` in `bindings`.
fn follow(
    part: &Stored,
    change: Delta,
    option: &Rc<NominalDecl>,
    bindings: &mut Bindings,
    site: &dyn Fn() -> Rc<Site>,
) {
    let hidden = &part.hidden;
    let history = &part.history;
    match change {
        Delta::Nil => {}
        // `h := h + 𝑑`.
        Delta::Add(d) => {
            let current = Name::fresh("__view_current");
            let int = history.read_value_type().clone();
            let moved = typed::read_root_cell(
                &current,
                hidden,
                history,
                typed::arithmetic(typed::var(&current, int), ArithmeticKind::Add, d),
            );
            bindings.write(
                typed::bool(true),
                statement(typed::write_whole(hidden, history, moved)),
            );
        }
        Delta::Expand(change, items, map) => {
            for (side, removes) in [(change.old, true), (change.new, false)] {
                let Side::Present { guard, value } = side else {
                    continue;
                };
                let collection = typed::apply(copy(&value), copy(&items));
                let held = Name::fresh("__view_items");
                let source = || typed::var(&held, collection.ty.clone());
                let visit = typed::for_loop(
                    &Name::fresh("__view_item"),
                    typed::keys(source()),
                    Some(site()),
                    |j| {
                        let key = typed::tuple(vec![copy(&change.key), j.duplicate()]);
                        if removes {
                            statement(typed::remove_entry(hidden, key))
                        } else {
                            let item = typed::apply(j, typed::unbox(source()));
                            let row = typed::apply(typed::tuple(vec![*value, item]), copy(&map));
                            statement(typed::write_entry(hidden, history, key, row))
                        }
                    },
                );
                bindings.write(*guard, typed::let_(&held, collection, visit));
            }
        }
        // `match 𝑛 { some(𝑣) → h[𝑘] := 𝑣; none → h.remove(𝑘) }`.
        Delta::Entry(change) => {
            let put =
                |v: Expr| statement(typed::write_entry(hidden, history, copy(&change.key), v));
            let remove = || statement(typed::remove_entry(hidden, copy(&change.key)));
            if let Some(w) = entry_writes(&change, &[], &put, &remove, option) {
                bindings.write(typed::bool(true), w);
            }
        }
        // Where the position is touched: `if after then h[𝑟] := (h[𝑟] or 0) + 𝑑 else h.remove(𝑟)`.
        Delta::At(at) => {
            let At {
                position,
                guard,
                inner,
                after,
            } = *at;
            let write = match inner {
                // A set's element: `unit` wherever it is present.
                Delta::Nil if is_set(history.read_value_type()) => {
                    let put =
                        typed::write_entry(hidden, history, position.duplicate(), typed::unit());
                    let remove = typed::remove_entry(hidden, position.duplicate());
                    statement(typed::if_else(after, statement(put), statement(remove)))
                }
                Delta::Nil | Delta::Add(_) => {
                    let d = match inner {
                        Delta::Add(d) => d,
                        _ => typed::int(0),
                    };
                    let current = bindings.bind(derivative::payload_or_zero(
                        typed::lookup_cell_entry(
                            &Name::fresh("__view_current"),
                            hidden,
                            history,
                            position.duplicate(),
                            option,
                        ),
                        option,
                    ));
                    let next = bindings.bind(arith(current, ArithmeticKind::Add, d));
                    let put = typed::write_entry(hidden, history, position.duplicate(), next);
                    let remove = typed::remove_entry(hidden, position.duplicate());
                    statement(typed::if_else(after, statement(put), statement(remove)))
                }
                Delta::Aggregate(a) => read_back(part, &position, a.kind, after, option),
                Delta::Entry(change) => {
                    follow_group(part, &position, &guard, *change, after, option)
                }
                _ => unreachable!("the selection keeps a group's value only where it is added to"),
            };
            bindings.write(guard, write);
        }
        Delta::Aggregate(_) | Delta::Each(_) | Delta::Recompute(_) => {
            unreachable!("the selection keeps only parts it can maintain")
        }
    }
}

/// Whether `ty` is a map whose values are `unit`: a set.
fn is_set(ty: &Type) -> bool {
    map_value_parts(ty).is_some_and(|(_, v)| {
        matches!(v.peel_refinements(), Type::Base(crate::ccl::BaseType::Unit))
    })
}

/// At the group `position`, touched where `guard` holds, the writes that follow the entry change
/// `change` of the group's collection: the entry's write into the group, created where it is
/// absent, then the group's removal where it is absent `after` the write.
///
/// ```text
/// match 𝑛 { some(𝑣) → (match h[𝑟] { some(_) → (); none → h[𝑟] := empty_map }); h[𝑟][𝑘] := 𝑣
///         ; none → match h[𝑟] { some(_) → h[𝑟].remove(𝑘); none → () } };
/// if after then () else h.remove(𝑟)
/// ```
fn follow_group(
    part: &Stored,
    position: &Expr,
    guard: &Expr,
    change: EntryChange,
    after: Expr,
    option: &Rc<NominalDecl>,
) -> Expr {
    let (hidden, history) = (&part.hidden, &part.history);
    let at = || position.duplicate();
    let group = |present: Expr, absent: Expr| {
        typed::match_option(
            typed::lookup_cell_entry(&Name::fresh("__view_group"), hidden, history, at(), option),
            &Name::fresh("__view_group"),
            present,
            absent,
            option,
        )
    };
    let put = |v: Expr| {
        let created = group(
            typed::unit(),
            statement(typed::write_entry(
                hidden,
                history,
                at(),
                typed::empty_map(group_ty_of(history)),
            )),
        );
        typed::then(
            created,
            statement(typed::write_entry_at(
                hidden,
                history,
                vec![at(), copy(&change.key)],
                v,
            )),
        )
    };
    let remove = || {
        statement(group(
            statement(typed::remove_entry_at(
                hidden,
                history,
                vec![at(), copy(&change.key)],
            )),
            typed::unit(),
        ))
    };
    let moved = entry_writes(&change, &[guard], &put, &remove, option);
    let gone = statement(typed::if_else(
        after,
        typed::unit(),
        statement(typed::remove_entry(hidden, at())),
    ));
    match moved {
        Some(moved) => typed::then(moved, gone),
        None => gone,
    }
}

/// At the group `position`, the aggregate `kind`'s value read back from the group's members,
/// which the members part wrote before, where the group is present `after` the write, else the
/// group's removal.
///
/// ```text
/// if after then (match M[𝑟] { some(𝑚) → h[𝑟] := Agg(values(𝑚)); none → () }) else h.remove(𝑟)
/// ```
fn read_back(
    part: &Stored,
    position: &Expr,
    kind: derivative::Reduction,
    after: Expr,
    option: &Rc<NominalDecl>,
) -> Expr {
    let (members, members_history) = part
        .members
        .clone()
        .expect("the selection keeps the members of an aggregate that reads them");
    let (hidden, history) = (&part.hidden, &part.history);
    let at = || position.duplicate();
    let kept = Name::fresh("__view_group");
    let group = || typed::var(&kept, group_ty_of(&members_history));
    let value = match kind {
        derivative::Reduction::One(kind) => typed::aggregate_values(kind, group()),
        derivative::Reduction::Tuple(kinds) => typed::tuple(
            kinds
                .into_iter()
                .enumerate()
                .map(|(i, kind)| {
                    typed::aggregate_over(kind, group(), |p| {
                        let row = typed::apply(p, typed::unbox(group()));
                        Expr::projection_of(&row, i)
                    })
                })
                .collect(),
        ),
    };
    let read_back = typed::match_option(
        typed::lookup_cell_entry(
            &Name::fresh("__view_members"),
            &members,
            &members_history,
            at(),
            option,
        ),
        &kept,
        statement(typed::write_entry(hidden, history, at(), value)),
        typed::unit(),
        option,
    );
    let gone = statement(typed::remove_entry(hidden, at()));
    statement(typed::if_else(after, statement(read_back), gone))
}

/// The type of one group of a members cell of history type `history`.
fn group_ty_of(history: &Type) -> Type {
    history
        .read_value_type()
        .peel_refinements()
        .codomain()
        .expect("the members cell is a map of maps")
}

/// A declaration the derivation places on the root chain.
enum Insertion {
    Hidden {
        name: Name,
        history: Type,
        seed: Expr,
        site: Rc<Site>,
    },
    Maintenance(Expr),
}

/// `body` without each `let 𝑥 ^= 𝑐` of a cell whose binder it no longer reads.
fn drop_unread_cells(e: Expr) -> Expr {
    let mut e = e;
    e.map_children(drop_unread_cells);
    if let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &e.node
        && cell_read(binding, bound_expr).is_some()
        && !crate::ccl::ccl_utils::free_names(body).contains(&binding.name)
    {
        let TypedExprNode::Let { body, .. } = e.node else {
            unreachable!("matched a `let`")
        };
        return *body;
    }
    e.absorbing_children_capabilities()
}

/// `expr` with each insertion below the root-chain node it names, and each view's body replaced
/// by its residual.
fn rebuild(
    mut expr: Expr,
    insertions: &mut Vec<(NodeId, Vec<Insertion>)>,
    residuals: &mut HashMap<NodeId, Expr>,
) -> Expr {
    let id = expr.node_id();
    if let Some(residual) = residuals.remove(&id)
        && let TypedExprNode::Let { bound_expr, .. } = &mut expr.node
        && let TypedExprNode::Lambda { body, .. } = &mut bound_expr.node
    {
        **body = residual;
        let lambda = std::mem::take(&mut **bound_expr).absorbing_children_capabilities();
        **bound_expr = lambda;
    }
    let here: Vec<Insertion> = match insertions.iter().position(|(at, _)| *at == id) {
        Some(i) => insertions.remove(i).1,
        None => Vec::new(),
    };
    let body = match &mut expr.node {
        TypedExprNode::Let { body, .. }
        | TypedExprNode::MutDecl { body, .. }
        | TypedExprNode::LetRec { body, .. }
        | TypedExprNode::ExprStmt { body, .. } => body,
        _ => {
            assert!(
                here.is_empty(),
                "an insertion is below a binding of the chain"
            );
            return expr;
        }
    };
    let mut below = rebuild(std::mem::take(&mut **body), insertions, residuals);
    for insertion in here.into_iter().rev() {
        below = match insertion {
            Insertion::Hidden {
                name,
                history,
                seed,
                site,
            } => typed::cell_decl(&name, history, seed, below).declared_at(site),
            Insertion::Maintenance(triple) => typed::let_(&Name::maintenance(), triple, below),
        };
    }
    **body = below;
    expr.absorbing_children_capabilities()
}
