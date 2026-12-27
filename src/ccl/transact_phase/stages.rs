//! Each `with begin():` block that is a site becomes a **request**: a feed of its inputs to a
//! channel of its own, which its store iterates. The site's source is that channel: the positions
//! where the block ran, each with its inputs. The block's value is read back where it was bound,
//! `key ▷ values`, at the tuple of the positions of the loops around it. A statement whose value
//! is itself a chain holding a block, as an inlined call's body is, opens into statements before
//! it ([`open_value`]), so the read of the block's value there is a statement of the spine.
//!
//! A request channel is declared on the top-level statement spine. Its domain is its own
//! `Type::ChanDom`, which `channelize` resolves to the tuples of the positions of the loops around
//! its feed that the feed reaches. A loop step that reads the value of a block it requests is cut
//! at that read by `mut_elim` (`src/ccl/design/mutability.md`, "A loop step cut at its
//! completions").

use super::{
    BlockValue, CellDomains, RawSite, collect_write_targets, contains_begin, feed_block_value,
    is_site, loop_induction_writes, proj_item, txn_keys,
};
use crate::ccl::Occurrence;
use crate::ccl::capabilities::{Capabilities, CapabilitySet, Requirement};
use crate::ccl::ccl_utils::free_names;
use crate::ccl::infer::solver::Closed;
use crate::ccl::mut_elim::{binding, fun_parts, tvar, unboxed_source};
use crate::ccl::place::{Place, PlaceRoot};
use crate::ccl::provenance::{self, Located, NodeId};
use crate::ccl::subst::Subst;
use crate::ccl::{
    BaseType, BindingTransparency, Builtin, Duplicate, Expr, Lit, Name, Type, TypedBinding,
    TypedExprNode,
};
use std::collections::{HashMap, HashSet};

/// The tree with every site a request, and the sites, each with its source.
pub(super) struct Staged {
    pub(super) expr: Expr,
    pub(super) sites: Vec<RawSite>,
}

/// Turn every site into a request ([module docs](self)).
/// A program this staging does not compile is refused at the first construct it fails on.
pub(super) fn run(
    expr: Expr,
    root_cells: &HashSet<Name>,
    domains: &CellDomains,
) -> Result<Staged, super::Refusal> {
    // The statements staging mints outside any loop or block recording stand for the program's
    // own spine; each loop and block opens a recording of its own beneath this one.
    let _g = provenance::enter(
        expr.node_id(),
        "transact.stage",
        provenance::Nature::Machinery,
    );
    let mut binder_types = HashMap::new();
    collect_binder_types(&expr, &mut binder_types);
    let mut cx = Cx {
        root_cells,
        domains,
        top: top_binders(&expr),
        binder_types,
        sites: Vec::new(),
        loops: Vec::new(),
        decls: Vec::new(),
        refusal: None,
    };
    let expr = cx.spine(expr, true);
    if let Some(refusal) = cx.refusal {
        return Err(refusal);
    }
    debug_assert!(cx.decls.is_empty(), "a request channel was never declared");
    Ok(Staged {
        expr,
        sites: cx.sites,
    })
}

/// A loop around the code being converted.
#[derive(Clone)]
struct Frame {
    position: Name,
    domain: Type,
    /// The loop's item over a collection: its binder, its type, and the source it reads at the
    /// position. A key type reads the item as that read ([`key_of`]).
    item: Option<(Name, Type, std::rc::Rc<Expr>)>,
    /// Whether this loop or one around it writes a variable it carries, which orders its
    /// transactions.
    ordered: bool,
}

struct Cx<'a> {
    root_cells: &'a HashSet<Name>,
    domains: &'a CellDomains,
    /// The names the top-level statement spine binds, which are in scope where the stores are
    /// placed. A block reads them where they stand rather than as inputs.
    top: HashSet<Name>,
    /// The type of every binder in the tree, and of every one this staging mints.
    binder_types: HashMap<Name, Type>,
    sites: Vec<RawSite>,
    loops: Vec<Frame>,
    /// Request channel declarations made under the top-level statement being converted, each a
    /// `let` with its body detached.
    decls: Vec<Expr>,
    /// The first construct staging does not compile yet ([`Cx::gap`]). Staging goes on past it,
    /// and [`run`] refuses the program.
    refusal: Option<super::Refusal>,
}

/// A statement spine: its statements, each with its continuation detached, and its tail.
struct Spine {
    nodes: Vec<Expr>,
    tail: Expr,
}

fn is_spine_node(e: &Expr) -> bool {
    matches!(
        e.node,
        TypedExprNode::Let { .. } | TypedExprNode::MutDecl { .. } | TypedExprNode::ExprStmt { .. }
    )
}

fn open(mut e: Expr) -> Spine {
    let mut nodes = Vec::new();
    while is_spine_node(&e) {
        let body = take_body(&mut e);
        nodes.push(e);
        e = body;
    }
    Spine { nodes, tail: e }
}

/// `node`, a spine node with its body detached, as statements of the spine it stands on. A value
/// that is itself a chain holding a block opens into statements before `node`, so a read of the
/// block's value in it is a statement of its own, which `mut_elim` can cut a loop's step at.
fn open_value(mut node: Expr) -> Vec<Expr> {
    let (TypedExprNode::Let { bound_expr: v, .. }
    | TypedExprNode::MutDecl { init: v, .. }
    | TypedExprNode::ExprStmt { expr: v, .. }) = &mut node.node
    else {
        unreachable!("a spine node")
    };
    if !is_spine_node(v) || !contains_begin(v) {
        return vec![node];
    }
    let Spine { nodes, tail } = open(std::mem::take(&mut **v));
    **v = tail;
    let mut out: Vec<Expr> = nodes.into_iter().flat_map(open_value).collect();
    out.push(node.absorbing_children_capabilities());
    out
}

fn close(spine: Spine) -> Expr {
    spine
        .nodes
        .into_iter()
        .rev()
        .fold(spine.tail, |body, node| relink(node, body))
}

fn take_body(node: &mut Expr) -> Expr {
    match &mut node.node {
        TypedExprNode::Let { body, .. }
        | TypedExprNode::MutDecl { body, .. }
        | TypedExprNode::ExprStmt { body, .. } => std::mem::take(&mut **body),
        _ => unreachable!("not a spine node"),
    }
}

/// `node` over `body`, typed as its new body makes it.
fn relink(mut node: Expr, body: Expr) -> Expr {
    let ty = match &node.node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } => crate::ccl::ccl_utils::closed_let_type(
            &mut Closed::default(),
            binding,
            bound_expr,
            body.ty.clone(),
        ),
        _ => body.ty.read_value_type().clone(),
    };
    match &mut node.node {
        TypedExprNode::Let { body: slot, .. }
        | TypedExprNode::MutDecl { body: slot, .. }
        | TypedExprNode::ExprStmt { body: slot, .. } => **slot = body,
        _ => unreachable!("not a spine node"),
    }
    node.ty = ty;
    node.absorbing_children_capabilities()
}

fn unit() -> Expr {
    crate::ccl::ccl_utils::unit_expr()
}

fn unit_ty() -> Type {
    Type::Base(BaseType::Unit)
}

/// A statement node holding `effect`, its body detached.
fn statement(effect: Expr) -> Expr {
    Expr::expr_stmt(effect, Expr::default())
}

/// A `let` node, its body detached.
fn let_node(binding: TypedBinding, value: Expr) -> Expr {
    Expr::let_in(binding, value, Expr::default())
}

/// The read of the variable `var`, whose history type is `history`.
fn read_of(var: &Name, history: &Type) -> Expr {
    tvar(var, history.clone()).doing_of_its_own(&Capabilities::known(CapabilitySet {
        requires: [Requirement::read(var.clone())].into(),
        ..Default::default()
    }))
}

/// `let into ^= var`, its body detached.
fn read_node(into: TypedBinding, var: &Name, history: &Type) -> Expr {
    let into = TypedBinding {
        transparency: BindingTransparency::Opaque,
        ..into
    };
    let_node(into, read_of(var, history))
}

/// The value of the inputs `inputs`, by their names: the one input, the tuple of several, or
/// `unit` where there are none.
fn tuple_of(inputs: &[(Name, Type)]) -> (Expr, Type) {
    match inputs {
        [] => (unit(), unit_ty()),
        [(name, ty)] => (tvar(name, ty.clone()), ty.clone()),
        _ => {
            let ty = Type::Tuple(inputs.iter().map(|(_, ty)| ty.clone()).collect());
            let value = Expr::tuple(inputs.iter().map(|(n, t)| tvar(n, t.clone())).collect())
                .with_ty(ty.clone());
            (value, ty)
        }
    }
}

/// The binder of every `let` and variable declaration on the top-level statement spine.
fn top_binders(expr: &Expr) -> HashSet<Name> {
    let mut out = HashSet::new();
    let mut at = expr;
    loop {
        match &at.node {
            TypedExprNode::Let { binding, body, .. }
            | TypedExprNode::MutDecl { binding, body, .. } => {
                out.insert(binding.name.clone());
                at = body;
            }
            TypedExprNode::ExprStmt { body, .. } => at = body,
            _ => return out,
        }
    }
}

fn collect_binder_types(e: &Expr, out: &mut HashMap<Name, Type>) {
    e.walk_binders(|b| {
        out.insert(b.name.clone(), b.ty.clone());
    });
    e.walk_children(|c| collect_binder_types(c, out));
}

/// The names `e` reads or writes: free in its values and its types, and the roots of its writes.
fn used_by(e: &Expr) -> HashSet<Name> {
    let mut out: HashSet<Name> = free_names(e).into_iter().collect();
    collect_write_targets(e, &mut out);
    out
}

/// Whether `e` is `let 𝑡 ^= 𝑚`, a read of the variable `𝑚` that is not a cell.
fn reads_variable(e: &Expr, root_cells: &HashSet<Name>) -> bool {
    matches!(&e.node, TypedExprNode::Let { binding, bound_expr, .. }
        if binding.transparency == BindingTransparency::Opaque
            && matches!(&bound_expr.node, TypedExprNode::Var(m)
                if !root_cells.contains(m) && bound_expr.ty.mut_value_type().is_some()))
}

/// `e` with each read of a variable that is not a cell and that `e` does not write moved into
/// `out`, as `let 𝑡 ^= 𝑚` with its body detached: a `let 𝑡 ^= 𝑚` in `e` is replaced by its
/// body, and a bare `𝑚` read as a value by a fresh `𝑡`. A read of a channel `e` does not feed
/// moves the same way, as `let 𝑡 = 𝑐`. The statement holding `e` reads the
/// variable where it stands, so the reads stand before it. `binder_types` records each fresh
/// binder.
fn extract_variable_reads(
    e: Expr,
    root_cells: &HashSet<Name>,
    binder_types: &mut HashMap<Name, Type>,
    out: &mut Vec<Expr>,
) -> Expr {
    let mut written = HashSet::new();
    collect_write_targets(&e, &mut written);
    collect_feed_targets(&e, &mut written);
    fn walk(
        mut e: Expr,
        skip: &HashSet<Name>,
        root_cells: &HashSet<Name>,
        binder_types: &mut HashMap<Name, Type>,
        out: &mut Vec<Expr>,
    ) -> Expr {
        let reads_kept = |e: &Expr| {
            matches!(&e.node, TypedExprNode::Let { bound_expr, .. }
                if matches!(&bound_expr.node, TypedExprNode::Var(m) if !skip.contains(m)))
        };
        if reads_variable(&e, root_cells) && reads_kept(&e) {
            let body = take_body(&mut e);
            out.push(e);
            return walk(body, skip, root_cells, binder_types, out);
        }
        if let TypedExprNode::Var(m) = &e.node
            && !root_cells.contains(m)
            && !skip.contains(m)
            && let Some(value_ty) = e.ty.mut_value_type()
        {
            let t = Name::fresh_like(m);
            binder_types.insert(t.clone(), value_ty.clone());
            out.push(read_node(binding(t.clone(), value_ty.clone()), m, &e.ty));
            return tvar(&t, value_ty.clone());
        }
        // A channel's contents are a value, read as one: `let 𝑡 = 𝑐`. The binder is not the
        // channel, so renaming it leaves the channel's domain (`Type::ChanDom`) alone.
        if let TypedExprNode::Var(c) = &e.node
            && !skip.contains(c)
            && e.ty.as_feed().is_some()
        {
            let t = Name::fresh_like(c);
            let view = e.ty.read_view().into_owned();
            binder_types.insert(t.clone(), view.clone());
            out.push(let_node(binding(t.clone(), view.clone()), e));
            return tvar(&t, view);
        }
        // The variable an opaque `let` reads is its definiens, not a read to move.
        if reads_variable(&e, root_cells) {
            let TypedExprNode::Let { body, .. } = &mut e.node else {
                unreachable!("a read is a `let`")
            };
            let inner = std::mem::take(&mut **body);
            **body = walk(inner, skip, root_cells, binder_types, out);
            return e;
        }
        e.map_children(|c| walk(c, skip, root_cells, binder_types, out));
        e
    }
    walk(e, &written, root_cells, binder_types, out)
}

impl Cx<'_> {
    /// Record that staging does not compile the construct `at` yet, unless an earlier one is
    /// recorded.
    fn gap(&mut self, at: NodeId, message: &str) {
        if self.refusal.is_none() {
            self.refusal = Some(super::Refusal::Gap(Located::new(
                format!("transact_phase: {message}"),
                at,
            )));
        }
    }

    /// The type of `name`'s binder.
    fn type_of(&self, name: &Name) -> Type {
        self.binder_types
            .get(name)
            .cloned()
            .unwrap_or_else(|| panic!("transact_phase: `{name}` has no binder in the tree"))
    }

    fn fresh_binding(&mut self, name: Name, ty: Type) -> TypedBinding {
        self.binder_types.insert(name.clone(), ty.clone());
        binding(name, ty)
    }

    /// Convert `e` wherever a block stands in it.
    fn expr(&mut self, e: Expr) -> Expr {
        if !contains_begin(&e) {
            return e;
        }
        if is_spine_node(&e) {
            return self.spine(e, false);
        }
        match &e.node {
            TypedExprNode::Begin { .. } => {
                // A block that ends a chain is the value of a binding of it, `let 𝑣 = Begin in 𝑣`.
                let _g = provenance::enter(
                    e.node_id(),
                    "transact.bind_block",
                    provenance::Nature::Machinery,
                );
                let value = Name::fresh("__block");
                let ty = e.ty.clone();
                let bound = Expr::let_in(binding(value.clone(), ty.clone()), e, tvar(&value, ty));
                self.binder_types.insert(value, bound.ty.clone());
                self.spine(bound, false)
            }
            TypedExprNode::For { .. } => {
                let ty = e.ty.clone();
                let stmts = self.stage_loop(statement(e));
                close(Spine {
                    nodes: stmts,
                    tail: unit().with_ty(ty),
                })
            }
            TypedExprNode::Case { .. } => self.case(e),
            TypedExprNode::Lambda { .. } | TypedExprNode::Cast { .. } => {
                self.gap(
                    e.node_id(),
                    "a `with begin():` block in a comprehension is not staged yet",
                );
                e
            }
            _ => {
                let mut e = e;
                e.map_children(|c| self.expr(c));
                e.absorbing_children_capabilities()
            }
        }
    }

    /// A `Case`, each branch converted as a spine.
    fn case(&mut self, mut e: Expr) -> Expr {
        let TypedExprNode::Case {
            scrutinee,
            branches,
            ..
        } = &mut e.node
        else {
            unreachable!("called on a Case")
        };
        if let Some(s) = scrutinee {
            **s = self.expr(std::mem::take(&mut **s));
        }
        for branch in branches.iter_mut() {
            branch.guard = self.expr(std::mem::take(&mut branch.guard));
            branch.body = self.spine(std::mem::take(&mut branch.body), false);
        }
        e.absorbing_children_capabilities()
    }

    /// Convert the statement spine `e`. On the top-level spine each statement is preceded by the
    /// request channels of the blocks in it.
    fn spine(&mut self, e: Expr, top: bool) -> Expr {
        let Spine { nodes, tail } = open(e);
        let mut out = Vec::new();
        for mut node in nodes.into_iter().flat_map(open_value) {
            let mut lifted = Vec::new();
            if let TypedExprNode::Let { bound_expr: v, .. }
            | TypedExprNode::MutDecl { init: v, .. }
            | TypedExprNode::ExprStmt { expr: v, .. } = &mut node.node
                && comprehension_arity(v).is_none()
            {
                **v = self.lift_comprehensions(std::mem::take(&mut **v), &mut lifted);
            }
            for node in lifted.into_iter().chain(std::iter::once(node)) {
                let mark = self.decls.len();
                let converted = self.statement_node(node);
                if top {
                    out.extend(self.decls.drain(mark..));
                }
                out.extend(converted);
            }
        }
        let mut lifted = Vec::new();
        let tail = self.lift_comprehensions(tail, &mut lifted);
        for node in lifted {
            let mark = self.decls.len();
            let converted = self.statement_node(node);
            if top {
                out.extend(self.decls.drain(mark..));
            }
            out.extend(converted);
        }
        let mark = self.decls.len();
        let (more, tail) = match &tail.node {
            TypedExprNode::Begin { .. } | TypedExprNode::For { .. } => {
                let ty = tail.ty.clone();
                let expr = self.expr(tail);
                let Spine { nodes, tail } = open(expr);
                debug_assert!(tail.ty == ty || matches!(tail.ty, Type::Base(BaseType::Unit)));
                (nodes, tail)
            }
            _ => (Vec::new(), self.expr(tail)),
        };
        if top {
            out.extend(self.decls.drain(mark..));
        }
        out.extend(more);
        close(Spine { nodes: out, tail })
    }

    /// `e` with each comprehension in it that holds a block replaced by a fresh binder, whose
    /// binding goes to `out`, in order. A comprehension in a branch, a loop, a block or a
    /// function in `e` stays where it is.
    fn lift_comprehensions(&mut self, mut e: Expr, out: &mut Vec<Expr>) -> Expr {
        if !contains_begin(&e) {
            return e;
        }
        if comprehension_arity(&e).is_some() {
            let _g = provenance::enter(
                e.node_id(),
                "transact.bind_comprehension",
                provenance::Nature::Machinery,
            );
            let ty = e.ty.clone();
            let bound = self.fresh_binding(Name::fresh("__comprehension"), ty.clone());
            let value = tvar(&bound.name, ty);
            out.push(let_node(bound, e));
            return value;
        }
        if is_spine_node(&e)
            || matches!(
                e.node,
                TypedExprNode::Case { .. }
                    | TypedExprNode::For { .. }
                    | TypedExprNode::Begin { .. }
                    | TypedExprNode::Lambda { .. }
                    | TypedExprNode::Cast { .. }
            )
        {
            return e;
        }
        e.map_children(|c| self.lift_comprehensions(c, out));
        e.absorbing_children_capabilities()
    }

    /// Convert one statement of a spine, its body detached, into the statements it becomes.
    fn statement_node(&mut self, mut node: Expr) -> Vec<Expr> {
        if !contains_begin(&node) {
            return vec![node];
        }
        match &node.node {
            TypedExprNode::ExprStmt { expr, .. }
                if matches!(expr.node, TypedExprNode::For { .. }) =>
            {
                self.stage_loop(node)
            }
            TypedExprNode::ExprStmt { expr, .. }
                if matches!(expr.node, TypedExprNode::Begin { .. }) =>
            {
                self.block(node)
            }
            TypedExprNode::Let { bound_expr, .. }
                if matches!(bound_expr.node, TypedExprNode::Begin { .. }) =>
            {
                self.block(node)
            }
            TypedExprNode::Let { bound_expr, .. } if comprehension_arity(bound_expr).is_some() => {
                self.comprehension(node)
            }
            _ => {
                match &mut node.node {
                    TypedExprNode::Let { bound_expr: v, .. }
                    | TypedExprNode::MutDecl { init: v, .. }
                    | TypedExprNode::ExprStmt { expr: v, .. } => {
                        **v = self.expr(std::mem::take(&mut **v));
                    }
                    _ => unreachable!("a spine node"),
                }
                vec![node.absorbing_children_capabilities()]
            }
        }
    }

    /// Convert the binding of a comprehension that holds a block, `node` with its body detached,
    /// into a loop over the comprehension's positions that feeds each element to a channel, and
    /// the binding of that channel's contents. The loop's body is the comprehension's element,
    /// after the bindings of the positions and items of its generators, so the loop is staged as
    /// any loop is. Over one generator the loop iterates the generator's source, under the
    /// comprehension's `cast` where a filter refines its domain. Over several it iterates the
    /// comprehension's domain, each position a tuple of the generators' positions.
    fn comprehension(&mut self, node: Expr) -> Vec<Expr> {
        let stmt_id = node.node_id();
        let TypedExprNode::Let {
            binding: bound,
            bound_expr,
            ..
        } = node.node
        else {
            unreachable!("called on a binding")
        };
        let _g = provenance::enter(
            stmt_id,
            "transact.comprehension",
            provenance::Nature::Expansion,
        );
        let arity = comprehension_arity(&bound_expr).expect("called on a comprehension");
        let value = *bound_expr;
        let value_ty = value.ty.clone();
        let (domain, element_ty) = fun_parts(&value_ty);
        let (inner, filtered) = match value.node {
            TypedExprNode::Cast { value, .. } => (*value, true),
            node => (Expr { node, ..value }, false),
        };
        let nest = match inner.node {
            TypedExprNode::Apply { argument, function }
                if matches!(function.node, TypedExprNode::Builtin(Builtin::Uncurry(_))) =>
            {
                *argument
            }
            node => Expr { node, ..inner },
        };
        // Each generator's position, read of its source, item, and the bindings between it and
        // the next generator.
        let mut levels: Vec<(TypedBinding, Expr, TypedBinding, Vec<Expr>)> = Vec::new();
        let mut at = nest;
        let element = loop {
            let (position, read, item, body) = take_map(at);
            if levels.len() + 1 == arity {
                levels.push((position, read, item, Vec::new()));
                break body;
            }
            let mut between = Vec::new();
            let mut next = body;
            while !is_map(&next) {
                let body = take_body(&mut next);
                between.push(next);
                next = body;
            }
            levels.push((position, read, item, between));
            at = next;
        };
        let elements = Name::fresh("__elements");
        let channel_ty = Type::feed(domain.clone(), element_ty.clone());
        let mut defer = Expr::new(TypedExprNode::Defer);
        defer.ty = channel_ty.clone();
        let decl = self.fresh_binding(elements.clone(), channel_ty.clone());
        let mut body = Vec::new();
        let (position, target, iter) = if arity == 1 {
            let (position, read, item, _) = levels.pop().expect("one generator");
            let TypedExprNode::Apply {
                function: source, ..
            } = read.node
            else {
                unreachable!("a generator reads its source at its position")
            };
            let source = *source;
            let iter = if filtered {
                let ty = with_domain(&source.ty, domain.clone());
                Expr::cast(source, ty.clone()).with_ty(ty)
            } else {
                source
            };
            (position.name, item, iter)
        } else {
            let base = domain.peel_refinements().clone();
            let k = self.fresh_binding(Name::fresh("__k"), base.clone());
            let k_value = tvar(&k.name, base.clone());
            let identity = Expr::new(TypedExprNode::Lambda {
                params: vec![k],
                body: Box::new(k_value),
            })
            .with_ty(Type::data_fun(base.clone(), base.clone()));
            // The `cast` views the identity as the collection over the comprehension's domain,
            // refined by its filter where it has one.
            let ty = Type::data_fun(domain.clone(), base.clone());
            let iter = Expr::cast(identity, ty.clone()).with_ty(ty);
            let target = self.fresh_binding(Name::fresh("__positions"), base.clone());
            let positions = tvar(&target.name, base.clone());
            for (i, (position, read, item, between)) in levels.into_iter().enumerate() {
                let ty = position.ty.clone();
                body.push(let_node(position, proj_item(&positions, &base, i, &ty)));
                body.push(let_node(item, read));
                body.extend(between);
            }
            (Name::fresh("__pos"), target, iter)
        };
        let Spine { nodes, tail } = open(element);
        body.extend(nodes);
        let mut feed = Expr::feed(elements.clone(), Occurrence::mint(), tail);
        if let TypedExprNode::Feed { row, .. } = &mut feed.node {
            *row = element_ty.clone();
        }
        body.push(statement(feed.with_ty(unit_ty())));
        let looped = Expr::new(TypedExprNode::For {
            position: Box::new(position),
            target,
            iter: Box::new(iter),
            body: Box::new(close(Spine {
                nodes: body,
                tail: unit(),
            })),
        })
        .with_ty(unit_ty())
        .absorbing_children_capabilities();
        let mut out = vec![let_node(decl, defer)];
        out.extend(self.stage_loop(statement(looped)));
        out.push(Expr::let_in_preserving(
            stmt_id,
            bound,
            tvar(&elements, channel_ty),
            Expr::default(),
        ));
        out
    }

    /// The tuple of the positions of the loops around the code being converted, and its type:
    /// `unit` outside every loop.
    fn key(&self) -> (Expr, Type) {
        key_of(&self.loops)
    }

    /// Convert a `with begin():` block statement, `node` with its body detached.
    fn block(&mut self, node: Expr) -> Vec<Expr> {
        let stmt_id = node.node_id();
        let (valued, begin) = match node.node {
            TypedExprNode::ExprStmt { expr, .. } => (None, *expr),
            TypedExprNode::Let {
                binding,
                bound_expr,
                ..
            } => (Some(binding), *bound_expr),
            _ => unreachable!("called on a block statement"),
        };
        let begin_id = begin.node_id;
        // What the block's transactions read and write, as its capabilities state it
        // (`txn_keys`).
        let footprint = begin.capabilities.clone();
        let additional_accesses = begin.own_capabilities.clone();
        let TypedExprNode::Begin {
            domain,
            body: block,
            commits_on,
            ..
        } = begin.node
        else {
            unreachable!("matched a Begin")
        };
        // ``match m: case `tag(w): <writes>`` in the block reaches here as a statement-position
        // tag-`Case`; the footprint scan and the writer walk read its test in the guard
        // ([`statement_tag_cases_to_guards`](crate::ccl::ccl_utils::statement_tag_cases_to_guards)).
        let block = {
            let g = provenance::enter(
                stmt_id,
                "transact.tag_guards",
                provenance::Nature::Expansion,
            );
            g.blame(&[begin_id]);
            crate::ccl::ccl_utils::statement_tag_cases_to_guards(&mut Closed::default(), *block)
        };
        let reachable = self.domains.reachable_from(&domain);
        if !is_site(&footprint, &block, &reachable) {
            // A block that mentions no root cell reads nothing a commit orders, so it is
            // unwrapped where it stands.
            let g = provenance::enter(
                stmt_id,
                "transact.unwrap_txn",
                provenance::Nature::Machinery,
            );
            g.blame(&[begin_id]);
            return match valued {
                Some(binding) => vec![Expr::let_in_preserving(
                    stmt_id,
                    binding,
                    block,
                    Expr::default(),
                )],
                None => {
                    let Spine { mut nodes, tail } = open(block);
                    if !matches!(tail.node, TypedExprNode::Lit(Lit::Unit)) {
                        nodes.push(statement(tail));
                    }
                    nodes
                }
            };
        }
        let g = provenance::enter(stmt_id, "transact.request", provenance::Nature::Expansion);
        g.blame(&[begin_id]);
        // A commit inside the body would ride this site into the outer transaction and commit
        // with it, silently: inference refuses one, so none is here.
        assert!(
            !contains_begin(&block),
            "transact_phase: inference refuses a commit inside a `with begin():` body"
        );
        let (block, value) = match &valued {
            Some(binding) => {
                let defer = Name::fresh("__block_value");
                let values = Name::fresh("__values");
                let block = feed_block_value(block, &defer, &binding.ty);
                let block = crate::ccl::ccl_utils::statement_tag_cases_to_guards(
                    &mut Closed::default(),
                    block,
                );
                (
                    block,
                    Some(BlockValue {
                        defer,
                        values,
                        commits_on,
                    }),
                )
            }
            None => (block, None),
        };
        let (outside, txn_block) = self.split_block(block);
        let mut fed = HashSet::new();
        collect_feed_targets(&txn_block, &mut fed);
        let free: HashSet<Name> = free_names(&txn_block).into_iter().collect();
        let mut local: Vec<&Name> = fed
            .iter()
            .filter(|c| {
                free.contains(*c)
                    && !self.top.contains(*c)
                    && value.as_ref().is_none_or(|v| v.defer != **c)
            })
            .collect();
        local.sort();
        if let Some(channel) = local.first() {
            self.gap(
                begin_id,
                &format!(
                    "this `with begin():` block feeds `{channel}`, a channel declared in a loop or \
                     a branch around the block; that is not staged yet"
                ),
            );
        }
        let inputs = self.inputs(&txn_block, &outside);
        let (item, item_ty) = tuple_of(&inputs);
        // The block reads its inputs from its item, under names of its own: the binders they
        // stand for stay in the loop's body.
        let renames: Vec<(Name, Name)> = inputs
            .iter()
            .map(|(name, _)| (name.clone(), Name::fresh_like(name)))
            .collect();
        let mut txn_block = txn_block;
        Subst::renaming(renames.clone()).rewrite_expr(&mut txn_block);
        let (target, txn_block) = match inputs.len() {
            0 => (binding(Name::fresh("__unit"), unit_ty()), txn_block),
            1 => (binding(renames[0].1.clone(), item_ty.clone()), txn_block),
            _ => {
                let item_binding = binding(Name::fresh("__item"), item_ty.clone());
                let at = tvar(&item_binding.name, item_ty.clone());
                let wrapped = inputs.iter().zip(&renames).enumerate().rev().fold(
                    txn_block,
                    |block, (i, ((_, ty), (_, to)))| {
                        let value = proj_item(&at, &item_ty, i, ty);
                        let bty = block.ty.clone();
                        Expr::let_in(binding(to.clone(), ty.clone()), value, block).with_ty(bty)
                    },
                );
                (item_binding, wrapped)
            }
        };
        let (read_keys, write_keys) = txn_keys(&footprint, &txn_block, &reachable);
        let ordered = self.loops.last().is_some_and(|f| f.ordered);
        let (request, channel_ty) = self.request_channel(item_ty.clone());
        self.sites.push(RawSite {
            parent: stmt_id,
            target,
            source: tvar(&request, channel_ty),
            block: txn_block,
            read_keys,
            write_keys,
            footprint,
            additional_accesses,
            value: value.clone(),
            ordered,
        });
        let mut out = outside;
        let mut feed = Expr::feed(request, Occurrence::mint(), item);
        if let TypedExprNode::Feed { row, .. } = &mut feed.node {
            *row = item_ty;
        }
        out.push(statement(feed.with_ty(unit_ty())));
        if let (Some(binding), Some(value)) = (valued, value) {
            // The value committed at the positions of the loops around the block.
            let (key, key_ty) = self.key();
            let values = tvar(&value.values, Type::data_fun(key_ty, binding.ty.clone()));
            let read = Expr::apply(key, values).with_ty(binding.ty.clone());
            out.push(Expr::let_in_preserving(
                stmt_id,
                binding,
                read,
                Expr::default(),
            ));
        }
        out
    }

    /// Declare the request channel of a site whose inputs have the type `item_ty`, on the
    /// top-level statement spine, and return its name and type. Its domain is its own
    /// `Type::ChanDom`, as a channel the program declares has, so `channelize` gives it the
    /// positions its feed reaches: a feed under a branch reaches only the positions where the
    /// branch holds.
    fn request_channel(&mut self, item_ty: Type) -> (Name, Type) {
        let request = Name::request();
        let channel_ty = Type::feed(
            Type::ChanDom(request.clone(), crate::ccl::ChanLevel(0)),
            item_ty,
        );
        let mut defer = Expr::new(TypedExprNode::Defer);
        defer.ty = channel_ty.clone();
        let decl = self.fresh_binding(request.clone(), channel_ty.clone());
        self.decls.push(let_node(decl, defer));
        (request, channel_ty)
    }

    /// Split `block`, the body of a block, into the statements that leave it, in order, and its
    /// transactional remainder. A read of a variable that is not a cell leaves the block, before
    /// the statement holding it ([`extract_variable_reads`]), and so does a write of one, with
    /// each binding with no effect that such a write reads. Those run at every position the block
    /// stands at, whatever its transaction decides. The remainder reads their values from the
    /// request.
    ///
    /// A write of a variable that is not a cell reading what the transaction reads passes the
    /// loop's state through the block, which is not staged yet.
    fn split_block(&mut self, block: Expr) -> (Vec<Expr>, Expr) {
        let Spine { nodes, tail } = open(block);
        let writes_variable = |node: &Expr| -> Option<Name> {
            let TypedExprNode::ExprStmt { expr: effect, .. } = &node.node else {
                return None;
            };
            match &effect.node {
                TypedExprNode::MutWrite {
                    place:
                        Place {
                            root: PlaceRoot::Binding(var),
                            ..
                        },
                    ..
                } if !self.root_cells.contains(var) => Some(var.clone()),
                _ => None,
            }
        };
        let pure_let = |node: &Expr| -> Option<Name> {
            match &node.node {
                TypedExprNode::Let {
                    binding,
                    bound_expr,
                    ..
                } if bound_expr.capabilities.set().causes.is_empty() => Some(binding.name.clone()),
                _ => None,
            }
        };
        // The bindings the leaving writes read, through one another.
        let mut needed = HashSet::new();
        let mut needed_let = vec![false; nodes.len()];
        for (i, node) in nodes.iter().enumerate().rev() {
            if writes_variable(node).is_some() {
                needed.extend(used_by(node));
            } else if let Some(name) = pure_let(node)
                && needed.contains(&name)
            {
                needed_let[i] = true;
                needed.extend(used_by(node));
            }
        }
        let mut outside = Vec::new();
        let mut inside = Vec::new();
        let mut transactional: HashSet<Name> = self.root_cells.clone();
        let reads_transaction =
            |e: &Expr, t: &HashSet<Name>| used_by(e).iter().any(|n| t.contains(n));
        for (i, node) in nodes.into_iter().enumerate() {
            // A read of a variable that is not a cell leaves whole.
            if reads_variable(&node, self.root_cells) {
                outside.push(node);
                continue;
            }
            let mut node =
                extract_variable_reads(node, self.root_cells, &mut self.binder_types, &mut outside);
            let leaves = if let Some(var) = writes_variable(&node) {
                if reads_transaction(&node, &transactional) {
                    self.gap(
                        node.node_id(),
                        &format!(
                            "`{var}`, which is not a cell, is written in a `with begin():` block \
                             from what the transaction reads, which passes the loop's state \
                             through the block; that is not staged yet"
                        ),
                    );
                }
                true
            } else {
                needed_let[i] && !reads_transaction(&node, &transactional)
            };
            if leaves {
                if let TypedExprNode::Let { binding, .. } = &node.node {
                    self.binder_types
                        .insert(binding.name.clone(), binding.ty.clone());
                }
                outside.push(node);
                continue;
            }
            if let TypedExprNode::Let { binding, .. } | TypedExprNode::MutDecl { binding, .. } =
                &mut node.node
            {
                transactional.insert(binding.name.clone());
            }
            inside.push(node);
        }
        let tail =
            extract_variable_reads(tail, self.root_cells, &mut self.binder_types, &mut outside);
        (
            outside,
            close(Spine {
                nodes: inside,
                tail,
            }),
        )
    }

    /// The inputs of the transactional part of a block, `block`, with `outside` the statements
    /// that left it ([`Cx::split_block`]): every name it reads that is bound in the code around
    /// it and out of scope where the stores are placed, a value and not a variable or a channel.
    fn inputs(&self, block: &Expr, outside: &[Expr]) -> Vec<(Name, Type)> {
        let hoisted: HashSet<Name> = outside
            .iter()
            .filter_map(|r| match &r.node {
                TypedExprNode::Let { binding, .. } => Some(binding.name.clone()),
                _ => None,
            })
            .collect();
        let mut inputs: Vec<(Name, Type)> = free_names(block)
            .into_iter()
            .filter(|name| {
                hoisted.contains(name)
                    || (!self.top.contains(name)
                        && !self.root_cells.contains(name)
                        && self.binder_types.contains_key(name))
            })
            .map(|name| {
                let ty = self.type_of(&name);
                (name, ty)
            })
            .filter(|(_, ty)| ty.mut_value_type().is_none() && ty.as_feed().is_none())
            .collect();
        inputs.sort_by(|a, b| a.0.cmp(&b.0));
        inputs
    }

    /// Convert the loop statement `node`, its body detached, wherever a block stands in it.
    fn stage_loop(&mut self, node: Expr) -> Vec<Expr> {
        if !contains_begin(&node) {
            return vec![node];
        }
        let stmt_id = node.node_id();
        let TypedExprNode::ExprStmt { expr: effect, .. } = node.node else {
            unreachable!("called on a loop statement")
        };
        let mut effect = *effect;
        let TypedExprNode::For {
            position,
            target,
            iter,
            body,
        } = &mut effect.node
        else {
            unreachable!("called on a loop statement")
        };
        **iter = self.expr(std::mem::take(&mut **iter));
        let domain = fun_parts(&unboxed_source(iter).ty).0;
        let ordered = self.loops.last().is_some_and(|f| f.ordered)
            || !loop_induction_writes(body, self.root_cells).is_empty();
        self.binder_types
            .insert((**position).clone(), domain.clone());
        let item = is_collection(iter).then(|| {
            let _g = provenance::enter(stmt_id, "transact.key_item", provenance::Nature::Machinery);
            (
                target.name.clone(),
                target.ty.clone(),
                std::rc::Rc::new((**iter).duplicate()),
            )
        });
        self.loops.push(Frame {
            position: (**position).clone(),
            domain,
            item,
            ordered,
        });
        **body = self.spine(std::mem::take(&mut **body), false);
        self.loops.pop();
        let effect = effect.absorbing_children_capabilities();
        vec![Expr::expr_stmt_preserving(stmt_id, effect, Expr::default())]
    }
}

/// The tuple of the positions of `frames`, outermost first, and its type: the one position, or
/// `unit` where there is no loop.
fn key_of(frames: &[Frame]) -> (Expr, Type) {
    // Each domain reads the items of the loops around it as their reads at their positions,
    // which the tuple binds.
    let domains: Vec<Type> = frames
        .iter()
        .enumerate()
        .map(|(i, frame)| {
            frames[..i]
                .iter()
                .fold(frame.domain.clone(), |ty, outer| match &outer.item {
                    Some((item, item_ty, source))
                        if crate::ccl::subst::type_free_vars(&ty).contains(item) =>
                    {
                        let read = Expr::apply(
                            tvar(&outer.position, outer.domain.clone()),
                            source.clone_preserving_ids(),
                        )
                        .with_ty(item_ty.clone());
                        Subst::discharge(item.clone(), read).apply_type(&ty)
                    }
                    _ => ty,
                })
        })
        .collect();
    match frames {
        [] => (unit(), unit_ty()),
        [frame] => (
            tvar(&frame.position, frame.domain.clone()),
            frame.domain.clone(),
        ),
        _ => {
            let ty = Type::dep_tuple(
                frames
                    .iter()
                    .zip(&domains)
                    .map(|(f, d)| (Some(f.position.clone()), d.clone()))
                    .collect(),
            );
            let value = Expr::tuple(
                frames
                    .iter()
                    .zip(&domains)
                    .map(|(f, d)| tvar(&f.position, d.clone()))
                    .collect(),
            )
            .with_ty(ty.clone());
            (value, ty)
        }
    }
}

/// Whether the loop source `iter` is a collection, which a loop's item reads at its position.
fn is_collection(iter: &Expr) -> bool {
    matches!(iter.ty.peel_refinements(), Type::Fun { .. })
        && iter
            .ty
            .fun_kind()
            .is_some_and(|k| matches!(k, crate::ccl::ty::FunKind::Data(_)))
}

/// The number of generators of the comprehension `e` is, as inference leaves it
/// (`crate::ccl::comprehension`): the nest of maps `λ 𝜉₁ → 𝜉₁ ▷ 𝑆₁ ▷ (λ 𝑥₁ → … 𝐸)`, flattened by
/// `uncurry(𝑛)` over several generators, under a `cast` to the domain a filter refines. Bindings
/// may stand between one generator's item and the next generator.
fn comprehension_arity(e: &Expr) -> Option<usize> {
    let inner = match &e.node {
        TypedExprNode::Cast { value, .. } => value,
        _ => e,
    };
    let (nest, arity) = match &inner.node {
        TypedExprNode::Apply { argument, function } => match &function.node {
            TypedExprNode::Builtin(Builtin::Uncurry(n)) => (argument.as_ref(), *n),
            _ => (inner, 1),
        },
        _ => (inner, 1),
    };
    let mut at = nest;
    for level in 1..=arity {
        let (_, _, _, body) = map_parts(at)?;
        if level == arity {
            return Some(arity);
        }
        at = body;
        while !is_map(at) {
            let TypedExprNode::Let { body, .. } = &at.node else {
                return None;
            };
            at = body;
        }
    }
    None
}

/// Whether `e` is one generator's map of a comprehension ([`map_parts`]).
fn is_map(e: &Expr) -> bool {
    map_parts(e).is_some()
}

/// The position binder, the read of the source, the item binder and the body of `e`, where `e`
/// is the data function `λ 𝜉 → 𝜉 ▷ 𝑆 ▷ (λ 𝑥 → body)` and `𝑆` does not read `𝜉`.
fn map_parts(e: &Expr) -> Option<(&TypedBinding, &Expr, &TypedBinding, &Expr)> {
    if !matches!(e.ty.fun_kind(), Some(crate::ccl::ty::FunKind::Data(_))) {
        return None;
    }
    let TypedExprNode::Lambda { params, body } = &e.node else {
        return None;
    };
    let [position] = params.as_slice() else {
        return None;
    };
    let TypedExprNode::Apply {
        function: element,
        argument: read,
    } = &body.node
    else {
        return None;
    };
    let TypedExprNode::Apply {
        function: source,
        argument: at,
    } = &read.node
    else {
        return None;
    };
    let TypedExprNode::Lambda {
        params: items,
        body,
    } = &element.node
    else {
        return None;
    };
    let [item] = items.as_slice() else {
        return None;
    };
    (matches!(&at.node, TypedExprNode::Var(n) if *n == position.name)
        && !free_names(source).contains(&position.name))
    .then_some((position, read.as_ref(), item, body.as_ref()))
}

/// [`map_parts`] of `e`, taken apart.
fn take_map(e: Expr) -> (TypedBinding, Expr, TypedBinding, Expr) {
    debug_assert!(is_map(&e), "called on a comprehension's map");
    let TypedExprNode::Lambda { params, body } = e.node else {
        unreachable!("a map is a lambda")
    };
    let position = params.into_iter().next().expect("one position");
    let TypedExprNode::Apply {
        function: element,
        argument: read,
    } = body.node
    else {
        unreachable!("a map applies its element")
    };
    let TypedExprNode::Lambda { params, body } = element.node else {
        unreachable!("a map's element is a lambda")
    };
    let item = params.into_iter().next().expect("one item");
    (position, *read, item, *body)
}

/// The function type `ty` over `domain`.
fn with_domain(ty: &Type, domain: Type) -> Type {
    let mut ty = ty.peel_refinements().clone();
    let Type::Fun { domain: d, .. } = &mut ty else {
        panic!("transact_phase: a comprehension's source is not a function: {ty}")
    };
    **d = domain;
    ty
}

/// Collect the channels `e` feeds into `out`.
fn collect_feed_targets(e: &Expr, out: &mut HashSet<Name>) {
    if let TypedExprNode::Feed { name, .. } = &e.node {
        out.insert(name.clone());
    }
    e.walk_children(|c| collect_feed_targets(c, out));
}
