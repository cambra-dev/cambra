//! Each `with begin():` block that is a site becomes a **request**: a write of its inputs to a
//! request variable, which its loop's step carries out on a stage channel. A loop whose body reads
//! a block's value at the position the block ran at **splits** before the read, and the code after
//! the split runs in a later loop over the same positions.
//!
//! A site's source is the request slot of the stage channel its block is fed on,
//! `C ≫ .slot ≫ variant_project(`fired)`: the positions where the block ran, each with its inputs.
//! The block's value is read back where it was bound, `key ▷ values`, at the tuple of the
//! positions of the loops around it. A statement whose value is itself a chain holding a block,
//! as an inlined call's body is, opens into statements before it ([`open_value`]), so a read of
//! the block's value there splits like one written on the spine.
//!
//! A stage channel is declared on the top-level statement spine, with the tuple of the positions
//! of every loop around its feed as its domain. A loop's later stage iterates the channel of the
//! stage before it, in nested loops at the positions of the loops around it, and binds the values
//! the stage before it computed for its code from the channel's record. A branch whose arm splits
//! records which arm ran, with the values the arm's later code reads, in a variable the later
//! stage dispatches on.
//!
//! The request variables, the arm variables and the variables a later stage re-declares are
//! eliminated as every variable no loop carries is
//! ([`crate::ccl::mut_elim::eliminate_sequential_variables`]).

use super::{
    BlockValue, CellDomains, RawSite, collect_write_targets, contains_begin, feed_block_value,
    is_site, loop_induction_writes, proj_item, txn_keys,
};
use crate::ccl::Occurrence;
use crate::ccl::RecordEntry;
use crate::ccl::capabilities::{Capabilities, CapabilitySet, Effect, Requirement};
use crate::ccl::ccl_utils::{fired_project, free_names, tap_fired, tap_idle, tap_variant_ty};
use crate::ccl::infer::solver::Closed;
use crate::ccl::label::Label;
use crate::ccl::mut_elim::{binding, fun_parts, tvar, unboxed_source};
use crate::ccl::place::{Place, PlaceRoot};
use crate::ccl::provenance::{self, Located, NodeId};
use crate::ccl::subst::Subst;
use crate::ccl::{
    BaseType, BindingTransparency, Branch, Builtin, Duplicate, Expr, FieldKey, Lit, Name, Pattern,
    PatternHead, Type, TypedBinding, TypedExprNode,
};
use std::collections::{HashMap, HashSet};

/// The tree with every site a request, and the sites, each with its source.
pub(super) struct Staged {
    pub(super) expr: Expr,
    pub(super) sites: Vec<RawSite>,
}

/// Turn every site into a request and split every loop that reads a block's value at the
/// position the block ran at ([module docs](self)).
/// A program this staging does not compile is refused at the first construct it fails on.
pub(super) fn run(
    expr: Expr,
    root_cells: &HashSet<Name>,
    domains: &CellDomains,
) -> Result<Staged, super::Refusal> {
    // The statements a split mints outside any loop or block recording stand for the program's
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
        by_slot: HashMap::new(),
        by_values: HashMap::new(),
        top_sites: Vec::new(),
        refusal: None,
        variable_reads: HashSet::new(),
    };
    collect_variable_reads(&expr, root_cells, &mut cx.variable_reads);
    let expr = cx.program(expr);
    if let Some(refusal) = cx.refusal {
        return Err(refusal);
    }
    debug_assert!(cx.decls.is_empty(), "a stage channel was never declared");
    let expr = crate::ccl::mut_elim::eliminate_sequential_variables(expr);
    let sites = cx
        .sites
        .into_iter()
        .map(|site| {
            assert!(
                site.sourced,
                "transact_phase: the site of a block was never given a source"
            );
            site.raw
        })
        .collect();
    Ok(Staged { expr, sites })
}

/// A site while its loop is staged: its request variable, the type of its inputs, and the name of
/// its values.
struct Site {
    raw: RawSite,
    slot: Name,
    item_ty: Type,
    /// The field of its stage channel's record that holds its request.
    label: Label,
    /// Whether its loop's staging has given it its source.
    sourced: bool,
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
    /// The sites whose blocks stand in this loop's body and in no loop inside it.
    sites: Vec<usize>,
}

struct Cx<'a> {
    root_cells: &'a HashSet<Name>,
    domains: &'a CellDomains,
    /// The names the top-level statement spine binds, which are in scope where the stores are
    /// placed. A block reads them where they stand rather than as inputs.
    top: HashSet<Name>,
    /// The type of every binder in the tree, and of every one this staging mints.
    binder_types: HashMap<Name, Type>,
    sites: Vec<Site>,
    loops: Vec<Frame>,
    /// Stage channel declarations made under the top-level statement being converted, each a
    /// `let` with its body detached.
    decls: Vec<Expr>,
    /// The first construct staging does not compile yet ([`Cx::gap`]). Staging goes on past it,
    /// and [`run`] refuses the program.
    refusal: Option<super::Refusal>,
    /// The binders of the reads of variables that are not cells, `let 𝑡 ^= 𝑚`.
    variable_reads: HashSet<Name>,
    by_slot: HashMap<Name, usize>,
    by_values: HashMap<Name, usize>,
    /// The sites whose blocks stand outside every loop.
    top_sites: Vec<usize>,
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
/// block's value in it is a statement of its own, which [`Cx::split`] can split the spine before.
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

/// `var := value`, its body detached.
fn write_node(var: &Name, value: Expr) -> Expr {
    let write = Expr::mut_write(var.clone(), Occurrence::mint(), value)
        .with_ty(unit_ty())
        .doing_of_its_own(&Capabilities::known(CapabilitySet {
            causes: [Effect::Write(var.clone().into())].into(),
            ..Default::default()
        }));
    statement(write)
}

/// `var := init`, the declaration of a variable no loop carries, its body detached.
fn decl_node(var: Name, history: Type, init: Expr) -> Expr {
    Expr::mut_decl(var, Occurrence::mint(), history, init, Expr::default())
}

/// `value ▷ .field`, typed `ty`.
fn field_of(value: Expr, field: &Label, ty: &Type) -> Expr {
    let project = Expr::proj_field(field.clone()).with_ty(Type::fun(value.ty.clone(), ty.clone()));
    Expr::apply(value, project).with_ty(ty.clone())
}

/// The record `(f₀: v₀, …)` of `fields`, or `unit` where there are none.
fn record(fields: Vec<(Label, Expr)>) -> Expr {
    if fields.is_empty() {
        return unit();
    }
    let ty = Type::Record(
        fields
            .iter()
            .map(|(label, value)| (label.clone(), value.ty.clone()))
            .collect(),
    );
    Expr::new(TypedExprNode::Record(RecordEntry::minted(fields))).with_ty(ty)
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

/// What the code after a split reads of what the code before it binds.
struct Crossing {
    /// The values: each binder, with its type.
    values: Vec<(Name, Type)>,
    /// The variables, each with its history type, which cross as their value at the split.
    variables: Vec<(Name, Type)>,
    /// At a stage split, the loop's variables that the code after the split writes and the code
    /// before it uses: each passes from a stage back to the one before, which is not staged yet.
    carried: Vec<Name>,
}

impl Crossing {
    fn is_empty(&self) -> bool {
        self.values.is_empty() && self.variables.is_empty()
    }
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

    fn program(&mut self, expr: Expr) -> Expr {
        let program = self.spine(expr, true);
        self.top_segments(program)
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

    fn is_variable(&self, name: &Name) -> bool {
        self.binder_types
            .get(name)
            .is_some_and(|ty| ty.mut_value_type().is_some())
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
    /// stage channels its loops declare.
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
        // The loop's source is the comprehension's domain, so a filter reading a variable is a
        // loop whose source reads it, which lowering refuses where the program writes one
        // (`crate::ccl::lower::loops`).
        let mut domain_reads: Vec<Name> = crate::ccl::subst::type_free_vars(&domain)
            .into_iter()
            .filter(|n| {
                !self.root_cells.contains(n)
                    && (self.is_variable(n) || self.variable_reads.contains(n))
            })
            .collect();
        domain_reads.sort();
        if let Some(var) = domain_reads.first()
            && !self.loops.is_empty()
        {
            self.gap(
                stmt_id,
                &format!(
                    "a comprehension holding a `with begin():` block, in a loop, whose filter \
                     reads `{var}`: a loop whose source reads a mutable variable the loops \
                     write, nested in a mutation loop and feeding, is not compiled yet"
                ),
            );
        }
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
        let slot = Name::fresh("__request");
        let ordered = self.loops.last().is_some_and(|f| f.ordered);
        let site = self.sites.len();
        self.sites.push(Site {
            raw: RawSite {
                parent: stmt_id,
                target,
                source: Expr::default(),
                block: txn_block,
                read_keys,
                write_keys,
                footprint,
                additional_accesses,
                value: value.clone(),
                ordered,
            },
            slot: slot.clone(),
            item_ty: item_ty.clone(),
            label: Label::new(format!("__rq{site}")),
            sourced: false,
        });
        self.by_slot.insert(slot.clone(), site);
        if let Some(v) = &value {
            self.by_values.insert(v.values.clone(), site);
        }
        match self.loops.last_mut() {
            Some(frame) => frame.sites.push(site),
            None => self.top_sites.push(site),
        }
        let mut out = outside;
        out.push(write_node(&slot, tap_fired(item, item_ty)));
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

    /// The sites among `sites` whose requests `spine` writes.
    fn requested_in(&self, spine: &Spine, sites: &[usize]) -> Vec<usize> {
        let mut written = HashSet::new();
        for node in &spine.nodes {
            collect_write_targets(node, &mut written);
        }
        collect_write_targets(&spine.tail, &mut written);
        sites
            .iter()
            .copied()
            .filter(|&s| written.contains(&self.sites[s].slot))
            .collect()
    }

    /// Whether `e` reads the value of a block whose request is among `fed`.
    fn reads_fed(&self, e: &Expr, fed: &HashSet<usize>) -> bool {
        free_names(e)
            .iter()
            .any(|n| self.by_values.get(n).is_some_and(|s| fed.contains(s)))
    }

    /// The sites whose requests `e` writes, in any loop.
    fn produces(&self, e: &Expr) -> HashSet<usize> {
        let mut written = HashSet::new();
        collect_write_targets(e, &mut written);
        written
            .iter()
            .filter_map(|n| self.by_slot.get(n).copied())
            .collect()
    }

    /// Split `spine` before its first statement that reads the value of a block whose request an
    /// earlier statement of it writes. A branch whose arm holds such a split is split into the
    /// branch up to the split, which records the arm it ran, and the dispatch on that record
    /// ([`Cx::split_branch`]). Returns the code before the split, ending in `unit`, and the code
    /// after it; or the whole spine and nothing.
    fn split(&mut self, spine: Spine) -> (Spine, Option<Spine>) {
        let Spine { nodes, tail } = spine;
        let mut fed: HashSet<usize> = HashSet::new();
        let mut before = Vec::new();
        let mut rest = nodes.into_iter();
        while let Some(node) = rest.next() {
            if self.reads_fed(&node, &fed) {
                let after: Vec<Expr> = std::iter::once(node).chain(rest).collect();
                return (
                    Spine {
                        nodes: before,
                        tail: unit(),
                    },
                    Some(Spine { nodes: after, tail }),
                );
            }
            match self.split_branch(node) {
                Ok((b, a)) => {
                    before.extend(b);
                    let after: Vec<Expr> = a.into_iter().chain(rest).collect();
                    return (
                        Spine {
                            nodes: before,
                            tail: unit(),
                        },
                        Some(Spine { nodes: after, tail }),
                    );
                }
                Err(node) => {
                    fed.extend(self.produces(&node));
                    before.push(*node);
                }
            }
        }
        if self.reads_fed(&tail, &fed) {
            return (
                Spine {
                    nodes: before,
                    tail: unit(),
                },
                Some(Spine {
                    nodes: Vec::new(),
                    tail,
                }),
            );
        }
        if matches!(tail.node, TypedExprNode::Case { .. })
            && matches!(tail.ty, Type::Base(BaseType::Unit))
        {
            match self.split_branch(statement(tail)) {
                Ok((b, a)) => {
                    before.extend(b);
                    return (
                        Spine {
                            nodes: before,
                            tail: unit(),
                        },
                        Some(Spine {
                            nodes: a,
                            tail: unit(),
                        }),
                    );
                }
                Err(node) => {
                    let TypedExprNode::ExprStmt { expr, .. } = node.node else {
                        unreachable!("built a statement")
                    };
                    return (
                        Spine {
                            nodes: before,
                            tail: *expr,
                        },
                        None,
                    );
                }
            }
        }
        (
            Spine {
                nodes: before,
                tail,
            },
            None,
        )
    }

    /// Split the branch `node`, a statement or a binding with its body detached, where an arm of
    /// it splits ([`Cx::split`]): the statements up to the split, and the statements after it.
    /// Before the split, the branch's value is the arm it ran, as a tag whose payload holds the
    /// values the arm's later part reads. After it, a `match` on that tag runs the arm's later
    /// part, and has the branch's value where the branch is bound. An arm that does not split has
    /// an empty first part: all of it runs after the split, so a variable the loop carries is
    /// written in one stage whichever arm runs. Returns `node` rebuilt where no arm splits.
    fn split_branch(&mut self, mut node: Expr) -> Result<(Vec<Expr>, Vec<Expr>), Box<Expr>> {
        let is_branch = match &node.node {
            TypedExprNode::ExprStmt { expr, .. } => {
                matches!(expr.node, TypedExprNode::Case { .. })
            }
            TypedExprNode::Let { bound_expr, .. } => {
                matches!(bound_expr.node, TypedExprNode::Case { .. })
            }
            _ => false,
        };
        if !is_branch {
            return Err(Box::new(node));
        }
        let stmt_id = node.node_id();
        let case_slot = match &mut node.node {
            TypedExprNode::ExprStmt { expr, .. } => expr,
            TypedExprNode::Let { bound_expr, .. } => bound_expr,
            _ => unreachable!("checked above"),
        };
        let mut case = std::mem::take(&mut **case_slot);
        let TypedExprNode::Case { branches, .. } = &mut case.node else {
            unreachable!("checked above")
        };
        let mut parts: Vec<(Option<TypedBinding>, Spine, Option<Spine>)> = Vec::new();
        for branch in branches.iter_mut() {
            let (b, a) = self.split(open(std::mem::take(&mut branch.body)));
            parts.push((branch.pattern.as_ref().map(|p| p.binding.duplicate()), b, a));
        }
        if parts.iter().all(|(_, _, a)| a.is_none()) {
            for (branch, (_, b, _)) in branches.iter_mut().zip(parts) {
                branch.body = close(b);
            }
            **case_slot = case.absorbing_children_capabilities();
            return Err(Box::new(node.absorbing_children_capabilities()));
        }
        let parts: Vec<(Option<TypedBinding>, Spine, Spine)> = parts
            .into_iter()
            .map(|(pattern, b, a)| match a {
                Some(a) => (pattern, b, a),
                None => (
                    pattern,
                    Spine {
                        nodes: Vec::new(),
                        tail: unit(),
                    },
                    b,
                ),
            })
            .collect();
        let _g = provenance::enter(
            stmt_id,
            "transact.split_branch",
            provenance::Nature::Expansion,
        );
        // Each arm's crossing, tag and payload type.
        let mut arms: Vec<(Crossing, Label, Type)> = Vec::new();
        for (i, (pattern, b, a)) in parts.iter().enumerate() {
            let extra: Vec<(Name, Type)> = pattern
                .iter()
                .map(|p| (p.name.clone(), p.ty.clone()))
                .collect();
            let crossing = self.crossing(b, a, &extra, false);
            let payload_ty = self.payload_ty(&crossing);
            arms.push((crossing, Label::new(format!("__arm{i}")), payload_ty));
        }
        let tag_ty = Type::variant(
            arms.iter()
                .map(|(_, tag, ty)| (FieldKey::Name(tag.clone()), ty.clone()))
                .collect(),
        );
        let mut dispatch: Vec<Branch> = Vec::new();
        for (branch, ((_, b, a), (crossing, tag, payload_ty))) in
            branches.iter_mut().zip(parts.into_iter().zip(arms))
        {
            let (mut nodes, payload) = self.snapshot(&crossing);
            let mut b = b;
            b.nodes.append(&mut nodes);
            b.tail = Expr::variant_ctor(tag.clone(), Occurrence::mint(), payload)
                .with_ty(tag_ty.clone());
            branch.body = close(b);
            let payload_binding = self.fresh_binding(Name::fresh("__payload"), payload_ty);
            let body = self.rebind(
                &crossing,
                tvar(&payload_binding.name, payload_binding.ty.clone()),
                a,
            );
            dispatch.push(Branch {
                pattern: Some(Pattern {
                    head: PatternHead::Tag(tag),
                    head_occurrence: Occurrence::mint(),
                    binding: payload_binding,
                    empty_payload: false,
                }),
                guard: Expr::lit(Lit::Bool(true)).with_ty(Type::Base(BaseType::Bool)),
                body,
            });
        }
        let valued = match node.node {
            TypedExprNode::Let { binding, .. } => Some(binding),
            _ => None,
        };
        let tag = self.fresh_binding(Name::fresh("__tag"), tag_ty.clone());
        let tag_value = tvar(&tag.name, tag_ty.clone());
        let case = case.with_ty(tag_ty).absorbing_children_capabilities();
        let before = vec![Expr::let_in_preserving(stmt_id, tag, case, Expr::default())];
        let matched = Expr::new(TypedExprNode::Case {
            scrutinee: Some(Box::new(tag_value)),
            branches: dispatch,
            refuted: Default::default(),
        });
        let after = match valued {
            Some(binding) => {
                let ty = binding.ty.clone();
                vec![let_node(
                    binding,
                    matched.with_ty(ty).absorbing_children_capabilities(),
                )]
            }
            None => vec![statement(
                matched.with_ty(unit_ty()).absorbing_children_capabilities(),
            )],
        };
        Ok((before, after))
    }

    /// Move each read in `before` of a variable that `after` writes to the start of `after`,
    /// where nothing later in `before` uses the value it binds or writes the variable. Such a read
    /// then sees the variable as the code after the split leaves it at the previous position.
    fn sink_reads(&self, before: &mut Spine, after: &mut Spine) {
        let mut written_after = HashSet::new();
        for node in &after.nodes {
            collect_write_targets(node, &mut written_after);
        }
        collect_write_targets(&after.tail, &mut written_after);
        let mut used_later = used_by(&before.tail);
        let mut kept = Vec::new();
        let mut moved = Vec::new();
        for node in std::mem::take(&mut before.nodes).into_iter().rev() {
            let sinks = reads_variable(&node, self.root_cells)
                && matches!(&node.node, TypedExprNode::Let { binding, bound_expr, .. }
                    if !used_later.contains(&binding.name)
                        && matches!(&bound_expr.node, TypedExprNode::Var(m)
                            if written_after.contains(m) && !used_later.contains(m)));
            if sinks {
                moved.push(node);
            } else {
                used_later.extend(used_by(&node));
                kept.push(node);
            }
        }
        kept.reverse();
        moved.reverse();
        before.nodes = kept;
        moved.append(&mut after.nodes);
        after.nodes = moved;
    }

    /// The code `after` reads of what `before` binds, `extra` included: the values, and the
    /// variables `before` declares. At a stage split (`stage`), also the variables declared
    /// outside the loop that `before` writes; one that `after` writes and `before` reads or
    /// writes passes from a later stage back to an earlier one, which is not staged yet.
    fn crossing(
        &self,
        before: &Spine,
        after: &Spine,
        extra: &[(Name, Type)],
        stage: bool,
    ) -> Crossing {
        let mut used = HashSet::new();
        for node in &after.nodes {
            used.extend(used_by(node));
        }
        used.extend(used_by(&after.tail));
        let mut crossing_carried = Vec::new();
        let mut values = Vec::new();
        let mut variables = Vec::new();
        let mut declared = HashSet::new();
        for (name, ty) in extra {
            if used.contains(name) {
                values.push((name.clone(), ty.clone()));
            }
        }
        for node in &before.nodes {
            match &node.node {
                TypedExprNode::Let { binding, .. } if used.contains(&binding.name) => {
                    values.push((binding.name.clone(), binding.ty.clone()));
                }
                TypedExprNode::MutDecl { binding, .. } => {
                    declared.insert(binding.name.clone());
                    if used.contains(&binding.name) {
                        variables.push((binding.name.clone(), binding.ty.clone()));
                    }
                }
                _ => {}
            }
        }
        if stage {
            let mut written_before = HashSet::new();
            let mut used_before = HashSet::new();
            for node in &before.nodes {
                collect_write_targets(node, &mut written_before);
                used_before.extend(used_by(node));
            }
            let mut written_after = HashSet::new();
            for node in &after.nodes {
                collect_write_targets(node, &mut written_after);
            }
            collect_write_targets(&after.tail, &mut written_after);
            let mut carried: Vec<&Name> = written_after
                .iter()
                .filter(|n| {
                    !declared.contains(*n)
                        && !self.root_cells.contains(*n)
                        && !self.by_slot.contains_key(*n)
                        && used_before.contains(*n)
                })
                .collect();
            carried.sort();
            crossing_carried = carried.into_iter().cloned().collect();
            let mut outer: Vec<&Name> = written_before
                .iter()
                .filter(|n| {
                    !declared.contains(*n)
                        && !self.root_cells.contains(*n)
                        && !self.by_slot.contains_key(*n)
                        && used.contains(*n)
                })
                .collect();
            outer.sort();
            for name in outer {
                variables.push((name.clone(), self.type_of(name)));
            }
        }
        Crossing {
            values,
            variables,
            carried: crossing_carried,
        }
    }

    fn crossing_fields(&self, crossing: &Crossing) -> Vec<(Label, Type)> {
        let values = crossing.values.iter().map(|(_, ty)| ty.clone());
        let variables = crossing.variables.iter().map(|(_, history)| {
            history
                .mut_value_type()
                .expect("a crossing variable has a history type")
                .clone()
        });
        values
            .chain(variables)
            .enumerate()
            .map(|(i, ty)| (Label::new(format!("__c{i}")), ty))
            .collect()
    }

    fn payload_ty(&self, crossing: &Crossing) -> Type {
        let fields = self.crossing_fields(crossing);
        if fields.is_empty() {
            unit_ty()
        } else {
            Type::Record(fields)
        }
    }

    /// The reads of the crossing variables at the split, and the record of the crossing values
    /// and those reads.
    fn snapshot(&mut self, crossing: &Crossing) -> (Vec<Expr>, Expr) {
        let fields = self.crossing_fields(crossing);
        let mut nodes = Vec::new();
        let mut values: Vec<Expr> = crossing
            .values
            .iter()
            .map(|(name, ty)| tvar(name, ty.clone()))
            .collect();
        for (name, history) in &crossing.variables {
            let value_ty = history
                .mut_value_type()
                .expect("a crossing variable has a history type")
                .clone();
            let snap = self.fresh_binding(Name::fresh_like(name), value_ty.clone());
            values.push(tvar(&snap.name, value_ty));
            nodes.push(read_node(snap, name, history));
        }
        let record = record(
            fields
                .into_iter()
                .zip(values)
                .map(|((label, _), value)| (label, value))
                .collect(),
        );
        (nodes, record)
    }

    /// `after` under fresh names for the crossing names, each bound from `from`, the record
    /// [`Cx::snapshot`] built: a value by a `let`, a variable by a declaration seeded with its
    /// value at the split.
    fn rebind(&mut self, crossing: &Crossing, from: Expr, after: Spine) -> Expr {
        let (nodes, renames) = self.rebinding(crossing, from);
        let mut after = close(after);
        Subst::renaming(renames).rewrite_expr(&mut after);
        close(Spine { nodes, tail: after })
    }

    /// The statements binding the crossing names afresh from `from`, and the renaming to them.
    fn rebinding(&mut self, crossing: &Crossing, from: Expr) -> (Vec<Expr>, Vec<(Name, Name)>) {
        let fields = self.crossing_fields(crossing);
        let mut nodes = Vec::new();
        let mut renames = Vec::new();
        let names = crossing.values.iter().map(|(name, _)| (name, None)).chain(
            crossing
                .variables
                .iter()
                .map(|(name, history)| (name, Some(history))),
        );
        for ((label, ty), (name, history)) in fields.into_iter().zip(names) {
            let fresh = Name::fresh_like(name);
            let value = field_of(from.duplicate(), &label, &ty);
            match history {
                None => {
                    let b = self.fresh_binding(fresh.clone(), ty);
                    nodes.push(let_node(b, value));
                }
                Some(history) => {
                    self.binder_types.insert(fresh.clone(), history.clone());
                    nodes.push(decl_node(fresh.clone(), history.clone(), value));
                }
            }
            renames.push((name.clone(), fresh));
        }
        (nodes, renames)
    }

    /// Stage the loop statement `node`, its body detached: its body converted, and split into a
    /// loop per stage wherever it reads the value of a block whose request it writes earlier.
    fn stage_loop(&mut self, node: Expr) -> Vec<Expr> {
        if !contains_begin(&node) {
            return vec![node];
        }
        let stmt_id = node.node_id();
        let TypedExprNode::ExprStmt { expr: effect, .. } = node.node else {
            unreachable!("called on a loop statement")
        };
        let Expr {
            node: for_node,
            ty: for_ty,
            user_annotation,
            capabilities,
            own_capabilities,
            node_id: for_id,
            site,
        } = *effect;
        let TypedExprNode::For {
            position,
            target,
            iter,
            body,
        } = for_node
        else {
            unreachable!("called on a loop statement")
        };
        let position: Name = *position;
        let iter = self.expr(*iter);
        let domain = fun_parts(&unboxed_source(&iter).ty).0;
        let ordered = self.loops.last().is_some_and(|f| f.ordered)
            || !loop_induction_writes(&body, self.root_cells).is_empty();
        self.binder_types.insert(position.clone(), domain.clone());
        let item = is_collection(&iter).then(|| {
            let _g = provenance::enter(stmt_id, "transact.key_item", provenance::Nature::Machinery);
            (
                target.name.clone(),
                target.ty.clone(),
                std::rc::Rc::new(iter.duplicate()),
            )
        });
        self.loops.push(Frame {
            position: position.clone(),
            domain: domain.clone(),
            item,
            ordered,
            sites: Vec::new(),
        });
        let body = self.spine(*body, false);
        let frame = self.loops.pop().expect("pushed above");
        let (before, after) = self.split(open(body));
        if after.is_none() && frame.sites.is_empty() {
            let looped = Expr {
                node: TypedExprNode::For {
                    position: Box::new(position),
                    target,
                    iter: Box::new(iter),
                    body: Box::new(close(before)),
                },
                ty: for_ty,
                user_annotation,
                capabilities,
                own_capabilities,
                node_id: for_id,
                site,
            }
            .absorbing_children_capabilities();
            return vec![Expr::expr_stmt_preserving(stmt_id, looped, Expr::default())];
        }
        let g = provenance::enter(stmt_id, "transact.stage", provenance::Nature::Expansion);
        g.blame(&[for_id]);
        let mut out = Vec::new();
        let mut stage = 0usize;
        // A later stage binds the loop's item as the loop does, `position ▷ source`, over a
        // collection; over any other source the item crosses as a value.
        let source = is_collection(&iter).then(|| iter.duplicate());
        let mut loop_item = (target.name.clone(), target.ty.clone());
        let mut cur = (position.clone(), target, iter);
        let mut prefix: Vec<Expr> = Vec::new();
        let mut item_binding: Option<Expr> = None;
        let (mut before, mut after) = (before, after);
        let mut first = Some((user_annotation, own_capabilities, for_id, site));
        loop {
            // What an earlier stage's values rebind is this stage's own.
            if !prefix.is_empty() {
                let mut nodes = std::mem::take(&mut prefix);
                nodes.append(&mut before.nodes);
                before.nodes = nodes;
            }
            if let Some(after) = after.as_mut() {
                self.sink_reads(&mut before, after);
            }
            let slots = self.requested_in(&before, &frame.sites);
            let crossing = match &after {
                Some(after) => {
                    let extra = match (&source, stage) {
                        (Some(_), _) => Vec::new(),
                        (None, 0) => vec![loop_item.clone()],
                        (None, _) => Vec::new(),
                    };
                    self.crossing(&before, after, &extra, true)
                }
                None => Crossing {
                    values: Vec::new(),
                    variables: Vec::new(),
                    carried: Vec::new(),
                },
            };
            // A variable of the program's is refused (`docs/chl-spec.md`, "A block is also the
            // value it computes"). The variable exception elimination gives a loop whose body
            // raises passes through its blocks whenever a raise escapes one, which the language
            // accepts.
            let (escapes, user): (Vec<&Name>, Vec<&Name>) =
                crossing.carried.iter().partition(|n| n.is_exception_loop());
            if !user.is_empty() {
                let names: Vec<String> = user.iter().map(|n| format!("`{n}`")).collect();
                self.gap(
                    stmt_id,
                    &format!(
                        "this loop writes {} after it reads a block's value and uses it before \
                         the block, which passes the variable's value through the block; that \
                         is not staged yet",
                        names.join(", ")
                    ),
                );
            } else if !escapes.is_empty() {
                self.gap(
                    stmt_id,
                    "an exception that escapes a block in this loop stops the loop, which \
                     passes the loop's state through the block; that is not staged yet",
                );
            }
            let mut nodes: Vec<Expr> = item_binding.take().into_iter().collect();
            nodes.extend(self.slot_declarations(&slots, &domain));
            let Spine {
                nodes: before_nodes,
                tail: before_tail,
            } = before;
            nodes.extend(before_nodes);
            let mut fields: Vec<(Label, Expr)> = Vec::new();
            if !crossing.is_empty() {
                let (reads, record) = self.snapshot(&crossing);
                nodes.extend(reads);
                fields.push((Label::new("__crossing"), record));
            }
            let (reads, requests) = self.slot_reads(&slots, &domain);
            nodes.extend(reads);
            fields.extend(requests);
            let mut channel = None;
            if after.is_some() || !slots.is_empty() {
                let name = Name::fresh(format!("__stage{stage}"));
                let (feed, channel_ty, record_ty) = self.channel(&name, fields);
                nodes.push(feed);
                for &s in &slots {
                    self.give_source(s, &name, &channel_ty, &record_ty);
                }
                channel = Some((name, channel_ty, record_ty));
            }
            let body = close(Spine {
                nodes,
                tail: if after.is_some() { unit() } else { before_tail },
            });
            let (position_now, target_now, iter_now) = cur;
            let stage_position = position_now.clone();
            let looped = match first.take() {
                Some((user_annotation, own_capabilities, node_id, site)) => Expr {
                    node: TypedExprNode::For {
                        position: Box::new(position_now),
                        target: target_now,
                        iter: Box::new(iter_now),
                        body: Box::new(body),
                    },
                    ty: for_ty.clone(),
                    user_annotation,
                    capabilities: capabilities.clone(),
                    own_capabilities,
                    node_id,
                    site,
                },
                None => Expr::new(TypedExprNode::For {
                    position: Box::new(position_now),
                    target: target_now,
                    iter: Box::new(iter_now),
                    body: Box::new(body),
                })
                .with_ty(for_ty.clone()),
            }
            .absorbing_children_capabilities();
            out.push(if stage == 0 {
                Expr::expr_stmt_preserving(stmt_id, looped, Expr::default())
            } else {
                statement(looped)
            });
            let Some(after_spine) = after else {
                break;
            };
            let (channel, channel_ty, record_ty) =
                channel.expect("a split loop feeds a stage channel");
            let next_position = Name::fresh_like(&position);
            self.binder_types
                .insert(next_position.clone(), domain.clone());
            let item = self.fresh_binding(Name::fresh("__stage_item"), record_ty.clone());
            let iter = self.stage_source(&channel, &channel_ty, &record_ty, &domain);
            let (nodes, mut renames) = if crossing.is_empty() {
                (Vec::new(), Vec::new())
            } else {
                let fields_ty = self.payload_ty(&crossing);
                let from = field_of(
                    tvar(&item.name, record_ty.clone()),
                    &Label::new("__crossing"),
                    &fields_ty,
                );
                self.rebinding(&crossing, from)
            };
            if let Some(source) = &source {
                let next_item = Name::fresh_like(&loop_item.0);
                let mut bound = let_node(
                    self.fresh_binding(next_item.clone(), loop_item.1.clone()),
                    Expr::apply(tvar(&next_position, domain.clone()), source.duplicate())
                        .with_ty(loop_item.1.clone()),
                );
                Subst::renaming(vec![(stage_position.clone(), next_position.clone())])
                    .rewrite_expr(&mut bound);
                renames.push((loop_item.0.clone(), next_item.clone()));
                loop_item.0 = next_item;
                item_binding = Some(bound);
            }
            renames.push((stage_position, next_position.clone()));
            let mut after_expr = close(after_spine);
            Subst::renaming(renames).rewrite_expr(&mut after_expr);
            prefix = nodes;
            cur = (next_position, item, iter);
            stage += 1;
            let (b, a) = self.split(open(after_expr));
            before = b;
            after = a;
        }
        out
    }

    /// The declarations of the request variables of `slots`, each `` `idle `` until its block
    /// runs, in a loop over `domain` (`unit` outside every loop).
    fn slot_declarations(&mut self, slots: &[usize], domain: &Type) -> Vec<Expr> {
        slots
            .iter()
            .map(|&s| {
                let (slot, item_ty) = (self.sites[s].slot.clone(), self.sites[s].item_ty.clone());
                let history = Type::mutable(domain.clone(), tap_variant_ty(item_ty.clone()));
                self.binder_types.insert(slot.clone(), history.clone());
                decl_node(slot, history, tap_idle(item_ty))
            })
            .collect()
    }

    /// The reads of the request variables of `slots` at the end of their stage, and the fields of
    /// the stage's record that carry them.
    fn slot_reads(&mut self, slots: &[usize], domain: &Type) -> (Vec<Expr>, Vec<(Label, Expr)>) {
        let mut reads = Vec::new();
        let mut fields = Vec::new();
        for &s in slots {
            let (slot, item_ty, label) = (
                self.sites[s].slot.clone(),
                self.sites[s].item_ty.clone(),
                self.sites[s].label.clone(),
            );
            let tap_ty = tap_variant_ty(item_ty);
            let history = Type::mutable(domain.clone(), tap_ty.clone());
            let read = self.fresh_binding(Name::fresh_like(&slot), tap_ty.clone());
            fields.push((label, tvar(&read.name, tap_ty)));
            reads.push(read_node(read, &slot, &history));
        }
        (reads, fields)
    }

    /// The declaration of the stage channel `name` with the record of `fields`, which goes to the
    /// top-level statement spine, and the feed of that record: the feed, the channel's type and
    /// the record's. The channel's domain is its own `Type::ChanDom`, as a channel the program
    /// declares has, so `channelize` gives it the positions its feeds reach: a feed under a branch
    /// reaches only the positions where the branch holds.
    fn channel(&mut self, name: &Name, fields: Vec<(Label, Expr)>) -> (Expr, Type, Type) {
        let value = record(fields);
        let record_ty = value.ty.clone();
        let channel_ty = Type::feed(
            Type::ChanDom(name.clone(), crate::ccl::ChanLevel(0)),
            record_ty.clone(),
        );
        let mut feed = Expr::feed(name.clone(), Occurrence::mint(), value);
        if let TypedExprNode::Feed { row, .. } = &mut feed.node {
            *row = record_ty.clone();
        }
        let mut defer = Expr::new(TypedExprNode::Defer);
        defer.ty = channel_ty.clone();
        let decl = self.fresh_binding(name.clone(), channel_ty.clone());
        self.decls.push(let_node(decl, defer));
        (statement(feed.with_ty(unit_ty())), channel_ty, record_ty)
    }

    /// Give site `s` its source: the request field of the stage channel `channel`,
    /// `channel ≫ .field ≫ variant_project(`fired)`, the positions its block ran at, each with its
    /// inputs.
    fn give_source(&mut self, s: usize, channel: &Name, channel_ty: &Type, record_ty: &Type) {
        let item_ty = self.sites[s].item_ty.clone();
        let label = self.sites[s].label.clone();
        let source = crate::ccl::ccl_utils::chain_typed(
            vec![
                tvar(channel, channel_ty.clone()),
                Expr::proj_field(label).with_ty(Type::fun(
                    record_ty.clone(),
                    tap_variant_ty(item_ty.clone()),
                )),
                fired_project(item_ty.clone()),
            ],
            Type::data_fun(
                channel_ty
                    .as_feed()
                    .expect("a stage channel is a feed")
                    .0
                    .clone(),
                item_ty,
            ),
        );
        self.sites[s].raw.source = source;
        self.sites[s].sourced = true;
    }

    /// The source of a loop's later stage: the stage channel `channel` of the stage before it,
    /// whose type is `channel_ty` and whose record is `record_ty`, at the positions of the loops
    /// around it.
    fn stage_source(
        &mut self,
        channel: &Name,
        channel_ty: &Type,
        record_ty: &Type,
        domain: &Type,
    ) -> Expr {
        let all = tvar(channel, channel_ty.clone());
        if self.loops.is_empty() {
            return all;
        }
        let q = Name::fresh("__inner");
        self.binder_types.insert(q.clone(), domain.clone());
        let mut frames = self.loops.clone();
        frames.push(Frame {
            position: q.clone(),
            domain: domain.clone(),
            item: None,
            ordered: false,
            sites: Vec::new(),
        });
        let (key, _) = key_of(&frames);
        let read = Expr::apply(key, all).with_ty(record_ty.clone());
        Expr::lambda(q, Occurrence::mint(), domain.clone(), read)
            .with_ty(Type::data_fun(domain.clone(), record_ty.clone()))
    }

    /// Feed each segment of the top-level spine its stage channel: the requests of the blocks in
    /// it, before the first statement after it that reads one of their values.
    fn top_segments(&mut self, program: Expr) -> Expr {
        let mut spine = open(program);
        let mut out: Vec<Expr> = Vec::new();
        let mut stage = 0usize;
        loop {
            let (before, after) = self.split(spine);
            let sites = self.top_sites.clone();
            let slots = self.requested_in(&before, &sites);
            let Spine {
                nodes: before_nodes,
                tail: before_tail,
            } = before;
            if slots.is_empty() {
                out.extend(before_nodes);
            } else {
                let parent = before_nodes
                    .first()
                    .map_or_else(|| before_tail.node_id(), Expr::node_id);
                let _g = provenance::enter(parent, "transact.stage", provenance::Nature::Expansion);
                let declarations = self.slot_declarations(&slots, &unit_ty());
                let (reads, fields) = self.slot_reads(&slots, &unit_ty());
                let name = Name::fresh(format!("__top{stage}"));
                let (feed, channel_ty, record_ty) = self.channel(&name, fields);
                for &s in &slots {
                    self.give_source(s, &name, &channel_ty, &record_ty);
                }
                out.append(&mut self.decls);
                out.extend(declarations);
                out.extend(before_nodes);
                out.extend(reads);
                out.push(feed);
            }
            stage += 1;
            match after {
                None => {
                    return close(Spine {
                        nodes: out,
                        tail: before_tail,
                    });
                }
                Some(after) => spine = after,
            }
        }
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

/// Collect into `out` the binder of each read in `e` of a variable that is not a cell.
fn collect_variable_reads(e: &Expr, root_cells: &HashSet<Name>, out: &mut HashSet<Name>) {
    if reads_variable(e, root_cells)
        && let TypedExprNode::Let { binding, .. } = &e.node
    {
        out.insert(binding.name.clone());
    }
    e.walk_children(|c| collect_variable_reads(c, root_cells, out));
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
