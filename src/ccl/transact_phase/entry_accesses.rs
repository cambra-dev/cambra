//! Entry regions for commit validation and updates of materialized maps.

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::ccl::{
    BaseType, BinOpKind, Builtin, Expr, Label, Lit, Name, RecordEntry, Type, TypedExprNode as Node,
    capabilities::{Capability, CapabilitySet, Effect, Requirement},
    ccl_utils::{free_names_in_value, unit_expr},
    mut_elim::{binding, keeps, tvar},
    mut_read::ReadFootprints,
    place::{Footprint, FootprintKey, FootprintStep},
    provenance::NodeId,
    ty::TypeKind,
};

fn map_key_type(ty: &Type) -> Option<BaseType> {
    let Some([witness]) = ty.sum() else {
        return None;
    };
    if ty.domain() != Some(Type::WitnessRef(*witness.id())) {
        return None;
    }
    let TypeKind::SubtypesOf(key) = witness.type_kind() else {
        return None;
    };
    match key.peel_refinements() {
        Type::Base(base @ (BaseType::Int | BaseType::String | BaseType::Bool)) => {
            Some(base.clone())
        }
        _ => None,
    }
}

fn literal_type(lit: &Lit) -> BaseType {
    match lit {
        Lit::Int(_) => BaseType::Int,
        Lit::String(_) => BaseType::String,
        Lit::Bool(_) => BaseType::Bool,
        Lit::Unit => BaseType::Unit,
    }
}

fn entry(region: &Footprint, access: &Footprint) -> Option<Option<FootprintKey>> {
    if !region.covers(access) {
        return None;
    }
    match access.path.get(region.path.len()) {
        Some(FootprintStep::Index(key)) => Some(key.clone()),
        _ => None,
    }
}

fn entries(
    set: &CapabilitySet,
    region: &Footprint,
    query: &Capability,
) -> Option<BTreeSet<Option<FootprintKey>>> {
    set.items()
        .filter(|item| item.may_include(&mut crate::ccl::infer::solver::Closed::default(), query))
        .map(|item| entry(region, &item.footprint()?))
        .collect()
}

fn literal_entries(keys: &BTreeSet<Option<FootprintKey>>, base: &BaseType) -> Option<Vec<Expr>> {
    keys.iter()
        .map(|key| match key {
            Some(FootprintKey::Literal(lit)) if literal_type(lit) == *base => {
                Some(Expr::lit(lit.clone()).with_ty(Type::Base(base.clone())))
            }
            _ => None,
        })
        .collect()
}

fn scalar_key(ty: &Type, base: &BaseType) -> bool {
    matches!(ty.peel_refinements(), Type::Base(ty) if ty == base)
}

fn visit_all(term: &Expr, visit: &mut impl FnMut(&Expr)) {
    stacker::maybe_grow(512 * 1024, 1024 * 1024, || {
        visit(term);
        term.walk_children(|child| visit_all(child, visit));
    });
}

// A decision field can keep a key alive. Restrict captures to uses demanded by
// the original decision, including bindings read by its unconditional operands.
fn visit_unconditional<'a>(
    term: &'a Expr,
    demanded: &mut HashSet<Name>,
    visit: &mut impl FnMut(&'a Expr),
) {
    stacker::maybe_grow(512 * 1024, 1024 * 1024, || {
        visit(term);
        match &term.node {
            Node::Var(name) => {
                demanded.insert(name.clone());
            }
            Node::Let {
                binding,
                bound_expr,
                body,
            } => {
                visit_unconditional(body, demanded, visit);
                if demanded.remove(&binding.name) {
                    visit_unconditional(bound_expr, demanded, visit);
                }
            }
            Node::Case {
                scrutinee: Some(scrutinee),
                ..
            } => {
                visit_unconditional(scrutinee, demanded, visit);
            }
            Node::Case { branches, .. } => {
                if let Some(first) = branches.first() {
                    visit_unconditional(&first.guard, demanded, visit);
                }
            }
            Node::BinOp {
                left,
                op: BinOpKind::BoolLogic(_),
                ..
            } => {
                visit_unconditional(left, demanded, visit);
            }
            Node::ExprStmt { .. }
            | Node::Apply { .. }
            | Node::Tuple(_)
            | Node::Record(_)
            | Node::MutWrite { .. }
            | Node::Feed { .. }
            | Node::BinOp { .. }
            | Node::UnaryOp { .. }
            | Node::VariantCtor { .. }
            | Node::Cast { .. } => {
                term.walk_children(|child| visit_unconditional(child, demanded, visit));
            }
            _ => {}
        }
    });
}

struct Reads<'a> {
    block: &'a Expr,
    footprints: ReadFootprints,
    // Only surrounding and spine bindings can appear in a field of the decision.
    unconditional: HashMap<NodeId, &'a Type>,
}

impl<'a> Reads<'a> {
    fn new(block: &'a Expr, roots: &[Name]) -> Self {
        let footprints = ReadFootprints::collect_for(block, |name| roots.contains(name));
        let mut available = free_names_in_value(block);
        available.extend(block.chain_statements().into_iter().filter_map(|stmt| {
            let Node::Let {
                binding,
                bound_expr,
                ..
            } = &stmt.node
            else {
                return None;
            };
            ((binding.transparency == crate::ccl::BindingTransparency::Transparent
                && keeps(bound_expr))
                || matches!(bound_expr.node, Node::Var(_) | Node::Lit(_)))
            .then(|| binding.name.clone())
        }));
        let mut unconditional = HashMap::new();
        visit_unconditional(block, &mut HashSet::new(), &mut |term| {
            if matches!(&term.node, Node::Var(name) if available.contains(name)) {
                unconditional.insert(term.node_id(), &term.ty);
            }
        });
        Self {
            block,
            footprints,
            unconditional,
        }
    }

    fn entries(
        &self,
        name: &Name,
        ty: &Type,
        base: &BaseType,
        query: &Capability,
    ) -> Option<Vec<Expr>> {
        let mut keys = BTreeSet::new();
        let own_root = Footprint::from(name.clone());
        let mut complete = true;
        visit_all(self.block, &mut |term| {
            if !complete || !term.own_capabilities.set().may_include(query) {
                return;
            }
            // A declared access can stand independently of a syntactic lookup.
            if !matches!(&term.node, Node::Var(root) if root == name) {
                complete = false;
                return;
            }
            let accesses =
                self.footprints
                    .regions_at(term.node_id(), name, ty, |at, key| match key {
                        FootprintKey::Literal(lit) => literal_type(lit) == *base,
                        FootprintKey::Value(_) => self
                            .unconditional
                            .get(&at)
                            .is_some_and(|ty| scalar_key(ty, base)),
                    });
            for access in accesses {
                match entry(&own_root, &access) {
                    Some(Some(key)) => {
                        keys.insert(key);
                    }
                    _ => complete = false,
                }
            }
        });
        if !complete || keys.is_empty() {
            return None;
        }
        Some(
            keys.into_iter()
                .map(|key| match key {
                    FootprintKey::Literal(lit) => Expr::lit(lit).with_ty(Type::Base(base.clone())),
                    FootprintKey::Value(name) => tvar(&name, Type::Base(base.clone())),
                })
                .collect(),
        )
    }
}

fn inserted_key<'a>(value: &'a mut Expr, name: &Name) -> Option<&'a mut Expr> {
    let Node::Apply { argument, function } = &mut value.node else {
        return None;
    };
    let Node::Tuple(parts) = &mut argument.node else {
        return None;
    };
    let [map, key, _] = parts.as_mut_slice() else {
        return None;
    };
    (matches!(function.node, Node::Builtin(Builtin::Insert))
        && matches!(&map.node, Node::Var(root) if root == name))
    .then_some(key)
}

fn spine_writes(term: &mut Expr, visit: &mut impl FnMut(NodeId, &Name, &mut Expr)) {
    let mut at = term;
    loop {
        match &mut at.node {
            Node::ExprStmt { expr, body } => {
                let id = expr.node_id();
                if let Node::MutWrite { place, value } = &mut expr.node {
                    visit(id, &place.root, value);
                }
                at = body;
            }
            Node::Let { body, .. } | Node::MutDecl { body, .. } => at = body,
            _ => return,
        }
    }
}

#[derive(Default)]
struct Captures {
    keys: HashMap<NodeId, Name>,
}

impl Captures {
    fn writes(&mut self, block: &mut Expr, name: &Name, base: &BaseType) -> Option<Vec<Expr>> {
        let mut writes = HashSet::new();
        visit_all(block, &mut |term| {
            if matches!(&term.node, Node::MutWrite { place, .. } if &place.root == name) {
                writes.insert(term.node_id());
            }
        });
        let mut captures = Vec::new();
        spine_writes(block, &mut |id, root, value| {
            if root == name
                && let Some(key) = inserted_key(value, root)
                && scalar_key(&key.ty, base)
                && (keeps(key) || matches!(key.node, Node::Lit(_) | Node::Var(_)))
            {
                writes.remove(&id);
                captures.push((id, Name::fresh("__entry_key")));
            }
        });
        if !writes.is_empty() || captures.is_empty() {
            return None;
        }
        let terms = captures
            .iter()
            .map(|(_, name)| tvar(name, Type::Base(base.clone())))
            .collect();
        self.keys.extend(captures);
        Some(terms)
    }

    fn bind(mut self, block: &mut Expr) {
        let mut at = block;
        loop {
            let capture = match &mut at.node {
                Node::ExprStmt { expr, .. } => self.keys.remove(&expr.node_id()).map(|name| {
                    let Node::MutWrite { place, value } = &mut expr.node else {
                        unreachable!()
                    };
                    let key = inserted_key(value, &place.root).expect("checked during planning");
                    let ty = key.ty.clone();
                    let value = std::mem::replace(key, tvar(&name, ty.clone()));
                    (binding(name, ty), value)
                }),
                _ => None,
            };
            if let Some((binding, key)) = capture {
                let body = std::mem::take(at);
                *at = Expr::let_in(binding, key, body);
            }
            match &mut at.node {
                Node::Let { body, .. }
                | Node::ExprStmt { body, .. }
                | Node::MutDecl { body, .. } => at = body,
                _ => return,
            }
        }
    }
}

fn closed(set: &CapabilitySet) -> bool {
    set.vars.is_empty() && set.named_requires.is_empty() && set.named_causes.is_empty()
}

pub(super) fn plan(
    set: &CapabilitySet,
    additional: &CapabilitySet,
    block: &mut Expr,
    reads: &[Name],
    writes: &[Name],
    value_ty: impl Fn(&Name) -> Type,
) -> Option<Expr> {
    if !closed(set) || !closed(additional) {
        return None;
    }
    let mut entry_reads = Vec::new();
    let mut entry_writes = Vec::new();
    let mut captures = Captures::default();
    let mut read_candidates = Vec::new();
    for name in reads {
        let ty = value_ty(name);
        let Some(base) = map_key_type(&ty) else {
            continue;
        };
        let region = super::record_cells::footprint(name);
        let patches_map = writes.contains(name);
        if patches_map {
            let query = Capability::Causes(Effect::WriteTxn(region.clone()));
            let Some(keys) = entries(set, &region, &query).filter(|keys| !keys.is_empty()) else {
                continue;
            };
            let Some(keys) = literal_entries(&keys, &base).or_else(|| {
                if additional.may_include(&query) {
                    None
                } else {
                    captures.writes(block, name, &base)
                }
            }) else {
                continue;
            };
            entry_writes.push((name.field_key(), tuple(keys)));
        }
        let query = Capability::Requires(Requirement::read_txn_region(region.clone()));
        if let Some(keys) = entries(set, &region, &query)
            && (!keys.is_empty() || patches_map)
        {
            if let Some(keys) = literal_entries(&keys, &base) {
                entry_reads.push((name.field_key(), tuple(keys)));
            } else if !additional.may_include(&query) {
                read_candidates.push((name, ty, base, query));
            }
        }
    }
    if !read_candidates.is_empty() {
        let analysis = Reads::new(block, reads);
        for (name, ty, base, query) in read_candidates {
            if let Some(keys) = analysis.entries(name, &ty, &base, &query) {
                entry_reads.push((name.field_key(), tuple(keys)));
            }
        }
    }
    captures.bind(block);
    let mut fields = Vec::new();
    if !entry_reads.is_empty() {
        fields.push((Label::fixed("reads"), record(entry_reads)));
    }
    if !entry_writes.is_empty() {
        fields.push((Label::fixed("writes"), record(entry_writes)));
    }
    (!fields.is_empty()).then(|| record(fields))
}

fn tuple(keys: Vec<Expr>) -> Expr {
    if keys.is_empty() {
        return unit_expr();
    }
    let ty = Type::Tuple(keys.iter().map(|term| term.ty.clone()).collect());
    Expr::tuple(keys).with_ty(ty)
}

fn record(fields: Vec<(Label, Expr)>) -> Expr {
    let ty = Type::record(
        fields
            .iter()
            .map(|(label, term)| (label.clone(), term.ty.clone()))
            .collect(),
    );
    Expr::new(Node::Record(RecordEntry::minted(fields))).with_ty(ty)
}
