//! Entry regions for commit validation and updates of materialized maps.

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::ccl::{
    BaseType, BinOpKind, Expr, Label, Name, ProjKey, RecordEntry, Type, TypedExprNode as Node,
    capabilities::{Capability, CapabilitySet, Effect, Requirement},
    ccl_utils::{free_names_in_value, unit_expr},
    mut_elim::{binding, keeps, tvar},
    mut_read::selections::{Selected, Selecting, Selector, Step},
    place::{EvaluatedKey, Footprint, FootprintStep, Place, Projection},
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
    let TypeKind::LosslessSubtypesOf(key) = witness.type_kind() else {
        return None;
    };
    match key.peel_refinements() {
        Type::Base(base @ (BaseType::Int | BaseType::String | BaseType::Bool)) => {
            Some(base.clone())
        }
        _ => None,
    }
}

fn entry(region: &Footprint, access: &Footprint) -> Option<Option<EvaluatedKey>> {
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
) -> Option<BTreeSet<Option<EvaluatedKey>>> {
    set.items()
        .filter(|item| item.may_include(&mut crate::ccl::infer::solver::Closed::default(), query))
        .map(|item| entry(region, item.footprint()?))
        .collect()
}

fn literal_entries(keys: &BTreeSet<Option<EvaluatedKey>>, base: &BaseType) -> Option<Vec<Expr>> {
    keys.iter()
        .map(|key| match key {
            Some(EvaluatedKey::Literal(lit)) if lit.base_type() == *base => {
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

/// One step of a selection from a root cell's read, a key with its occurrence, which decides
/// whether the decision can evaluate it.
#[derive(Clone)]
enum Part {
    Field(ProjKey),
    Entry {
        key: Option<EvaluatedKey>,
        occurrence: NodeId,
    },
}

/// A selection from the read at `mention`.
#[derive(Clone)]
struct Selection {
    mention: NodeId,
    path: Vec<Part>,
    /// Whether the selection is a checked lookup's `Option`, holding the entry `path` names.
    in_option: bool,
}

impl Selected for Selection {
    fn select(&mut self, step: &Step<'_>) {
        self.path.push(match step {
            Step::Same | Step::Collection(_) => return,
            Step::Field(key) => Part::Field((*key).clone()),
            Step::Entry(key) | Step::Checked(key) => Part::Entry {
                key: EvaluatedKey::of(key),
                occurrence: key.node_id(),
            },
        });
        self.in_option = matches!(step, Step::Checked(_));
    }

    fn option_payload(&self) -> Option<Self> {
        self.in_option.then(|| Self {
            in_option: false,
            ..self.clone()
        })
    }
}

/// The selections a block's uses demand of each read of its root cells, by the rules inference
/// records a read's region by (`crate::ccl::mut_read::selections`). Inference records each
/// region on the mention, where a key bound after the mention has no name; the decision needs
/// that key's term.
#[derive(Default)]
struct Selections {
    demanded: HashMap<NodeId, Vec<Vec<Part>>>,
}

/// The walk over a block that follows its reads' selections, as inference's emission does.
struct SelectionWalk<'r> {
    roots: &'r [Name],
    selector: Selector<Selection>,
    selections: Selections,
}

impl Selecting for SelectionWalk<'_> {
    type Selection = Selection;

    fn selector(&mut self) -> &mut Selector<Selection> {
        &mut self.selector
    }

    fn demand(&mut self, selection: Selection) {
        self.selections
            .demanded
            .entry(selection.mention)
            .or_default()
            .push(selection.path);
    }
}

impl SelectionWalk<'_> {
    fn visit(&mut self, expr: &Expr) {
        stacker::maybe_grow(512 * 1024, 1024 * 1024, || self.visit_node(expr));
    }

    fn visit_node(&mut self, expr: &Expr) {
        let operand = self.enter_selecting(expr);
        let began = match &expr.node {
            Node::Var(name) => self.use_copy(name).or_else(|| {
                self.roots.contains(name).then(|| Selection {
                    mention: expr.node_id(),
                    path: Vec::new(),
                    in_option: false,
                })
            }),
            Node::Let {
                binding,
                bound_expr,
                body,
            } => {
                self.take_selection(bound_expr.node_id());
                self.visit(bound_expr);
                let selection = self.selection_taken();
                self.with_copy(binding, selection, |walk| walk.visit(body));
                None
            }
            Node::Case {
                scrutinee: Some(scrutinee),
                branches,
                ..
            } => {
                self.take_selection(scrutinee.node_id());
                self.visit(scrutinee);
                let selection = self.selection_taken();
                let payload = self.match_payload(selection, branches);
                for branch in branches {
                    let arm = |walk: &mut Self| {
                        walk.visit(&branch.guard);
                        walk.visit(&branch.body);
                    };
                    match payload.as_ref().and(branch.pattern.as_ref()) {
                        Some(pattern) => self.with_copy(&pattern.binding, payload.clone(), arm),
                        None => arm(self),
                    }
                }
                None
            }
            _ => {
                expr.walk_children(|child| self.visit(child));
                None
            }
        };
        let taken = operand.and_then(|_| self.selection_taken());
        self.yield_selection(expr, began, taken);
    }
}

impl Selections {
    fn of(block: &Expr, roots: &[Name]) -> Self {
        let mut walk = SelectionWalk {
            roots,
            selector: Selector::default(),
            selections: Self::default(),
        };
        walk.visit(block);
        walk.selections
    }

    /// The regions of `root` the read at `mention` requires, keeping only the keys `available`
    /// accepts at their occurrences.
    fn regions_at(
        &self,
        mention: NodeId,
        root: &Name,
        available: impl Fn(NodeId, &EvaluatedKey) -> bool,
    ) -> Vec<Footprint> {
        let paths = self.demanded.get(&mention).unwrap_or_else(|| {
            panic!("the read of `{root}` at {mention:?} is no mention the walk saw")
        });
        let mut regions: Vec<Footprint> = Vec::new();
        for path in paths {
            let mut region = Footprint::from(root.clone());
            for part in path {
                region.path.push(match part {
                    Part::Field(key) => FootprintStep::Field(key.clone()),
                    Part::Entry { key, occurrence } => {
                        FootprintStep::Index(key.clone().filter(|key| available(*occurrence, key)))
                    }
                });
            }
            if region.path.is_empty() {
                return vec![region];
            }
            if !regions.iter().any(|other| other.covers(&region)) {
                regions.retain(|other| !region.covers(other));
                regions.push(region);
            }
        }
        regions
    }
}

struct Reads<'a> {
    block: &'a Expr,
    selections: Selections,
    // Only surrounding and spine bindings can appear in a field of the decision.
    unconditional: HashMap<NodeId, &'a Type>,
}

impl<'a> Reads<'a> {
    fn new(block: &'a Expr, roots: &[Name]) -> Self {
        let selections = Selections::of(block, roots);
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
            selections,
            unconditional,
        }
    }

    fn entries(&self, name: &Name, base: &BaseType, query: &Capability) -> Option<Vec<Expr>> {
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
            let accesses = self
                .selections
                .regions_at(term.node_id(), name, |at, key| match key {
                    EvaluatedKey::Literal(lit) => lit.base_type() == *base,
                    EvaluatedKey::Value(_) => self
                        .unconditional
                        .get(&at)
                        .is_some_and(|ty| scalar_key(ty, base)),
                });
            // Inference recorded the same selections on the mention, with a key bound after it
            // as any key, so a read it recorded whole is whole here as well.
            assert!(
                !accesses
                    .iter()
                    .all(|access| entry(&own_root, access).is_some())
                    || entries(&term.own_capabilities.set(), &own_root, query).is_some(),
                "planning selects entries of the read of `{name}` that inference recorded whole"
            );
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
                    EvaluatedKey::Literal(lit) => Expr::lit(lit).with_ty(Type::Base(base.clone())),
                    EvaluatedKey::Value(name) => tvar(&name, Type::Base(base.clone())),
                })
                .collect(),
        )
    }
}

fn entry_key(place: &mut Place) -> Option<&mut Expr> {
    let [Projection::Index(key)] = place.path.as_mut_slice() else {
        return None;
    };
    Some(key)
}

fn spine_writes(term: &mut Expr, visit: &mut impl FnMut(NodeId, &mut Place)) {
    let mut at = term;
    loop {
        match &mut at.node {
            Node::ExprStmt { expr, body } => {
                let id = expr.node_id();
                if let Node::MutWrite { place, .. } = &mut expr.node {
                    visit(id, place);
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
    /// The terms of the keys a block's assignments to `name` write, captured where they are
    /// made, or `None` where an assignment's key is not one the decision can name.
    ///
    /// An assignment of an entry in a loop is not observed: it replaces or removes the entry
    /// without reading it, and the decision carries it as an edit (`mut_elim::loop_edit_roots`),
    /// so the store applies it to the entry as it stands at the commit. A loop's assignment
    /// through an entry into what the entry holds reads the entry, and leaves the map unplanned.
    fn writes(
        &mut self,
        block: &mut Expr,
        name: &Name,
        base: &BaseType,
        loop_edits: &HashSet<Name>,
    ) -> Option<Vec<Expr>> {
        fn visit(
            term: &Expr,
            name: &Name,
            in_loop: bool,
            writes: &mut HashSet<NodeId>,
            looped: &mut bool,
        ) {
            if let Node::MutWrite { place, .. } = &term.node
                && place.binding_name() == name
            {
                *looped |= in_loop;
                if !(in_loop && matches!(place.path.as_slice(), [Projection::Index(_)])) {
                    writes.insert(term.node_id());
                }
            }
            let in_loop = in_loop || matches!(term.node, Node::For { .. });
            term.walk_children(|child| visit(child, name, in_loop, writes, looped));
        }
        let mut writes = HashSet::new();
        let mut looped = false;
        visit(block, name, false, &mut writes, &mut looped);
        if looped && !loop_edits.contains(name) {
            return None;
        }
        let blind = looped;
        let mut captures = Vec::new();
        spine_writes(block, &mut |id, place| {
            if place.binding() == Some(name)
                && let Some(key) = entry_key(place)
                && scalar_key(&key.ty, base)
                && (keeps(key) || matches!(key.node, Node::Lit(_) | Node::Var(_)))
            {
                writes.remove(&id);
                captures.push((id, Name::fresh("__entry_key")));
            }
        });
        if !writes.is_empty() || (captures.is_empty() && !blind) {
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
                    let Node::MutWrite { place, .. } = &mut expr.node else {
                        unreachable!()
                    };
                    let key = entry_key(place).expect("checked during planning");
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

/// A point read can use the root even when the key is conditional or the writer
/// replaces the map. Validation still needs its own proof that it can enumerate
/// the keys. A projected write can introduce a read of the old map during lowering.
pub(super) fn point_reads(
    set: &CapabilitySet,
    additional: &CapabilitySet,
    reads: &[Name],
    value_ty: impl Fn(&Name) -> Type,
) -> Vec<Label> {
    if !closed(set) || !closed(additional) {
        return Vec::new();
    }
    reads
        .iter()
        .filter_map(|name| {
            map_key_type(&value_ty(name))?;
            let region = super::product_cells::footprint(name);
            let query = Capability::Requires(Requirement::read_cell_region(region.clone()));
            let keys = entries(set, &region, &query)?;
            (!keys.is_empty() && !additional.may_include(&query)).then(|| name.field_key())
        })
        .collect()
}

pub(super) fn plan(
    (option, param): (
        &std::rc::Rc<crate::ccl::nominal::NominalDecl>,
        &super::WriterParam,
    ),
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
    let observe = |name: &Name, keys: Vec<Expr>| {
        use crate::ccl::{Builtin, Duplicate};
        let index = reads
            .iter()
            .position(|k| k == name)
            .expect("a planned entry has a snapshot slot");
        let value = param
            .snapshot(index)
            .ty
            .peel_refinements()
            .codomain()
            .expect("a planned map has a value type");
        let answer = Type::option_of(option, value);
        tuple(
            keys.into_iter()
                .map(|key| {
                    let pair = tuple(vec![param.snapshot(index), key.duplicate()]);
                    let lookup = Expr::builtin(Builtin::LookupChecked)
                        .with_ty(Type::fun(pair.ty.clone(), answer.clone()));
                    let original = Expr::apply(pair, lookup).with_ty(answer.clone());
                    tuple(vec![key, original])
                })
                .collect(),
        )
    };
    let mut entry_reads = Vec::new();
    let mut entry_writes = Vec::new();
    let mut captures = Captures::default();
    let loop_edits = crate::ccl::mut_elim::loop_edit_roots(block);
    let mut read_candidates = Vec::new();
    for name in reads {
        let ty = value_ty(name);
        let Some(base) = map_key_type(&ty) else {
            continue;
        };
        let region = super::product_cells::footprint(name);
        let patches_map = writes.contains(name);
        if patches_map {
            let query = Capability::Causes(Effect::WriteCell(region.clone()));
            let Some(keys) = entries(set, &region, &query).filter(|keys| !keys.is_empty()) else {
                continue;
            };
            let Some(keys) = literal_entries(&keys, &base).or_else(|| {
                if additional.may_include(&query) {
                    None
                } else {
                    captures.writes(block, name, &base, &loop_edits)
                }
            }) else {
                continue;
            };
            entry_writes.push((name.field_key(), observe(name, keys)));
        }
        let query = Capability::Requires(Requirement::read_cell_region(region.clone()));
        if let Some(keys) = entries(set, &region, &query)
            && (!keys.is_empty() || patches_map)
        {
            if let Some(keys) = literal_entries(&keys, &base) {
                entry_reads.push((name.field_key(), observe(name, keys)));
            } else if !additional.may_include(&query) {
                read_candidates.push((name, base, query));
            }
        }
    }
    if !read_candidates.is_empty() {
        let analysis = Reads::new(block, reads);
        for (name, base, query) in read_candidates {
            if let Some(keys) = analysis.entries(name, &base, &query) {
                entry_reads.push((name.field_key(), observe(name, keys)));
            }
        }
    }
    captures.bind(block);
    let mut fields = Vec::new();
    if !entry_reads.is_empty() {
        fields.push((crate::ccl::F_ENTRY_READS, record(entry_reads)));
    }
    if !entry_writes.is_empty() {
        fields.push((crate::ccl::F_ENTRY_WRITES, record(entry_writes)));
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
