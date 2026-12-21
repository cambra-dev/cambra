//! Entry regions for commit validation and updates of materialized maps.

use std::{
    cell::RefCell,
    collections::{BTreeSet, HashMap, HashSet},
    rc::Rc,
};

use crate::ccl::{
    BinOpKind, Expr, Label, Lit, Name, ProjKey, RecordEntry, Type, TypedExprNode as Node,
    capabilities::{Capability, CapabilitySet, Effect, Requirement},
    ccl_utils::{free_names_in_value, strip_refinements, unit_expr},
    infer::solver::Closed,
    mut_elim::{binding, keeps, tvar},
    mut_read::selections::{Selected, Selecting, Selector, Step},
    nominal::NominalDecl,
    place::{EvaluatedKey, Footprint, FootprintStep, Place, Projection},
    provenance::NodeId,
    ty::TypeKind,
};

/// A written read remains a requirement even when the body reads the same map.
/// After inference a single item can stand for both, so keep the written roots
/// before inference clears the annotations.
#[derive(Default)]
pub(crate) struct DeclaredReads {
    roots: HashSet<Name>,
    unknown: bool,
}

impl DeclaredReads {
    pub(crate) fn of(expr: &Expr) -> Self {
        fn collect(ty: &Type, out: &mut DeclaredReads) {
            if let Type::Fun { capabilities, .. } = ty
                && let crate::ccl::capabilities::Repr::Written(written) = capabilities.repr()
            {
                for read in &written.set.requires {
                    if let Some(region) = read.footprint() {
                        if let Some(root) = region.binding() {
                            out.roots.insert(root.clone());
                        } else {
                            out.unknown = true;
                        }
                    }
                }
                out.unknown |= written.set.tops.iter().any(|top| {
                    !top.of_causes
                        && matches!(
                            top.family,
                            None | Some(crate::ccl::capabilities::Family::ReadCell)
                        )
                });
            }
            ty.walk_children(|part| collect(part, out));
        }
        let mut out = Self::default();
        visit_all(expr, &mut |term| {
            term.walk_type_slots(|ty| collect(ty, &mut out))
        });
        out
    }

    pub(crate) fn protects(&self, name: &Name) -> bool {
        self.unknown || self.roots.contains(name)
    }
}

/// A direct map read can acquire a selection after its function is inlined.
/// Change only that mention, and only when every use of the read selects an
/// entry. Its key need not be in scope here. Planning will follow the same
/// selections to observe the key at the lookup.
pub(crate) fn select_inlined_reads(expr: &mut Expr, declared: &DeclaredReads) {
    fn visit(
        expr: &mut Expr,
        roots: &[Name],
        declared: &DeclaredReads,
        selections: Option<&Selections>,
    ) -> bool {
        let block = match &expr.node {
            Node::Begin { body, .. } => Some(Selections::of(body, roots)),
            _ => None,
        };
        let selections = block.as_ref().or(selections);
        let mut changed = false;
        if let Some(selections) = selections
            && let Node::Var(name) = &expr.node
            && roots.contains(name)
            && !declared.protects(name)
            && map_key_type(expr.ty.read_value_type()).is_some()
            && let Some(paths) = selections.demanded.get(&expr.node_id())
            && !paths.is_empty()
            && paths
                .iter()
                .all(|path| matches!(path.first(), Some(Part::Entry { .. })))
        {
            let mut own = expr.own_capabilities.set();
            let mut narrowed = Vec::new();
            own.requires.retain(|r| {
                if r.reads_cell()
                    && let Some(region) = r.footprint()
                    && region.binding() == Some(name)
                    && region.path.is_empty()
                {
                    let mut entry = region.clone();
                    entry.path.push(FootprintStep::Index(None));
                    narrowed.push(Requirement::read_cell_region(entry));
                    return false;
                }
                true
            });
            if !narrowed.is_empty() {
                own.requires.extend(narrowed);
                expr.own_capabilities = crate::ccl::capabilities::Capabilities::known(own);
                changed = true;
            }
        }
        expr.walk_children_mut(|child| changed |= visit(child, roots, declared, selections));
        if changed {
            expr.absorb_children_capabilities();
        }
        changed
    }
    let roots: Vec<_> = crate::ccl::place::root_cells(expr).into_keys().collect();
    if !roots.is_empty() {
        visit(expr, &roots, declared, None);
    }
}

/// The key type of a materialized map whose entries a writer can observe one at a time.
pub(crate) fn map_key_type(ty: &Type) -> Option<Type> {
    let Some([witness]) = ty.sum() else {
        return None;
    };
    if ty.domain() != Some(Type::WitnessRef(*witness.id())) {
        return None;
    }
    let TypeKind::LosslessSubtypesOf(key) = witness.type_kind() else {
        return None;
    };
    let key = strip_refinements(&key);
    is_entry_key(&key, &mut Vec::new()).then_some(key)
}

/// Whether `ty` is an admissible entry key: plain data, whose runtime value identifies a map
/// entry by structural equality (`Value`'s `Eq` and `Hash`). It is a primitive, a tuple, a
/// record or a variant of admissible keys, or a nominal type whose representation is one.
/// A function, an abstract parameter or an unsolved type is not.
///
/// This is a property of runtime values, separate from the checked-lookup key rule
/// (`__LookupKey`), which asks inference for an `Equatable` instance at the key type.
///
/// A nominal type met again inside its own representation answers `false`, which leaves the map
/// to whole-map validation. Lowering refuses a recursive nominal type, and
/// `NominalDecl::define_in` reads the body of each nominal type a constructor names, so no
/// declaration reaches itself; the check keeps the walk finite without admitting a key on that
/// assumption. `a_recursive_nominal_key_is_refused` pins the refusal.
fn is_entry_key(ty: &Type, visiting: &mut Vec<Rc<NominalDecl>>) -> bool {
    match ty.peel_refinements() {
        Type::Base(_) => true,
        Type::Tuple(items) => items.iter().all(|item| is_entry_key(item, visiting)),
        Type::Record(fields) => fields
            .iter()
            .all(|(_, field)| is_entry_key(field, visiting)),
        Type::Variant(arms, _) => arms.iter().all(|(_, arm)| is_entry_key(arm, visiting)),
        Type::Nominal(decl, args) => {
            if visiting.iter().any(|seen| Rc::ptr_eq(seen, decl)) {
                return false;
            }
            visiting.push(Rc::clone(decl));
            let representation = decl.representation(&mut Closed::default(), args);
            let admissible = args.iter().all(|arg| is_entry_key(arg, visiting))
                && is_entry_key(&representation, visiting);
            visiting.pop();
            admissible
        }
        _ => false,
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
        .filter(|item| item.may_include(&mut Closed::default(), query))
        .map(|item| entry(region, item.footprint()?))
        .collect()
}

fn literal_entries(keys: &BTreeSet<Option<EvaluatedKey>>, key_ty: &Type) -> Option<Vec<Expr>> {
    keys.iter()
        .map(|key| match key {
            Some(EvaluatedKey::Literal(lit)) => literal_key(lit, key_ty),
            _ => None,
        })
        .collect()
}

fn literal_key(lit: &Lit, key_ty: &Type) -> Option<Expr> {
    (Type::Base(lit.base_type()) == *key_ty).then(|| Expr::lit(lit.clone()).with_ty(key_ty.clone()))
}

fn is_key(ty: &Type, key_ty: &Type) -> bool {
    // A key from another map retains the witness of that map's domain. Its kind
    // certifies the lossless inclusion into the observed key type.
    if let Type::WitnessProjection(p) = ty.peel_refinements()
        && let Some(witness) = p.witness()
        && let TypeKind::LosslessSubtypesOf(bound) = witness.type_kind()
    {
        return strip_refinements(&bound) == *key_ty;
    }
    strip_refinements(ty) == *key_ty
}

pub(crate) fn visit_all(term: &Expr, visit: &mut impl FnMut(&Expr)) {
    stacker::maybe_grow(512 * 1024, 1024 * 1024, || {
        visit(term);
        term.walk_children(|child| visit_all(child, visit));
    });
}

/// How evaluating a term evaluates its subterms. [`demanded`] and [`evaluated_occurrences`]
/// both read it, so a name and an occurrence follow the same evaluation positions.
enum Evaluates<'t> {
    /// Each subterm, wherever the term is evaluated.
    Always(Vec<&'t Expr>),
    /// A `let`: its body wherever the term is evaluated, and its bound value where the body
    /// demands the binder.
    Let {
        binder: &'t Name,
        bound: &'t Expr,
        body: &'t Expr,
    },
    /// A case: `first` (the scrutinee, or the first guard of a first-match case) wherever the
    /// term is evaluated, and each arm on the paths that reach it. Where `total`, every path
    /// evaluates exactly one arm: a `match`, or a first-match case whose last guard is `true`.
    Case {
        first: &'t Expr,
        arms: Vec<&'t crate::ccl::Branch>,
        total: bool,
    },
}

/// The subterms evaluating `term` evaluates. A lambda evaluates none, and a short-circuit
/// operator only its left operand. A node outside this list evaluates none, which
/// under-approximates.
fn evaluates(term: &Expr) -> Evaluates<'_> {
    match &term.node {
        Node::Let {
            binding,
            bound_expr,
            body,
        } => Evaluates::Let {
            binder: &binding.name,
            bound: bound_expr,
            body,
        },
        Node::Case {
            scrutinee,
            branches,
            ..
        } => {
            let first = match (scrutinee.as_deref(), branches.first()) {
                (Some(scrutinee), _) => scrutinee,
                (None, Some(first)) => &first.guard,
                (None, None) => return Evaluates::Always(Vec::new()),
            };
            Evaluates::Case {
                first,
                arms: branches.iter().collect(),
                total: scrutinee.is_some()
                    || branches
                        .last()
                        .is_some_and(|last| matches!(last.guard.node, Node::Lit(Lit::Bool(true)))),
            }
        }
        Node::BinOp {
            left,
            op: BinOpKind::BoolLogic(_),
            ..
        } => Evaluates::Always(vec![left]),
        Node::ExprStmt { .. }
        | Node::Apply { .. }
        | Node::Arguments(_)
        | Node::Tuple(_)
        | Node::Record(_)
        | Node::List(_)
        | Node::MutWrite { .. }
        | Node::Feed { .. }
        | Node::BinOp { .. }
        | Node::UnaryOp { .. }
        | Node::VariantCtor { .. }
        | Node::NominalCtor { .. }
        | Node::Cast { .. } => {
            let mut children = Vec::new();
            term.walk_children(|child| children.push(child));
            Evaluates::Always(children)
        }
        _ => Evaluates::Always(Vec::new()),
    }
}

/// The names `term` evaluates on every path through it, its own binders included. A decision
/// field that reads one of them evaluates nothing the block does not, while a binding the block
/// evaluates on some paths can be partial (`10 // d`) on the others.
///
/// A total case demands a name every arm demands, its guard included ([`Evaluates::Case`]).
pub(crate) fn demanded(term: &Expr) -> HashSet<Name> {
    stacker::maybe_grow(512 * 1024, 1024 * 1024, || {
        if let Node::Var(name) = &term.node {
            return HashSet::from([name.clone()]);
        }
        match evaluates(term) {
            Evaluates::Always(children) => children.into_iter().flat_map(demanded).collect(),
            Evaluates::Let {
                binder,
                bound,
                body,
            } => {
                let mut names = demanded(body);
                if names.contains(binder) {
                    names.extend(demanded(bound));
                }
                names
            }
            Evaluates::Case { first, arms, total } => {
                let mut names = demanded(first);
                if total {
                    let every = arms.into_iter().map(|arm| {
                        let mut names = demanded(&arm.body);
                        names.extend(demanded(&arm.guard));
                        names
                    });
                    names.extend(every.reduce(|every, arm| &every & &arm).unwrap_or_default());
                }
                names
            }
        }
    })
}

/// The free uses of an immutable key in the value of a body. The checked read that types
/// a write through an entry can mention the key in the definition of an unused binding.
/// Such a read needs no observation.
pub(crate) fn uses_of_key<'t>(body: &'t Expr, key: &Name) -> Vec<&'t Expr> {
    fn visit<'t>(term: &'t Expr, key: &Name, uses: &mut Vec<&'t Expr>) {
        use crate::ccl::scope::{ScopedItem, for_each_scoped_item};
        stacker::maybe_grow(512 * 1024, 1024 * 1024, || {
            if matches!(&term.node, Node::Var(n) if n == key) {
                uses.push(term);
            }
            for_each_scoped_item(term, &mut |item| {
                if let ScopedItem::Child { expr, binders } = item
                    && !binders.shadows(key)
                {
                    let start = uses.len();
                    visit(expr, key, uses);
                    if uses.len() > start
                        && let Node::Let {
                            binding,
                            bound_expr,
                            body,
                        } = &term.node
                        && expr.node_id() == bound_expr.node_id()
                        && !crate::ccl::ccl_utils::is_free_in_value(&binding.name, body)
                    {
                        uses.truncate(start);
                    }
                }
            });
        });
    }
    let mut uses = Vec::new();
    visit(body, key, &mut uses);
    uses
}

/// The subterms of `term` among `wanted` that evaluating `term` evaluates on every path, by
/// the positions [`demanded`] reads, each with whether its free names are all bound outside
/// `term`.
///
/// An occurrence is one node, so it stands in one arm of a case. It is evaluated on every path
/// only where that arm is the case's one arm and the case is total. A name, unlike an
/// occurrence, can stand in every arm, which is where [`demanded`] takes more.
pub(crate) fn evaluated_occurrences<'t>(
    term: &'t Expr,
    wanted: &impl Fn(NodeId) -> bool,
) -> Vec<(&'t Expr, bool)> {
    fn visit<'t>(
        term: &'t Expr,
        wanted: &impl Fn(NodeId) -> bool,
        inner: &mut Vec<Name>,
        out: &mut Vec<(&'t Expr, bool)>,
    ) {
        stacker::maybe_grow(512 * 1024, 1024 * 1024, || {
            if wanted(term.node_id()) {
                let closed = crate::ccl::ccl_utils::free_names(term)
                    .iter()
                    .all(|name| !inner.contains(name));
                out.push((term, closed));
            }
            match evaluates(term) {
                Evaluates::Always(children) => {
                    for child in children {
                        visit(child, wanted, inner, out);
                    }
                }
                Evaluates::Let {
                    binder,
                    bound,
                    body,
                } => {
                    inner.push(binder.clone());
                    visit(body, wanted, inner, out);
                    if demanded(body).contains(binder) {
                        visit(bound, wanted, inner, out);
                    }
                    inner.pop();
                }
                Evaluates::Case { first, arms, total } => {
                    visit(first, wanted, inner, out);
                    if let ([arm], true) = (arms.as_slice(), total) {
                        let bound = arm.pattern.as_ref().map(|p| p.binding.name.clone());
                        inner.extend(bound.clone());
                        visit(&arm.guard, wanted, inner, out);
                        visit(&arm.body, wanted, inner, out);
                        if bound.is_some() {
                            inner.pop();
                        }
                    }
                }
            }
        });
    }
    let mut out = Vec::new();
    visit(term, wanted, &mut Vec::new(), &mut out);
    out
}

/// One step of a selection from a root cell's read, a key with its occurrence, which decides
/// whether the decision can evaluate it.
#[derive(Clone)]
enum Part {
    Field(ProjKey),
    Entry {
        key: Option<EvaluatedKey>,
        occurrence: NodeId,
        ty: Type,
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
                ty: key.ty.clone(),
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

    /// The regions of `root` the read at `mention` requires, with the key `accept` gives each
    /// entry step from its occurrence, its evaluated key, if any, and its type. A step `accept`
    /// gives no key reads the whole map.
    fn regions_at(
        &self,
        mention: NodeId,
        root: &Name,
        accept: impl Fn(NodeId, Option<&EvaluatedKey>, &Type) -> Option<EvaluatedKey>,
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
                    Part::Entry {
                        key,
                        occurrence,
                        ty,
                    } => FootprintStep::Index(accept(*occurrence, key.as_ref(), ty)),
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
    /// The names a key can read at any occurrence: those bound around the block, and spine
    /// bindings of a variable or a literal. Evaluating one never fails.
    total: BTreeSet<Name>,
    /// The other spine bindings the decision may evaluate: those the block demands on every
    /// path ([`demanded`]).
    unconditional: HashSet<Name>,
}

/// The entries of one map a decision observes. A key in `at` is evaluated in the decision. A
/// key occurrence in `fed` is observed where the block evaluates its lookup, under that
/// lookup's path.
struct PlannedReads {
    at: Vec<Expr>,
    fed: Vec<NodeId>,
}

impl<'a> Reads<'a> {
    fn new(block: &'a Expr, roots: &[Name]) -> Self {
        let selections = Selections::of(block, roots);
        let mut total = free_names_in_value(block);
        let mut kept = HashSet::new();
        for stmt in block.chain_statements() {
            let Node::Let {
                binding,
                bound_expr,
                ..
            } = &stmt.node
            else {
                continue;
            };
            if matches!(bound_expr.node, Node::Var(_) | Node::Lit(_)) {
                total.insert(binding.name.clone());
            } else if binding.transparency == crate::ccl::BindingTransparency::Transparent
                && keeps(bound_expr)
            {
                kept.insert(binding.name.clone());
            }
        }
        let demanded = demanded(block);
        let unconditional = kept.intersection(&demanded).cloned().collect();
        Self {
            block,
            selections,
            total,
            unconditional,
        }
    }

    fn entries(&self, name: &Name, key_ty: &Type, query: &Capability) -> Option<PlannedReads> {
        let mut keys = BTreeSet::new();
        let values = RefCell::new(Vec::new());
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
                self.selections
                    .regions_at(term.node_id(), name, |at, key, ty| match key {
                        Some(EvaluatedKey::Literal(lit)) => {
                            literal_key(lit, key_ty).map(|_| EvaluatedKey::Literal(lit.clone()))
                        }
                        // A key that is no name, such as a tuple built in place, is observed where
                        // its lookup evaluates it. Its region names a fresh key no other step
                        // shares.
                        Some(EvaluatedKey::Value(_)) | None if is_key(ty, key_ty) => {
                            let key = match key {
                                Some(EvaluatedKey::Value(key)) => key.clone(),
                                _ => Name::fresh("__entry_key"),
                            };
                            values.borrow_mut().push((at, key.clone()));
                            Some(EvaluatedKey::Value(key))
                        }
                        _ => None,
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
        // A key the decision can evaluate is observed there once, whichever occurrences read
        // it. Each other occurrence is observed where its lookup stands.
        let values = values.into_inner();
        let in_decision: HashSet<&Name> = values
            .iter()
            .filter(|(_, key)| self.total.contains(key) || self.unconditional.contains(key))
            .map(|(_, key)| key)
            .collect();
        let at = keys
            .iter()
            .filter_map(|key| match key {
                EvaluatedKey::Literal(lit) => literal_key(lit, key_ty),
                EvaluatedKey::Value(name) => in_decision
                    .contains(name)
                    .then(|| tvar(name, key_ty.clone())),
            })
            .collect();
        let fed = values
            .iter()
            .filter(|(_, key)| !in_decision.contains(key))
            .map(|(at, _)| *at)
            .collect();
        Some(PlannedReads { at, fed })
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
        key_ty: &Type,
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
                && is_key(&key.ty, key_ty)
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
            .map(|(_, name)| tvar(name, key_ty.clone()))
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

/// A loop's position occurs once. If an iteration reads and writes a map only at
/// that position, and no read follows a write in the block's syntax, each lookup
/// sees the block's snapshot. Bind just the snapshot, leaving each lookup in its
/// guard and its key in the loop for the usual observation rules. A loop over
/// `keys(m)` returns its position as its value. Other loop values can repeat.
///
/// Require a single loop to enclose all the root's reads and writes. A nested
/// loop can revisit an outer position and an earlier loop can have edited it.
pub(super) fn snapshot_independent_entries(block: &mut Expr, writes: &[Name], points: &[Label]) {
    fn eligible(block: &Expr, root: &Name) -> Option<Type> {
        let mut readers = 0;
        let mut writers = 0;
        let mut history = None;
        visit_all(block, &mut |term| match &term.node {
            Node::Var(n) if n == root => {
                readers += 1;
                history = Some(term.ty.clone());
            }
            Node::MutWrite { place, .. } if place.binding() == Some(root) => writers += 1,
            _ => {}
        });
        if readers == 0 || writers == 0 {
            return None;
        }
        let mut at = block;
        loop {
            let expr = match &at.node {
                Node::ExprStmt { expr, body } => {
                    at = body;
                    expr
                }
                Node::Let { body, .. } | Node::MutDecl { body, .. } => {
                    at = body;
                    continue;
                }
                _ => return None,
            };
            let Node::For {
                position,
                target,
                iter,
                body,
            } = &expr.node
            else {
                continue;
            };
            let mut keys = HashSet::from([position.as_ref().clone()]);
            if matches!(&iter.node, Node::Apply { function, .. } if matches!(function.node, Node::Builtin(crate::ccl::Builtin::MapDomain)))
            {
                keys.insert(target.name.clone());
            }
            let selections = Selections::of(body, std::slice::from_ref(root));
            let mut seen = (0, 0);
            let mut valid = true;
            visit_all(body, &mut |part| match &part.node {
                Node::For { .. } | Node::Lambda { .. } => valid = false,
                Node::Let {
                    binding,
                    bound_expr,
                    ..
                } if matches!(&bound_expr.node, Node::Var(k) if keys.contains(k)) => {
                    keys.insert(binding.name.clone());
                }
                Node::Var(n) if n == root => {
                    seen.0 += 1;
                    valid &= selections.demanded.get(&part.node_id()).is_some_and(|paths| {
                        !paths.is_empty() && paths.iter().all(|path| matches!(path.first(),
                            Some(Part::Entry { key: Some(EvaluatedKey::Value(k)), .. }) if keys.contains(k)))
                    });
                }
                Node::MutWrite { place, .. } if place.binding() == Some(root) => {
                    seen.1 += 1;
                    valid &= matches!(place.path.as_slice(), [Projection::Index(key)] if matches!(&key.node, Node::Var(k) if keys.contains(k)));
                }
                _ => {}
            });
            if valid && seen == (readers, writers) {
                return history;
            }
        }
    }
    fn replace(term: &mut Expr, root: &Name, alias: &Name) {
        if matches!(&term.node, Node::Var(n) if n == root) {
            *term = tvar(alias, term.ty.read_value_type().clone());
        } else {
            term.walk_children_mut(|child| replace(child, root, alias));
        }
    }
    if points.is_empty() || writes.is_empty() {
        return;
    }
    let back = crate::ccl::mut_elim::read_back(block);
    for root in writes {
        if !points.contains(&root.field_key()) || back.contains(root) {
            continue;
        }
        let Some(history) = eligible(block, root) else {
            continue;
        };
        let alias = Name::fresh("__snapshot");
        replace(block, root, &alias);
        let mut region = Footprint::from(root.clone());
        region.path.push(FootprintStep::Index(None));
        let mention = tvar(root, history).doing_of_its_own(
            &crate::ccl::capabilities::Capabilities::known(CapabilitySet {
                requires: [Requirement::read_cell_region(region)].into(),
                ..Default::default()
            }),
        );
        *block = crate::ccl::typed::opaque_let(&alias, mention, std::mem::take(block));
    }
}

/// Where a writer observes the entries of one map that the decision cannot evaluate: a slot
/// the writer walk feeds an observation into where the block evaluates the key, under the path
/// it is evaluated on (`crate::ccl::mut_elim::WriterWalk`).
pub(crate) struct Observer {
    pub(crate) root: Name,
    pub(crate) slot: Name,
    snapshot: Expr,
    key_ty: Type,
    answer: Type,
}

impl Observer {
    /// `(key, (snapshot, key) ▷ lookup?)`: the entry's binding at the writer's snapshot.
    ///
    /// A planned key's type is the map's key type under refinements ([`is_key`]), which hold of
    /// its value wherever the key stands. The observation types it by the key type alone, so the
    /// observations of one map form a tuple of one row type outside the block.
    pub(crate) fn observation(&self, key: Expr) -> Expr {
        use crate::ccl::{Builtin, Duplicate};
        assert!(
            is_key(&key.ty, &self.key_ty),
            "an observed key of type {} is no value of the map's key type {}",
            key.ty,
            self.key_ty
        );
        let key = if key.ty == self.key_ty {
            key
        } else {
            key.with_ty(self.key_ty.clone())
        };
        let pair = tuple(vec![self.snapshot.duplicate(), key.duplicate()]);
        let lookup = Expr::builtin(Builtin::LookupChecked)
            .with_ty(Type::fun(pair.ty.clone(), self.answer.clone()));
        let original = Expr::apply(pair, lookup).with_ty(self.answer.clone());
        tuple(vec![key, original])
    }
}

/// The entries of one map on one side of the plan: keys the decision evaluates, and a slot for
/// the keys the walk feeds.
struct Entries {
    at: Vec<Expr>,
    fed: Option<Rc<Observer>>,
}

struct MapEntries {
    label: Label,
    reads: Option<Entries>,
    writes: Option<Entries>,
}

/// A writer's entry accesses: per map, the entries it reads and the candidate entries it
/// writes. Each side lists keys the decision evaluates and a slot for keys observed where the
/// block evaluates them. The slot is the general form: it carries any number of observations,
/// each under its own path. The planner gives slots to reads only, since the guarded writes it
/// cannot evaluate at the decision are edits of a projected root, which need no candidates.
pub(crate) struct EntryPlan {
    maps: Vec<MapEntries>,
    /// The key occurrence of each lookup the walk observes where it stands, with the slot it
    /// feeds.
    pub(crate) lookups: HashMap<NodeId, Rc<Observer>>,
}

impl EntryPlan {
    /// The slots the walk feeds.
    pub(crate) fn slots(&self) -> HashSet<Name> {
        self.lookups
            .values()
            .map(|observer| observer.slot.clone())
            .collect()
    }

    /// The `entry_accesses` decision field, and the maps its read plan lists. `fed` holds each
    /// slot's gated observations, and `missed` the slots of which the walk did not reach every
    /// key. A side with a missed slot is dropped, which leaves a map without a read plan to
    /// whole-key validation.
    pub(crate) fn render(
        self,
        missed: &HashSet<Name>,
        mut fed: HashMap<Name, Vec<Expr>>,
        mut discharge: impl FnMut(Expr) -> Expr,
    ) -> (Option<Expr>, HashSet<Label>) {
        let mut side = |entries: Entries| -> Option<Expr> {
            let mut terms: Vec<Expr> = entries.at.into_iter().map(&mut discharge).collect();
            if let Some(observer) = entries.fed {
                if missed.contains(&observer.slot) {
                    return None;
                }
                terms.extend(fed.remove(&observer.slot).unwrap_or_default());
            }
            Some(tuple(terms))
        };
        let mut entry_reads = Vec::new();
        let mut entry_writes = Vec::new();
        for map in self.maps {
            if let Some(term) = map.reads.and_then(&mut side) {
                entry_reads.push((map.label.clone(), term));
            }
            if let Some(term) = map.writes.and_then(&mut side) {
                entry_writes.push((map.label, term));
            }
        }
        let observed = entry_reads.iter().map(|(label, _)| label.clone()).collect();
        let mut fields = Vec::new();
        if !entry_reads.is_empty() {
            fields.push((crate::ccl::F_ENTRY_READS, record(entry_reads)));
        }
        if !entry_writes.is_empty() {
            fields.push((crate::ccl::F_ENTRY_WRITES, record(entry_writes)));
        }
        ((!fields.is_empty()).then(|| record(fields)), observed)
    }
}

/// Plan the entry accesses of a transaction block over the maps it reads (`reads`, the
/// writer's snapshot slots) and writes. Reads and writes are planned independently: a read
/// plan lists every entry the decision depends on, and a write plan every entry a whole
/// replacement of the map may change. See `src/ccl/design/mutability.md`, "Map entry
/// commits".
pub(super) fn plan(
    (option, param): (&Rc<NominalDecl>, &super::WriterParam),
    set: &CapabilitySet,
    additional: &CapabilitySet,
    block: &mut Expr,
    reads: &[Name],
    writes: &[Name],
    value_ty: impl Fn(&Name) -> Type,
) -> Option<EntryPlan> {
    if !closed(set) || !closed(additional) {
        return None;
    }
    let observer = |name: &Name, key_ty: &Type| {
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
        Observer {
            root: name.clone(),
            slot: Name::fresh("__entry_observations"),
            snapshot: param.snapshot(index),
            key_ty: key_ty.clone(),
            answer: Type::option_of(option, value),
        }
    };
    let observe = |observer: &Observer, keys: Vec<Expr>| Entries {
        at: keys
            .into_iter()
            .map(|key| observer.observation(key))
            .collect(),
        fed: None,
    };
    let mut maps = Vec::new();
    let mut plan_lookups = HashMap::new();
    let mut captures = Captures::default();
    let loop_edits = crate::ccl::mut_elim::loop_edit_roots(block);
    let mut read_candidates = Vec::new();
    for name in reads {
        let ty = value_ty(name);
        let Some(key_ty) = map_key_type(&ty) else {
            continue;
        };
        let region = super::product_cells::footprint(name);
        let patches_map = writes.contains(name);
        let mut map = MapEntries {
            label: name.field_key(),
            reads: None,
            writes: None,
        };
        if patches_map {
            let query = Capability::Causes(Effect::WriteCell(region.clone()));
            if let Some(keys) = entries(set, &region, &query).filter(|keys| !keys.is_empty()) {
                map.writes = if let Some(keys) = literal_entries(&keys, &key_ty) {
                    Some(observe(&observer(name, &key_ty), keys))
                } else if additional.may_include(&query) {
                    None
                } else {
                    captures
                        .writes(block, name, &key_ty, &loop_edits)
                        .map(|keys| observe(&observer(name, &key_ty), keys))
                };
            }
        }
        let query = Capability::Requires(Requirement::read_cell_region(region.clone()));
        if let Some(keys) = entries(set, &region, &query)
            && (!keys.is_empty() || patches_map)
        {
            if let Some(keys) = literal_entries(&keys, &key_ty) {
                map.reads = Some(observe(&observer(name, &key_ty), keys));
            } else if !additional.may_include(&query) {
                read_candidates.push((maps.len(), name, key_ty, query));
            }
        }
        maps.push(map);
    }
    if !read_candidates.is_empty() {
        let analysis = Reads::new(block, reads);
        for (index, name, key_ty, query) in read_candidates {
            let Some(planned) = analysis.entries(name, &key_ty, &query) else {
                continue;
            };
            let mut entries = observe(&observer(name, &key_ty), planned.at);
            if !planned.fed.is_empty() {
                let slot = Rc::new(observer(name, &key_ty));
                for at in planned.fed {
                    plan_lookups.insert(at, Rc::clone(&slot));
                }
                entries.fed = Some(slot);
            }
            maps[index].reads = Some(entries);
        }
    }
    captures.bind(block);
    maps.retain(|map| map.reads.is_some() || map.writes.is_some());
    (!maps.is_empty()).then_some(EntryPlan {
        maps,
        lookups: plan_lookups,
    })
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
