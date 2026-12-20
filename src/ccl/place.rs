//! Places hold values; reading a place and borrowing it are distinct operations.

use crate::ccl::{Duplicate, Expr, Ids, Lit, Name, Occurrence, ProjKey, Type, TypedExprNode};

/// The declaration of a root cell.
pub struct RootCell {
    /// The tag of the cell's allocation site, which its references' address carries
    /// ([`address_type`]). `None` for a cell no source declaration writes.
    pub site: Option<crate::ccl::Label>,
}

/// The root cells `expr` declares, by binder: its declarations whose storage is
/// [`crate::ccl::StorageKind::Cell`]. A cell's identity is its α-unique binder, so a local
/// spelled like one is not one. A borrowed parameter has no storage of its own; on the
/// inlined tree its writes name the caller's cell instead.
pub fn root_cells(expr: &Expr) -> std::collections::HashMap<Name, RootCell> {
    fn go(expr: &Expr, out: &mut std::collections::HashMap<Name, RootCell>) {
        if let TypedExprNode::MutDecl {
            binding, storage, ..
        } = &expr.node
            && storage.is_cell()
        {
            let site = binding
                .site
                .as_ref()
                .map(|site| crate::ccl::Label::new(site.tag()));
            out.insert(binding.name.clone(), RootCell { site });
        }
        expr.walk_children(|c| go(c, out));
    }
    let mut out = std::collections::HashMap::new();
    go(expr, &mut out);
    out
}

/// The allocation-site tag of every root cell declared by a program.
pub fn root_cell_sites(expr: &Expr) -> std::collections::HashMap<Name, crate::ccl::Label> {
    root_cells(expr)
        .into_iter()
        .filter_map(|(name, cell)| Some((name, cell.site?)))
        .collect()
}

/// An address at one allocation site. Root declarations use the singleton Unit key;
/// allocated cells use the site's own address type.
pub(crate) fn address_type(site: &crate::ccl::Label, key: Type) -> Type {
    Type::variant(vec![(crate::ccl::FieldKey::Name(site.clone()), key)])
}

/// How a source parameter receives its argument. Lowering infers a borrow from a parameter
/// the body writes, feeds or passes on with `&`, or from a place annotation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ParameterMode {
    /// The parameter receives a value; a place passed to it is read.
    #[default]
    Value,
    /// The parameter borrows a place for the call, passed with `&`.
    Borrow,
}

/// What a place holds, which decides how it may be borrowed and captured.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PlaceKind {
    /// An induction `Mut(V)`.
    Mutable,
    /// A root cell.
    Cell,
    /// A `Feed(T)`.
    Deferred,
}

impl PlaceKind {
    /// Whether one call may hold this place at most once: its writes overwrite.
    pub fn is_exclusive(self) -> bool {
        matches!(self, Self::Mutable | Self::Cell)
    }

    /// Whether this binding class admits captured writes.
    pub fn allows_captured_writes(self) -> bool {
        matches!(self, Self::Cell | Self::Deferred)
    }
}

/// The type of a place and the ordinary value obtained by reading it.
pub struct PlaceType<'a> {
    pub kind: PlaceKind,
    /// The type a value read of the place has: a `Mut`'s value, a `Feed`'s collection.
    pub value: &'a Type,
}

/// Declarations whose storage identity is known at a call. A loan parameter
/// introduces neither a cell nor an induction declaration.
#[derive(Default)]
pub(crate) struct StorageRoots {
    pub cells: std::collections::HashMap<Name, crate::ccl::Label>,
    pub locals: std::collections::HashSet<Name>,
}

impl StorageRoots {
    /// Whether `region` is in a root cell, rather than an induction variable.
    pub(crate) fn is_cell_region(&self, region: &Footprint) -> bool {
        match &region.root {
            FootprintRoot::Cell { .. } => true,
            FootprintRoot::Binding(name) => self.cells.contains_key(name),
        }
    }
}

/// A region of a place named by a capability. Type operands identify their
/// inference variables independently of the variables' bounds.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Footprint {
    pub root: FootprintRoot,
    pub path: Vec<FootprintStep>,
}

/// A lexical place or a cell region. A directly named cell retains its lexical
/// name for scope and substitution; the address type identifies its storage.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum FootprintRoot {
    Binding(Name),
    Cell {
        binding: Option<Name>,
        addresses: Box<Type>,
        key: Option<FootprintKey>,
    },
}

impl From<Name> for FootprintRoot {
    fn from(name: Name) -> Self {
        Self::Binding(name)
    }
}

impl PartialOrd for FootprintRoot {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for FootprintRoot {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        match (self, other) {
            (Self::Binding(a), Self::Binding(b)) => a.cmp(b),
            (Self::Binding(_), Self::Cell { .. }) => Ordering::Less,
            (Self::Cell { .. }, Self::Binding(_)) => Ordering::Greater,
            (
                Self::Cell {
                    binding: an,
                    addresses: a,
                    key: ak,
                },
                Self::Cell {
                    binding: bn,
                    addresses: b,
                    key: bk,
                },
            ) => crate::ccl::ty::cmp_type_for_term(a, b)
                .then_with(|| ak.cmp(bk))
                .then_with(|| an.cmp(bn)),
        }
    }
}

impl FootprintRoot {
    fn binding(&self) -> Option<&Name> {
        match self {
            Self::Binding(name) => Some(name),
            Self::Cell { binding, .. } => binding.as_ref(),
        }
    }

    fn reference_key(&self) -> Option<&FootprintKey> {
        match self {
            Self::Cell { key, .. } => key.as_ref(),
            Self::Binding(_) => None,
        }
    }

    fn covers(&self, other: &Self) -> bool {
        self.covers_with(other, &address_covers)
    }

    fn covers_with(&self, other: &Self, addresses_cover: &impl Fn(&Type, &Type) -> bool) -> bool {
        match (self, other) {
            (
                Self::Cell {
                    addresses: a,
                    key: ak,
                    ..
                },
                Self::Cell {
                    addresses: b,
                    key: bk,
                    ..
                },
            ) => match (ak, bk) {
                // A key is one reference value, which names one cell: two regions with the same
                // key reach it whatever either side's type states of the addresses it may hold.
                (Some(ak), Some(bk)) => ak == bk,
                (Some(_), None) => false,
                (None, _) => addresses_cover(a, b),
            },
            _ => self
                .binding()
                .zip(other.binding())
                .is_some_and(|(a, b)| a == b),
        }
    }

    fn intersection(&self, other: &Self) -> Option<Self> {
        if self.covers(other) {
            return Some(other.clone());
        }
        if other.covers(self) {
            return Some(self.clone());
        }
        let (
            Self::Cell {
                addresses: a,
                key: ak,
                ..
            },
            Self::Cell {
                addresses: b,
                key: bk,
                ..
            },
        ) = (self, other)
        else {
            return None;
        };
        let key = if key_covers(ak, bk) {
            bk.clone()
        } else if key_covers(bk, ak) {
            ak.clone()
        } else {
            return None;
        };
        let (a, b) = (closed_addresses(a)?, closed_addresses(b)?);
        let arms: Vec<_> = a.iter().filter(|arm| b.contains(arm)).cloned().collect();
        // The address type of one site is fixed. An unequal payload type would
        // need a type intersection, not a set intersection of the tags.
        if arms.is_empty()
            || a.iter().any(|(tag, ty)| {
                b.iter()
                    .any(|(other, other_ty)| tag == other && ty != other_ty)
            })
        {
            return None;
        }
        Some(Self::Cell {
            binding: None,
            addresses: Box::new(Type::variant(arms)),
            key,
        })
    }

    fn overlaps(&self, other: &Self) -> bool {
        match (self, other) {
            (
                Self::Cell {
                    addresses: a,
                    key: ak,
                    ..
                },
                Self::Cell {
                    addresses: b,
                    key: bk,
                    ..
                },
            ) => {
                addresses_overlap(a, b)
                    && keys_overlap(ak, bk, |key| {
                        matches!(key, FootprintKey::Evaluated(EvaluatedKey::Literal(_)))
                    })
            }
            // A lexical loan can denote a cell whose address is not known here.
            _ => self
                .binding()
                .zip(other.binding())
                .is_none_or(|(a, b)| a == b),
        }
    }
}

fn closed_addresses(ty: &Type) -> Option<&[(crate::ccl::FieldKey, Type)]> {
    match ty {
        Type::Variant(arms, crate::ccl::ty::Openness::Closed) => Some(arms),
        _ => None,
    }
}

/// A closed address variant whose sites are singleton root cells.
pub(crate) fn root_address_sites(addresses: &Type) -> Option<Vec<&crate::ccl::Label>> {
    closed_addresses(addresses)?
        .iter()
        .map(|(tag, key)| match (tag, key) {
            (crate::ccl::FieldKey::Name(tag), Type::Base(crate::ccl::BaseType::Unit)) => Some(tag),
            _ => None,
        })
        .collect()
}

fn address_covers(a: &Type, b: &Type) -> bool {
    a == b
        || match (closed_addresses(a), closed_addresses(b)) {
            (Some(a), Some(b)) => b.iter().all(|arm| a.contains(arm)),
            _ => false,
        }
}

fn addresses_overlap(a: &Type, b: &Type) -> bool {
    match (closed_addresses(a), closed_addresses(b)) {
        (Some(a), Some(b)) => a
            .iter()
            .any(|(tag, _)| b.iter().any(|(other, _)| tag == other)),
        _ => true,
    }
}

fn key_covers<K: Eq>(a: &Option<K>, b: &Option<K>) -> bool {
    a.is_none() || a == b
}

fn keys_overlap<K: Eq>(a: &Option<K>, b: &Option<K>, literal: impl Fn(&K) -> bool) -> bool {
    a.as_ref().is_some_and(|key| !literal(key))
        || b.as_ref().is_some_and(|key| !literal(key))
        || key_covers(a, b)
        || key_covers(b, a)
}

/// One step in an access region. An unknown index ranges over every entry;
/// subsequent steps still restrict the region within each entry.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FootprintStep {
    Field(ProjKey),
    Index(Option<EvaluatedKey>),
}

/// An exact entry key: a literal or the name of an immutable value, whether ANF assigned the
/// name or the program did (a `let` or a parameter). Names identify evaluated values, not the
/// computations that produced them.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EvaluatedKey {
    Literal(Lit),
    Value(Name),
}

impl EvaluatedKey {
    pub(crate) fn of(expr: &Expr) -> Option<Self> {
        match &expr.node {
            TypedExprNode::Lit(lit) => Some(Self::Literal(lit.clone())),
            TypedExprNode::Var(name)
                if !expr.ty.is_place()
                    && name.pi_bound_index().is_none()
                    && name.elem_index().is_none() =>
            {
                Some(Self::Value(name.clone()))
            }
            _ => None,
        }
    }

    fn names<'a>(&'a self, out: &mut Vec<&'a Name>) {
        if let Self::Value(name) = self {
            out.push(name);
        }
    }

    fn mapped(
        &self,
        map: &mut impl FnMut(&FootprintKey) -> Option<Option<FootprintKey>>,
    ) -> Option<Self> {
        FootprintKey::Evaluated(self.clone())
            .mapped_terms(map)?
            .into_evaluated()
    }
}

/// The key of a reference region: the reference value it reaches through. A path describes the
/// reads that select storage; only an evaluated operand establishes the reference value's
/// identity.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FootprintKey {
    Evaluated(EvaluatedKey),
    Project(Box<FootprintKey>, Box<FootprintStep>),
    /// The content of the cell the inner key names, read at a point of the body that read it.
    /// With no point it is the content when the function starts, or when the transaction reading
    /// it starts, as a written clause names it (`docs/chl-spec.md`, "Discharging requirements and
    /// effects").
    Deref(Box<FootprintKey>, Option<ReadPoint>),
}

/// Where in a function body a read through a reference happened: one of the points
/// [`crate::ccl::read_points::ReadPoints`] records. Two reads at one point see the same writes,
/// so they read the same value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ReadPoint {
    /// The lambda whose body read it.
    pub body: crate::ccl::provenance::NodeId,
    /// The point, numbered in its body.
    pub point: u32,
}

#[derive(Clone, Copy)]
enum PathSource {
    Written,
    Typed,
}

impl FootprintKey {
    pub(crate) fn value(name: Name) -> Self {
        Self::Evaluated(EvaluatedKey::Value(name))
    }

    pub(crate) fn of(expr: &Expr) -> Option<Self> {
        EvaluatedKey::of(expr).map(Self::Evaluated)
    }

    pub(crate) fn into_evaluated(self) -> Option<EvaluatedKey> {
        match self {
            Self::Evaluated(key) => Some(key),
            _ => None,
        }
    }

    fn evaluated(&self) -> Option<&EvaluatedKey> {
        match self {
            Self::Evaluated(key) => Some(key),
            _ => None,
        }
    }

    pub(crate) fn mapped_names(&self, map: &impl Fn(&Name) -> Option<Self>) -> Option<Self> {
        self.mapped(&mut |name| map(name))
    }

    pub(crate) fn written_path(expr: &Expr) -> Option<Self> {
        Self::value_path(expr, PathSource::Written)
    }

    pub(crate) fn typed_path(expr: &Expr) -> Option<Self> {
        Self::value_path(expr, PathSource::Typed)
    }

    /// The reference-valued path spelled by a written clause or a synthetic read alias.
    /// Only typed data applications select an entry; a written path has not yet been typed.
    fn value_path(expr: &Expr, source: PathSource) -> Option<Self> {
        if let TypedExprNode::Var(name) = &expr.node {
            return Some(Self::value(name.clone()));
        }
        if let Some(atom) = Self::of(expr) {
            return Some(atom);
        }
        let TypedExprNode::Apply { function, argument } = &expr.node else {
            return None;
        };
        match &function.node {
            TypedExprNode::Proj(key) => Some(Self::Project(
                Box::new(Self::value_path(argument, source)?),
                Box::new(FootprintStep::Field(key.clone())),
            )),
            TypedExprNode::Builtin(crate::ccl::Builtin::CellDeref(_)) => Some(Self::Deref(
                Box::new(Self::value_path(argument, source)?),
                None,
            )),
            _ if matches!(source, PathSource::Written)
                || matches!(function.ty.peel_refinements(), Type::Fun { fun_kind, .. } if matches!(fun_kind, crate::ccl::ty::FunKind::Data(_))) =>
            {
                Some(Self::Project(
                    Box::new(Self::value_path(function, source)?),
                    Box::new(FootprintStep::Index(Some(EvaluatedKey::of(argument)?))),
                ))
            }
            _ => None,
        }
    }

    fn names<'a>(&'a self, out: &mut Vec<&'a Name>) {
        match self {
            Self::Evaluated(key) => key.names(out),
            Self::Project(value, step) => {
                value.names(out);
                if let FootprintStep::Index(Some(key)) = step.as_ref() {
                    key.names(out);
                }
            }
            Self::Deref(value, _) => value.names(out),
        }
    }

    /// This key with each read through a reference that names no point read at `at`.
    pub(crate) fn read_at(&self, at: ReadPoint) -> Self {
        match self {
            Self::Evaluated(_) => self.clone(),
            Self::Project(value, step) => Self::Project(Box::new(value.read_at(at)), step.clone()),
            Self::Deref(value, point) => {
                Self::Deref(Box::new(value.read_at(at)), Some(point.unwrap_or(at)))
            }
        }
    }

    /// Whether this key reads through a reference.
    pub(crate) fn reads_through_reference(&self) -> bool {
        match self {
            Self::Evaluated(_) => false,
            Self::Project(value, _) => value.reads_through_reference(),
            Self::Deref(..) => true,
        }
    }

    /// Whether a read in this key names a point.
    pub(crate) fn has_read_point(&self) -> bool {
        match self {
            Self::Evaluated(_) => false,
            Self::Project(value, _) => value.has_read_point(),
            Self::Deref(value, point) => point.is_some() || value.has_read_point(),
        }
    }

    pub(crate) fn mapped(
        &self,
        map: &mut impl FnMut(&Name) -> Option<FootprintKey>,
    ) -> Option<Self> {
        self.mapped_terms(&mut |key| match key {
            Self::Evaluated(EvaluatedKey::Value(name)) => Some(map(name)),
            _ => None,
        })
    }

    /// Restate a key or its components. An absent mapping descends into the path;
    /// a mapped `None` makes the whole key unnameable.
    pub(crate) fn mapped_terms(
        &self,
        map: &mut impl FnMut(&Self) -> Option<Option<Self>>,
    ) -> Option<Self> {
        if let Some(mapped) = map(self) {
            return mapped;
        }
        match self {
            Self::Project(value, step) => {
                let step = match step.as_ref() {
                    FootprintStep::Field(_) => step.clone(),
                    FootprintStep::Index(key) => {
                        Box::new(FootprintStep::Index(Some(key.as_ref()?.mapped(map)?)))
                    }
                };
                Some(Self::Project(Box::new(value.mapped_terms(map)?), step))
            }
            Self::Deref(value, point) => {
                Some(Self::Deref(Box::new(value.mapped_terms(map)?), *point))
            }
            Self::Evaluated(_) => Some(self.clone()),
        }
    }
}

impl EvaluatedKey {
    fn query_term(
        &self,
        solver: &mut crate::ccl::infer::solver::Solver,
        scope: &crate::ccl::infer::solver::smt::BinderScope,
    ) -> Option<Expr> {
        let (node, ty) = match self {
            Self::Literal(lit) => (TypedExprNode::Lit(lit.clone()), Type::Base(lit.base_type())),
            Self::Value(name) => {
                let ty = scope.lexical_type(solver, name)?;
                if ty.is_place() {
                    return None;
                }
                (TypedExprNode::Var(name.clone()), ty)
            }
        };
        Some(Expr::throwaway(node).with_ty(ty))
    }
}

impl From<Name> for Footprint {
    fn from(root: Name) -> Self {
        Self {
            root: root.into(),
            path: Vec::new(),
        }
    }
}

impl FootprintStep {
    fn covers(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Field(a), Self::Field(b)) => same_field(a, b),
            (Self::Index(a), Self::Index(b)) => key_covers(a, b),
            _ => false,
        }
    }

    fn overlaps(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Index(a), Self::Index(b)) => {
                keys_overlap(a, b, |key| matches!(key, EvaluatedKey::Literal(_)))
            }
            _ => self.covers(other) || other.covers(self),
        }
    }

    pub(crate) fn map_name(&self, map: &mut dyn FnMut(&Name) -> Name) -> Self {
        match self {
            Self::Index(Some(key)) => Self::Index(Some(match key {
                EvaluatedKey::Value(name) => EvaluatedKey::Value(map(name)),
                EvaluatedKey::Literal(_) => key.clone(),
            })),
            _ => self.clone(),
        }
    }
}

impl Footprint {
    pub fn reference(addresses: Type, key: Option<FootprintKey>) -> Self {
        Self {
            root: FootprintRoot::Cell {
                binding: None,
                addresses: Box::new(addresses),
                key,
            },
            path: Vec::new(),
        }
    }

    /// Resolve a named declaration to its singleton allocation site.
    pub(crate) fn at_cell_site(&self, site: &crate::ccl::Label) -> Self {
        let FootprintRoot::Binding(name) = &self.root else {
            return self.clone();
        };
        Self {
            root: FootprintRoot::Cell {
                binding: Some(name.clone()),
                addresses: Box::new(address_type(site, Type::Base(crate::ccl::BaseType::Unit))),
                key: None,
            },
            path: self.path.clone(),
        }
    }

    pub fn binding(&self) -> Option<&Name> {
        self.root.binding()
    }

    /// The allocation sites of the root cells a reference root ranges over, when its addresses
    /// are closed and name root cells alone ([`root_address_sites`]).
    pub(crate) fn root_sites(&self) -> Option<Vec<&crate::ccl::Label>> {
        match &self.root {
            FootprintRoot::Cell { addresses, .. } => root_address_sites(addresses),
            FootprintRoot::Binding(_) => None,
        }
    }

    pub(crate) fn key_names(&self) -> impl Iterator<Item = &Name> {
        let mut names = Vec::new();
        if let Some(key) = self.root.reference_key() {
            key.names(&mut names);
        }
        for step in &self.path {
            if let FootprintStep::Index(Some(key)) = step {
                key.names(&mut names);
            }
        }
        names.into_iter()
    }

    /// The types [`Self::map_types`] maps: the addresses a reference root ranges over.
    pub(crate) fn types(&self) -> impl Iterator<Item = &Type> {
        match &self.root {
            FootprintRoot::Cell { addresses, .. } => Some(&**addresses),
            FootprintRoot::Binding(_) => None,
        }
        .into_iter()
    }

    pub(crate) fn map_types(&self, mut f: impl FnMut(&Type) -> Type) -> Self {
        let root = match &self.root {
            FootprintRoot::Cell {
                binding,
                addresses,
                key,
            } => FootprintRoot::Cell {
                binding: binding.clone(),
                addresses: Box::new(f(addresses)),
                key: key.clone(),
            },
            FootprintRoot::Binding(_) => self.root.clone(),
        };
        Self {
            root,
            ..self.clone()
        }
    }

    /// Restate the address type of a reference key at its actual argument.
    pub(crate) fn with_reference_addresses(
        &self,
        address_at: &impl Fn(&Name) -> Option<Type>,
    ) -> Self {
        let mut region = self.clone();
        if let FootprintRoot::Cell {
            addresses,
            key: Some(FootprintKey::Evaluated(EvaluatedKey::Value(name))),
            ..
        } = &mut region.root
            && let Some(actual) = address_at(name)
        {
            **addresses = actual;
        }
        region
    }

    pub(crate) fn has_wildcard(&self) -> bool {
        matches!(
            self.root,
            FootprintRoot::Cell {
                binding: None,
                key: None,
                ..
            }
        ) || self
            .path
            .iter()
            .any(|step| matches!(step, FootprintStep::Index(None)))
    }

    /// Restate a reference footprint at its possible singleton storage roots. A key
    /// selecting one of several sites has no exact spelling as a union of bindings.
    pub(crate) fn at_root_cells(
        &self,
        binding: &impl Fn(&crate::ccl::Label) -> Option<Name>,
        widen: bool,
    ) -> Vec<Self> {
        let FootprintRoot::Cell {
            binding: named,
            addresses,
            key,
        } = &self.root
        else {
            return vec![self.clone()];
        };
        if let Some(name) = named {
            return vec![self.renamed(name.clone())];
        }
        let Some(sites) = root_address_sites(addresses) else {
            return vec![self.clone()];
        };
        let Some(names) = sites
            .iter()
            .map(|tag| binding(tag))
            .collect::<Option<Vec<_>>>()
        else {
            return vec![self.clone()];
        };
        if !widen && key.is_some() && names.len() > 1 {
            return vec![];
        }
        names.into_iter().map(|name| self.renamed(name)).collect()
    }

    /// Every part of `other` lies within this region.
    pub fn covers(&self, other: &Self) -> bool {
        self.root.covers(&other.root)
            && self.path.len() <= other.path.len()
            && self.path.iter().zip(&other.path).all(|(a, b)| a.covers(b))
    }

    /// The regions may reach the same part. Prefixes overlap descendants;
    /// unrecognized key expressions are never evidence of disjointness.
    pub fn overlaps(&self, other: &Self) -> bool {
        self.root_overlaps(other)
            && self
                .path
                .iter()
                .zip(&other.path)
                .all(|(a, b)| a.overlaps(b))
    }

    pub(crate) fn root_overlaps(&self, other: &Self) -> bool {
        self.root.overlaps(&other.root)
    }

    /// Whether the regions can overlap under the facts at a call. All their shared exact
    /// index keys must coincide for an overlap. An unnameable key supplies no equality.
    pub(crate) fn overlaps_in(
        &self,
        other: &Self,
        scope: &crate::ccl::infer::solver::smt::BinderScope,
        storage: &StorageRoots,
    ) -> bool {
        let local = |region: &Self| {
            region
                .binding()
                .is_some_and(|name| storage.locals.contains(name))
        };
        let named_site = |region: &Self| {
            let FootprintRoot::Binding(name) = &region.root else {
                return None;
            };
            storage
                .cells
                .get(name)
                .map(|site| region.at_cell_site(site))
        };
        let a = named_site(self);
        let b = named_site(other);
        let a = a.as_ref().unwrap_or(self);
        let b = b.as_ref().unwrap_or(other);
        if (local(a) && matches!(b.root, FootprintRoot::Cell { .. }))
            || (local(b) && matches!(a.root, FootprintRoot::Cell { .. }))
        {
            return false;
        }
        a.overlaps_in_scope(b, scope)
    }

    fn overlaps_in_scope(
        &self,
        other: &Self,
        scope: &crate::ccl::infer::solver::smt::BinderScope,
    ) -> bool {
        use crate::ccl::infer::solver::smt::{WithFacts, refuted};
        use crate::ccl::{BaseType, BinOpKind, CompareKind};
        if !self.overlaps(other) {
            return false;
        }
        let mut solver = crate::ccl::infer::solver::Solver::new();
        let root_keys = self
            .root
            .reference_key()
            .and_then(FootprintKey::evaluated)
            .zip(other.root.reference_key().and_then(FootprintKey::evaluated))
            .into_iter();
        let path_keys = self.path.iter().zip(&other.path).filter_map(|(a, b)| {
            let (FootprintStep::Index(Some(a)), FootprintStep::Index(Some(b))) = (a, b) else {
                return None;
            };
            Some((a, b))
        });
        let equalities: Vec<_> = root_keys
            .chain(path_keys)
            .filter_map(|(a, b)| {
                if a == b {
                    return None;
                }
                Some(
                    Expr::throwaway(TypedExprNode::BinOp {
                        left: Box::new(a.query_term(&mut solver, scope)?),
                        op: BinOpKind::Compare(CompareKind::Equals),
                        right: Box::new(b.query_term(&mut solver, scope)?),
                        obligation: Default::default(),
                    })
                    .with_ty(Type::Base(BaseType::Bool)),
                )
            })
            .collect();
        equalities.is_empty()
            || !refuted(
                &mut solver,
                &WithFacts {
                    inner: scope,
                    facts: &equalities,
                },
            )
            .proven()
    }

    /// Restate key names in a destination scope. A name the scope cannot express becomes
    /// a wildcard; `false` forbids widening an exclusion.
    pub(crate) fn mapped_key_terms(
        &self,
        map: &impl Fn(&FootprintKey) -> Option<FootprintKey>,
        widen: bool,
    ) -> Option<Self> {
        let mut region = self.clone();
        if let FootprintRoot::Cell { key, .. } = &mut region.root
            && let Some(original) = key
        {
            let to = map(original);
            if to.is_none() && !widen {
                return None;
            }
            *key = to;
        }
        for step in &mut region.path {
            if let FootprintStep::Index(Some(original)) = step {
                let to = map(&FootprintKey::Evaluated(original.clone()))
                    .and_then(FootprintKey::into_evaluated);
                if to.is_none() && !widen {
                    return None;
                }
                *step = FootprintStep::Index(to);
            }
        }
        Some(region)
    }

    /// The expressible common region. Distinct symbolic keys may coincide, but without an
    /// equality the region algebra cannot name their conditional intersection.
    pub fn intersection(&self, other: &Self) -> Option<Self> {
        if !self.overlaps(other) {
            return None;
        }
        let root = self.root.intersection(&other.root)?;
        let path = (0..self.path.len().max(other.path.len()))
            .map(|i| match (self.path.get(i), other.path.get(i)) {
                (Some(a), Some(b)) if a.covers(b) => Some(b.clone()),
                (Some(a), Some(b)) if b.covers(a) => Some(a.clone()),
                (Some(_), Some(_)) => None,
                (Some(a), None) | (None, Some(a)) => Some(a.clone()),
                (None, None) => unreachable!(),
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Self { root, path })
    }

    /// A region relative to a parameter, restated at the argument lent to it.
    pub fn under(&self, prefix: &Self) -> Self {
        let mut path = prefix.path.clone();
        path.extend(self.path.iter().cloned());
        let root = match (&self.root, &prefix.root) {
            (
                FootprintRoot::Cell {
                    binding: Some(_),
                    addresses,
                    key,
                },
                FootprintRoot::Binding(name),
            ) => FootprintRoot::Cell {
                binding: Some(name.clone()),
                addresses: addresses.clone(),
                key: key.clone(),
            },
            _ => prefix.root.clone(),
        };
        Self { root, path }
    }

    pub(crate) fn map_names(&self, mut map: impl FnMut(&Name) -> Name) -> Self {
        let root = match &self.root {
            FootprintRoot::Binding(name) => FootprintRoot::Binding(map(name)),
            FootprintRoot::Cell {
                binding,
                addresses,
                key,
            } => FootprintRoot::Cell {
                binding: binding.as_ref().map(&mut map),
                addresses: addresses.clone(),
                key: key
                    .as_ref()
                    .and_then(|key| key.mapped(&mut |name| Some(FootprintKey::value(map(name))))),
            },
        };
        Self {
            root,
            path: self
                .path
                .iter()
                .map(|step| step.map_name(&mut map))
                .collect(),
        }
    }

    pub fn renamed(&self, root: Name) -> Self {
        Self {
            root: root.into(),
            path: self.path.clone(),
        }
    }
}

impl std::fmt::Display for EvaluatedKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Value(name) => write!(f, "{name}"),
            Self::Literal(key) => match key {
                Lit::Int(n) => write!(f, "{n}"),
                Lit::String(s) => write!(f, "{s:?}"),
                Lit::Bool(b) => write!(f, "{b}"),
                Lit::Unit => f.write_str("unit"),
            },
        }
    }
}

impl std::fmt::Display for FootprintKey {
    /// A key is written as the program writes the value: `r->a` for a field of the cell `r`
    /// names, `(*r)[k]` for an entry of it, and `*r` for its whole content.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Evaluated(key) => write!(f, "{key}"),
            Self::Project(value, step) => match (value.as_ref(), step.as_ref()) {
                (Self::Deref(reference, _), FootprintStep::Field(field)) => {
                    write!(f, "{reference}->{field}")
                }
                (Self::Deref(reference, _), step) => write!(f, "(*{reference}){step}"),
                (value, step) => write!(f, "{value}{step}"),
            },
            Self::Deref(value, _) => write!(f, "*{value}"),
        }
    }
}

impl std::fmt::Display for FootprintStep {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Field(key) => write!(f, ".{key}"),
            Self::Index(Some(key)) => write!(f, "[{key}]"),
            Self::Index(None) => f.write_str("[*]"),
        }
    }
}

impl std::fmt::Display for Footprint {
    /// A path through a reference is written as the program writes it: `*r` for the whole cell,
    /// `r->a` for a field of it, and `(*r)[k]` for an entry.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let reference = match &self.root {
            FootprintRoot::Binding(name)
            | FootprintRoot::Cell {
                binding: Some(name),
                ..
            } => {
                write!(f, "{name}")?;
                None
            }
            FootprintRoot::Cell { key: Some(key), .. } => Some(key.to_string()),
            FootprintRoot::Cell { addresses, .. } => Some(addresses.to_string()),
        };
        let mut path = self.path.as_slice();
        if let Some(reference) = reference {
            match path.split_first() {
                None => write!(f, "*{reference}")?,
                Some((FootprintStep::Field(key), rest)) => {
                    write!(f, "{reference}->{key}")?;
                    path = rest;
                }
                Some(_) => write!(f, "(*{reference})")?,
            }
        }
        for step in path {
            write!(f, "{step}")?;
        }
        Ok(())
    }
}

/// A step from a place to one of its parts.
#[derive(Debug, PartialEq)]
pub enum Projection {
    Field {
        key: ProjKey,
        occurrence: Occurrence,
    },
    Index(Box<Expr>),
}

/// A place starts at a named storage binding or at the cell addressed by a Ref.
#[derive(Debug, PartialEq)]
pub enum PlaceRoot {
    Binding(Name),
    Reference {
        operand: Box<Expr>,
        decl: std::rc::Rc<crate::ccl::nominal::NominalDecl>,
    },
}

impl Duplicate for PlaceRoot {
    fn copied(&self, ids: Ids) -> Self {
        match self {
            Self::Binding(name) => Self::Binding(name.clone()),
            Self::Reference { operand, decl } => Self::Reference {
                operand: operand.copied(ids),
                decl: decl.clone(),
            },
        }
    }
}

impl PlaceRoot {
    /// How a diagnostic names this root: a binding by its source spelling, `stock`, and a
    /// reference by the variable that holds it, `*r`. `None` for a reference the program
    /// computes, as `*pick()` does, and for a binding the source does not spell.
    pub fn source_name(&self) -> Option<String> {
        match self {
            Self::Binding(name) => name.source_spelling().map(str::to_string),
            Self::Reference { operand, .. } => match &operand.node {
                TypedExprNode::Var(name) => name.source_spelling().map(|r| format!("*{r}")),
                _ => None,
            },
        }
    }
}

impl std::fmt::Display for PlaceRoot {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Binding(name) => write!(f, "{name}"),
            Self::Reference { operand, .. } => {
                write!(f, "(*{})", crate::ccl::symbolic::symbolic(operand))
            }
        }
    }
}

/// What a [`crate::ccl::TypedExprNode::MutWrite`] does at its place.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum WriteKind {
    /// The place takes the written value. At a map's terminal index this inserts the key where
    /// it was absent.
    #[default]
    Replace,
    /// The entry the place's terminal index names leaves its map or set. The place's path ends
    /// in an index into a partial collection, and the write's value is `unit`. Removing an
    /// absent key leaves the collection unchanged.
    Remove,
}

/// A place is a root and a path from it. The reference operand, if present, and
/// index operands are ordinary value expressions, the place's children in that order.
#[derive(Debug, PartialEq)]
pub struct Place {
    pub root: PlaceRoot,
    pub occurrence: Occurrence,
    pub path: Vec<Projection>,
    /// Whether the write reads the entry it replaces, as a compound write `p op= v` does.
    pub reads_entry: bool,
    /// Storage type of a projected binding loan, or the type of a reference operand.
    pub root_ty: Option<Box<Type>>,
}

impl Duplicate for Projection {
    fn copied(&self, ids: Ids) -> Self {
        match self {
            Self::Field { key, occurrence } => Self::Field {
                key: key.clone(),
                occurrence: occurrence.copied(ids),
            },
            Self::Index(key) => Self::Index(key.copied(ids)),
        }
    }
}

impl Duplicate for Place {
    fn copied(&self, ids: Ids) -> Self {
        Self {
            root: self.root.copied(ids),
            occurrence: self.occurrence.copied(ids),
            path: self.path.copied(ids),
            reads_entry: self.reads_entry,
            root_ty: self.root_ty.clone(),
        }
    }
}

impl Place {
    pub fn whole(root: impl Into<Name>, occurrence: Occurrence) -> Self {
        Self {
            root: PlaceRoot::Binding(root.into()),
            occurrence,
            path: Vec::new(),
            reads_entry: false,
            root_ty: None,
        }
    }

    pub fn reference(
        operand: Expr,
        decl: std::rc::Rc<crate::ccl::nominal::NominalDecl>,
        occurrence: Occurrence,
    ) -> Self {
        Self {
            root: PlaceRoot::Reference {
                operand: Box::new(operand),
                decl,
            },
            occurrence,
            path: Vec::new(),
            reads_entry: false,
            root_ty: None,
        }
    }

    pub fn binding(&self) -> Option<&Name> {
        match &self.root {
            PlaceRoot::Binding(name) => Some(name),
            PlaceRoot::Reference { .. } => None,
        }
    }

    /// The binding at a phase where reference places have been resolved.
    pub(crate) fn binding_name(&self) -> &Name {
        self.binding()
            .expect("reference place must be resolved to a binding")
    }

    pub(crate) fn binding_mut(&mut self) -> Option<&mut Name> {
        match &mut self.root {
            PlaceRoot::Binding(name) => Some(name),
            PlaceRoot::Reference { .. } => None,
        }
    }

    pub(crate) fn reference_types(&self) -> Option<(&Type, &Type, &Type)> {
        let PlaceRoot::Reference { decl, .. } = &self.root else {
            return None;
        };
        let Type::Nominal(found, args) = self.root_ty.as_deref()?.peel_refinements() else {
            return None;
        };
        if found != decl {
            return None;
        }
        let [value, realm, addresses] = args.as_slice() else {
            return None;
        };
        Some((value, realm, addresses))
    }

    pub fn operands(&self) -> impl Iterator<Item = &Expr> {
        let operand = match &self.root {
            PlaceRoot::Reference { operand, .. } => Some(operand.as_ref()),
            PlaceRoot::Binding(_) => None,
        };
        operand.into_iter().chain(self.indices())
    }

    pub fn operands_mut(&mut self) -> impl Iterator<Item = &mut Expr> {
        let operand = match &mut self.root {
            PlaceRoot::Reference { operand, .. } => Some(operand.as_mut()),
            PlaceRoot::Binding(_) => None,
        };
        operand
            .into_iter()
            .chain(self.path.iter_mut().filter_map(|step| match step {
                Projection::Index(key) => Some(key.as_mut()),
                Projection::Field { .. } => None,
            }))
    }

    /// The region named by the place's evaluated index operands. An operand that is
    /// neither a literal nor a value name ranges over the collection.
    pub fn footprint(&self) -> Footprint {
        self.footprint_with_addresses(
            self.reference_types()
                .map(|(_, _, addresses)| addresses.clone()),
        )
    }

    /// A written region's reference type is supplied by the signature's scope in inference.
    pub(crate) fn written_footprint(&self) -> Footprint {
        let mut footprint = self.footprint_with_addresses(Some(Type::Hole));
        if let PlaceRoot::Reference { operand, .. } = &self.root
            && let FootprintRoot::Cell { key, .. } = &mut footprint.root
        {
            *key = FootprintKey::written_path(operand);
        }
        footprint
    }

    fn footprint_with_addresses(&self, addresses: Option<Type>) -> Footprint {
        Footprint {
            root: match &self.root {
                PlaceRoot::Binding(name) => name.clone().into(),
                PlaceRoot::Reference { operand, .. } => FootprintRoot::Cell {
                    binding: None,
                    addresses: Box::new(addresses.expect("typed reference place")),
                    key: FootprintKey::of(operand),
                },
            },
            path: self
                .path
                .iter()
                .map(|p| match p {
                    Projection::Field { key, .. } => FootprintStep::Field(key.clone()),
                    Projection::Index(key) => FootprintStep::Index(EvaluatedKey::of(key)),
                })
                .collect(),
        }
    }

    pub fn is_whole(&self) -> bool {
        self.path.is_empty()
    }

    /// Read the lent place's content. Substitution restores a named storage type or
    /// reads through the reference operand, then follows the projected path.
    pub(crate) fn read_term(&self, ty: &Type, ids: Ids) -> Expr {
        if self.is_whole()
            && let Some(name) = self.binding()
        {
            return Expr::preserve(
                ids.of_copy(self.occurrence.id()),
                TypedExprNode::Var(name.clone()),
            )
            .with_ty(self.root_ty.as_deref().unwrap_or(ty).clone());
        }
        let _g = crate::ccl::provenance::enter(
            self.occurrence.id(),
            "place.read",
            crate::ccl::provenance::Nature::Expansion,
        );
        let root_ty = self
            .root_ty
            .as_deref()
            .expect("a typed projected loan carries its root type");
        let root = match &self.root {
            PlaceRoot::Binding(name) => Expr::var(name).with_ty(root_ty.clone()),
            PlaceRoot::Reference { operand, decl } => {
                let (value, _, _) = self.reference_types().expect("typed reference place");
                let deref = Expr::builtin(crate::ccl::Builtin::CellDeref(decl.clone()))
                    .with_ty(Type::fun(root_ty.clone(), value.clone()));
                Expr::apply(operand.as_ref().copied(ids), deref).with_ty(value.clone())
            }
        };
        self.read_path(root, |key| key.copied(ids))
    }

    /// Prefix the place lent by the caller to a path from the callee's parameter.
    pub(crate) fn prefix_with(&mut self, prefix: &Place, ids: Ids) {
        self.root = prefix.root.copied(ids);
        self.root_ty = prefix.root_ty.clone();
        let mut path = prefix.path.copied(ids);
        path.append(&mut self.path);
        self.path = path;
    }

    /// Read the part of `root`, the value of this place's root, that the path selects: each
    /// step reads from the value the step before it read. `index` gives the term each index
    /// operand stands for there.
    pub(crate) fn read_path(&self, root: Expr, mut index: impl FnMut(&Expr) -> Expr) -> Expr {
        self.path.iter().fold(root, |read, step| match step {
            Projection::Field { key, .. } => select_field(read, key.clone()),
            Projection::Index(key) => select_entry(read, index(key), None),
        })
    }

    pub fn indices(&self) -> impl Iterator<Item = &Expr> {
        self.path.iter().filter_map(|step| match step {
            Projection::Index(key) => Some(key.as_ref()),
            Projection::Field { .. } => None,
        })
    }

    pub fn indices_mut(&mut self) -> impl Iterator<Item = &mut Expr> {
        self.path.iter_mut().filter_map(|step| match step {
            Projection::Index(key) => Some(key.as_mut()),
            Projection::Field { .. } => None,
        })
    }
}

/// Whether `a` and `b` project the same component: equal keys, or one tuple position spelled
/// two ways (`.0` and `._0`).
pub(crate) fn same_field(a: &ProjKey, b: &ProjKey) -> bool {
    a == b || matches!((a.tuple_index(), b.tuple_index()), (Some(a), Some(b)) if a == b)
}

/// Read field `key` of `container`. Before inference a container has no type, and neither
/// has the read; after it, the read has the field's type.
pub(crate) fn select_field(container: Expr, key: ProjKey) -> Expr {
    let projection = Expr::new(TypedExprNode::Proj(key.clone()));
    if container.ty == Type::Hole {
        return Expr::apply(container, projection);
    }
    let content = container.ty.read_value_type().clone();
    let (_, field) = content
        .product_field(&key)
        .expect("inference checked the projected field");
    let field = field.clone();
    let projection = projection.with_ty(Type::fun(content, field.clone()));
    Expr::apply(container, projection).with_ty(field)
}

/// Read the entry of `container` at `key`, typed as [`select_field`] is: the step `[𝑘]` of a
/// place's path, for a path inference has accepted.
///
/// A collection over an explicit domain holds every key its type admits, so the read is the
/// total application `𝑘 ▷ 𝑐`. A collection indexed by a witness, a partial map or a list, holds
/// only the keys its value has. Inference accepted the step as a `!` step, so the facts where the
/// path stands prove `𝑘` present, and the read is the checked lookup's payload
/// `(𝑐, 𝑘) ▷ lookup? ▷ variant_project(`some)`. A total application there would require `𝑘` in
/// the witness, which no type of `𝑘` states. `option` is `std`'s `Option` declaration, the checked
/// lookup's answer type; a tree with a partial collection links `std`.
pub(crate) fn select_entry(
    container: Expr,
    key: Expr,
    option: Option<&std::rc::Rc<crate::ccl::nominal::NominalDecl>>,
) -> Expr {
    if container.ty == Type::Hole {
        return Expr::apply(key, container);
    }
    let content = container.ty.read_value_type().clone();
    let Some(entry) = content.peel_refinements().codomain() else {
        unreachable!("inference checks that an indexed place is a collection: {content}");
    };
    if !content.is_witness_indexed() {
        return Expr::apply(key, container).with_ty(entry);
    }
    let option = option.expect("a tree that indexes a partial collection links `std`'s `Option`");
    let answer = Type::option_of(option, entry.clone());
    let pair = Expr::tuple(vec![container, key]);
    let pair_ty = Type::tuple(pair_types(&pair));
    let pair = pair.with_ty(pair_ty.clone());
    let lookup = Expr::builtin(crate::ccl::Builtin::LookupChecked)
        .with_ty(Type::fun(pair_ty, answer.clone()));
    let looked_up = Expr::apply(pair, lookup).with_ty(answer.clone());
    let some = crate::ccl::FieldKey::Name(option.tag(crate::ccl::V_SOME.name()));
    let payload = Expr::builtin(crate::ccl::Builtin::VariantProject(some))
        .with_ty(Type::fun(answer, entry.clone()));
    Expr::apply(looked_up, payload).with_ty(entry)
}

fn pair_types(pair: &Expr) -> Vec<Type> {
    let TypedExprNode::Tuple(elts) = &pair.node else {
        unreachable!("built a tuple")
    };
    elts.iter().map(|e| e.ty.clone()).collect()
}

/// Visit every place type in `ty`, with whether it stands where a place may: the whole type of a
/// declaration or a parameter (`at_top`), or a parameter of a function type, whose product
/// domain is its parameter list. Anywhere else a place would be part of another type, a tuple,
/// a record, a collection's or a feed's values, a `Mut`'s value or a function's result, and a
/// place type nests in nothing (`docs/chl-spec.md`, "Places and values"). Lowering refuses a
/// written type by this rule, and the check after inference applies it to every inferred one.
pub fn visit_places<'a>(ty: &'a Type, at_top: bool, visit: &mut impl FnMut(&'a Type, bool)) {
    match ty {
        Type::History { .. } => {
            visit(ty, at_top);
            let (domain, value, _) = ty.history_parts().expect("matched a history");
            visit_places(value, false, visit);
            visit_places(domain, false, visit);
        }
        Type::Fun {
            binder,
            domain,
            codomain,
            ..
        } => {
            match domain.peel_refinements() {
                Type::Tuple(ts) if binder.parameter_count().is_some() => {
                    ts.iter().for_each(|t| visit_places(t, true, visit))
                }
                Type::DepTuple(cs) if binder.parameter_count().is_some() => {
                    cs.iter().for_each(|(_, t)| visit_places(t, true, visit))
                }
                _ => visit_places(domain, true, visit),
            }
            visit_places(codomain, false, visit);
        }
        Type::Refinement(base, _) => visit_places(base, at_top, visit),
        _ => ty.walk_children(|c| visit_places(c, false, visit)),
    }
}

/// The first place type in `ty` that stands where no place may ([`visit_places`]).
pub fn misplaced(ty: &Type, at_top: bool) -> Option<&Type> {
    let mut found = None;
    visit_places(ty, at_top, &mut |place, allowed| {
        if !allowed && found.is_none() {
            found = Some(place);
        }
    });
    found
}

/// The refusal of a place type `ty` standing inside another type.
pub fn nested_place_message(ty: &str) -> String {
    format!(
        "a `Mut(…)` or `Feed(…)` type cannot be part of another type, such as a tuple, a record, \
         a feed's values or a function's result: {ty}"
    )
}

/// Compiler bindings of borrowed places retain their annotation check, while every use
/// names the lent place's declaration before read naming and capability inference.
pub(crate) fn resolve_borrow_bindings(expr: &mut Expr) {
    if let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &mut expr.node
        && binding.parameter_mode == ParameterMode::Borrow
        && binding.annotation_ty().unwrap_or(&binding.ty).is_place()
    {
        let root = match &bound_expr.node {
            TypedExprNode::Borrow(place) if place.is_whole() => place.binding(),
            TypedExprNode::Var(root) => Some(root),
            _ => None,
        };
        if let Some(root) = root {
            crate::ccl::subst::Subst::rename(binding.name.clone(), root.clone()).rewrite_expr(body);
        }
    }
    expr.walk_children_mut(resolve_borrow_bindings);
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_tuple_position_and_its_field_label_overlap() {
        let root = Place::whole("tuple", Occurrence::mint());
        let with = |key| Place {
            path: vec![Projection::Field {
                key,
                occurrence: Occurrence::mint(),
            }],
            ..root.duplicate()
        };
        assert!(
            with(ProjKey::Index(0))
                .footprint()
                .overlaps(&with(ProjKey::Field("_0".into())).footprint())
        );
        assert!(
            !with(ProjKey::Index(1))
                .footprint()
                .overlaps(&with(ProjKey::Field("_0".into())).footprint())
        );
    }

    #[test]
    fn field_paths_overlap_at_ancestors_but_not_siblings() {
        let whole = Place::whole("r", Occurrence::mint());
        let field = |key: &str| Projection::Field {
            key: ProjKey::Field(key.into()),
            occurrence: Occurrence::mint(),
        };
        let left = Place {
            path: vec![field("left")],
            ..whole.duplicate()
        };
        let nested = Place {
            path: vec![field("left"), field("inner")],
            ..whole.duplicate()
        };
        let right = Place {
            path: vec![field("right")],
            ..whole.duplicate()
        };
        let other = Place::whole("other", Occurrence::mint());
        assert!(whole.footprint().overlaps(&nested.footprint()));
        assert!(left.footprint().overlaps(&nested.footprint()));
        assert!(nested.footprint().overlaps(&left.footprint()));
        assert!(!left.footprint().overlaps(&right.footprint()));
        assert!(!left.footprint().overlaps(&other.footprint()));
    }

    #[test]
    fn place_root_and_indices_are_uses_in_both_writes_and_borrows() {
        use crate::ccl::ccl_utils::free_names_in_value;
        use crate::ccl::subst::Subst;
        use crate::ccl::symbolic::symbolic;

        let place = Place {
            path: vec![
                Projection::Field {
                    key: ProjKey::Field("items".into()),
                    occurrence: Occurrence::mint(),
                },
                Projection::Index(Box::new(Expr::var("i"))),
                Projection::Field {
                    key: ProjKey::Field("counts".into()),
                    occurrence: Occurrence::mint(),
                },
                Projection::Index(Box::new(Expr::var("j"))),
            ],
            ..Place::whole("record", Occurrence::mint())
        };
        let borrow = Expr::borrow(place.duplicate());
        let write = Expr::new(TypedExprNode::MutWrite {
            place,
            value: Box::new(Expr::var("v")),
            kind: WriteKind::Replace,
        });
        assert_eq!(symbolic(&borrow), "&record.items[i].counts[j]");
        assert_eq!(symbolic(&write), "record.items[i].counts[j] := v");
        assert_eq!(
            free_names_in_value(&borrow),
            ["record", "i", "j"].map(Name::raw).into_iter().collect()
        );
        assert_eq!(
            free_names_in_value(&write),
            ["record", "i", "j", "v"]
                .map(Name::raw)
                .into_iter()
                .collect()
        );

        let subst = Subst::rename(Name::raw("record"), Name::raw("other"));
        assert_eq!(
            symbolic(&subst.apply_expr(&borrow)),
            "&other.items[i].counts[j]"
        );
        assert_eq!(
            symbolic(&subst.apply_expr(&write)),
            "other.items[i].counts[j] := v"
        );
    }

    #[test]
    fn only_a_parameter_list_can_contain_several_place_parameters() {
        let feed = Type::feed(Type::Hole, Type::Base(crate::ccl::BaseType::Int));
        let unit = Type::Base(crate::ccl::BaseType::Unit);
        let tuple_argument = Type::fun(Type::tuple(vec![feed.clone(), unit.clone()]), unit.clone());
        assert!(misplaced(&tuple_argument, false).is_some());
        let parameters = Type::fun_of_params(
            vec![("out".into(), feed), ("value".into(), unit.clone())],
            unit,
            crate::ccl::FunKind::Compute,
        );
        assert!(misplaced(&parameters, false).is_none());
    }
}
