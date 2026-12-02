//! Places hold values; reading a place and borrowing it are distinct operations.

use crate::ccl::{Duplicate, Expr, Ids, Lit, Name, Occurrence, ProjKey, Type, TypedExprNode};

/// The declaration of a root cell, including its allocation site.
pub(crate) struct RootCell {
    pub site: Option<crate::ccl::Label>,
}

pub(crate) fn root_cells(expr: &Expr) -> std::collections::HashMap<Name, RootCell> {
    expr.chain_statements()
        .into_iter()
        .filter_map(|statement| {
            let TypedExprNode::MutDecl {
                binding, storage, ..
            } = &statement.node
            else {
                return None;
            };
            if !storage.is_cell() {
                return None;
            }
            Some((
                binding.name.clone(),
                RootCell {
                    site: binding
                        .site
                        .as_ref()
                        .map(|site| crate::ccl::Label::new(site.tag())),
                },
            ))
        })
        .collect()
}

/// The allocation-site tag of every root cell declared by a program.
pub(crate) fn root_cell_sites(expr: &Expr) -> std::collections::HashMap<Name, crate::ccl::Label> {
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
    Transactional,
    /// A `Feed(T)`.
    Deferred,
}

impl PlaceKind {
    /// Whether one call may hold this place at most once: its writes overwrite.
    pub fn is_exclusive(self) -> bool {
        matches!(self, Self::Mutable | Self::Transactional)
    }

    /// Whether this binding class admits captured writes.
    pub fn allows_captured_writes(self) -> bool {
        matches!(self, Self::Transactional | Self::Deferred)
    }
}

/// The type of a place and the ordinary value obtained by reading it.
pub struct PlaceType<'a> {
    pub kind: PlaceKind,
    /// The type a value read of the place has: a `Mut`'s value, a `Feed`'s collection.
    pub value: &'a Type,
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
            ) => addresses_cover(a, b) && key_covers(ak, bk),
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
            ) => addresses_overlap(a, b) && keys_overlap(ak, bk),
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

fn key_covers(a: &Option<FootprintKey>, b: &Option<FootprintKey>) -> bool {
    a.is_none() || a == b
}

fn keys_overlap(a: &Option<FootprintKey>, b: &Option<FootprintKey>) -> bool {
    matches!(a, Some(FootprintKey::Value(_)))
        || matches!(b, Some(FootprintKey::Value(_)))
        || key_covers(a, b)
        || key_covers(b, a)
}

/// One step in an access region. An unknown index ranges over every entry;
/// subsequent steps still restrict the region within each entry.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FootprintStep {
    Field(ProjKey),
    Index(Option<FootprintKey>),
}

/// An exact entry key: a literal or the immutable value name assigned by ANF.
/// Names identify evaluated values, not the computations that produced them.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FootprintKey {
    Literal(Lit),
    Value(Name),
}

impl FootprintKey {
    pub(crate) fn mapped_names(&self, map: &impl Fn(&Name) -> Option<Self>) -> Option<Self> {
        match self {
            Self::Value(name) => map(name),
            Self::Literal(_) => Some(self.clone()),
        }
    }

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

    fn query_term(
        &self,
        solver: &mut crate::ccl::infer::solver::Solver,
        scope: &crate::ccl::infer::solver::smt::BinderScope,
    ) -> Option<Expr> {
        use crate::ccl::BaseType;
        let (node, ty) = match self {
            Self::Literal(lit) => (
                TypedExprNode::Lit(lit.clone()),
                Type::Base(match lit {
                    Lit::Int(_) => BaseType::Int,
                    Lit::Bool(_) => BaseType::Bool,
                    Lit::String(_) => BaseType::String,
                    Lit::Unit => BaseType::Unit,
                }),
            ),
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
            (Self::Index(a), Self::Index(b)) => keys_overlap(a, b),
            _ => self.covers(other) || other.covers(self),
        }
    }

    pub(crate) fn key_name(&self) -> Option<&Name> {
        match self {
            Self::Index(Some(FootprintKey::Value(name))) => Some(name),
            _ => None,
        }
    }

    pub(crate) fn map_name(&self, map: &mut dyn FnMut(&Name) -> Name) -> Self {
        match self.key_name() {
            Some(name) => Self::Index(Some(FootprintKey::Value(map(name)))),
            None => self.clone(),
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

    pub fn binding(&self) -> Option<&Name> {
        self.root.binding()
    }

    pub(crate) fn key_names(&self) -> impl Iterator<Item = &Name> {
        self.root
            .reference_key()
            .and_then(|key| match key {
                FootprintKey::Value(name) => Some(name),
                _ => None,
            })
            .into_iter()
            .chain(self.path.iter().filter_map(FootprintStep::key_name))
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
            .zip(other.root.reference_key())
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
                    })
                    .with_ty(Type::Base(BaseType::Bool)),
                )
            })
            .collect();
        equalities.is_empty()
            || !matches!(
                refuted(
                    &mut solver,
                    &WithFacts {
                        inner: scope,
                        facts: &equalities
                    }
                ),
                Ok(true)
            )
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
            if let FootprintStep::Index(Some(key)) = step {
                let to = map(key);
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
                key: key.as_ref().map(|k| match k {
                    FootprintKey::Value(name) => FootprintKey::Value(map(name)),
                    _ => k.clone(),
                }),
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

impl std::fmt::Display for Footprint {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.root {
            FootprintRoot::Binding(name)
            | FootprintRoot::Cell {
                binding: Some(name),
                ..
            } => write!(f, "{name}")?,
            FootprintRoot::Cell {
                key: Some(FootprintKey::Value(name)),
                ..
            } => write!(f, "(*{name})")?,
            FootprintRoot::Cell { addresses, .. } => write!(f, "(*{addresses})")?,
        }
        for step in &self.path {
            match step {
                FootprintStep::Field(key) => write!(f, ".{key}")?,
                FootprintStep::Index(Some(FootprintKey::Value(key))) => write!(f, "[{key}]")?,
                FootprintStep::Index(Some(FootprintKey::Literal(key))) => match key {
                    Lit::Int(n) => write!(f, "[{n}]")?,
                    Lit::String(s) => write!(f, "[{s:?}]")?,
                    Lit::Bool(b) => write!(f, "[{b}]")?,
                    Lit::Unit => f.write_str("[unit]")?,
                },
                FootprintStep::Index(None) => f.write_str("[*]")?,
            }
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

/// A place is a declaration and a path from it. An empty path denotes the whole place.
/// Index terms are ordinary value expressions evaluated in path order.
#[derive(Debug, PartialEq)]
pub struct Place {
    pub root: Name,
    pub occurrence: Occurrence,
    pub path: Vec<Projection>,
    /// Type of the root when the loan selects a field or lends a cell's content.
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
            root: self.root.clone(),
            occurrence: self.occurrence.copied(ids),
            path: self.path.copied(ids),
            root_ty: self.root_ty.clone(),
        }
    }
}

impl Place {
    pub fn whole(root: impl Into<Name>, occurrence: Occurrence) -> Self {
        Self {
            root: root.into(),
            occurrence,
            path: Vec::new(),
            root_ty: None,
        }
    }

    /// The region named by the place's evaluated index operands. An operand that is
    /// neither a literal nor a value name ranges over the collection.
    pub fn footprint(&self) -> Footprint {
        Footprint {
            root: self.root.clone().into(),
            path: self
                .path
                .iter()
                .map(|p| match p {
                    Projection::Field { key, .. } => FootprintStep::Field(key.clone()),
                    Projection::Index(key) => FootprintStep::Index(FootprintKey::of(key)),
                })
                .collect(),
        }
    }

    pub fn is_whole(&self) -> bool {
        self.path.is_empty()
    }

    /// A whole-place loan is a reference to the lent declaration. A projected loan
    /// is read by applying its projections to the root's current value.
    pub(crate) fn read_term(&self, ty: &Type, ids: Ids) -> Expr {
        if self.is_whole() {
            return Expr::preserve(
                ids.of_copy(self.occurrence.id()),
                TypedExprNode::Var(self.root.clone()),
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
        let mut read = Expr::var(&self.root).with_ty(root_ty.clone());
        for step in &self.path {
            let content = read.ty.read_value_type();
            read = match step {
                Projection::Field { key, .. } => {
                    let (_, field) = content
                        .product_field(key)
                        .expect("inference checked the projected field");
                    let field = field.clone();
                    let projection = Expr::new(TypedExprNode::Proj(key.clone()))
                        .with_ty(Type::fun(content.clone(), field.clone()));
                    Expr::apply(read, projection).with_ty(field)
                }
                Projection::Index(key) => {
                    let Type::Fun { codomain, .. } = content.peel_refinements() else {
                        unreachable!("a lent index has an explicit domain");
                    };
                    let field = (**codomain).clone();
                    Expr::apply((**key).copied(ids), read).with_ty(field)
                }
            };
        }
        read
    }

    /// Prefix the place lent by the caller to a path from the callee's parameter.
    pub(crate) fn prefix_with(&mut self, prefix: &Place, ids: Ids) {
        self.root = prefix.root.clone();
        self.root_ty = prefix.root_ty.clone();
        let mut path = prefix.path.copied(ids);
        path.append(&mut self.path);
        self.path = path;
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

fn same_field(a: &ProjKey, b: &ProjKey) -> bool {
    a == b || matches!((a.tuple_index(), b.tuple_index()), (Some(a), Some(b)) if a == b)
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
            TypedExprNode::Borrow(place) if place.is_whole() => Some(&place.root),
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
