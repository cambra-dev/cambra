//! The components of a product cell, a record's fields or a tuple's elements, are keys in one
//! commit store (`src/ccl/design/mutability.md`, "Product cell keys").

use std::collections::{HashMap, HashSet};

use crate::ccl::{
    BaseType, Builtin, Expr, Name, Occurrence, ProjKey, RecordEntry, Type, TypedBinding,
    TypedExprNode as Node,
    capabilities::{Capabilities, CapabilitySet, Effect},
    ccl_utils::{free_reads, unit_expr},
    mut_elim::{binding, tvar},
    mut_read::selections::copies,
    place::{Footprint, FootprintStep, PlaceRoot, Projection, same_field},
    provenance::{self, Nature},
};

/// One component of a product cell and the store key that holds it.
struct Part {
    /// The component: `ProjKey::Field` of a record, `ProjKey::Index` of a tuple.
    component: ProjKey,
    key: Name,
    ty: Type,
}

struct Product {
    domain: Type,
    parts: Vec<Part>,
    ty: Type,
}

impl Product {
    /// The cell `binding` declares, split into one part per component, if its content is a
    /// nonempty record or tuple. A refined or dependent product stays one key: its components
    /// have no closed types of their own.
    fn of(binding: &TypedBinding) -> Option<Self> {
        let ty = binding.ty.mut_value_type()?;
        let components: Vec<(ProjKey, &Type)> = match ty {
            Type::Record(fields) => fields
                .iter()
                .map(|(label, ty)| (ProjKey::Field(label.clone()), ty))
                .collect(),
            Type::Tuple(elements) => elements
                .iter()
                .enumerate()
                .map(|(i, ty)| (ProjKey::Index(i), ty))
                .collect(),
            _ => return None,
        };
        if components.is_empty() {
            return None;
        }
        Some(Product {
            domain: binding
                .ty
                .history_parts()
                .expect("a cell has a history")
                .0
                .clone(),
            ty: ty.clone(),
            parts: components
                .into_iter()
                .map(|(component, ty)| Part {
                    key: Name::for_cell_part(&binding.name, &component),
                    component,
                    ty: ty.clone(),
                })
                .collect(),
        })
    }

    fn index(&self, component: &ProjKey) -> usize {
        self.parts
            .iter()
            .position(|part| same_field(&part.component, component))
            .expect("a typed cell projection names a declared component")
    }

    fn part(&self, component: &ProjKey) -> &Part {
        &self.parts[self.index(component)]
    }

    fn value(&self, part_value: impl Fn(&Part) -> Expr) -> Expr {
        let node = match &self.ty {
            Type::Tuple(_) => Node::Tuple(self.parts.iter().map(part_value).collect()),
            _ => Node::Record(RecordEntry::minted(self.parts.iter().map(|part| {
                let ProjKey::Field(label) = &part.component else {
                    unreachable!("a record's components are fields")
                };
                (label.clone(), part_value(part))
            }))),
        };
        Expr::new(node).with_ty(self.ty.clone())
    }
}

/// A key's region in source capabilities.
pub(super) fn footprint(key: &Name) -> Footprint {
    match key.cell_part() {
        Some((root, component)) => Footprint {
            root: root.clone().into(),
            path: vec![FootprintStep::Field(component.clone())],
        },
        None => key.clone().into(),
    }
}

/// `expr` with each product cell split into one cell per component, and the storage keys of the
/// result: `cells`, with each product cell replaced by its component keys.
pub(crate) fn split(expr: Expr, cells: &HashSet<Name>) -> (Expr, HashSet<Name>) {
    let mut keys = cells.clone();
    if keys.is_empty() {
        return (expr, keys);
    }
    fn collect(expr: &Expr, products: &mut HashMap<Name, Product>) {
        if let Node::MutDecl {
            binding, storage, ..
        } = &expr.node
            && storage.is_cell()
            && !products.contains_key(&binding.name)
            && let Some(product) = Product::of(binding)
        {
            products.insert(binding.name.clone(), product);
        }
        expr.walk_children(|child| collect(child, products));
    }

    let mut products = HashMap::new();
    collect(&expr, &mut products);
    if products.is_empty() {
        return (expr, keys);
    }
    for (root, product) in &products {
        keys.remove(root);
        keys.extend(product.parts.iter().map(|part| part.key.clone()));
    }
    (rewrite(expr, &products, &mut HashMap::new()), keys)
}

fn project(value: &TypedBinding, component: &ProjKey) -> Expr {
    let (_, ty) = value
        .ty
        .product_field(component)
        .expect("a product value has every component of its cell's declared type");
    let projection =
        Expr::new(Node::Proj(component.clone())).with_ty(Type::fun(value.ty.clone(), ty.clone()));
    Expr::apply(tvar(&value.name, value.ty.clone()), projection).with_ty(ty.clone())
}

/// A snapshot of a product cell, or a copy of one: the cell, and the binder that reads each of
/// its parts, in the order of [`Product::parts`].
#[derive(Clone)]
struct Snapshot {
    root: Name,
    reads: Vec<Name>,
}

fn rewrite(
    mut expr: Expr,
    products: &HashMap<Name, Product>,
    snapshots: &mut HashMap<Name, Snapshot>,
) -> Expr {
    stacker::maybe_grow(512 * 1024, 1024 * 1024, || {
        let id = expr.node_id();
        if let Node::Apply { function, argument } = &expr.node
            && let Node::Var(name) = &argument.node
        {
            match &function.node {
                Node::Proj(component) => {
                    let part = match snapshots.get(name) {
                        Some(snapshot) => {
                            Some(&snapshot.reads[products[&snapshot.root].index(component)])
                        }
                        None => products
                            .get(name)
                            .map(|product| &product.part(component).key),
                    };
                    if let Some(part) = part {
                        expr.node = Node::Var(part.clone());
                        return expr;
                    }
                }
                Node::Builtin(Builtin::History) if let Some(product) = products.get(name) => {
                    let _g = provenance::enter(id, "transact.product_history", Nature::Expansion);
                    // A write to any component is a write of the product. The history
                    // reads the components together over the union of their write positions.
                    let parts: Vec<_> = product
                        .parts
                        .iter()
                        .map(|part| {
                            tvar(
                                &part.key,
                                Type::mutable(product.domain.clone(), part.ty.clone()),
                            )
                        })
                        .collect();
                    let ty = Type::tuple(parts.iter().map(|part| part.ty.clone()).collect());
                    let history = Expr::builtin(Builtin::History)
                        .with_ty(Type::fun(ty.clone(), expr.ty.clone()));
                    expr.node = Expr::apply(Expr::tuple(parts).with_ty(ty), history).node;
                    return expr;
                }
                Node::Builtin(Builtin::AwaitFinal) if let Some(product) = products.get(name) => {
                    let _g =
                        provenance::enter(id, "transact.product_cell_await", Nature::Expansion);
                    let value = product.value(|part| {
                        let history = Type::mutable(product.domain.clone(), part.ty.clone());
                        let await_final = Expr::builtin(Builtin::AwaitFinal)
                            .with_ty(Type::fun(history.clone(), part.ty.clone()));
                        Expr::apply(tvar(&part.key, history), await_final).with_ty(part.ty.clone())
                    });
                    expr.node = value.node;
                    return expr;
                }
                _ => {}
            }
        }

        if let Node::Let {
            binding,
            bound_expr,
            ..
        } = &expr.node
            && copies(binding)
            && let Node::Var(source) = &bound_expr.node
        {
            if products.contains_key(source) {
                let root = source.clone();
                return split_snapshot(expr, root, products, snapshots);
            }
            // A copy's uses select from the snapshot as the snapshot's own would
            // (`crate::ccl::mut_read::selections`).
            if let Some(snapshot) = snapshots.get(source) {
                let snapshot = snapshot.clone();
                return copy_snapshot(expr, snapshot, products, snapshots);
            }
        }

        expr.map_children(|child| rewrite(child, products, snapshots));
        match expr.node {
            Node::MutDecl {
                binding: root,
                storage,
                init,
                body,
            } if products.contains_key(&root.name) => {
                let _g = provenance::enter(id, "transact.product_cell", Nature::Machinery);
                let product = &products[&root.name];
                let seed = binding(Name::fresh("__cell_seed"), init.ty.clone());
                let mut next = *body;
                for part in product.parts.iter().rev() {
                    let mut decl = Expr::storage_decl(
                        storage,
                        part.key.clone(),
                        Occurrence::copied_from(root.occurrence.id()),
                        Type::mutable(product.domain.clone(), part.ty.clone()),
                        project(&seed, &part.component),
                        next,
                    )
                    .with_ty(expr.ty.clone());
                    if let Some(site) = &root.site {
                        decl = decl.declared_at(site.clone());
                    }
                    next = decl;
                }
                Expr::let_in_preserving(id, seed, *init, next)
                    .with_own_capabilities(expr.own_capabilities)
            }
            Node::MutWrite {
                mut place,
                value,
                kind,
            } if products.contains_key(place.binding_name()) => {
                let product = &products[place.binding_name()];
                if let Some(Projection::Field { key, .. }) = place.path.first() {
                    place.root = PlaceRoot::Binding(product.part(key).key.clone());
                    place.path.remove(0);
                    place.root_ty = None;
                    return Expr {
                        node: Node::MutWrite { place, value, kind },
                        ..expr
                    };
                }
                assert!(
                    place.is_whole(),
                    "a product place starts with a component projection"
                );
                let _g = provenance::enter(id, "transact.product_cell_write", Nature::Expansion);
                let input = binding(
                    Name::fresh("__cell_value"),
                    value.ty.read_value_type().clone(),
                );
                let mut rest = unit_expr();
                for part in product.parts.iter().rev() {
                    let mut set = CapabilitySet::default();
                    set.causes.insert(Effect::WriteCell(footprint(&part.key)));
                    let write = Expr::mut_write(
                        part.key.clone(),
                        Occurrence::copied_from(place.occurrence.id()),
                        project(&input, &part.component),
                    )
                    .with_ty(Type::Base(BaseType::Unit))
                    .with_own_capabilities(Capabilities::known(set));
                    rest = Expr::expr_stmt(write, rest).absorbing_children_capabilities();
                }
                Expr::let_in_preserving(id, input, *value, rest)
                    .with_own_capabilities(expr.own_capabilities)
            }
            Node::Var(ref name) if products.contains_key(name) => {
                let _g = provenance::enter(id, "transact.product_cell_read", Nature::Expansion);
                let value = products[name].value(|part| tvar(&part.key, part.ty.clone()));
                Expr {
                    node: value.node,
                    ty: value.ty,
                    ..expr
                }
            }
            node => Expr { node, ..expr },
        }
    })
}

/// Keep snapshots at their bindings when a projection use follows an intervening write.
/// A snapshot still used as a value or mentioned by a type retains its full product.
fn split_snapshot(
    expr: Expr,
    root: Name,
    products: &HashMap<Name, Product>,
    snapshots: &mut HashMap<Name, Snapshot>,
) -> Expr {
    let id = expr.node_id();
    let Node::Let {
        binding: snapshot,
        bound_expr,
        body,
    } = expr.node
    else {
        unreachable!()
    };
    let product = &products[&root];
    let reads = product.parts.iter().map(|_| Name::mut_read()).collect();
    let previous = snapshots.insert(snapshot.name.clone(), Snapshot { root, reads });
    let body = rewrite(*body, products, snapshots);
    let Snapshot { reads, .. } = snapshots
        .remove(&snapshot.name)
        .expect("the snapshot is in scope");
    if let Some(previous) = previous {
        snapshots.insert(snapshot.name.clone(), previous);
    }
    let used = free_reads(&body);
    let whole = used.contains(&snapshot.name);
    let g = provenance::enter(id, "transact.product_cell_snapshot", Nature::Machinery);
    g.also_consumes(bound_expr.node_id());
    let mut rest = if whole {
        let value = product.value(|part| {
            let i = product.index(&part.component);
            tvar(&reads[i], part.ty.clone())
        });
        Expr::let_in_preserving(id, snapshot, value, body)
    } else {
        body
    };
    for (part, name) in product.parts.iter().zip(&reads).rev() {
        if whole || used.contains(name) {
            let mut read = binding(name.clone(), part.ty.clone());
            read.transparency = crate::ccl::BindingTransparency::Opaque;
            let value = tvar(&part.key, part.ty.clone());
            rest = Expr::let_in(read, value, rest).absorbing_children_capabilities();
        }
    }
    rest.doing_of_its_own(&expr.capabilities)
}

/// A `let` copying a snapshot of a product cell, whose parts its uses read through the
/// snapshot's binders. The copy stays bound only where a use takes it whole, which reads every
/// part.
fn copy_snapshot(
    expr: Expr,
    snapshot: Snapshot,
    products: &HashMap<Name, Product>,
    snapshots: &mut HashMap<Name, Snapshot>,
) -> Expr {
    let id = expr.node_id();
    let Node::Let {
        binding: copy,
        bound_expr,
        body,
    } = expr.node
    else {
        unreachable!()
    };
    let previous = snapshots.insert(copy.name.clone(), snapshot);
    let body = rewrite(*body, products, snapshots);
    snapshots.remove(&copy.name);
    if let Some(previous) = previous {
        snapshots.insert(copy.name.clone(), previous);
    }
    if free_reads(&body).contains(&copy.name) {
        return Expr::let_in_preserving(id, copy, *bound_expr, body)
            .doing_of_its_own(&expr.capabilities);
    }
    let g = provenance::enter(id, "transact.product_cell_copy", Nature::Machinery);
    g.also_consumes(bound_expr.node_id());
    body.doing_of_its_own(&expr.capabilities)
}
