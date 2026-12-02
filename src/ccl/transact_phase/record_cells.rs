//! The fields of a record cell are keys in one commit store.

use std::collections::{HashMap, HashSet};

use crate::ccl::{
    BaseType, Builtin, Expr, Label, Name, Occurrence, ProjKey, RecordEntry, Type, TypedBinding,
    TypedExprNode as Node,
    capabilities::{Capabilities, CapabilitySet, Effect},
    ccl_utils::{free_reads, unit_expr},
    mut_elim::{binding, tvar},
    mut_read::is_snapshot_alias,
    place::{Footprint, FootprintStep, Projection},
    provenance::{self, Nature},
};

struct Field {
    label: Label,
    key: Name,
    ty: Type,
}

struct Record {
    domain: Type,
    fields: Vec<Field>,
    ty: Type,
}

impl Record {
    fn field(&self, label: &Label) -> &Field {
        self.fields
            .iter()
            .find(|field| &field.label == label)
            .expect("a typed cell projection names a declared field")
    }

    fn value(&self, field_value: impl Fn(&Field) -> Expr) -> Expr {
        Expr::new(Node::Record(RecordEntry::minted(
            self.fields
                .iter()
                .map(|field| (field.label.clone(), field_value(field))),
        )))
        .with_ty(self.ty.clone())
    }
}

/// A key's region in source capabilities.
pub(super) fn footprint(key: &Name) -> Footprint {
    match key.cell_field() {
        Some((root, label)) => Footprint {
            root: root.clone().into(),
            path: vec![FootprintStep::Field(ProjKey::Field(label.clone()))],
        },
        None => key.clone().into(),
    }
}

pub(crate) fn split(expr: Expr, keys: &mut HashSet<Name>) -> Expr {
    if keys.is_empty() {
        return expr;
    }
    fn collect(expr: &Expr, records: &mut HashMap<Name, Record>) {
        if let Node::MutDecl {
            binding, storage, ..
        } = &expr.node
            && storage.is_cell()
            && let Some(ty @ Type::Record(fields)) = binding.ty.mut_value_type()
            && !fields.is_empty()
        {
            records
                .entry(binding.name.clone())
                .or_insert_with(|| Record {
                    domain: binding
                        .ty
                        .history_parts()
                        .expect("a cell has a history")
                        .0
                        .clone(),
                    ty: ty.clone(),
                    fields: fields
                        .iter()
                        .map(|(label, ty)| Field {
                            label: label.clone(),
                            key: Name::for_cell_field(&binding.name, label),
                            ty: ty.clone(),
                        })
                        .collect(),
                });
        }
        expr.walk_children(|child| collect(child, records));
    }

    let mut records = HashMap::new();
    collect(&expr, &mut records);
    if records.is_empty() {
        return expr;
    }
    for (root, record) in &records {
        keys.remove(root);
        keys.extend(record.fields.iter().map(|field| field.key.clone()));
    }
    rewrite(expr, &records, &mut HashMap::new())
}

fn project(value: &TypedBinding, label: &Label) -> Expr {
    let (_, ty) = value
        .ty
        .product_field(&ProjKey::Field(label.clone()))
        .expect("a record value has every field of its cell's declared type");
    let projection =
        Expr::proj_field(label.clone()).with_ty(Type::fun(value.ty.clone(), ty.clone()));
    Expr::apply(tvar(&value.name, value.ty.clone()), projection).with_ty(ty.clone())
}

fn rewrite(
    mut expr: Expr,
    records: &HashMap<Name, Record>,
    aliases: &mut HashMap<Name, HashMap<Label, Name>>,
) -> Expr {
    stacker::maybe_grow(512 * 1024, 1024 * 1024, || {
        let id = expr.node_id();
        if let Node::Apply { function, argument } = &expr.node
            && let Node::Var(name) = &argument.node
        {
            match &function.node {
                Node::Proj(ProjKey::Field(label)) => {
                    let field = aliases
                        .get(name)
                        .and_then(|fields| fields.get(label))
                        .or_else(|| records.get(name).map(|record| &record.field(label).key));
                    if let Some(field) = field {
                        expr.node = Node::Var(field.clone());
                        return expr;
                    }
                }
                Node::Builtin(Builtin::AwaitFinal) if let Some(record) = records.get(name) => {
                    let _g = provenance::enter(id, "transact.record_cell_await", Nature::Expansion);
                    let value = record.value(|field| {
                        let history = Type::mutable(record.domain.clone(), field.ty.clone());
                        let await_final = Expr::builtin(Builtin::AwaitFinal)
                            .with_ty(Type::fun(history.clone(), field.ty.clone()));
                        Expr::apply(tvar(&field.key, history), await_final)
                            .with_ty(field.ty.clone())
                    });
                    expr.node = value.node;
                    return expr;
                }
                _ => {}
            }
        }

        if let Node::Let {
            binding: alias,
            bound_expr,
            ..
        } = &expr.node
            && is_snapshot_alias(alias)
            && let Node::Var(root) = &bound_expr.node
            && let Some(record) = records.get(root)
        {
            return split_snapshot(expr, record, records, aliases);
        }

        expr.map_children(|child| rewrite(child, records, aliases));
        match expr.node {
            Node::MutDecl {
                binding: root,
                storage,
                init,
                body,
            } if records.contains_key(&root.name) => {
                let _g = provenance::enter(id, "transact.record_cell", Nature::Machinery);
                let record = &records[&root.name];
                let seed = binding(Name::fresh("__cell_seed"), init.ty.clone());
                let mut next = *body;
                for field in record.fields.iter().rev() {
                    let mut decl = Expr::storage_decl(
                        storage,
                        field.key.clone(),
                        Occurrence::copied_from(root.occurrence.id()),
                        Type::mutable(record.domain.clone(), field.ty.clone()),
                        project(&seed, &field.label),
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
            Node::MutWrite { mut place, value } if records.contains_key(&place.root) => {
                let record = &records[&place.root];
                if let Some(Projection::Field {
                    key: ProjKey::Field(label),
                    ..
                }) = place.path.first()
                {
                    place.root = record.field(label).key.clone();
                    place.path.remove(0);
                    place.root_ty = None;
                    return Expr {
                        node: Node::MutWrite { place, value },
                        ..expr
                    };
                }
                assert!(
                    place.is_whole(),
                    "a record place starts with a field projection"
                );
                let _g = provenance::enter(id, "transact.record_cell_write", Nature::Expansion);
                let input = binding(
                    Name::fresh("__cell_value"),
                    value.ty.read_value_type().clone(),
                );
                let mut rest = unit_expr();
                for field in record.fields.iter().rev() {
                    let mut set = CapabilitySet::default();
                    set.causes.insert(Effect::WriteTxn(footprint(&field.key)));
                    let write = Expr::mut_write(
                        field.key.clone(),
                        Occurrence::copied_from(place.occurrence.id()),
                        project(&input, &field.label),
                    )
                    .with_ty(Type::Base(BaseType::Unit))
                    .with_own_capabilities(Capabilities::known(set));
                    rest = Expr::expr_stmt(write, rest).absorbing_children_capabilities();
                }
                Expr::let_in_preserving(id, input, *value, rest)
                    .with_own_capabilities(expr.own_capabilities)
            }
            Node::Var(ref name) if records.contains_key(name) => {
                let _g = provenance::enter(id, "transact.record_cell_read", Nature::Expansion);
                let value = records[name].value(|field| tvar(&field.key, field.ty.clone()));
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
/// An alias still used as a value or mentioned by a type retains its full record.
fn split_snapshot(
    expr: Expr,
    record: &Record,
    records: &HashMap<Name, Record>,
    aliases: &mut HashMap<Name, HashMap<Label, Name>>,
) -> Expr {
    let id = expr.node_id();
    let Node::Let {
        binding: alias,
        bound_expr,
        body,
    } = expr.node
    else {
        unreachable!()
    };
    let fields: HashMap<_, _> = record
        .fields
        .iter()
        .map(|field| (field.label.clone(), Name::mut_read()))
        .collect();
    let previous = aliases.insert(alias.name.clone(), fields);
    let body = rewrite(*body, records, aliases);
    let fields = aliases
        .remove(&alias.name)
        .expect("the snapshot alias is in scope");
    if let Some(previous) = previous {
        aliases.insert(alias.name.clone(), previous);
    }
    let reads = free_reads(&body);
    let whole = reads.contains(&alias.name);
    let g = provenance::enter(id, "transact.record_cell_snapshot", Nature::Machinery);
    g.also_consumes(bound_expr.node_id());
    let mut rest = if whole {
        let value = record.value(|field| tvar(&fields[&field.label], field.ty.clone()));
        Expr::let_in_preserving(id, alias, value, body)
    } else {
        body
    };
    for field in record.fields.iter().rev() {
        let name = &fields[&field.label];
        if whole || reads.contains(name) {
            let mut read = binding(name.clone(), field.ty.clone());
            read.transparency = crate::ccl::BindingTransparency::Opaque;
            let value = tvar(&field.key, field.ty.clone());
            rest = Expr::let_in(read, value, rest).absorbing_children_capabilities();
        }
    }
    rest.doing_of_its_own(&expr.capabilities)
}
