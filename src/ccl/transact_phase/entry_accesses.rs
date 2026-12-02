//! Static entry regions for commit validation and updates of materialized maps.

use std::collections::{BTreeMap, BTreeSet};

use crate::ccl::{
    BaseType, EntryAccesses, Expr, Label, Lit, Name, RecordEntry, Type, TypedExprNode as Node,
    capabilities::{Capability, CapabilitySet, Effect, Requirement},
    place::{Footprint, FootprintKey, FootprintStep},
    ty::TypeKind,
};

pub(crate) const READS: Label = Label::fixed("entry_reads");
pub(crate) const WRITES: Label = Label::fixed("entry_writes");

fn literal_domain(ty: &Type) -> Option<BaseType> {
    // The map has one subset witness and no enclosing invariant over the collection.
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

fn entries(
    set: &CapabilitySet,
    region: &Footprint,
    base: &BaseType,
    writes: bool,
) -> Option<Vec<Lit>> {
    let query = if writes {
        Capability::Causes(Effect::WriteTxn(region.clone()))
    } else {
        Capability::Requires(Requirement::read_txn_region(region.clone()))
    };
    let mut literals = BTreeSet::new();
    for item in set
        .items()
        .filter(|item| item.may_include(&mut crate::ccl::infer::solver::Closed::default(), &query))
    {
        let footprint = item.footprint()?;
        if !region.covers(&footprint) {
            return None;
        }
        let Some(FootprintStep::Index(Some(FootprintKey::Literal(key)))) =
            footprint.path.get(region.path.len())
        else {
            return None;
        };
        if &literal_type(key) != base {
            return None;
        }
        literals.insert(key.clone());
    }
    Some(literals.into_iter().collect())
}

pub(super) fn plan(
    set: &CapabilitySet,
    reads: &[Name],
    writes: &[Name],
    value_ty: impl Fn(&Name) -> Type,
) -> EntryAccesses {
    let mut plan = EntryAccesses::default();
    if !set.vars.is_empty() || !set.named_requires.is_empty() || !set.named_causes.is_empty() {
        return plan;
    }
    for name in reads {
        let Some(base) = literal_domain(&value_ty(name)) else {
            continue;
        };
        let region = super::record_cells::footprint(name);
        let patches_map = writes.contains(name);
        if patches_map {
            // A replacement can carry the rest of the snapshot forward.
            // Narrow its read only when we can apply its changes as entry writes.
            let Some(keys) = entries(set, &region, &base, true).filter(|keys| !keys.is_empty())
            else {
                continue;
            };
            plan.writes.insert(name.field_key(), keys);
        }
        if let Some(entries) = entries(set, &region, &base, false)
            && (!entries.is_empty() || patches_map)
        {
            plan.reads.insert(name.field_key(), entries);
        }
    }
    plan
}

/// A closed commit-record field. The record's labels identify the map histories
/// and each tuple gives the literal entry keys of one of those maps.
pub(super) fn encode(sets: BTreeMap<Label, Vec<Lit>>) -> Option<Expr> {
    if sets.is_empty() {
        return None;
    }
    let values: Vec<_> = sets
        .into_iter()
        .map(|(label, keys)| {
            let tuple = if keys.is_empty() {
                crate::ccl::ccl_utils::unit_expr()
            } else {
                let types = keys
                    .iter()
                    .map(|key| Type::Base(literal_type(key)))
                    .collect();
                let values = keys
                    .into_iter()
                    .map(|key| {
                        let ty = Type::Base(literal_type(&key));
                        Expr::lit(key).with_ty(ty)
                    })
                    .collect();
                Expr::tuple(values).with_ty(Type::Tuple(types))
            };
            (label, tuple)
        })
        .collect();
    let ty = Type::record(
        values
            .iter()
            .map(|(label, value)| (label.clone(), value.ty.clone()))
            .collect(),
    );
    Some(Expr::new(Node::Record(RecordEntry::minted(values))).with_ty(ty))
}

pub(crate) fn decode(term: Expr) -> BTreeMap<Label, Vec<Lit>> {
    let Node::Record(fields) = term.node else {
        panic!("entry regions are encoded as a record");
    };
    fields
        .into_iter()
        .map(|RecordEntry { label, value, .. }| {
            let keys = match value.node {
                Node::Lit(Lit::Unit) => Vec::new(),
                Node::Tuple(keys) => keys
                    .into_iter()
                    .map(|key| {
                        let Node::Lit(lit) = key.node else {
                            panic!("a planned entry key is a literal")
                        };
                        lit
                    })
                    .collect(),
                _ => panic!("planned entry keys form a tuple"),
            };
            (label, keys)
        })
        .collect()
}
