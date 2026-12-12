//! Resolve reference reads to the ordinary reads of their possible root cells.

use std::collections::HashMap;

use crate::ccl::capabilities::Capabilities;
use crate::ccl::ccl_utils::{PredMemo, walk_nodes_mut};
use crate::ccl::place::{Footprint, root_address_sites};
use crate::ccl::provenance::{self, Located};
use crate::ccl::{
    BaseType, Branch, Builtin, Expr, Label, Lit, Name, Occurrence, Pattern, PatternHead, Type,
    TypedExprNode as Node,
};

pub(crate) fn materialize_ref_reads(mut expr: Expr) -> Result<Expr, Located<String>> {
    fn has_read(expr: &Expr) -> bool {
        stacker::maybe_grow(512 * 1024, 1024 * 1024, || {
            if matches!(expr.node, Node::Builtin(Builtin::CellDeref(_))) {
                return true;
            }
            let mut found = false;
            expr.walk_type_slots(|ty| ty.walk_held_terms(&mut |term| found |= has_read(term)));
            found || expr.any_child(has_read)
        })
    }
    let sites = crate::ccl::place::root_cell_sites(&expr);
    if sites.is_empty() && !has_read(&expr) {
        return Ok(expr);
    }
    let cells: HashMap<Label, (Name, Type)> = expr
        .chain_statements()
        .into_iter()
        .filter_map(|stmt| {
            let Node::MutDecl { binding, .. } = &stmt.node else {
                return None;
            };
            Some((
                sites.get(&binding.name)?.clone(),
                (binding.name.clone(), binding.ty.clone()),
            ))
        })
        .collect();
    let map = |region: &Footprint, widen| {
        region.at_root_cells(&|tag| cells.get(tag).map(|(name, _)| name.clone()), widen)
    };
    fn map_capabilities(
        caps: &mut Capabilities,
        map: &impl Fn(&Footprint, bool) -> Vec<Footprint>,
    ) -> bool {
        let mapped = caps.map_regions(map);
        if mapped == *caps {
            return false;
        }
        *caps = mapped;
        true
    }
    fn map_type(ty: &mut Type, map: &impl Fn(&Footprint, bool) -> Vec<Footprint>) -> bool {
        let mut changed = false;
        if let Type::Fun { capabilities, .. } = ty {
            changed |= map_capabilities(capabilities, map);
        }
        ty.walk_children_mut(|child| changed |= map_type(child, map));
        changed
    }
    let mut error = None;
    walk_nodes_mut(&mut expr, &PredMemo::replacing(), &|_| true, &mut |term| {
        if error.is_some() {
            return false;
        }
        let mut changed = map_capabilities(&mut term.capabilities, &map);
        changed |= map_capabilities(&mut term.own_capabilities, &map);
        term.walk_type_slots_mut(|ty| changed |= map_type(ty, &map));
        let id = term.node_id();
        let Node::Apply { function, argument } = &mut term.node else {
            return changed;
        };
        let Node::Builtin(Builtin::CellDeref(decl)) = &function.node else {
            return changed;
        };
        let Type::Nominal(_, args) = argument.ty.read_value_type().peel_refinements() else {
            unreachable!("inference checked the reference operand");
        };
        let [_, _, addresses] = args.as_slice() else {
            unreachable!("Ref has three type arguments");
        };
        let invalid_address =
            || "a dereference needs a resolved address type naming linked root cells".to_string();
        let Some(tags) = root_address_sites(addresses) else {
            error = Some(Located::new(invalid_address(), id));
            return false;
        };
        if tags.is_empty() || tags.iter().any(|tag| !cells.contains_key(*tag)) {
            error = Some(Located::new(invalid_address(), id));
            return false;
        }
        let _recording = provenance::enter(id, "transact.ref_read", provenance::Nature::Expansion);
        let branches = tags
            .into_iter()
            .map(|tag| {
                let (name, ty) = &cells[tag];
                let own = term.own_capabilities.map_regions(&|region, widen| {
                    map(region, widen)
                        .into_iter()
                        .filter(|region| region.binding() == Some(name))
                        .collect()
                });
                let body = Expr::var(name)
                    .with_ty(ty.clone())
                    .with_own_capabilities(own);
                Branch {
                    pattern: Some(Pattern {
                        head: PatternHead::Tag(tag.clone()),
                        head_occurrence: Occurrence::mint(),
                        binding: crate::ccl::mut_elim::binding(
                            Name::fresh("__ref_key"),
                            Type::Base(BaseType::Unit),
                        ),
                        empty_payload: true,
                    }),
                    guard: Expr::lit(Lit::Bool(true)).with_ty(Type::Base(BaseType::Bool)),
                    body,
                }
            })
            .collect();
        let payload =
            crate::ccl::mut_elim::binding(Name::fresh("__ref_address"), addresses.clone());
        let dispatch = Expr::new(Node::Case {
            scrutinee: Some(Box::new(
                Expr::var(&payload.name).with_ty(payload.ty.clone()),
            )),
            branches,
            refuted: Vec::new(),
        })
        .with_ty(term.ty.clone());
        term.node = Node::Case {
            scrutinee: Some(Box::new(std::mem::take(argument.as_mut()))),
            branches: vec![Branch {
                pattern: Some(Pattern {
                    head: PatternHead::Constructor {
                        decl: decl.clone(),
                        ctor: "address".into(),
                    },
                    head_occurrence: Occurrence::mint(),
                    binding: payload,
                    empty_payload: false,
                }),
                guard: Expr::lit(Lit::Bool(true)).with_ty(Type::Base(BaseType::Bool)),
                body: dispatch,
            }],
            refuted: Vec::new(),
        };
        term.own_capabilities = Capabilities::none();
        term.absorb_children_capabilities();
        true
    });
    if let Some(error) = error {
        Err(error)
    } else {
        Ok(expr)
    }
}
