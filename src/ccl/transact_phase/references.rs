//! Resolve reference accesses to the ordinary accesses of their possible root cells.

use std::collections::HashMap;

use crate::ccl::capabilities::Capabilities;
use crate::ccl::ccl_utils::{PredMemo, walk_nodes_mut};
use crate::ccl::place::{Footprint, Place, PlaceRoot, root_address_sites};
use crate::ccl::provenance::{self, Located};
use crate::ccl::{
    BaseType, Branch, Builtin, Duplicate, Expr, Ids, Label, Lit, Name, Occurrence, Pattern,
    PatternHead, Type, TypedExprNode as Node,
};

pub(crate) fn materialize_ref_accesses(mut expr: Expr) -> Result<Expr, Located<String>> {
    fn has_access(expr: &Expr) -> bool {
        stacker::maybe_grow(512 * 1024, 1024 * 1024, || {
            if matches!(
                expr.node,
                Node::Builtin(
                    Builtin::CellDeref(_) | Builtin::RefHistory(_) | Builtin::RefFinal(_)
                )
            ) || matches!(&expr.node, Node::MutWrite {place, ..} | Node::Borrow(place) if place.binding().is_none())
            {
                return true;
            }
            let mut found = false;
            expr.walk_type_slots(|ty| ty.walk_held_terms(&mut |term| found |= has_access(term)));
            found || expr.any_child(has_access)
        })
    }
    let sites = crate::ccl::place::root_cell_sites(&expr);
    if sites.is_empty() && !has_access(&expr) {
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
        let binding = &|tag: &Label| cells.get(tag).map(|(name, _)| name.clone());
        region.at_root_cells(binding, widen)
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
        let (operand, decl, addresses) = match &term.node {
            Node::Apply { function, argument } => {
                let Node::Builtin(
                    Builtin::CellDeref(decl) | Builtin::RefHistory(decl) | Builtin::RefFinal(decl),
                ) = &function.node
                else {
                    return changed;
                };
                let (_, _, addresses) = argument
                    .ty
                    .read_value_type()
                    .reference_parts()
                    .expect("inference checked the reference operand");
                (argument.as_ref(), decl.clone(), addresses.clone())
            }
            Node::MutWrite { place, .. } => {
                let PlaceRoot::Reference { operand, decl } = &place.root else {
                    return changed;
                };
                let (_, _, addresses) = place.reference_types().expect("typed reference place");
                (operand.as_ref(), decl.clone(), addresses.clone())
            }
            Node::Borrow(place) if place.binding().is_none() => {
                error = Some(Located::new(
                    "a reference loan must be consumed by its call during inlining".into(),
                    id,
                ));
                return false;
            }
            _ => return changed,
        };
        let invalid_address =
            || "a dereference needs a resolved address type naming linked root cells".to_string();
        let Some(tags) = root_address_sites(&addresses) else {
            error = Some(Located::new(invalid_address(), id));
            return false;
        };
        if tags.is_empty() || tags.iter().any(|tag| !cells.contains_key(*tag)) {
            error = Some(Located::new(invalid_address(), id));
            return false;
        }
        let _recording =
            provenance::enter(id, "transact.ref_access", provenance::Nature::Expansion);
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
                let body = match &term.node {
                    Node::MutWrite { place, value, kind } => {
                        let direct = Place {
                            path: place.path.copied(Ids::Fresh),
                            ..Place::whole(name, Occurrence::mint())
                        };
                        let write = Expr::new(Node::MutWrite {
                            place: direct,
                            value: Box::new(value.as_ref().duplicate()),
                            kind: *kind,
                        })
                        .with_ty(Type::Base(BaseType::Unit))
                        .with_own_capabilities(own);
                        Expr::expr_stmt(write, crate::ccl::ccl_utils::unit_expr())
                    }
                    Node::Apply { function, .. } => {
                        let cell = Expr::var(name).with_ty(ty.clone());
                        let operation = match function.node {
                            Node::Builtin(Builtin::RefHistory(_)) => {
                                // The arm binds its own subset of the clock. Realizing
                                // the case instantiates the choice's witness and must
                                // leave the selected root's witness in scope.
                                let (clock, value, _) = ty.history_parts().expect("a root cell");
                                Some((Builtin::History, Type::map_of(clock.clone(), value.clone())))
                            }
                            Node::Builtin(Builtin::RefFinal(_)) => {
                                Some((Builtin::AwaitFinal, ty.read_value_type().clone()))
                            }
                            Node::Builtin(Builtin::CellDeref(_)) => None,
                            _ => unreachable!("reference access"),
                        };
                        if let Some((op, result)) = operation {
                            let read =
                                Expr::builtin(op).with_ty(Type::fun(ty.clone(), result.clone()));
                            Expr::apply(cell, read)
                                .with_ty(result)
                                .with_own_capabilities(own)
                        } else {
                            cell.with_own_capabilities(own)
                        }
                    }
                    _ => unreachable!("reference access"),
                };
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
            refuted: Default::default(),
        })
        .with_ty(term.ty.clone());
        let operand = operand.clone_preserving_ids();
        let writing = matches!(term.node, Node::MutWrite { .. });
        let dispatch = if writing {
            Expr::expr_stmt(dispatch, crate::ccl::ccl_utils::unit_expr())
        } else {
            dispatch
        };
        let outer = Node::Case {
            scrutinee: Some(Box::new(operand)),
            branches: vec![Branch {
                pattern: Some(Pattern {
                    head: PatternHead::Constructor {
                        decl,
                        ctor: "address".into(),
                    },
                    head_occurrence: Occurrence::mint(),
                    binding: payload,
                    empty_payload: false,
                }),
                guard: Expr::lit(Lit::Bool(true)).with_ty(Type::Base(BaseType::Bool)),
                body: dispatch,
            }],
            refuted: Default::default(),
        };
        term.node = if writing {
            Node::ExprStmt {
                expr: Box::new(Expr::new(outer).with_ty(Type::Base(BaseType::Unit))),
                body: Box::new(crate::ccl::ccl_utils::unit_expr()),
            }
        } else {
            outer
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
