//! The single-binder nodes `Let`, `MutDecl` and `For` through the passes that walk their binding
//! structure: α-uniquification's home assignment, type-blind term equality, and the content hash.
//! `bound_expr`, `init` or `iter` sits outside the binder's scope; the binder scopes over `body`,
//! beside a `For`'s position.

use cambra::ccl::Annotation;
use cambra::ccl::Occurrence;
use std::collections::HashMap;
use std::sync::Arc;

use crate::ccl::Duplicate;
use cambra::ccl::content_hash::content_hash;
use cambra::ccl::{
    BindingTransparency, Expr, Home, Lit, Name, SharedImport, Type, TypedBinding, TypedExpr,
    TypedExprNode, eq_term_modulo_ty_slots, uniquify,
};
use cambra::chl_parser::ModulePath;

/// A binding of `name` with no type and the given annotation.
fn binding(name: &str, user_annotation: Option<Type>) -> TypedBinding {
    TypedBinding {
        parameter_mode: Default::default(),
        occurrence: Occurrence::mint(),
        name: name.into(),
        ty: Type::Hole,
        user_annotation: user_annotation.map(|ty| Annotation::new(ty, Occurrence::mint())),
        transparency: BindingTransparency::Transparent,
        site: None,
    }
}

/// `Let`, `MutDecl` and `For`, each binding `x` with `annotation` over the body `x`, with the
/// literal `value` as its `bound_expr`, `init` or `iter`.
fn single_binder_nodes(value: i64, annotation: Option<Type>) -> [TypedExpr; 3] {
    let e = || Box::new(TypedExpr::lit(Lit::Int(value)));
    let body = || Box::new(TypedExpr::var("x"));
    let b = || binding("x", annotation.clone());
    [
        TypedExpr::new(TypedExprNode::Let {
            binding: b(),
            bound_expr: e(),
            body: body(),
        }),
        TypedExpr::new(TypedExprNode::MutDecl {
            storage: cambra::ccl::StorageKind::Induction,
            binding: b(),
            init: e(),
            body: body(),
        }),
        TypedExpr::new(TypedExprNode::For {
            position: Box::new(Name::raw("p")),
            target: b(),
            iter: e(),
            body: body(),
        }),
    ]
}

/// Term equality compares each node's `bound_expr`, `init` or `iter`, outside the binder's scope.
#[test]
fn term_equality_compares_the_expression_outside_the_binder() {
    for (one, two) in single_binder_nodes(1, None)
        .into_iter()
        .zip(single_binder_nodes(2, None))
    {
        assert!(eq_term_modulo_ty_slots(&one, &one.duplicate()));
        assert!(!eq_term_modulo_ty_slots(&one, &two));
    }
}

/// The content hash takes in each node's binder, here through its annotation.
#[test]
fn content_hash_covers_the_binder() {
    for (bare, annotated) in single_binder_nodes(1, None)
        .into_iter()
        .zip(single_binder_nodes(1, Some(Type::Hole)))
    {
        assert_ne!(content_hash(&bare), content_hash(&annotated));
    }
}

/// A top-level `MutDecl` is minted with the module as its home and leaves its body top-level;
/// its seed is not top-level.
#[test]
fn a_top_level_mut_decl_is_minted_with_its_home() {
    let catalog = Home::Import(SharedImport {
        module: ModulePath::new(["catalog".into()]),
        arguments: Arc::new([]),
    });
    // m : Mut(_, _) := (let b = 1 in b) in let f = m in f
    let expr = uniquify::run_in(
        Expr::mut_decl(
            "m",
            Occurrence::mint(),
            Type::mutable(Type::Hole, Type::Hole),
            Expr::let_bind(
                "b",
                Occurrence::mint(),
                Expr::lit(Lit::Int(1)),
                Expr::var("b"),
            ),
            Expr::let_bind("f", Occurrence::mint(), Expr::var("m"), Expr::var("f")),
        ),
        &HashMap::new(),
        Some(catalog.clone()),
    );
    let mut homes = Vec::new();
    fn collect(e: &Expr, out: &mut Vec<(String, Option<Home>)>) {
        e.walk_binders(|b| out.push((b.name.base().to_string(), b.name.home().cloned())));
        e.walk_children(|c| collect(c, out));
    }
    collect(&expr, &mut homes);
    let at_home = |base: &str| homes.iter().find(|(b, _)| b == base).unwrap().1.clone();
    assert_eq!(at_home("m"), Some(catalog.clone()));
    assert_eq!(at_home("f"), Some(catalog));
    assert_eq!(at_home("b"), None);
}

/// Both child walkers visit each node's `bound_expr`, `init` or `iter` before its `body`.
#[test]
fn child_walkers_visit_the_expression_outside_the_binder_first() {
    let is_value = |e: &TypedExpr| matches!(e.node, TypedExprNode::Lit(Lit::Int(1)));
    let is_body = |e: &TypedExpr| matches!(&e.node, TypedExprNode::Var(v) if v.base() == "x");
    for (kind, mut node) in ["Let", "MutDecl", "For"]
        .into_iter()
        .zip(single_binder_nodes(1, None))
    {
        let mut children = Vec::new();
        node.walk_children(|c| children.push((is_value(c), is_body(c))));
        let mut children_mut = Vec::new();
        node.walk_children_mut(|c| children_mut.push((is_value(c), is_body(c))));
        assert_eq!(children, [(true, false), (false, true)], "{kind}");
        assert_eq!(children_mut, children, "{kind}");
    }
}

#[test]
fn storage_kind_is_part_of_declaration_identity() {
    use cambra::ccl::{StorageKind, transact_phase::collect_txn_mut_vars};
    let [_, mut local, _] = single_binder_nodes(1, None);
    let TypedExprNode::MutDecl { binding, .. } = &mut local.node else {
        unreachable!()
    };
    binding.ty = Type::mutable(Type::Txn, Type::Hole);
    let mut cell = local.clone_preserving_ids();
    let TypedExprNode::MutDecl { storage, .. } = &mut cell.node else {
        unreachable!()
    };
    *storage = StorageKind::Cell;
    assert!(!eq_term_modulo_ty_slots(&local, &cell));
    assert_ne!(content_hash(&local), content_hash(&cell));
    assert!(collect_txn_mut_vars(&local).is_empty());
    assert_eq!(collect_txn_mut_vars(&cell).len(), 1);
}
