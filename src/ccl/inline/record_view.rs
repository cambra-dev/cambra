//! A use of a binder observes its resolved type. A wider initializer is legal,
//! but substituting it unmodified would expose fields to whole-value consumers
//! such as equality. Express the view with ordinary typed CCL before inlining.

use crate::ccl::{
    Expr, FieldKey, FunKind, Name, Occurrence, ProjKey, RecordEntry, Type, TypedExprNode,
    ccl_utils::{project_component, typed_compose, value_match},
    mut_elim::{binding, tvar},
    provenance,
};

/// Width can change beneath a product, a tag or a collection's values.
/// A collection's keys stay fixed. The target is the inferred binder type,
/// so a bound alone never causes a projection.
pub(super) fn needs_view(source: &Type, target: &Type) -> bool {
    match (source.peel_refinements(), target.peel_refinements()) {
        (Type::Record(a), Type::Record(b)) => {
            a.len() > b.len()
                || b.iter().any(|(label, want)| {
                    a.iter()
                        .find(|(name, _)| name == label)
                        .is_some_and(|(_, got)| needs_view(got, want))
                })
        }
        (Type::Tuple(a), Type::Tuple(b)) => {
            a.iter().zip(b).any(|(got, want)| needs_view(got, want))
        }
        (Type::Variant(a, _), Type::Variant(b, _)) => {
            a.iter().all(|(key, _)| matches!(key, FieldKey::Name(_)))
                && a.iter().any(|(tag, got)| {
                    b.iter()
                        .find(|(key, _)| key == tag)
                        .is_some_and(|(_, want)| needs_view(got, want))
                })
        }
        (
            Type::Fun {
                fun_kind: FunKind::Data(_),
                codomain: a,
                ..
            },
            Type::Fun {
                fun_kind: FunKind::Data(_),
                codomain: b,
                ..
            },
        ) => needs_view(a, b),
        _ => false,
    }
}

/// A compiler-built product can already state its result type while a
/// component still has the type of the term supplying it. That position
/// makes the same promise to readers as a binding of its declared type.
pub(super) fn project_components(expr: &mut Expr) {
    let project = |part: &mut Expr, want: &Type| {
        if needs_view(&part.ty, want) {
            *part = project_value(std::mem::take(part), want);
        }
    };
    match (&mut expr.node, expr.ty.peel_refinements()) {
        (TypedExprNode::Record(entries), Type::Record(fields)) => {
            for entry in entries {
                if let Some((_, want)) = fields.iter().find(|(name, _)| name == &entry.label) {
                    project(&mut entry.value, want);
                }
            }
        }
        (TypedExprNode::Tuple(parts), Type::Tuple(types)) => {
            for (part, want) in parts.iter_mut().zip(types) {
                project(part, want);
            }
        }
        _ => {}
    }
}

pub(super) fn at_type(value: Expr, target: &Type) -> Expr {
    if !needs_view(&value.ty, target) {
        return value;
    }
    project_value(value, target)
}

fn project_value(value: Expr, target: &Type) -> Expr {
    let _g = provenance::enter(
        value.node_id(),
        "inline.record_view",
        provenance::Nature::Machinery,
    );
    if let (Type::Fun { codomain: got, .. }, Type::Fun { codomain: want, .. }) =
        (value.ty.peel_refinements(), target.peel_refinements())
    {
        let item = binding(Name::fresh("__item"), (**got).clone());
        let body = at_type(tvar(&item.name, item.ty.clone()), want);
        return typed_compose(vec![value, Expr::lambda_of(vec![item], body)]);
    }

    // Project from one binding. Evaluating the initializer separately for
    // each retained field could repeat effects or discard a sibling's work.
    let source = binding(Name::fresh("__wide"), value.ty.clone());
    let body = match (source.ty.peel_refinements(), target.peel_refinements()) {
        (Type::Record(_), Type::Record(fields)) => {
            let parts = fields.iter().map(|(label, want)| {
                let key = ProjKey::Field(label.clone());
                let part = project_component(&source, &key);
                (label.clone(), at_type(part, want))
            });
            Expr::new(TypedExprNode::Record(RecordEntry::minted(parts))).with_ty(target.clone())
        }
        (Type::Tuple(_), Type::Tuple(parts)) => Expr::tuple(
            parts
                .iter()
                .enumerate()
                .map(|(i, want)| at_type(project_component(&source, &ProjKey::Index(i)), want))
                .collect(),
        )
        .with_ty(target.clone()),
        (Type::Variant(arms, _), Type::Variant(wanted, _)) => {
            let branches = arms
                .iter()
                .map(|(key, got)| {
                    let FieldKey::Name(tag) = key else {
                        unreachable!()
                    };
                    let (_, want) = wanted
                        .iter()
                        .find(|(k, _)| k == key)
                        .expect("variant subtype only carries declared tags");
                    let payload = binding(Name::fresh("__payload"), got.clone());
                    let part = at_type(tvar(&payload.name, got.clone()), want);
                    let arm = Expr::variant_ctor(tag.clone(), Occurrence::mint(), part)
                        .with_ty(target.clone());
                    (tag.clone(), payload, arm)
                })
                .collect();
            value_match(&source, branches, target)
        }
        _ => unreachable!("only structures with a narrower record need a view"),
    };
    Expr::let_in(source, value, body)
}

#[test]
fn a_generated_product_reads_its_component_at_the_declared_width() {
    let int = Type::Base(crate::ccl::BaseType::Int);
    let wide = Type::record(vec![("p".into(), int.clone()), ("q".into(), int.clone())]);
    let narrow = Type::record(vec![("p".into(), int)]);
    let input = Expr::var("input").with_ty(wide);
    let record = Expr::new(TypedExprNode::Record(RecordEntry::minted([(
        "cost".into(),
        input,
    )])))
    .with_ty(Type::record(vec![("cost".into(), narrow.clone())]));
    let result = super::inline_compute_lambdas(record);
    let cost = result
        .product_component(&ProjKey::Field("cost".into()))
        .unwrap();
    assert_eq!(cost.ty, narrow);
}
