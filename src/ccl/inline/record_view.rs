//! A use of a binder observes its resolved type. A wider initializer is legal,
//! but substituting it unmodified would expose fields to whole-value consumers
//! such as equality. Express the view with ordinary typed CCL before inlining.

use crate::ccl::{
    Expr, FieldKey, FunKind, Label, Name, Occurrence, ProjKey, RecordEntry, Type, TypedExprNode,
    ccl_utils::{indexed_loop, project_component, typed_compose, value_match},
    infer::solver::Closed,
    mut_elim::{binding, tvar},
    provenance,
    subst::codomain_renamed,
};

/// A conversion is needed only where a record loses fields. In particular a
/// bound alone never causes a conversion: the target is the resolved type.
/// Compute functions keep their identity. Their results are viewed at each call.
enum View {
    Identity,
    Record(Vec<View>),
    Tuple(Vec<View>),
    Sum(Vec<(Label, Type, Type, View)>),
    Values(Box<ValueMap>),
}

/// Both row types are open at the same position. A nested plan can store
/// payload types, so the position must be in scope even while planning it.
struct ValueMap {
    position: Option<Name>,
    input: Type,
    output: Type,
    view: View,
}

impl View {
    fn changes(&self) -> bool {
        !matches!(self, Self::Identity)
    }

    fn plan(source: &Type, target: &Type) -> Self {
        let target = target.peel_refinements();
        // Only a value use reads a place. A borrow or a place alias keeps its identity.
        if target.is_place() {
            return Self::Identity;
        }
        let source = source.read_view();
        if source.as_ref() == target {
            return Self::Identity;
        }
        match (source.as_ref(), target) {
            (Type::Record(a), Type::Record(b)) => {
                let fields: Vec<_> = b
                    .iter()
                    .map(|(label, want)| {
                        a.iter()
                            .find(|(name, _)| name == label)
                            .map_or(Self::Identity, |(_, got)| Self::plan(got, want))
                    })
                    .collect();
                if a.len() > b.len() || fields.iter().any(Self::changes) {
                    return Self::Record(fields);
                }
            }
            (Type::Tuple(a), Type::Tuple(b)) => {
                let parts: Vec<_> = a
                    .iter()
                    .zip(b)
                    .map(|(got, want)| Self::plan(got, want))
                    .collect();
                if parts.iter().any(Self::changes) {
                    return Self::Tuple(parts);
                }
            }
            (Type::Nominal(a, _), Type::Nominal(b, _)) if a == b => {
                return Self::plan(&source.structure(), &target.structure());
            }
            (Type::Variant(a, _), Type::Variant(b, _)) => {
                let mut arms = Vec::new();
                for (key, got) in a {
                    let FieldKey::Name(tag) = key else {
                        return Self::Identity;
                    };
                    let Some((_, want)) = b.iter().find(|(k, _)| k == key) else {
                        return Self::Identity;
                    };
                    arms.push((tag, got, want, Self::plan(got, want)));
                }
                if arms.iter().any(|(_, _, _, v)| v.changes()) {
                    return Self::Sum(
                        arms.into_iter()
                            .map(|(tag, got, want, view)| {
                                (tag.clone(), got.clone(), want.clone(), view)
                            })
                            .collect(),
                    );
                }
            }
            (
                Type::Fun {
                    fun_kind: FunKind::Data(_),
                    binder: from,
                    domain,
                    codomain: a,
                    ..
                },
                Type::Fun {
                    fun_kind: FunKind::Data(_),
                    binder: to,
                    codomain: b,
                    ..
                },
            ) => {
                let position = (!from.is_none() || !to.is_none()).then(Name::iter_record);
                let opened = position.as_ref().map(|key| {
                    let vars = &mut Closed::default();
                    (
                        codomain_renamed(vars, from, domain, key, a),
                        codomain_renamed(vars, to, domain, key, b),
                    )
                });
                let (input, output) = opened
                    .as_ref()
                    .map_or((a.as_ref(), b.as_ref()), |(x, y)| (x, y));
                let view = Self::plan(input, output);
                if view.changes() {
                    return Self::Values(Box::new(ValueMap {
                        position,
                        input: input.clone(),
                        output: output.clone(),
                        view,
                    }));
                }
            }
            _ => {}
        }
        Self::Identity
    }
}

pub(super) fn needs_view(source: &Type, target: &Type) -> bool {
    View::plan(source, target).changes()
}

/// Report a changed definition so a let can close its result type over it.
pub(super) fn project(part: &mut Expr, want: &Type) -> bool {
    let view = View::plan(&part.ty, want);
    if !view.changes() {
        return false;
    }
    *part = view.apply(std::mem::take(part), want);
    true
}

/// A compiler-built product can already state its result type while a
/// component still has the type of the term supplying it. That position
/// makes the same promise to readers as a binding of its declared type.
pub(super) fn project_components(expr: &mut Expr) {
    match (&mut expr.node, expr.ty.peel_refinements()) {
        (TypedExprNode::Record(entries), Type::Record(fields)) => {
            for entry in entries {
                if let Some((_, want)) = fields.iter().find(|(name, _)| *name == entry.label) {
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
    View::plan(&value.ty, target).apply(value, target)
}

impl View {
    fn apply(self, value: Expr, target: &Type) -> Expr {
        if !self.changes() {
            return value;
        }
        let _g = provenance::enter(
            value.node_id(),
            "inline.record_view",
            provenance::Nature::Machinery,
        );
        // Bind the read once, at its original position. Projecting directly
        // from the producer could repeat work or discard a sibling's effects.
        let source = binding(Name::fresh("__wide"), value.ty.read_view().into_owned());
        let body = match (self, target.peel_refinements()) {
            (Self::Record(fields), Type::Record(types)) => {
                let parts = fields.into_iter().zip(types).map(|(view, (label, want))| {
                    let part = project_component(&source, &ProjKey::Field(label.clone()));
                    (label.clone(), view.apply(part, want))
                });
                Expr::new(TypedExprNode::Record(RecordEntry::minted(parts))).with_ty(target.clone())
            }
            (Self::Tuple(parts), Type::Tuple(types)) => Expr::tuple(
                parts
                    .into_iter()
                    .zip(types)
                    .enumerate()
                    .map(|(i, (view, want))| {
                        view.apply(project_component(&source, &ProjKey::Index(i)), want)
                    })
                    .collect(),
            )
            .with_ty(target.clone()),
            (Self::Sum(arms), ty) => {
                let branches = arms
                    .into_iter()
                    .map(|(tag, got, want, view)| {
                        let payload = binding(Name::fresh("__payload"), got);
                        let part = view.apply(tvar(&payload.name, payload.ty.clone()), &want);
                        let arm = match ty {
                            Type::Nominal(decl, _) => {
                                Expr::nominal_ctor(decl.clone(), tag.name(), part)
                            }
                            _ => Expr::variant_ctor(tag.clone(), Occurrence::mint(), part),
                        }
                        .with_ty(target.clone());
                        (tag, payload, arm)
                    })
                    .collect();
                value_match(&source, branches, target)
            }
            (Self::Values(plan), _) => {
                let ValueMap {
                    position,
                    input,
                    output,
                    view,
                } = *plan;
                let item = binding(Name::fresh("__item"), input);
                let body = view.apply(tvar(&item.name, item.ty.clone()), &output);
                let map = Expr::lambda_of(vec![item], body);
                let apply = |values| match position {
                    Some(key) => indexed_loop(Some(key), values, map),
                    None => typed_compose(vec![values, map]),
                };
                if !value.ty.is_place() {
                    return apply(value);
                }
                apply(tvar(&source.name, source.ty.clone()))
            }
            _ => unreachable!("view follows its target type"),
        };
        Expr::let_in(source, value, body)
    }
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
