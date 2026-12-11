//! Map a strength's collection values to the parts its row body consumes.
use crate::ccl::ccl_utils::{apply_primitive, is_builtin};
use crate::ccl::generalize::{body as quantified_body, regeneralized};
use crate::ccl::lambda_elim::typed_tuple;
use crate::ccl::provenance;
use crate::ccl::subst::is_dependent;
use crate::ccl::{
    BaseType, BinOpKind, Builtin, Duplicate, Expr, ProjKey, Type, TypedExprNode as Node,
};

/// Push eligible value computations through adjacent strength and map steps in each chain.
pub(super) fn run(expr: &mut Expr) {
    at_chain(expr);
    expr.walk_children_mut(run);
}

/// Apply the rule at one chain. Correlated pairing also calls this when it creates a strength.
pub(super) fn at_chain(expr: &mut Expr) {
    let site = expr.node_id();
    if let Node::Compose(steps) = &mut expr.node {
        let _recording = provenance::enter(
            site,
            "planning.function_pushdown",
            provenance::Nature::Machinery,
        );
        for i in 1..steps.len() {
            let (before, after) = steps.split_at_mut(i);
            let (strength, map) = (&mut before[i - 1], &mut after[0]);
            if let Some((pushed, residual)) = factor(strength, map) {
                *strength = pushed;
                *map = residual;
            }
        }
    }
}

/// Each node keeps its own quantified parameters. Only the closed scalar result of a
/// value computation crosses between the producer's and the consumer's type frames.
fn yielding(ty: &Type, result: Type) -> Option<Type> {
    let fun = quantified_body(ty);
    Some(regeneralized(
        ty,
        Type::fun_like(fun, fun.domain()?, result),
    ))
}

fn row_with_value(row: &Type, value: &Type) -> Option<Type> {
    let Type::Tuple(pair) = row else { return None };
    let [outer, _] = pair.as_slice() else {
        return None;
    };
    Some(Type::Tuple(vec![outer.clone(), value.clone()]))
}

/// A scalar whose size is bounded independently of the input.
fn bounded_scalar(ty: &Type) -> bool {
    matches!(
        ty,
        Type::UIntRange(_)
            | Type::Base(BaseType::Int | BaseType::UInt | BaseType::Bool | BaseType::Unit)
    )
}

/// The number of scalar fields in a fixed-width product. A collection or an unbounded
/// field has no such width. A tuple of computed reads must shrink a known-width input.
fn fixed_width(ty: &Type) -> Option<usize> {
    match ty.peel_refinements() {
        scalar if bounded_scalar(scalar) => Some(1),
        Type::Tuple(fields) => fields.iter().map(fixed_width).sum(),
        Type::Record(fields) => fields.iter().map(|(_, ty)| fixed_width(ty)).sum(),
        Type::DepTuple(fields) => fields.iter().map(|(_, ty)| fixed_width(ty)).sum(),
        _ => None,
    }
}

/// Read product fields until a projection or a total computation yields a bounded scalar.
/// A fold's merge must be total and its result must have an identity on an empty group.
/// In particular, an extreme over an unbounded product cannot be taken speculatively on
/// the way to projecting one of its fields.
fn scalar_read(steps: &[Expr]) -> Option<&[Expr]> {
    for (i, step) in steps.iter().enumerate() {
        if is_dependent(quantified_body(&step.ty)) {
            return None;
        }
        let domain = step.ty.domain()?;
        let result = step.ty.codomain()?;
        let total = match &step.node {
            Node::Proj(_) => matches!(
                domain.peel_refinements(),
                Type::Tuple(_) | Type::Record(_) | Type::DepTuple(_)
            ),
            Node::Builtin(Builtin::BinOp(BinOpKind::Compare(_) | BinOpKind::BoolLogic(_))) => {
                matches!(domain.peel_refinements(), Type::Tuple(fields) if fields.iter().all(bounded_scalar))
            }
            Node::Builtin(op) => {
                bounded_scalar(&result) && op.as_aggregate().is_some_and(|fold| !fold.is_partial())
            }
            _ => false,
        };
        if !total {
            return None;
        }
        if bounded_scalar(&result) {
            return Some(&steps[..=i]);
        }
    }
    None
}

/// Collect distinct scalar reads from the eager inputs of the body. Several reads become
/// a tuple on the value side. The residual verifies that these serve every use of the pair.
#[derive(Default)]
struct Reads<'a>(Vec<&'a [Expr]>);

impl<'a> Reads<'a> {
    fn collect(&mut self, body: &'a Expr) {
        match &body.node {
            Node::Compose(steps) => {
                if let Some((head, rest)) = steps.split_first() {
                    if matches!(head.node, Node::Proj(ProjKey::Index(1))) {
                        if let Some(read) = scalar_read(rest)
                            && self.position(read).is_none()
                        {
                            self.0.push(read);
                        }
                    } else {
                        self.collect(head);
                    }
                }
            }
            Node::Apply { argument, function } if is_builtin(function, Builtin::Zip) => {
                match &argument.node {
                    Node::Tuple(arms) => arms.iter().for_each(|arm| self.collect(arm)),
                    Node::Record(fields) => fields.iter().for_each(|f| self.collect(&f.value)),
                    _ => {}
                }
            }
            _ => {}
        }
    }

    fn position(&self, read: &[Expr]) -> Option<usize> {
        self.0.iter().position(|other| {
            other.len() == read.len()
                && other
                    .iter()
                    .zip(read)
                    .all(|(a, b)| crate::ccl::ty::eq_term_modulo_ty_slots(a, b))
                && other.last().and_then(|e| e.ty.codomain())
                    == read.last().and_then(|e| e.ty.codomain())
        })
    }

    fn morphism(&self) -> Option<Expr> {
        let mut arms = Vec::new();
        for &read in &self.0 {
            let ty = yielding(&read.first()?.ty, read.last()?.ty.codomain()?)?;
            let arm = match read {
                [only] => only.duplicate(),
                _ => Expr::compose(read.iter().map(Duplicate::duplicate).collect()).with_ty(ty),
            };
            arms.push(arm);
        }
        let first = arms.first()?;
        if arms.len() == 1 {
            return arms.pop();
        }
        let outputs = arms
            .iter()
            .map(|arm| arm.ty.codomain())
            .collect::<Option<_>>()?;
        let ty = yielding(&first.ty, Type::Tuple(outputs))?;
        Some(apply_primitive(typed_tuple(arms), Builtin::Zip, ty))
    }
}

/// Rebuild the eager reads on the new pair. An unsupported read abandons the candidate
/// before either of the original chain elements is replaced.
fn residual(e: &Expr, reads: &Reads, value: &Type) -> Option<Expr> {
    let ty = quantified_body(&e.ty);
    if is_dependent(ty)
        || matches!(
            ty,
            Type::Fun {
                binder: crate::ccl::FunBinder::Parameters(_),
                ..
            }
        )
    {
        return None;
    }
    let domain = row_with_value(&ty.domain()?, value)?;
    let retyped = regeneralized(&e.ty, Type::fun_like(ty, domain.clone(), ty.codomain()?));
    match &e.node {
        Node::Proj(ProjKey::Index(0)) => Some(e.duplicate().with_ty(retyped)),
        Node::Compose(steps) => {
            let (head, rest) = steps.split_first()?;
            let (head, tail) = if matches!(head.node, Node::Proj(ProjKey::Index(1))) {
                let read = scalar_read(rest)?;
                let position = reads.position(read)?;
                let field_ty = quantified_body(&head.ty);
                if is_dependent(field_ty) {
                    return None;
                }
                let field_domain = row_with_value(&field_ty.domain()?, value)?;
                let field = Expr::proj_index(1).with_ty(regeneralized(
                    &head.ty,
                    Type::fun_like(field_ty, field_domain, value.clone()),
                ));
                let leaf = read.last()?.ty.codomain()?;
                let project = match reads.0.len() {
                    1 => field,
                    _ => Expr::compose(vec![
                        field,
                        Expr::proj_index(position).with_ty(Type::fun(value.clone(), leaf.clone())),
                    ])
                    .with_ty(regeneralized(&e.ty, Type::fun_like(ty, domain, leaf))),
                };
                (project, &rest[read.len()..])
            } else {
                (residual(head, reads, value)?, rest)
            };
            if tail.is_empty() {
                return Some(head.with_ty(retyped));
            }
            Some(
                Expr::compose(
                    std::iter::once(head)
                        .chain(tail.iter().map(Duplicate::duplicate))
                        .collect(),
                )
                .with_ty(retyped),
            )
        }
        Node::Apply { argument, function } if is_builtin(function, Builtin::Zip) => {
            let args = match &argument.node {
                Node::Tuple(arms) => typed_tuple(
                    arms.iter()
                        .map(|arm| residual(arm, reads, value))
                        .collect::<Option<_>>()?,
                ),
                Node::Record(fields) => {
                    let mut fields = fields.duplicate();
                    for field in &mut fields {
                        field.value = residual(&field.value, reads, value)?;
                    }
                    let ty = Type::Record(
                        fields
                            .iter()
                            .map(|f| (f.label.clone(), f.value.ty.clone()))
                            .collect(),
                    );
                    Expr::new(Node::Record(fields)).with_ty(ty)
                }
                _ => return None,
            };
            Some(apply_primitive(args, Builtin::Zip, retyped))
        }
        Node::Apply { argument, function } if is_builtin(function, Builtin::Const) => Some(
            apply_primitive(argument.as_ref().duplicate(), Builtin::Const, retyped),
        ),
        _ => None,
    }
}

/// Retype both sides of the strength builtin under its own quantifier. In a generalized
/// strength, the operand and result share the same enclosing type parameter.
fn strength_type(ty: &Type, value: &Type) -> Option<Type> {
    let c = ty.codomain()?;
    yielding(ty, yielding(&c, row_with_value(&c.codomain()?, value)?)?)
}

fn source_type(ty: &Type, value: &Type) -> Option<Type> {
    yielding(ty, yielding(&ty.codomain()?, value.clone())?)
}

/// For a constant collection, map its values inside the existing lazy broadcast. For a
/// per-row collection, map the values within the row that produced them.
fn mapped_source(source: &Expr, step: &Expr, value: &Type) -> Option<Expr> {
    let src_ty = quantified_body(&source.ty);
    if is_dependent(src_ty) {
        return None;
    }
    let collection = src_ty.codomain()?;
    let mapped = yielding(&collection, value.clone())?;
    let output = yielding(&source.ty, mapped.clone())?;
    if let Node::Apply { argument, function } = &source.node
        && is_builtin(function, Builtin::Const)
    {
        let ty = yielding(&argument.ty, value.clone())?;
        let chain =
            Expr::compose(vec![argument.as_ref().duplicate(), step.duplicate()]).with_ty(ty);
        return Some(apply_primitive(chain, Builtin::Const, output));
    }
    let map = apply_primitive(
        step.duplicate(),
        Builtin::Map,
        regeneralized(&source.ty, Type::fun(collection, mapped)),
    );
    Some(Expr::compose(vec![source.duplicate(), map]).with_ty(output))
}

/// `strength_over(F) ≫ map(b)` with `b(x,v) = h(x,q(v))` becomes
/// `strength_over(F ≫ map(q)) ≫ map(h)`, including a strength with an enclosing projection.
fn factor(strength: &Expr, map: &Expr) -> Option<(Expr, Expr)> {
    let Node::Apply {
        argument,
        function: builtin,
    } = &strength.node
    else {
        return None;
    };
    if !is_builtin(builtin, Builtin::StrengthOver) {
        return None;
    }
    let Node::Apply {
        argument: body,
        function,
    } = &map.node
    else {
        return None;
    };
    if !is_builtin(function, Builtin::Map) {
        return None;
    }
    if is_dependent(quantified_body(&map.ty)) || crate::ccl::simplify::narrows_keys(body) {
        return None;
    }
    let mut reads = Reads::default();
    reads.collect(body);
    let step = reads.morphism()?;
    if fixed_width(&step.ty.domain()?).is_some_and(|width| width <= reads.0.len()) {
        return None;
    }
    let value = step.ty.codomain()?;
    let body = residual(body, &reads, &value)?;
    let source = match &argument.node {
        Node::Tuple(args) => {
            let [source, part] = args.as_slice() else {
                return None;
            };
            typed_tuple(vec![
                mapped_source(source, &step, &value)?,
                part.duplicate(),
            ])
        }
        _ => mapped_source(argument, &step, &value)?,
    };
    let paired_collection = |c: &Type| yielding(c, row_with_value(&c.codomain()?, &value)?);
    let signature = quantified_body(&builtin.ty);
    let operand = match signature.domain()? {
        Type::Tuple(args) => {
            let [source, part] = args.as_slice() else {
                return None;
            };
            Type::Tuple(vec![source_type(source, &value)?, part.clone()])
        }
        source => source_type(&source, &value)?,
    };
    let signature = regeneralized(
        &builtin.ty,
        Type::fun_like(
            signature,
            operand,
            strength_type(&signature.codomain()?, &value)?,
        ),
    );
    let strength = Expr::apply(source, builtin.as_ref().duplicate().with_ty(signature))
        .with_ty(strength_type(&strength.ty, &value)?);
    let mut map_ty = map.ty.clone();
    super::set_domain_ty(&mut map_ty, &paired_collection(&map.ty.domain()?)?);
    Some((strength, apply_primitive(body, Builtin::Map, map_ty)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::FunKind;
    use crate::ccl::lambda_elim::{id, strength_over};
    use crate::ccl::planning::test_helpers::{data_fun_ty, fun_ty, int_ty, tuple_ty};
    use crate::ccl::symbolic::symbolic;

    fn pair_ty() -> Type {
        tuple_ty(vec![int_ty(), int_ty()])
    }

    /// Each row supplies a different collection of pairs. Only the first field of each
    /// value and the scalar part of the enclosing row reach the strength.
    #[test]
    fn both_sides_of_a_per_row_strength_project_before_pairing() {
        let collection = data_fun_ty(Type::UIntRange(3), pair_ty());
        let outer = tuple_ty(vec![int_ty(), collection.clone()]);
        let row = tuple_ty(vec![outer.clone(), pair_ty()]);
        let project =
            |index, domain, result| Expr::proj_index(index).with_ty(fun_ty(domain, result));
        let source = project(1, outer.clone(), collection);
        let strength = strength_over(source, &FunKind::Compute);
        let path = |first, domain: Type| {
            Expr::compose(vec![
                project(first, row.clone(), domain.clone()),
                project(0, domain, int_ty()),
            ])
            .with_ty(fun_ty(row.clone(), int_ty()))
        };
        let body = crate::ccl::lambda_elim::zip_pair(
            path(1, pair_ty()),
            path(0, outer.clone()),
            &FunKind::Compute,
        );
        let mapped = data_fun_ty(Type::UIntRange(3), pair_ty());
        let map = apply_primitive(
            body,
            Builtin::Map,
            fun_ty(strength.ty.codomain().unwrap(), mapped.clone()),
        );
        let mut term = Expr::compose(vec![strength, map]).with_ty(fun_ty(outer, mapped));
        run(&mut term);
        assert_eq!(
            symbolic(&term),
            "(.1 ≫ .0 ▷ map) ▷ strength_over ≫ (.1, .0 ≫ .0) ▷ zip ▷ map"
        );
        super::super::projection_pruning::run(&mut term);
        super::super::FragmentChecker::default()
            .check(&term)
            .unwrap();
        assert_eq!(
            symbolic(&term),
            "(.1 ≫ .0 ▷ map, .0) ▷ strength_over ≫ (.1, .0) ▷ zip ▷ map"
        );
    }

    #[test]
    fn correlated_pairing_pushes_a_read_of_one_key_field() {
        let field = Type::UIntRange(2);
        let key = tuple_ty(vec![field.clone(), field.clone()]);
        let row = tuple_ty(vec![int_ty(), key.clone()]);
        let value = Expr::compose(vec![
            Expr::proj_index(1).with_ty(fun_ty(row.clone(), key.clone())),
            Expr::proj_index(0).with_ty(fun_ty(key.clone(), field.clone())),
        ])
        .with_ty(fun_ty(row.clone(), field.clone()));
        let outer = Expr::proj_index(0).with_ty(fun_ty(row, int_ty()));
        let body = crate::ccl::lambda_elim::zip_pair(outer, value, &FunKind::Compute);
        let result = data_fun_ty(key, tuple_ty(vec![int_ty(), field]));
        let mut term = crate::ccl::lambda_elim::curry_at(body, fun_ty(int_ty(), result));
        let mut ctx = super::super::PlanningCtx::default();
        super::super::correlated::pair_correlated_sites(&mut term, &mut ctx).unwrap();
        ctx.checker.check(&term).unwrap();
        assert_eq!(
            symbolic(&term),
            "(iterate ≫ .0) ▷ const ▷ strength_over ≫ (.0, .1) ▷ zip ▷ map"
        );
    }

    #[test]
    fn computing_both_value_fields_keeps_a_two_field_product() {
        let collection = data_fun_ty(Type::UIntRange(3), pair_ty());
        let row = tuple_ty(vec![collection.clone(), pair_ty()]);
        let field = |i| {
            Expr::compose(vec![
                Expr::proj_index(1).with_ty(fun_ty(row.clone(), pair_ty())),
                Expr::proj_index(i).with_ty(fun_ty(pair_ty(), int_ty())),
            ])
            .with_ty(fun_ty(row.clone(), int_ty()))
        };
        let body = crate::ccl::lambda_elim::zip_pair(field(1), field(0), &FunKind::Compute);
        let source = id().with_ty(fun_ty(collection.clone(), collection.clone()));
        let strength = strength_over(source, &FunKind::Compute);
        let map = apply_primitive(
            body,
            Builtin::Map,
            fun_ty(strength.ty.codomain().unwrap(), collection),
        );
        assert!(factor(&strength, &map).is_none());
    }

    #[test]
    fn a_partial_fold_and_a_partial_intermediate_stay_on_the_demanded_rows() {
        let sole =
            Expr::builtin(Builtin::Sole).with_ty(fun_ty(data_fun_ty(int_ty(), int_ty()), int_ty()));
        assert!(scalar_read(&[sole]).is_none());

        // The lexicographic minimum of this product has no identity on an empty group.
        let pair = Type::Tuple(vec![int_ty(), Type::Base(BaseType::String)]);
        let min = Expr::builtin(Builtin::Min)
            .with_ty(fun_ty(data_fun_ty(int_ty(), pair.clone()), pair.clone()));
        let first = Expr::proj_index(0).with_ty(fun_ty(pair, int_ty()));
        assert!(scalar_read(&[min, first]).is_none());
    }
}
