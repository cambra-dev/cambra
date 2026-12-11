//! Compute aggregates of either side before strength pairs the enclosing row with each inner value.
use crate::ccl::ccl_utils::{apply_primitive, is_builtin};
use crate::ccl::generalize::{body as quantified_body, regeneralized};
use crate::ccl::lambda_elim::typed_tuple;
use crate::ccl::provenance;
use crate::ccl::subst::is_dependent;
use crate::ccl::{BaseType, Builtin, Duplicate, Expr, ProjKey, Type, TypedExprNode as Node};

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
            "planning.aggregate_pushdown",
            provenance::Nature::Machinery,
        );
        for i in 1..steps.len() {
            let (before, after) = steps.split_at_mut(i);
            let (strength, map) = (&mut before[i - 1], &mut after[0]);
            for side in [Side::Inner, Side::Outer] {
                if let Some((pushed, residual)) = factor(strength, map, side) {
                    *strength = pushed;
                    *map = residual;
                }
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

#[derive(Clone, Copy)]
enum Side {
    Outer,
    Inner,
}

impl Side {
    fn index(self) -> usize {
        match self {
            Self::Outer => 0,
            Self::Inner => 1,
        }
    }

    fn reads(self, expr: &Expr) -> bool {
        matches!(expr.node, Node::Proj(ProjKey::Index(i)) if i == self.index())
    }

    fn replace(self, row: &Type, value: &Type) -> Option<Type> {
        let Type::Tuple(pair) = row else { return None };
        let [outer, inner] = pair.as_slice() else {
            return None;
        };
        Some(Type::Tuple(match self {
            Self::Outer => vec![value.clone(), inner.clone()],
            Self::Inner => vec![outer.clone(), value.clone()],
        }))
    }
}

/// A scalar whose size is bounded independently of the input.
fn bounded_scalar(ty: &Type) -> bool {
    matches!(
        ty,
        Type::UIntRange(_)
            | Type::Base(BaseType::Int | BaseType::UInt | BaseType::Bool | BaseType::Unit)
    )
}

/// A fold moved across strength must be defined for every group, including an empty one.
fn eligible_aggregate(step: &Expr) -> bool {
    matches!(&step.node, Node::Builtin(op) if op.as_aggregate().is_some_and(|fold| !fold.is_partial()))
        && !is_dependent(quantified_body(&step.ty))
        && step
            .ty
            .codomain()
            .is_some_and(|result| bounded_scalar(&result))
}

/// The point-free value transformations that can travel with a group fold. The initial
/// pair projection supplies the group, so projections and zipped arms here read that group or its
/// elements. A row-dependent map instead starts by pairing the enclosing row with them.
fn prepares_group(expr: &Expr) -> bool {
    match &expr.node {
        Node::Proj(_)
        | Node::Builtin(Builtin::Id | Builtin::NotFn | Builtin::Neg | Builtin::BinOp(_)) => true,
        // A single-constructor payload projection is total. Projecting one arm of a
        // sum needs the branch guard that selected its tag.
        Node::Builtin(Builtin::VariantProject(crate::ccl::FieldKey::Name(tag))) => {
            expr.ty.domain().is_some_and(|domain| {
                matches!(domain.peel_refinements(), Type::Nominal(decl, _)
                    if decl.ctor_count() == 1 && decl.ctor(tag.name()).is_some())
            })
        }
        Node::Compose(steps) => steps.iter().all(prepares_group),
        Node::Apply { argument, function } => match &function.node {
            Node::Builtin(Builtin::Map | Builtin::FilterValues) => prepares_group(argument),
            Node::Builtin(Builtin::Const) => matches!(argument.node, Node::Lit(_) | Node::Var(_)),
            Node::Builtin(Builtin::Zip) => match &argument.node {
                Node::Tuple(arms) => arms.iter().all(prepares_group),
                Node::Record(fields) => fields.iter().all(|field| prepares_group(&field.value)),
                _ => false,
            },
            _ => false,
        },
        _ => false,
    }
}

/// Split immediately after the first eligible aggregate reached from the group projection.
/// The suffix still runs on the paired row.
fn aggregate_prefix(steps: &[Expr]) -> Option<(&[Expr], &[Expr])> {
    for (i, step) in steps.iter().enumerate() {
        if eligible_aggregate(step) {
            return Some(steps.split_at(i + 1));
        }
        if !prepares_group(step) {
            return None;
        }
    }
    None
}

/// Distinct group-to-scalar chains used in eager arms of the body.
struct Reads<'a> {
    side: Side,
    chains: Vec<&'a [Expr]>,
}

impl<'a> Reads<'a> {
    fn collect(&mut self, body: &'a Expr) {
        match &body.node {
            Node::Compose(steps) => {
                if let Some((head, rest)) = steps.split_first() {
                    if self.side.reads(head) {
                        if let Some((read, _)) = aggregate_prefix(rest)
                            && self.position(read).is_none()
                        {
                            self.chains.push(read);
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
        self.chains.iter().position(|other| *other == read)
    }

    fn morphism(&self) -> Option<Expr> {
        let mut arms = Vec::new();
        for &read in &self.chains {
            let arm = match read {
                [fold] => fold.duplicate(),
                [first, .., fold] => {
                    let ty = yielding(&first.ty, fold.ty.codomain()?)?;
                    Expr::compose(read.iter().map(Duplicate::duplicate).collect()).with_ty(ty)
                }
                [] => return None,
            };
            arms.push(arm);
        }
        if arms.len() == 1 {
            return arms.pop();
        }
        let first = arms.first()?;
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
    let domain = reads.side.replace(&ty.domain()?, value)?;
    let retyped = regeneralized(&e.ty, Type::fun_like(ty, domain.clone(), ty.codomain()?));
    match &e.node {
        Node::Proj(ProjKey::Index(i @ (0 | 1))) if *i != reads.side.index() => {
            Some(e.duplicate().with_ty(retyped))
        }
        Node::Compose(steps) => {
            let (head, rest) = steps.split_first()?;
            let (head, tail) = if reads.side.reads(head) {
                let (read, tail) = aggregate_prefix(rest)?;
                let position = reads.position(read)?;
                let field_ty = quantified_body(&head.ty);
                if is_dependent(field_ty) {
                    return None;
                }
                let field_domain = reads.side.replace(&field_ty.domain()?, value)?;
                let field = Expr::proj_index(reads.side.index()).with_ty(regeneralized(
                    &head.ty,
                    Type::fun_like(field_ty, field_domain, value.clone()),
                ));
                let leaf = read.last()?.ty.codomain()?;
                let project = match reads.chains.len() {
                    1 => field,
                    _ => Expr::compose(vec![
                        field,
                        Expr::proj_index(position).with_ty(Type::fun(value.clone(), leaf.clone())),
                    ])
                    .with_ty(regeneralized(&e.ty, Type::fun_like(ty, domain, leaf))),
                };
                (project, tail)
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
fn strength_type(ty: &Type, side: Side, value: &Type) -> Option<Type> {
    let c = ty.codomain()?;
    yielding(ty, yielding(&c, side.replace(&c.codomain()?, value)?)?)
}

fn source_type(ty: &Type, value: &Type) -> Option<Type> {
    yielding(ty, yielding(&ty.codomain()?, value.clone())?)
}

/// Map the fold over the shared groups inside a constant source, or over the groups
/// produced by each row for a per-row source.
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

/// Factor one side of the paired row at a time. An inner fold maps over the values of
/// the collection source. An outer fold becomes the part strength pairs with those values.
fn factor(strength: &Expr, map: &Expr, side: Side) -> Option<(Expr, Expr)> {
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
    let mut reads = Reads {
        side,
        chains: Vec::new(),
    };
    reads.collect(body);
    let step = reads.morphism()?;
    let value = step.ty.codomain()?;
    let body = residual(body, &reads, &value)?;
    let signature = quantified_body(&builtin.ty);
    let operand_ty = signature.domain()?;
    let (source, source_ty, part) = match (&argument.node, &operand_ty) {
        (Node::Tuple(args), Type::Tuple(types)) => {
            let [source, part] = args.as_slice() else {
                return None;
            };
            let [source_ty, part_ty] = types.as_slice() else {
                return None;
            };
            (source, source_ty, Some((part, part_ty)))
        }
        (Node::Tuple(_), _) | (_, Type::Tuple(_)) => return None,
        _ => (argument.as_ref(), &operand_ty, None),
    };
    let (source, operand) = match side {
        Side::Inner => {
            let mapped = mapped_source(source, &step, &value)?;
            let ty = source_type(source_ty, &value)?;
            match part {
                Some((p, p_ty)) => (
                    typed_tuple(vec![mapped, p.duplicate()]),
                    Type::Tuple(vec![ty, p_ty.clone()]),
                ),
                None => (mapped, ty),
            }
        }
        Side::Outer => {
            // The collection source still consumes the original row, including when its
            // keys or values depend on it. Only the part paired with each inner value changes.
            let (part, ty) = match part {
                Some((p, p_ty)) => {
                    let ty = yielding(&p.ty, value.clone())?;
                    (
                        Expr::compose(vec![p.duplicate(), step]).with_ty(ty),
                        yielding(p_ty, value.clone())?,
                    )
                }
                None => {
                    let ty = Type::fun_like(
                        quantified_body(&step.ty),
                        source_ty.domain()?,
                        value.clone(),
                    );
                    (step, ty)
                }
            };
            (
                typed_tuple(vec![source.duplicate(), part]),
                Type::Tuple(vec![source_ty.clone(), ty]),
            )
        }
    };
    let paired_collection = |c: &Type| yielding(c, side.replace(&c.codomain()?, &value)?);
    let signature = regeneralized(
        &builtin.ty,
        Type::fun_like(
            signature,
            operand,
            strength_type(&signature.codomain()?, side, &value)?,
        ),
    );
    let strength = Expr::apply(source, builtin.as_ref().duplicate().with_ty(signature))
        .with_ty(strength_type(&strength.ty, side, &value)?);
    let mut map_ty = map.ty.clone();
    super::set_domain_ty(&mut map_ty, &paired_collection(&map.ty.domain()?)?);
    Some((strength, apply_primitive(body, Builtin::Map, map_ty)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::FunKind;
    use crate::ccl::lambda_elim::strength_over;
    use crate::ccl::planning::test_helpers::{data_fun_ty, fun_ty, int_ty, tuple_ty};
    use crate::ccl::symbolic::symbolic;

    fn pair_ty() -> Type {
        tuple_ty(vec![int_ty(), int_ty()])
    }

    /// Each enclosing row supplies its own groups. The group sum moves across strength,
    /// and projection pruning then narrows the enclosing row to its first field.
    #[test]
    fn sums_move_before_a_per_row_strength_and_its_outer_projection() {
        let group = data_fun_ty(Type::UIntRange(2), int_ty());
        let groups = data_fun_ty(Type::UIntRange(3), group.clone());
        let outer = tuple_ty(vec![int_ty(), groups.clone()]);
        let row = tuple_ty(vec![outer.clone(), group.clone()]);
        let source = Expr::proj_index(1).with_ty(fun_ty(outer.clone(), groups));
        let strength = strength_over(source, &FunKind::Compute);
        let sum = Expr::compose(vec![
            Expr::proj_index(1).with_ty(fun_ty(row.clone(), group.clone())),
            Expr::builtin(Builtin::Sum).with_ty(fun_ty(group, int_ty())),
        ])
        .with_ty(fun_ty(row.clone(), int_ty()));
        let field = Expr::compose(vec![
            Expr::proj_index(0).with_ty(fun_ty(row.clone(), outer.clone())),
            Expr::proj_index(0).with_ty(fun_ty(outer.clone(), int_ty())),
        ])
        .with_ty(fun_ty(row, int_ty()));
        let body = crate::ccl::lambda_elim::zip_pair(sum, field, &FunKind::Compute);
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
            "(.1 ≫ sum ▷ map) ▷ strength_over ≫ (.1, .0 ≫ .0) ▷ zip ▷ map"
        );
        super::super::projection_pruning::run(&mut term);
        super::super::FragmentChecker::default()
            .check(&term)
            .unwrap();
        assert_eq!(
            symbolic(&term),
            "(.1 ≫ sum ▷ map, .0) ▷ strength_over ≫ (.1, .0) ▷ zip ▷ map"
        );
    }

    #[test]
    fn outer_aggregate_follows_an_existing_part() {
        let group = data_fun_ty(Type::UIntRange(2), int_ty());
        let members = data_fun_ty(Type::UIntRange(3), int_ty());
        let outer = tuple_ty(vec![group.clone(), members.clone()]);
        let source = Expr::proj_index(1).with_ty(fun_ty(outer.clone(), members));
        let part = Expr::proj_index(0).with_ty(fun_ty(outer.clone(), group.clone()));
        let strength = crate::ccl::lambda_elim::strength_over_part(source, part, &FunKind::Compute);
        let row = tuple_ty(vec![group.clone(), int_ty()]);
        let sum = Expr::compose(vec![
            Expr::proj_index(0).with_ty(fun_ty(row.clone(), group.clone())),
            Expr::builtin(Builtin::Sum).with_ty(fun_ty(group, int_ty())),
        ])
        .with_ty(fun_ty(row.clone(), int_ty()));
        let member = Expr::proj_index(1).with_ty(fun_ty(row, int_ty()));
        let body = crate::ccl::lambda_elim::zip_pair(sum, member, &FunKind::Compute);
        let result = data_fun_ty(Type::UIntRange(3), pair_ty());
        let map = apply_primitive(
            body,
            Builtin::Map,
            fun_ty(strength.ty.codomain().unwrap(), result.clone()),
        );
        let mut term = Expr::compose(vec![strength, map]).with_ty(fun_ty(outer, result));
        run(&mut term);
        super::super::FragmentChecker::default()
            .check(&term)
            .unwrap();
        assert_eq!(
            symbolic(&term),
            "(.1, .0 ≫ sum) ▷ strength_over ≫ (.0, .1) ▷ zip ▷ map"
        );
    }

    #[test]
    fn correlated_pairing_keeps_a_plain_key_projection_after_strength() {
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
            "iterate ▷ const ▷ strength_over ≫ (.0, .1 ≫ .0) ▷ zip ▷ map"
        );
    }

    #[test]
    fn ordinary_scalar_functions_stay_after_strength() {
        use crate::ccl::{BinOpKind, CompareKind, LogicKind};

        let boolean = Type::Base(BaseType::Bool);
        let equals = Builtin::BinOp(BinOpKind::Compare(CompareKind::Equals));
        let and = Builtin::BinOp(BinOpKind::BoolLogic(LogicKind::And));
        for step in [
            Expr::proj_index(0).with_ty(fun_ty(pair_ty(), int_ty())),
            Expr::builtin(equals).with_ty(fun_ty(pair_ty(), boolean.clone())),
            Expr::builtin(and).with_ty(fun_ty(tuple_ty(vec![boolean.clone(); 2]), boolean)),
        ] {
            assert!(!eligible_aggregate(&step));
        }
    }

    #[test]
    fn partial_and_unbounded_folds_stay_on_the_demanded_rows() {
        let sole =
            Expr::builtin(Builtin::Sole).with_ty(fun_ty(data_fun_ty(int_ty(), int_ty()), int_ty()));
        assert!(!eligible_aggregate(&sole));

        // The lexicographic minimum of this product has no identity on an empty group.
        let pair = Type::Tuple(vec![int_ty(), Type::Base(BaseType::String)]);
        let min =
            Expr::builtin(Builtin::Min).with_ty(fun_ty(data_fun_ty(int_ty(), pair.clone()), pair));
        assert!(!eligible_aggregate(&min));
    }
}
