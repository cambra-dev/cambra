//! Compute eligible values on either side before strength pairs the row with each inner value.
use super::compose;
use crate::ccl::ccl_utils::{apply_primitive, is_builtin};
use crate::ccl::generalize::{body as quantified_body, regeneralized};
use crate::ccl::lambda_elim::typed_tuple;
use crate::ccl::provenance;
use crate::ccl::subst::is_dependent;
use crate::ccl::{
    BaseType, BinOpKind, Builtin, Duplicate, Expr, ProjKey, RecordEntry, Type,
    TypedExprNode as Node,
};
use itertools::Either;

/// Factor eligible computations on either side of the paired row.
pub(super) fn rewrite_pair(site: provenance::NodeId, strength: &mut Expr, map: &mut Expr) -> bool {
    let _recording = provenance::enter(
        site,
        "planning.strength_rewrites.pushdown",
        provenance::Nature::Machinery,
    );
    let mut changed = false;
    for side in [Side::Inner, Side::Outer] {
        if let Some((pushed, residual)) = factor(strength, map, side) {
            *strength = pushed;
            *map = residual;
            changed = true;
        }
    }
    changed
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

/// Prefer prefixes that leave a bounded scalar to carry through each pair.
fn profitable_result(step: &Expr) -> bool {
    matches!(
        step.ty.codomain(),
        Some(
            Type::UIntRange(_)
                | Type::Base(BaseType::Int | BaseType::UInt | BaseType::Bool | BaseType::Unit)
        )
    )
}

/// An empty Sole accumulator emits no value row, so moving it can drop a pair's key.
/// Faults from a moved fold travel under the error-mask contract.
fn key_preserving_aggregate(step: &Expr) -> bool {
    matches!(&step.node, Node::Builtin(op) if op.as_aggregate().is_some() && !matches!(op, Builtin::Sole))
        && is_pure_non_dependent(step)
}

enum ZipArms<'a> {
    Tuple(&'a [Expr]),
    Record(&'a [RecordEntry]),
}

impl<'a> ZipArms<'a> {
    fn iter(self) -> impl Iterator<Item = &'a Expr> {
        match self {
            Self::Tuple(arms) => Either::Left(arms.iter()),
            Self::Record(fields) => Either::Right(fields.iter().map(|field| &field.value)),
        }
    }
}

/// A literal zip evaluates every arm on the same input.
fn zip_arms(argument: &Expr) -> Option<ZipArms<'_>> {
    match &argument.node {
        Node::Tuple(arms) => Some(ZipArms::Tuple(arms)),
        Node::Record(fields) => Some(ZipArms::Record(fields)),
        _ => None,
    }
}

/// The point-free value transformations that can travel with a group fold. The initial
/// pair projection supplies the group, so projections and zipped arms here read that group or its
/// elements. A row-dependent map instead starts by pairing the enclosing row with them.
fn prepares_group(expr: &Expr) -> bool {
    match &expr.node {
        Node::Proj(_)
        | Node::Builtin(Builtin::Id | Builtin::NotFn | Builtin::Neg | Builtin::BinOp(_)) => true,
        Node::Builtin(Builtin::VariantProject(_)) => {
            crate::ccl::simplify::projects_only_constructor(expr)
        }
        Node::Compose(steps) => steps.iter().all(prepares_group),
        Node::Apply { argument, function } => match &function.node {
            Node::Builtin(Builtin::Map | Builtin::FilterValues) => prepares_group(argument),
            Node::Builtin(Builtin::Const) => matches!(argument.node, Node::Lit(_) | Node::Var(_)),
            Node::Builtin(Builtin::Zip) => {
                zip_arms(argument).is_some_and(|arms| arms.iter().all(prepares_group))
            }
            _ => false,
        },
        _ => false,
    }
}

fn is_pure_non_dependent(expr: &Expr) -> bool {
    let ty = quantified_body(&expr.ty);
    !is_dependent(ty)
        && matches!(ty, Type::Fun { capabilities, .. }
            if *capabilities == crate::ccl::capabilities::Capabilities::none())
}

fn scalar_operation(op: &Builtin, allow_arithmetic: bool) -> bool {
    matches!(
        op,
        Builtin::NotFn | Builtin::BinOp(BinOpKind::BoolLogic(_) | BinOpKind::Compare(_))
    ) || allow_arithmetic && matches!(op, Builtin::Neg | Builtin::BinOp(BinOpKind::Arithmetic(_)))
}

/// A pure scalar step in an eager composition. Pushdown permits arithmetic before pairing
/// under the error-mask contract.
pub(super) fn scalar_step(expr: &Expr, allow_arithmetic: bool) -> bool {
    if !is_pure_non_dependent(expr) {
        return false;
    }
    let accepts = |step: &Expr| scalar_step(step, allow_arithmetic);
    match &expr.node {
        Node::Proj(_) | Node::Builtin(Builtin::Id) => true,
        Node::Builtin(op) => scalar_operation(op, allow_arithmetic),
        Node::Compose(steps) => steps.iter().all(accepts),
        Node::Apply { argument, function } => match &function.node {
            Node::Builtin(Builtin::Const) => matches!(argument.node, Node::Lit(_)),
            Node::Builtin(Builtin::Zip) => {
                zip_arms(argument).is_some_and(|arms| arms.iter().all(accepts))
            }
            _ => false,
        },
        _ => false,
    }
}

/// Keep the existing aggregate prefix when it matches. Otherwise take a pure scalar prefix
/// ending in a computation. Projection pruning handles bare projections.
fn pushdown_prefix(steps: &[Expr]) -> Option<(&[Expr], &[Expr])> {
    for (i, step) in steps.iter().enumerate() {
        if key_preserving_aggregate(step) && profitable_result(step) {
            return Some(steps.split_at(i + 1));
        }
        if !prepares_group(step) {
            break;
        }
    }
    steps
        .iter()
        .take_while(|step| scalar_step(step, true))
        .enumerate()
        .filter(|(_, step)| {
            matches!(&step.node, Node::Builtin(op) if scalar_operation(op, true))
                && profitable_result(step)
        })
        .last()
        .map(|(i, _)| steps.split_at(i + 1))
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
                        if let Some((read, _)) = pushdown_prefix(rest)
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
                if let Some(arms) = zip_arms(argument) {
                    arms.iter().for_each(|arm| self.collect(arm));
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
                    compose(read.iter().map(Duplicate::duplicate), ty)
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
                let (read, tail) = pushdown_prefix(rest)?;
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
            Some(compose(
                std::iter::once(head).chain(tail.iter().map(Duplicate::duplicate)),
                retyped,
            ))
        }
        Node::Apply { argument, function } if is_builtin(function, Builtin::Zip) => {
            let args = match zip_arms(argument)? {
                ZipArms::Tuple(arms) => typed_tuple(
                    arms.iter()
                        .map(|arm| residual(arm, reads, value))
                        .collect::<Option<_>>()?,
                ),
                ZipArms::Record(fields) => {
                    let mut fields: Vec<_> = fields.iter().map(Duplicate::duplicate).collect();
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
        let chain = compose([argument.as_ref().duplicate(), step.duplicate()], ty);
        return Some(apply_primitive(chain, Builtin::Const, output));
    }
    let map = apply_primitive(
        step.duplicate(),
        Builtin::Map,
        regeneralized(&source.ty, Type::fun(collection, mapped)),
    );
    Some(compose([source.duplicate(), map], output))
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
    let (source, source_ty, part) = match side {
        Side::Inner => (
            mapped_source(source, &step, &value)?,
            source_type(source_ty, &value)?,
            part.map(|(p, ty)| (p.duplicate(), ty.clone())),
        ),
        Side::Outer => {
            // The collection source still consumes the original row, including when its
            // keys or values depend on it. Only the part paired with each inner value changes.
            let (part, ty) = match part {
                Some((p, p_ty)) => {
                    let ty = yielding(&p.ty, value.clone())?;
                    (
                        compose([p.duplicate(), step], ty),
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
            (source.duplicate(), source_ty.clone(), Some((part, ty)))
        }
    };
    let (source, operand) = match part {
        Some((part, part_ty)) => (
            typed_tuple(vec![source, part]),
            Type::Tuple(vec![source_ty, part_ty]),
        ),
        None => (source, source_ty),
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
    crate::ccl::planning::set_domain_ty(&mut map_ty, &paired_collection(&map.ty.domain()?)?);
    Some((strength, apply_primitive(body, Builtin::Map, map_ty)))
}

#[cfg(test)]
mod tests {
    use super::super::run;
    use super::*;
    use crate::ccl::lambda_elim::strength_over;
    use crate::ccl::planning::test_helpers::{data_fun_ty, fun_ty, int_ty, tuple_ty};
    use crate::ccl::symbolic::symbolic;
    use crate::ccl::{ArithmeticKind, CompareKind, FunKind};

    #[rstest::rstest]
    #[case::comparison(
        0,
        false,
        BinOpKind::Compare(CompareKind::Greater),
        "gt",
        Type::Base(BaseType::Bool)
    )]
    #[case::division(
        0,
        false,
        BinOpKind::Arithmetic(ArithmeticKind::FloorDiv),
        "floor_div",
        int_ty()
    )]
    #[case::inner_comparison(
        1,
        false,
        BinOpKind::Compare(CompareKind::Greater),
        "gt",
        Type::Base(BaseType::Bool)
    )]
    #[case::named_inner_comparison(
        1,
        true,
        BinOpKind::Compare(CompareKind::Greater),
        "gt",
        Type::Base(BaseType::Bool)
    )]
    fn scalar_work_moves_before_strength(
        #[case] side: usize,
        #[case] named: bool,
        #[case] operation: BinOpKind,
        #[case] name: &str,
        #[case] result_ty: Type,
    ) {
        use crate::ccl::Lit;
        use crate::ccl::lambda_elim::{id, strength_over_part, zip_pair};

        let members = data_fun_ty(Type::UIntRange(3), int_ty());
        let input = tuple_ty(vec![int_ty(), members.clone()]);
        let source = Expr::proj_index(1).with_ty(fun_ty(input.clone(), members));
        let carried = Expr::proj_index(0).with_ty(fun_ty(input.clone(), int_ty()));
        let strength = strength_over_part(source, carried, &FunKind::Compute);
        let candidate = Expr::proj_index(side).with_ty(fun_ty(pair_ty(), int_ty()));
        let two = apply_primitive(
            Expr::lit(Lit::Int(2)).with_ty(int_ty()),
            Builtin::Const,
            fun_ty(int_ty(), int_ty()),
        );
        let operands = zip_pair(
            id().with_ty(fun_ty(int_ty(), int_ty())),
            two,
            &FunKind::Compute,
        );
        let op =
            Expr::builtin(Builtin::BinOp(operation)).with_ty(fun_ty(pair_ty(), result_ty.clone()));
        let scalar = Expr::compose(vec![candidate, operands, op])
            .with_ty(fun_ty(pair_ty(), result_ty.clone()));
        let (body, result_ty) = if named {
            let fields = vec![
                RecordEntry::new("shifted", crate::ccl::Occurrence::mint(), scalar),
                RecordEntry::new(
                    "carried",
                    crate::ccl::Occurrence::mint(),
                    Expr::proj_index(1 - side).with_ty(fun_ty(pair_ty(), int_ty())),
                ),
            ];
            let record = Type::Record(
                fields
                    .iter()
                    .map(|f| (f.label.clone(), f.value.ty.clone()))
                    .collect(),
            );
            let values = Type::Record(
                fields
                    .iter()
                    .map(|f| (f.label.clone(), f.value.ty.codomain().unwrap()))
                    .collect(),
            );
            let body = apply_primitive(
                Expr::new(Node::Record(fields)).with_ty(record),
                Builtin::Zip,
                fun_ty(pair_ty(), values.clone()),
            );
            (body, values)
        } else {
            (scalar, result_ty)
        };
        let output = data_fun_ty(Type::UIntRange(3), result_ty);
        let map = apply_primitive(
            body,
            Builtin::Map,
            fun_ty(strength.ty.codomain().unwrap(), output.clone()),
        );
        let mut term = Expr::compose(vec![strength, map]).with_ty(fun_ty(input, output));

        run(&mut term);

        let source = if side == 0 {
            format!("(.1, .0 ≫ (id, 2 ▷ const) ▷ zip ≫ {name})")
        } else {
            format!("(.1 ≫ ((id, 2 ▷ const) ▷ zip ≫ {name}) ▷ map, .0)")
        };
        let body = if named {
            format!("(shifted: .{side}, carried: .{}) ▷ zip", 1 - side)
        } else {
            format!(".{side}")
        };
        assert_eq!(
            symbolic(&term),
            format!("{source} ▷ strength_over ≫ {body} ▷ map")
        );
        crate::ccl::planning::FragmentChecker::default()
            .check(&term)
            .unwrap();
    }

    fn pair_ty() -> Type {
        tuple_ty(vec![int_ty(), int_ty()])
    }

    #[rstest::rstest]
    #[case::sum(
        Builtin::Sum,
        "(.1 ≫ sum ▷ map) ▷ strength_over ≫ (.1, .0 ≫ .0) ▷ zip ▷ map",
        "(.1 ≫ sum ▷ map, .0) ▷ strength_over ≫ (.1, .0) ▷ zip ▷ map"
    )]
    #[case::sole(
        Builtin::Sole,
        ".1 ▷ strength_over ≫ (.1 ≫ sole, .0 ≫ .0) ▷ zip ▷ map",
        "(.1, .0) ▷ strength_over ≫ (.1 ≫ sole, .0) ▷ zip ▷ map"
    )]
    fn inner_fold_preserves_pairing_keys(
        #[case] builtin: Builtin,
        #[case] expected: &str,
        #[case] pruned: &str,
    ) {
        let group = data_fun_ty(Type::UIntRange(2), int_ty());
        let groups = data_fun_ty(Type::UIntRange(3), group.clone());
        let outer = tuple_ty(vec![int_ty(), groups.clone()]);
        let row = tuple_ty(vec![outer.clone(), group.clone()]);
        let source = Expr::proj_index(1).with_ty(fun_ty(outer.clone(), groups));
        let strength = strength_over(source, &FunKind::Compute);
        let aggregate = Expr::compose(vec![
            Expr::proj_index(1).with_ty(fun_ty(row.clone(), group.clone())),
            Expr::builtin(builtin).with_ty(fun_ty(group, int_ty())),
        ])
        .with_ty(fun_ty(row.clone(), int_ty()));
        let field = Expr::compose(vec![
            Expr::proj_index(0).with_ty(fun_ty(row.clone(), outer.clone())),
            Expr::proj_index(0).with_ty(fun_ty(outer.clone(), int_ty())),
        ])
        .with_ty(fun_ty(row, int_ty()));
        let body = crate::ccl::lambda_elim::zip_pair(aggregate, field, &FunKind::Compute);
        let mapped = data_fun_ty(Type::UIntRange(3), pair_ty());
        let map = apply_primitive(
            body,
            Builtin::Map,
            fun_ty(strength.ty.codomain().unwrap(), mapped.clone()),
        );
        let mut term = Expr::compose(vec![strength, map]).with_ty(fun_ty(outer, mapped));
        run(&mut term);
        assert_eq!(symbolic(&term), expected);
        crate::ccl::planning::projection_pruning::run(&mut term);
        crate::ccl::planning::FragmentChecker::default()
            .check(&term)
            .unwrap();
        assert_eq!(symbolic(&term), pruned);
    }

    #[rstest::rstest]
    #[case::sum(Builtin::Sum, "(.1, .0 ≫ sum) ▷ strength_over ≫ (.0, .1) ▷ zip ▷ map")]
    #[case::sole(
        Builtin::Sole,
        "(.1, .0) ▷ strength_over ≫ (.0 ≫ sole, .1) ▷ zip ▷ map"
    )]
    fn outer_part_retains_its_keys(#[case] builtin: Builtin, #[case] expected: &str) {
        let group = data_fun_ty(Type::UIntRange(2), int_ty());
        let members = data_fun_ty(Type::UIntRange(3), int_ty());
        let outer = tuple_ty(vec![group.clone(), members.clone()]);
        let source = Expr::proj_index(1).with_ty(fun_ty(outer.clone(), members));
        let part = Expr::proj_index(0).with_ty(fun_ty(outer.clone(), group.clone()));
        let strength = crate::ccl::lambda_elim::strength_over_part(source, part, &FunKind::Compute);
        let row = tuple_ty(vec![group.clone(), int_ty()]);
        let aggregate = Expr::compose(vec![
            Expr::proj_index(0).with_ty(fun_ty(row.clone(), group.clone())),
            Expr::builtin(builtin).with_ty(fun_ty(group, int_ty())),
        ])
        .with_ty(fun_ty(row.clone(), int_ty()));
        let member = Expr::proj_index(1).with_ty(fun_ty(row, int_ty()));
        let body = crate::ccl::lambda_elim::zip_pair(aggregate, member, &FunKind::Compute);
        let result = data_fun_ty(Type::UIntRange(3), pair_ty());
        let map = apply_primitive(
            body,
            Builtin::Map,
            fun_ty(strength.ty.codomain().unwrap(), result.clone()),
        );
        let mut term = Expr::compose(vec![strength, map]).with_ty(fun_ty(outer, result));
        run(&mut term);
        crate::ccl::planning::FragmentChecker::default()
            .check(&term)
            .unwrap();
        assert_eq!(symbolic(&term), expected);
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
        let mut ctx = crate::ccl::planning::PlanningCtx::default();
        crate::ccl::planning::correlated::pair_correlated_sites(&mut term, &mut ctx).unwrap();
        ctx.checker.check(&term).unwrap();
        assert_eq!(
            symbolic(&term),
            "iterate ▷ const ▷ strength_over ≫ (.0, .1 ≫ .0) ▷ zip ▷ map"
        );
    }

    #[test]
    fn scalar_steps_are_distinct_from_aggregate_steps() {
        use crate::ccl::{BinOpKind, CompareKind, LogicKind};

        let boolean = Type::Base(BaseType::Bool);
        let equals = Builtin::BinOp(BinOpKind::Compare(CompareKind::Equals));
        let and = Builtin::BinOp(BinOpKind::BoolLogic(LogicKind::And));
        for step in [
            Expr::proj_index(0).with_ty(fun_ty(pair_ty(), int_ty())),
            Expr::builtin(equals).with_ty(fun_ty(pair_ty(), boolean.clone())),
            Expr::builtin(Builtin::Neg).with_ty(fun_ty(int_ty(), int_ty())),
            Expr::builtin(Builtin::NotFn).with_ty(fun_ty(boolean.clone(), boolean.clone())),
            Expr::builtin(and).with_ty(fun_ty(tuple_ty(vec![boolean.clone(); 2]), boolean)),
        ] {
            assert!(!key_preserving_aggregate(&step));
            assert!(scalar_step(&step, true));
        }
    }

    #[test]
    fn unbounded_fold_results_stay_after_strength() {
        let pair = Type::Tuple(vec![int_ty(), Type::Base(BaseType::String)]);
        let min =
            Expr::builtin(Builtin::Min).with_ty(fun_ty(data_fun_ty(int_ty(), pair.clone()), pair));
        assert!(key_preserving_aggregate(&min));
        assert!(!profitable_result(&min));
    }
}
