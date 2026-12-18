//! Compute eligible values on either side before strength pairs the row with each inner value.
use super::compose;
use crate::ccl::ccl_utils::{apply_primitive, is_builtin};
use crate::ccl::generalize::{body as quantified_body, free_params, regeneralized};
use crate::ccl::lambda_elim::typed_tuple;
use crate::ccl::provenance;
use crate::ccl::subst::is_dependent;
use crate::ccl::{
    BinOpKind, Builtin, Duplicate, Expr, Name, ProjKey, RecordEntry, Type, TypedExprNode as Node,
};
use itertools::Either;
use std::collections::HashMap;

/// Apply one rewrite. The strength walk inspects the rebuilt pair before trying the next rule.
pub(super) fn rewrite_pair(
    site: provenance::NodeId,
    preceding: Option<&Expr>,
    complete_bindings: &HashMap<Name, bool>,
    strength: &mut Expr,
    map: &mut Expr,
) -> bool {
    let _recording = provenance::enter(
        site,
        "planning.strength_rewrites.pushdown",
        provenance::Nature::Machinery,
    );
    let Some((pushed, residual)) = factor(
        preceding,
        complete_bindings,
        strength,
        map,
        &[Side::Inner, Side::Outer],
    ) else {
        return false;
    };
    *strength = pushed;
    *map = residual;
    true
}

/// Each node keeps its own quantified parameters. Only the closed result of a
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

    fn input(self, row: &Type) -> Option<&Type> {
        let Type::Tuple(pair) = row else { return None };
        let [outer, inner] = pair.as_slice() else {
            return None;
        };
        Some(match self {
            Self::Outer => outer,
            Self::Inner => inner,
        })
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

/// An empty Sole accumulator emits no value row, so moving it can drop a pair's key.
/// Faults from a moved fold, including an empty extremum without an identity,
/// travel under the error-mask contract.
fn key_preserving_aggregate(step: &Expr) -> bool {
    matches!(&step.node, Node::Builtin(op) if op.as_aggregate().is_some() && !matches!(op, Builtin::Sole))
        && is_pure_non_dependent(&step.ty)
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

fn rebuild_zip<'a>(
    argument: &'a Expr,
    ty: Type,
    mut rewrite: impl FnMut(&'a Expr) -> Option<Expr>,
) -> Option<Expr> {
    let args = match zip_arms(argument)? {
        ZipArms::Tuple(arms) => typed_tuple(arms.iter().map(rewrite).collect::<Option<_>>()?),
        ZipArms::Record(fields) => {
            let fields: Vec<_> = fields
                .iter()
                .map(|field| {
                    Some(RecordEntry::new(
                        field.label.clone(),
                        field.label_occurrence.duplicate(),
                        rewrite(&field.value)?,
                    ))
                })
                .collect::<Option<_>>()?;
            let ty = Type::Record(
                fields
                    .iter()
                    .map(|field| (field.label.clone(), field.value.ty.clone()))
                    .collect(),
            );
            Expr::new(Node::Record(fields)).with_ty(ty)
        }
    };
    Some(apply_primitive(args, Builtin::Zip, ty))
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

fn is_pure_non_dependent(ty: &Type) -> bool {
    let ty = quantified_body(ty);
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
    if !is_pure_non_dependent(&expr.ty) {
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
        if key_preserving_aggregate(step) {
            return Some(steps.split_at(i + 1));
        }
        if !prepares_group(step) {
            break;
        }
    }
    scalar_prefix(steps)
}

fn scalar_prefix(steps: &[Expr]) -> Option<(&[Expr], &[Expr])> {
    steps
        .iter()
        .take_while(|step| scalar_step(step, true))
        .enumerate()
        .filter(|(_, step)| matches!(&step.node, Node::Builtin(op) if scalar_operation(op, true)))
        .last()
        .map(|(i, _)| steps.split_at(i + 1))
}

/// Retype an eager arm against one component of the pair. Check its first step
/// before inspecting the suffix, so a nested zip is considered only when the
/// walk reaches it.
fn scalar_arm_on_side(e: &Expr, side: Side, input: &Type, saw_read: &mut bool) -> Option<Expr> {
    let (head, tail) = match &e.node {
        Node::Compose(steps) => steps.split_first()?,
        _ => (e, &[][..]),
    };
    let reads = side.reads(head);
    if !reads
        && !matches!(&head.node, Node::Apply { argument, function }
            if is_builtin(function, Builtin::Const) && matches!(argument.node, Node::Lit(_)))
    {
        return None;
    }
    if !scalar_step(e, true) {
        return None;
    }
    let fun = quantified_body(&e.ty);
    let head_fun = quantified_body(&head.ty);
    let head_result = head_fun.codomain()?;
    let head_ty = regeneralized(
        &head.ty,
        Type::fun_like(head_fun, input.clone(), head_result.clone()),
    );
    let head = match &head.node {
        Node::Proj(_) if head_result == *input => {
            *saw_read = true;
            crate::ccl::lambda_elim::id().with_ty(head_ty)
        }
        Node::Apply { argument, .. } => {
            apply_primitive(argument.as_ref().duplicate(), Builtin::Const, head_ty)
        }
        _ => return None,
    };
    if tail.is_empty() {
        return Some(head);
    }
    let ty = regeneralized(&e.ty, Type::fun_like(fun, input.clone(), fun.codomain()?));
    Some(compose(
        std::iter::once(head).chain(tail.iter().map(Duplicate::duplicate)),
        ty,
    ))
}

/// A projected prefix excludes its opening projection. A zip prefix includes
/// the zip because its arms contain the projections from the pair.
#[derive(Clone, Copy, PartialEq)]
enum Read<'a> {
    Projected(&'a [Expr]),
    Zipped(&'a [Expr]),
}

impl<'a> Read<'a> {
    fn split(side: Side, steps: &'a [Expr]) -> Option<(Self, &'a [Expr])> {
        let (head, rest) = steps.split_first()?;
        if side.reads(head) {
            let (prefix, tail) = pushdown_prefix(rest)?;
            return Some((Self::Projected(prefix), tail));
        }
        if !matches!(&head.node, Node::Apply { function, .. } if is_builtin(function, Builtin::Zip))
        {
            return None;
        }
        let (prefix, tail) = scalar_prefix(rest)?;
        Some((Self::Zipped(&steps[..=prefix.len()]), tail))
    }

    fn steps(self) -> &'a [Expr] {
        match self {
            Self::Projected(steps) | Self::Zipped(steps) => steps,
        }
    }

    fn moved(self, side: Side) -> Option<Expr> {
        let (head, tail) = self.steps().split_first()?;
        let head = match self {
            Self::Projected(_) => head.duplicate(),
            Self::Zipped(_) => {
                let Node::Apply { argument, .. } = &head.node else {
                    return None;
                };
                let fun = quantified_body(&head.ty);
                if !is_pure_non_dependent(&head.ty) {
                    return None;
                }
                let pair = fun.domain()?;
                let input = side.input(&pair)?;
                if !free_params(input).is_empty()
                    || crate::ccl::ty::has_free_witness_ref(input, &[])
                {
                    return None;
                }
                let ty = regeneralized(
                    &head.ty,
                    Type::fun_like(fun, input.clone(), fun.codomain()?),
                );
                let mut saw_read = false;
                let moved = rebuild_zip(argument, ty, |arm| {
                    scalar_arm_on_side(arm, side, input, &mut saw_read)
                })?;
                if !saw_read {
                    return None;
                }
                moved
            }
        };
        let Some(last) = tail.last() else {
            return Some(head);
        };
        let ty = yielding(&head.ty, last.ty.codomain()?)?;
        Some(compose(
            std::iter::once(head).chain(tail.iter().map(Duplicate::duplicate)),
            ty,
        ))
    }
}

/// Where a prefix can be read and which key-preservation checks it needs.
enum ReadMatcher<'a> {
    Eager(Side),
    WholeBodyLookup(&'a [Expr]),
    SharedCollection(Side, &'a Expr),
}

impl<'a> ReadMatcher<'a> {
    fn side(&self) -> Side {
        match self {
            Self::Eager(side) | Self::SharedCollection(side, _) => *side,
            Self::WholeBodyLookup(_) => Side::Inner,
        }
    }

    fn split(&self, steps: &'a [Expr]) -> Option<(Read<'a>, &'a [Expr])> {
        match self {
            Self::Eager(side) => Read::split(*side, steps),
            Self::WholeBodyLookup(root) if std::ptr::eq(steps, *root) => {
                Some((Read::Projected(&steps[1..2]), &steps[2..]))
            }
            Self::WholeBodyLookup(_) => None,
            Self::SharedCollection(side, collection) => {
                let [key, lookup, tail @ ..] = steps else {
                    return None;
                };
                if !side.reads(key)
                    || !matches!((&lookup.node, &collection.node),
                        (Node::Var(read), Node::Var(name)) if read == name)
                    || lookup.ty != collection.ty
                {
                    return None;
                }
                // Use the source binding as the common read for every matching arm.
                Some((Read::Projected(std::slice::from_ref(collection)), tail))
            }
        }
    }
}

/// Distinct one-sided chains used in eager arms of the body.
struct Reads<'a> {
    matcher: ReadMatcher<'a>,
    chains: Vec<(Read<'a>, Expr)>,
}

impl<'a> Reads<'a> {
    fn collect(&mut self, body: &'a Expr) {
        match &body.node {
            Node::Compose(steps) => {
                if let Some((read, _)) = self.matcher.split(steps) {
                    if self.position(read).is_some() {
                        return;
                    }
                    if let Some(moved) = read.moved(self.matcher.side()) {
                        self.chains.push((read, moved));
                        return;
                    }
                }
                if let Some(head) = steps.first() {
                    self.collect(head);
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

    fn position(&self, read: Read<'_>) -> Option<usize> {
        self.chains.iter().position(|(other, _)| *other == read)
    }

    fn morphism(&self) -> Option<Expr> {
        let mut arms: Vec<_> = self.chains.iter().map(|(_, arm)| arm.duplicate()).collect();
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

/// Find a shared named collection whose key enumeration is the strength source.
fn shared_key_collection(source: &Expr) -> Option<&Expr> {
    let Node::Apply {
        argument: keys,
        function,
    } = &source.node
    else {
        return None;
    };
    if !is_builtin(function, Builtin::Const) {
        return None;
    }
    key_collection(keys)
}

/// The complete key enumeration of a pure, named collection.
fn key_collection(keys: &Expr) -> Option<&Expr> {
    let Node::Apply {
        argument: collection,
        function,
    } = &keys.node
    else {
        return None;
    };
    let key_ty = collection.ty.domain()?;
    (matches!(collection.node, Node::Var(_))
        && is_builtin(function, Builtin::MapDomain)
        && collection.ty.is_collection()
        && is_pure_non_dependent(&collection.ty)
        && keys.ty == Type::data_fun(key_ty.clone(), key_ty))
    .then_some(collection)
}

type PairedRead<'a> = (Option<(usize, Type)>, &'a [Expr]);

/// Rebuild the eager reads on the new pair. An unsupported read abandons the candidate
/// before either of the original chain elements is replaced.
fn residual<'a>(
    e: &'a Expr,
    side: Side,
    value: &Type,
    select: &impl Fn(&'a [Expr]) -> Option<PairedRead<'a>>,
) -> Option<Expr> {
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
    let domain = side.replace(&ty.domain()?, value)?;
    let retyped = regeneralized(&e.ty, Type::fun_like(ty, domain.clone(), ty.codomain()?));
    match &e.node {
        Node::Proj(ProjKey::Index(i @ (0 | 1))) if *i != side.index() => {
            Some(e.duplicate().with_ty(retyped))
        }
        Node::Compose(steps) => {
            let (head, rest) = steps.split_first()?;
            let (head, tail) = if let Some((projection, tail)) = select(steps) {
                let field_ty = quantified_body(&head.ty);
                if is_dependent(field_ty) {
                    return None;
                }
                let field_domain = side.replace(&field_ty.domain()?, value)?;
                let field = Expr::proj_index(side.index()).with_ty(regeneralized(
                    &head.ty,
                    Type::fun_like(field_ty, field_domain, value.clone()),
                ));
                let project = match projection {
                    None => field,
                    Some((position, leaf)) => Expr::compose(vec![
                        field,
                        Expr::proj_index(position).with_ty(Type::fun(value.clone(), leaf.clone())),
                    ])
                    .with_ty(regeneralized(&e.ty, Type::fun_like(ty, domain, leaf))),
                };
                (project, tail)
            } else {
                (residual(head, side, value, select)?, rest)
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
            rebuild_zip(argument, retyped, |arm| residual(arm, side, value, select))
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
fn mapped_source(
    source: &Expr,
    step: &Expr,
    value: &Type,
    shared_collection: Option<&Type>,
) -> Option<Expr> {
    let constant = match &source.node {
        Node::Apply { argument, function } if is_builtin(function, Builtin::Const) => {
            Some(argument.as_ref())
        }
        _ => None,
    };
    let src_ty = quantified_body(&source.ty);
    let collection = src_ty.codomain()?;
    let mapped = match shared_collection {
        Some(ty) => {
            constant?;
            ty.clone()
        }
        None if !is_dependent(src_ty) => yielding(&collection, value.clone())?,
        None => return None,
    };
    let output = yielding(&source.ty, mapped.clone())?;
    if let Some(argument) = constant {
        let ty = match shared_collection {
            Some(_) => mapped,
            None => yielding(&argument.ty, value.clone())?,
        };
        let chain = compose([argument.duplicate(), step.duplicate()], ty);
        return Some(apply_primitive(chain, Builtin::Const, output));
    }
    let map = apply_primitive(
        step.duplicate(),
        Builtin::Map,
        regeneralized(&source.ty, Type::fun(collection, mapped)),
    );
    Some(compose([source.duplicate(), map], output))
}

struct StrengthOperands<'a> {
    source: &'a Expr,
    source_ty: &'a Type,
    part: Option<(&'a Expr, &'a Type)>,
}

fn strength_operands<'a>(argument: &'a Expr, operand_ty: &'a Type) -> Option<StrengthOperands<'a>> {
    match (&argument.node, operand_ty) {
        (Node::Tuple(args), Type::Tuple(types)) => {
            let [source, part] = args.as_slice() else {
                return None;
            };
            let [source_ty, part_ty] = types.as_slice() else {
                return None;
            };
            Some(StrengthOperands {
                source,
                source_ty,
                part: Some((part, part_ty)),
            })
        }
        (Node::Tuple(_), _) | (_, Type::Tuple(_)) => None,
        _ => Some(StrengthOperands {
            source: argument,
            source_ty: operand_ty,
            part: None,
        }),
    }
}

fn strength_argument(source: Expr, source_ty: Type, part: Option<(Expr, Type)>) -> (Expr, Type) {
    match part {
        Some((part, part_ty)) => (
            typed_tuple(vec![source, part]),
            Type::Tuple(vec![source_ty, part_ty]),
        ),
        None => (source, source_ty),
    }
}

fn rebuild_pair(
    strength: &Expr,
    map: &Expr,
    source: Expr,
    operand: Type,
    body: Expr,
    side: Side,
    value: &Type,
) -> Option<(Expr, Expr)> {
    let Node::Apply {
        function: builtin, ..
    } = &strength.node
    else {
        return None;
    };
    let signature = quantified_body(&builtin.ty);
    let paired_collection = |c: &Type| yielding(c, side.replace(&c.codomain()?, value)?);
    let signature = regeneralized(
        &builtin.ty,
        Type::fun_like(
            signature,
            operand,
            strength_type(&signature.codomain()?, side, value)?,
        ),
    );
    let strength = Expr::apply(source, builtin.as_ref().duplicate().with_ty(signature))
        .with_ty(strength_type(&strength.ty, side, value)?);
    let mut map_ty = map.ty.clone();
    crate::ccl::planning::set_domain_ty(&mut map_ty, &paired_collection(&map.ty.domain()?)?);
    Some((strength, apply_primitive(body, Builtin::Map, map_ty)))
}

/// A lookup at the start of the entire mapped body gates each inner row, so moving it
/// omits the same keys where entries are missing. Keep only unrefined primitive results:
/// they carry neither partially delivered groups nor predicates across type frames.
fn lookup_prefix<'a>(body: &'a Expr, source_ty: &Type) -> Option<&'a [Expr]> {
    let Node::Compose(steps) = &body.node else {
        return None;
    };
    let [inner, lookup, ..] = steps.as_slice() else {
        return None;
    };
    let collection = source_ty.codomain()?;
    if !Side::Inner.reads(inner)
        || !matches!(lookup.node, Node::Var(_))
        || !is_pure_non_dependent(&lookup.ty)
        || !lookup.ty.is_collection()
        || !matches!(lookup.ty.codomain()?, Type::Base(_))
        || !collection.is_collection()
        || !is_pure_non_dependent(&collection)
        || lookup.ty.domain()? != collection.codomain()?
    {
        return None;
    }
    Some(steps)
}

/// Factor one side of the paired row at a time. An inner fold maps over the values of
/// the collection source. An outer fold becomes the part strength pairs with those values.
fn factor(
    preceding: Option<&Expr>,
    complete_bindings: &HashMap<Name, bool>,
    strength: &Expr,
    map: &Expr,
    sides: &[Side],
) -> Option<(Expr, Expr)> {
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
    if is_dependent(quantified_body(&map.ty)) {
        return None;
    }
    let operand_ty = quantified_body(&builtin.ty).domain()?;
    let operands = strength_operands(argument, &operand_ty)?;
    let narrows_keys = crate::ccl::simplify::narrows_keys(body);
    sides.iter().find_map(|&side| {
        let eager = (!narrows_keys).then_some(ReadMatcher::Eager(side));
        let matchers = match side {
            Side::Outer => {
                let shared = (!narrows_keys && operands.part.is_none())
                    .then(|| preceding.and_then(key_collection))
                    .flatten()
                    .filter(|collection| {
                        // The key enumeration can see a held key before its value
                        // arrives. Require the producer to deliver both together.
                        matches!(&collection.node, Node::Var(name) if complete_bindings.get(name) == Some(&true))
                            && matches!(collection.ty.codomain(), Some(Type::Base(_)))
                            && collection.ty.domain() == operands.source_ty.domain()
                    })
                    .map(|collection| ReadMatcher::SharedCollection(side, collection));
                [shared, eager]
            }
            Side::Inner => {
                let shared = (!narrows_keys)
                    .then(|| shared_key_collection(operands.source))
                    .flatten()
                    .map(|collection| ReadMatcher::SharedCollection(side, collection));
                let lookup = is_pure_non_dependent(&operands.source.ty)
                    .then(|| lookup_prefix(body, operands.source_ty))
                    .flatten()
                    .map(ReadMatcher::WholeBodyLookup);
                [shared, lookup.or(eager)]
            }
        };
        matchers
            .into_iter()
            .flatten()
            .find_map(|matcher| factor_reads(strength, map, body, &operands, matcher))
    })
}

fn factor_reads<'a>(
    strength: &Expr,
    map: &Expr,
    body: &'a Expr,
    operands: &StrengthOperands<'a>,
    matcher: ReadMatcher<'a>,
) -> Option<(Expr, Expr)> {
    let StrengthOperands {
        source,
        source_ty,
        part,
    } = *operands;
    let side = matcher.side();
    let shared_collection = match matcher {
        ReadMatcher::SharedCollection(Side::Inner, collection) => Some(&collection.ty),
        _ => None,
    };
    let mut reads = Reads {
        matcher,
        chains: Vec::new(),
    };
    reads.collect(body);
    let step = reads.morphism()?;
    let value = step.ty.codomain()?;
    // A computed result crosses independently quantified nodes. The same-binding
    // case instead keeps the type of the collection already in scope at the source.
    if shared_collection.is_none()
        && (!free_params(&value).is_empty() || crate::ccl::ty::has_free_witness_ref(&value, &[]))
    {
        return None;
    }
    let body = residual(body, side, &value, &|steps| {
        let (read, tail) = reads.matcher.split(steps)?;
        let position = reads.position(read)?;
        let projection = if reads.chains.len() == 1 {
            None
        } else {
            Some((position, read.steps().last()?.ty.codomain()?))
        };
        Some((projection, tail))
    })?;
    let (source, source_ty, part) = match side {
        Side::Inner => (
            mapped_source(source, &step, &value, shared_collection)?,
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
    let (source, operand) = strength_argument(source, source_ty, part);
    rebuild_pair(strength, map, source, operand, body, side, &value)
}

#[cfg(test)]
mod tests {
    use super::super::run;
    use super::*;
    use crate::ccl::lambda_elim::strength_over;
    use crate::ccl::planning::test_helpers::{data_fun_ty, fun_ty, int_ty, tuple_ty};
    use crate::ccl::symbolic::symbolic;
    use crate::ccl::{ArithmeticKind, BaseType, CompareKind, FunKind};

    #[rstest::rstest]
    #[case::same_collection(Some("xs"), false, false, true)]
    #[case::different_collection(Some("other"), false, false, false)]
    #[case::raw_key(None, false, false, false)]
    #[case::raw_key_with_part(None, true, false, false)]
    #[case::outer_after_inner(None, false, true, true)]
    fn shared_collection_pushdown_checks_every_inner_key_read(
        #[case] second_lookup: Option<&str>,
        #[case] has_part: bool,
        #[case] outer_work: bool,
        #[case] expected: bool,
    ) {
        use crate::ccl::lambda_elim::{id, strength_over_part, zip_pair};
        use crate::ccl::{Lit, Name};

        let keys = Type::UIntRange(3);
        let collection = data_fun_ty(keys.clone(), int_ty());
        let xs = Expr::var(Name::from("xs")).with_ty(collection.clone());
        let key_set = data_fun_ty(keys.clone(), keys.clone());
        let domain = apply_primitive(xs, Builtin::MapDomain, key_set.clone());
        let source = apply_primitive(domain, Builtin::Const, fun_ty(int_ty(), key_set));
        let strength = if has_part {
            let part = id().with_ty(fun_ty(int_ty(), int_ty()));
            strength_over_part(source, part, &FunKind::Compute)
        } else {
            strength_over(source, &FunKind::Compute)
        };
        let strengthened = strength.ty.codomain().unwrap();
        let key =
            || Expr::proj_index(1).with_ty(fun_ty(strengthened.codomain().unwrap(), keys.clone()));
        let read = |name| {
            let input = key().ty.domain().unwrap();
            let lookup = Expr::var(Name::from(name)).with_ty(collection.clone());
            let neg = Expr::builtin(Builtin::Neg).with_ty(fun_ty(int_ty(), int_ty()));
            Expr::compose(vec![key(), lookup, neg]).with_ty(fun_ty(input, int_ty()))
        };
        let second = if outer_work {
            let pair = strengthened.codomain().unwrap();
            let outer = Expr::proj_index(0).with_ty(fun_ty(pair.clone(), int_ty()));
            let zero = apply_primitive(
                Expr::lit(Lit::int(0)).with_ty(int_ty()),
                Builtin::Const,
                fun_ty(pair.clone(), int_ty()),
            );
            let operands = zip_pair(outer, zero, &FunKind::Compute);
            let bool_ty = Type::Base(BaseType::Bool);
            let gt = Expr::builtin(Builtin::BinOp(BinOpKind::Compare(CompareKind::Greater)))
                .with_ty(fun_ty(pair_ty(), bool_ty.clone()));
            Expr::compose(vec![operands, gt]).with_ty(fun_ty(pair, bool_ty))
        } else {
            second_lookup.map_or_else(key, read)
        };
        let body = zip_pair(read("xs"), second, &FunKind::Compute);
        let output = data_fun_ty(keys, body.ty.codomain().unwrap());
        let map = apply_primitive(body, Builtin::Map, fun_ty(strengthened, output.clone()));
        let mut term = Expr::compose(vec![strength, map]).with_ty(fun_ty(int_ty(), output));
        let before = symbolic(&term);

        let outer_first = if outer_work {
            let mut first_visit = term.duplicate();
            let id = first_visit.node_id();
            let Node::Compose(steps) = &mut first_visit.node else {
                unreachable!()
            };
            let [strength, map] = steps.as_mut_slice() else {
                unreachable!()
            };
            let (outer_strength, outer_map) =
                factor(None, &HashMap::new(), strength, map, &[Side::Outer]).unwrap();
            let outer_first =
                Expr::compose(vec![outer_strength, outer_map]).with_ty(term.ty.clone());
            assert_eq!(
                symbolic(&outer_first),
                "(xs ▷ map_domain ▷ const, (id, 0 ▷ const) ▷ zip ≫ gt) ▷ strength_over ≫ (.1 ≫ xs ≫ neg, .0) ▷ zip ▷ map"
            );
            assert!(rewrite_pair(id, None, &HashMap::new(), strength, map));
            assert_eq!(
                symbolic(&first_visit),
                "(xs ▷ map_domain ≫ xs) ▷ const ▷ strength_over ≫ (.1 ≫ neg, (.0, 0 ▷ const) ▷ zip ≫ gt) ▷ zip ▷ map"
            );
            Some(outer_first)
        } else {
            None
        };

        run(&mut term);

        let after = symbolic(&term);
        if let Some(mut outer_first) = outer_first {
            run(&mut outer_first);
            assert_eq!(outer_first, term);
            crate::ccl::planning::std_checker().check(&term).unwrap();
            assert_eq!(
                after,
                "((xs ▷ map_domain ≫ xs ≫ neg) ▷ const, (id, 0 ▷ const) ▷ zip ≫ gt) ▷ strength_over ≫ (.1, .0) ▷ zip ▷ map"
            );
        } else if expected {
            assert_eq!(
                after,
                "(xs ▷ map_domain ≫ xs ≫ neg) ▷ const ▷ strength_over ≫ (.1, .1) ▷ zip ▷ map"
            );
        } else {
            assert_eq!(after, before);
        }
    }

    #[test]
    fn run_revisits_collection_pairing_and_scalar_factoring_independently() {
        let keys = Type::UIntRange(3);
        let collection = data_fun_ty(keys.clone(), int_ty());
        let stage = |name, input: Type, scalar: Option<Expr>| {
            let lookup = Expr::var(Name::from(name)).with_ty(collection.clone());
            let key_set = data_fun_ty(keys.clone(), keys.clone());
            let domain = apply_primitive(lookup.duplicate(), Builtin::MapDomain, key_set.clone());
            let source = apply_primitive(domain, Builtin::Const, fun_ty(input.clone(), key_set));
            let strength = strength_over(source, &FunKind::Compute);
            let paired = strength.ty.codomain().unwrap();
            let row = paired.codomain().unwrap();
            let key = Expr::proj_index(1).with_ty(fun_ty(row.clone(), keys.clone()));
            let body = Expr::compose([key, lookup].into_iter().chain(scalar).collect())
                .with_ty(fun_ty(row, int_ty()));
            let map = apply_primitive(body, Builtin::Map, fun_ty(paired, collection.clone()));
            (strength, map)
        };
        let neg = Expr::builtin(Builtin::Neg).with_ty(fun_ty(int_ty(), int_ty()));
        let (first, first_map) = stage("xs", int_ty(), Some(neg));
        let (second, second_map) = stage("ys", collection.clone(), None);
        let mut term = Expr::compose(vec![first, first_map, second, second_map])
            .with_ty(fun_ty(int_ty(), collection));

        run(&mut term);

        assert_eq!(
            symbolic(&term),
            "(xs ▷ map_domain ≫ xs ≫ neg) ▷ const ▷ strength_over ≫ .1 ▷ map ≫ (ys ▷ map_domain ≫ ys) ▷ const ▷ strength_over ≫ .1 ▷ map"
        );
        crate::ccl::planning::std_checker().check(&term).unwrap();
    }

    #[test]
    fn factoring_exposes_a_second_collection_lookup_on_the_same_strength() {
        use crate::ccl::ccl_utils::{make_iterate, trivially_true_predicate};
        use crate::ccl::context::{Phase, compile_to};
        use crate::ccl::load::LoadedProgram;
        use crate::ccl::{Lit, Name, Occurrence};
        use crate::interpreter::operator_conversion::{OpConversionContext, convert_to_operators};
        use crate::interpreter::tile_operators::test_helpers::{ReadInPipeline, consume_breakers};
        use crate::interpreter::{CurryLevel, SubscribeContext, Tile, Value};

        let keys = Type::UIntRange(3);
        let collection = data_fun_ty(keys.clone(), int_ty());
        let xs = Expr::var(Name::from("xs")).with_ty(collection.clone());
        let ys = Expr::var(Name::from("ys")).with_ty(data_fun_ty(int_ty(), int_ty()));
        let key_set = data_fun_ty(keys.clone(), keys.clone());
        let domain = apply_primitive(xs.duplicate(), Builtin::MapDomain, key_set.clone());
        let source = apply_primitive(domain, Builtin::Const, fun_ty(int_ty(), key_set));
        let strength = strength_over(source, &FunKind::Compute);
        let paired = strength.ty.codomain().unwrap();
        let row = paired.codomain().unwrap();
        let key = Expr::proj_index(1).with_ty(fun_ty(row.clone(), keys));
        let neg = Expr::builtin(Builtin::Neg).with_ty(fun_ty(int_ty(), int_ty()));
        let body = Expr::compose(vec![key, xs, neg, ys]).with_ty(fun_ty(row, int_ty()));
        let map = apply_primitive(body, Builtin::Map, fun_ty(paired, collection.clone()));
        let mut term =
            Expr::compose(vec![strength, map]).with_ty(fun_ty(int_ty(), collection.clone()));
        let original = term.duplicate();

        let mut traced = term.duplicate();
        let rewrite = |term: &mut Expr| {
            let site = term.node_id();
            let Node::Compose(steps) = &mut term.node else {
                unreachable!()
            };
            let [strength, map] = steps.as_mut_slice() else {
                unreachable!()
            };
            rewrite_pair(site, None, &HashMap::new(), strength, map)
        };
        assert_eq!(
            symbolic(&traced),
            "xs ▷ map_domain ▷ const ▷ strength_over ≫ (.1 ≫ xs ≫ neg ≫ ys) ▷ map"
        );
        assert!(rewrite(&mut traced));
        assert_eq!(
            symbolic(&traced),
            "(xs ▷ map_domain ≫ xs) ▷ const ▷ strength_over ≫ (.1 ≫ neg ≫ ys) ▷ map"
        );
        assert!(rewrite(&mut traced));
        let factored = "(xs ▷ map_domain ≫ xs ≫ neg) ▷ const ▷ strength_over ≫ (.1 ≫ ys) ▷ map";
        assert_eq!(symbolic(&traced), factored);
        let before_lookup = traced.duplicate();
        assert!(rewrite(&mut traced));
        assert_eq!(
            symbolic(&traced),
            "(xs ▷ map_domain ≫ xs ≫ neg ≫ ys) ▷ const ▷ strength_over ≫ .1 ▷ map"
        );
        assert!(!rewrite(&mut traced));

        run(&mut term);
        assert_eq!(term, traced);
        crate::ccl::planning::std_checker().check(&term).unwrap();

        let cleaned = crate::ccl::simplify::simplify(term.duplicate());
        assert_eq!(
            symbolic(&cleaned),
            "(xs ≫ neg ≫ ys) ▷ const ▷ strength_over ≫ .1 ▷ map"
        );
        crate::ccl::planning::std_checker().check(&cleaned).unwrap();

        let list = |values: &[i64]| {
            let keys = Type::UIntRange(values.len().try_into().unwrap());
            let ty = data_fun_ty(keys.clone(), int_ty());
            let values = Expr::list(
                values
                    .iter()
                    .map(|&v| Expr::lit(Lit::int(v)).with_ty(int_ty()))
                    .collect(),
            )
            .with_ty(ty.clone());
            compose([make_iterate(trivially_true_predicate(keys)), values], ty)
        };
        let evaluate = |rows: Expr, term: Expr, ys_keys: &[i64]| {
            // Invert the list to get a collection keyed by Int. Its single position
            // under each key is the value returned by the lookup.
            let groups = data_fun_ty(
                int_ty(),
                data_fun_ty(Type::UIntRange(ys_keys.len().try_into().unwrap()), int_ty()),
            );
            let ys_groups = apply_primitive(list(ys_keys), Builtin::Converse, groups.clone());
            let ys_ty = data_fun_ty(int_ty(), int_ty());
            let sole =
                Expr::builtin(Builtin::Sole).with_ty(fun_ty(groups.codomain().unwrap(), int_ty()));
            let map = apply_primitive(sole, Builtin::Map, fun_ty(groups, ys_ty.clone()));
            let ys = compose([ys_groups, map], ys_ty);
            let output = data_fun_ty(rows.ty.domain().unwrap(), term.ty.codomain().unwrap());
            let applied = compose([rows, term], output.clone());
            let bound_ys =
                Expr::let_bind("ys", Occurrence::mint(), ys, applied).with_ty(output.clone());
            let root = Expr::let_bind("xs", Occurrence::mint(), list(&[-1, -2, -1]), bound_ys)
                .with_ty(output);
            let op = convert_to_operators(&root, &mut OpConversionContext::new()).unwrap();
            let guard = op.tiling().universal_guard();
            let mut producer =
                op.subscribe(guard.clone(), Box::new(|| {}), &mut SubscribeContext::new());
            consume_breakers(&*producer);
            let mut tile = producer.read_in_pipeline(guard);
            tile.compact();
            tile
        };
        for (keys, surviving_positions) in [(&[1, 3][..], &[0, 2][..]), (&[3][..], &[][..])] {
            let before = evaluate(list(&[4, 5]), original.duplicate(), keys);
            let after = evaluate(list(&[4, 5]), term.duplicate(), keys);
            assert!(before.is_terminal());
            assert!(after.is_terminal());
            assert_eq!(before, after);
            assert_eq!(evaluate(list(&[4, 5]), cleaned.duplicate(), keys), after);
            assert_eq!(
                evaluate(list(&[4, 5]), before_lookup.duplicate(), keys),
                after
            );
            assert_eq!(
                after.row_paths_at(1),
                vec![vec![Value::index(0)], vec![Value::index(1)]]
            );
            let expected: Vec<_> = (0..2)
                .flat_map(|row| {
                    surviving_positions
                        .iter()
                        .map(move |&i| vec![Value::index(row), Value::index(i)])
                })
                .collect();
            assert_eq!(after.row_paths_at(2), expected);
        }

        // Each outer row supplies its own inner values. The first has two hits
        // around a miss, while every lookup in the second row misses.
        let rows = compile_to(
            &LoadedProgram::test("[[1, 2, 1], [4, 5, 4]]"),
            Phase::Planning,
        )
        .unwrap();
        let input = rows.ty.codomain().unwrap();
        let source = Expr::builtin(Builtin::Id).with_ty(fun_ty(input.clone(), input.clone()));
        let strength = strength_over(source, &FunKind::Compute);
        let paired = strength.ty.codomain().unwrap();
        let row = paired.codomain().unwrap();
        let ys = Expr::var("ys").with_ty(data_fun_ty(int_ty(), int_ty()));
        let inner = Expr::proj_index(1).with_ty(fun_ty(row.clone(), int_ty()));
        let body = compose([inner, ys], fun_ty(row, int_ty()));
        let output = data_fun_ty(input.domain().unwrap(), int_ty());
        let map = apply_primitive(body, Builtin::Map, fun_ty(paired, output.clone()));
        let mut per_row = compose([strength, map], fun_ty(input, output));
        let before = evaluate(rows.duplicate(), per_row.duplicate(), &[1, 3]);
        run(&mut per_row);
        assert!(symbolic(&per_row).contains("(id ≫ ys ▷ map) ▷ strength_over"));
        let after = evaluate(rows, per_row, &[1, 3]);
        assert!(before.is_terminal());
        assert!(after.is_terminal());
        for level in [CurryLevel::OUTERMOST, CurryLevel::new(1)] {
            assert_eq!(before.completion_at(level), after.completion_at(level));
        }
        for depth in [1, 2] {
            assert_eq!(before.row_paths_at(depth), after.row_paths_at(depth));
        }
        let leaf = CurryLevel::new(2);
        assert_eq!(before.values_at(leaf), after.values_at(leaf));
        assert_eq!(after.values_at(leaf), &Tile::from_indices([0, 0]));
        assert_eq!(
            after.row_paths_at(1),
            vec![vec![Value::index(0)], vec![Value::index(1)]]
        );
        assert_eq!(
            after.row_paths_at(2),
            vec![
                vec![Value::index(0), Value::index(0)],
                vec![Value::index(0), Value::index(2)],
            ]
        );
    }

    #[rstest::rstest]
    #[case::same_binding("xs", "[100, 200]", true, &[100, 100, 200, 200])]
    #[case::sparse_lookup("ys", "[100, 200]", false, &[300, 300])]
    #[case::unproven_producer("xs", "[x + 1 for x in [100, 200]]", false, &[101, 101, 201, 201])]
    #[case::open_source("xs", "source1()", true, &[100, 100])]
    fn outer_lookup_requires_complete_values_from_the_same_key_collection(
        #[case] lookup: &str,
        #[case] binding: &str,
        #[case] moves: bool,
        #[case] expected: &[i64],
    ) {
        use crate::ccl::context::{GlobalContext, Phase};
        use crate::ccl::lambda_elim::{id, zip_pair};
        use crate::ccl::load::LoadedProgram;
        use crate::ccl::{Lit, Occurrence};
        use crate::interpreter::operator_conversion::{OpConversionContext, convert_to_operators};
        use crate::interpreter::tile_operators::test_helpers::{ReadInPipeline, consume_breakers};
        use crate::interpreter::{
            CurryLevel, Extent, Predicate, SubscribeContext, TestDataSource, Value,
        };

        let open_source = binding == "source1()";
        let sparse = lookup == "ys";
        let test_source = || TestDataSource::new("source1", int_ty(), Extent::Base(BaseType::Int));
        let mut compiler = GlobalContext::default();
        compiler.register_source(test_source());
        let plan = |program| {
            compiler
                .sources_and_sinks()
                .compile_to(&LoadedProgram::test(program), Phase::Planning)
                .unwrap()
        };
        let xs = plan(binding);
        let key = xs.ty.domain().unwrap();
        let keys = apply_primitive(
            Expr::var("xs").with_ty(xs.ty.clone()),
            Builtin::MapDomain,
            data_fun_ty(key.clone(), key.clone()),
        );
        let inner = plan("[1, 2]");
        let source = apply_primitive(
            inner.duplicate(),
            Builtin::Const,
            fun_ty(key.clone(), inner.ty.clone()),
        );
        let strength = strength_over(source, &FunKind::Compute);
        let paired = strength.ty.codomain().unwrap();
        let row = paired.codomain().unwrap();
        let read = Expr::var(lookup).with_ty(xs.ty.clone());
        let outer = Expr::proj_index(0).with_ty(fun_ty(row.clone(), key.clone()));
        let body = compose([outer, read], fun_ty(row, int_ty()));
        let map = apply_primitive(body, Builtin::Map, fun_ty(paired, inner.ty.clone()));
        let output = data_fun_ty(key, inner.ty.clone());
        let term = compose([keys, strength, map], output.clone());

        let root = |term| {
            let body = if sparse {
                let bool_ty = Type::Base(BaseType::Bool);
                let zero = apply_primitive(
                    Expr::lit(Lit::int(0)).with_ty(int_ty()),
                    Builtin::Const,
                    fun_ty(int_ty(), int_ty()),
                );
                let args = zip_pair(
                    id().with_ty(fun_ty(int_ty(), int_ty())),
                    zero,
                    &FunKind::Compute,
                );
                let gt = Expr::builtin(Builtin::BinOp(BinOpKind::Compare(CompareKind::Greater)))
                    .with_ty(fun_ty(pair_ty(), bool_ty.clone()));
                let predicate = compose([args, gt], fun_ty(int_ty(), bool_ty));
                let filter =
                    apply_primitive(predicate, Builtin::FilterValues, fun_ty(int_ty(), int_ty()));
                // FilterValues can omit a position without changing the map's static type.
                let ys = compose([plan("[0, 300]"), filter], xs.ty.clone());
                Expr::let_bind("ys", Occurrence::mint(), ys, term).with_ty(output.clone())
            } else {
                term
            };
            Expr::let_bind("xs", Occurrence::mint(), xs.duplicate(), body).with_ty(output.clone())
        };
        let original = root(term.duplicate());
        let mut rewritten = root(term);
        run(&mut rewritten);
        if moves {
            let plan = symbolic(&rewritten);
            assert!(plan.contains("in xs ▷ map_domain ≫ ("), "{plan}");
            assert!(plan.ends_with(", xs) ▷ strength_over ≫ .0 ▷ map"), "{plan}");
        } else {
            assert_eq!(rewritten, original);
        }
        let evaluate = |root: &Expr| {
            crate::ccl::planning::std_checker().check(root).unwrap();
            let mut context = OpConversionContext::new();
            if open_source {
                let feed = test_source();
                {
                    let mut feed = feed.write().unwrap();
                    feed.add_data(&[(Value::UInt(0), Value::int(100))]);
                    feed.set_yield_predicate(Predicate::at_or_below(Value::UInt(0)));
                }
                context.register_source("source1", feed.runtime());
            }
            let op = convert_to_operators(root, &mut context).unwrap();
            let guard = op.tiling().universal_guard();
            let mut producer =
                op.subscribe(guard.clone(), Box::new(|| {}), &mut SubscribeContext::new());
            consume_breakers(&*producer);
            let mut tile = producer.read_in_pipeline(guard);
            tile.compact();
            tile
        };
        let before = evaluate(&original);
        let after = evaluate(&rewritten);
        assert_eq!(before.is_terminal(), !open_source);
        assert_eq!(after.is_terminal(), !open_source);
        for level in [CurryLevel::OUTERMOST, CurryLevel::new(1)] {
            assert_eq!(before.completion_at(level), after.completion_at(level));
        }
        for depth in [1, 2] {
            assert_eq!(before.row_paths_at(depth), after.row_paths_at(depth));
        }
        let outer_rows = if open_source { 1 } else { 2 };
        let outer_key = |key| {
            if open_source {
                Value::UInt(key)
            } else {
                Value::index(key)
            }
        };
        assert_eq!(
            after.row_paths_at(1),
            (0..outer_rows)
                .map(|key| vec![outer_key(key)])
                .collect::<Vec<_>>()
        );
        assert_eq!(
            after.row_paths_at(2),
            (u64::from(sparse)..outer_rows)
                .flat_map(|key| (0..2).map(move |i| vec![outer_key(key), Value::index(i)]))
                .collect::<Vec<_>>()
        );
        let leaf = CurryLevel::new(2);
        assert_eq!(before.values_at(leaf), after.values_at(leaf));
        let values = after.values_at(leaf);
        assert_eq!(
            (0..values.len())
                .map(|i| values.index_at(i))
                .collect::<Vec<_>>(),
            expected.iter().copied().map(Value::int).collect::<Vec<_>>()
        );
    }

    #[rstest::rstest]
    #[case::shared(
        "xs ▷ const ▷ strength_over",
        "(xs ≫ ys) ▷ const ▷ strength_over",
        true
    )]
    #[case::per_row(".1 ▷ strength_over", "(.1 ≫ ys ▷ map) ▷ strength_over", false)]
    fn lookup_prefix_factors_with_either_kind_of_source(
        #[case] before: &str,
        #[case] after: &str,
        #[case] shared: bool,
    ) {
        let collection = data_fun_ty(Type::UIntRange(3), int_ty());
        let xs = Expr::var("xs").with_ty(collection.clone());
        let ys = Expr::var("ys").with_ty(data_fun_ty(int_ty(), int_ty()));
        let input = if shared {
            int_ty()
        } else {
            tuple_ty(vec![int_ty(), collection.clone()])
        };
        let source_ty = fun_ty(input.clone(), collection.clone());
        let source = if shared {
            apply_primitive(xs, Builtin::Const, source_ty)
        } else {
            Expr::proj_index(1).with_ty(source_ty)
        };
        let strength = strength_over(source, &FunKind::Compute);
        let paired = strength.ty.codomain().unwrap();
        let row = paired.codomain().unwrap();
        let inner = Expr::proj_index(1).with_ty(fun_ty(row.clone(), int_ty()));
        let body = compose([inner, ys], fun_ty(row, int_ty()));
        let map = apply_primitive(body, Builtin::Map, fun_ty(paired, collection.clone()));
        let mut term = compose([strength, map], fun_ty(input, collection));

        assert_eq!(symbolic(&term), format!("{before} ≫ (.1 ≫ ys) ▷ map"));
        run(&mut term);
        assert_eq!(symbolic(&term), format!("{after} ≫ .1 ▷ map"));
        crate::ccl::planning::std_checker().check(&term).unwrap();
    }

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
            Expr::lit(Lit::int(2)).with_ty(int_ty()),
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
        crate::ccl::planning::std_checker().check(&term).unwrap();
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
        crate::ccl::planning::std_checker().check(&term).unwrap();
        assert_eq!(symbolic(&term), pruned);
    }

    #[rstest::rstest]
    #[case::sum(
        Builtin::Sum,
        int_ty(),
        "(.1, .0 ≫ sum) ▷ strength_over ≫ (.0, .1) ▷ zip ▷ map"
    )]
    #[case::tuple_min(
        Builtin::Min,
        pair_ty(),
        "(.1, .0 ≫ min) ▷ strength_over ≫ (.0, .1) ▷ zip ▷ map"
    )]
    #[case::sole(
        Builtin::Sole,
        int_ty(),
        "(.1, .0) ▷ strength_over ≫ (.0 ≫ sole, .1) ▷ zip ▷ map"
    )]
    fn outer_part_retains_its_keys(
        #[case] builtin: Builtin,
        #[case] value: Type,
        #[case] expected: &str,
    ) {
        let group = data_fun_ty(Type::UIntRange(2), value.clone());
        let members = data_fun_ty(Type::UIntRange(3), int_ty());
        let outer = tuple_ty(vec![group.clone(), members.clone()]);
        let source = Expr::proj_index(1).with_ty(fun_ty(outer.clone(), members));
        let part = Expr::proj_index(0).with_ty(fun_ty(outer.clone(), group.clone()));
        let strength = crate::ccl::lambda_elim::strength_over_part(source, part, &FunKind::Compute);
        let row = tuple_ty(vec![group.clone(), int_ty()]);
        let aggregate = Expr::compose(vec![
            Expr::proj_index(0).with_ty(fun_ty(row.clone(), group.clone())),
            Expr::builtin(builtin).with_ty(fun_ty(group, value.clone())),
        ])
        .with_ty(fun_ty(row.clone(), value.clone()));
        let member = Expr::proj_index(1).with_ty(fun_ty(row, int_ty()));
        let body = crate::ccl::lambda_elim::zip_pair(aggregate, member, &FunKind::Compute);
        let result = data_fun_ty(Type::UIntRange(3), tuple_ty(vec![value, int_ty()]));
        let map = apply_primitive(
            body,
            Builtin::Map,
            fun_ty(strength.ty.codomain().unwrap(), result.clone()),
        );
        let mut term = Expr::compose(vec![strength, map]).with_ty(fun_ty(outer, result));
        run(&mut term);
        crate::ccl::planning::std_checker().check(&term).unwrap();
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
        let mut ctx = crate::ccl::planning::PlanningCtx::of(crate::ccl::planning::std_checker());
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
}
