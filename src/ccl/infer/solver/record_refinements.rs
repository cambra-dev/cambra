//! The refinements a copy of a record keeps (`docs/chl-spec.md`, "Replacing and appending
//! fields").
//!
//! `r.appending(s)` holds every field of `r` and of `s` unchanged, so the whole-record refinements
//! of both hold of it, restated over its record type ([`appended_refinements`]). `r.replacing(s)`
//! has the receiver's type, so the receiver's whole-record refinements are checked of the copy at
//! the call ([`replaced_copy`]).

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::ccl::expr::{Duplicate, Ids};
use crate::ccl::free_names::{self, EVERY_READ};
use crate::ccl::infer::solver::Solver;
use crate::ccl::infer::solver::smt::ScopeEnv;
use crate::ccl::scope::{ScopedItem, for_each_scoped_item};
use crate::ccl::{Expr, Label, Name, ProjKey, Refinement, RefinementSet, Type, TypedExprNode};

/// The labels of the element's fields that `refinement` reads, or `None` when it reads the
/// element other than through one of its fields: whole, or from a type inside the predicate.
pub(super) fn fields_read(refinement: &Refinement) -> Option<BTreeSet<Label>> {
    let mut read = BTreeSet::new();
    let through_fields = field_reads(&refinement.predicate, &mut read);
    let every = free_names::count(&Name::elem(), &refinement.predicate, EVERY_READ);
    (through_fields == every).then_some(read)
}

/// The whole-record refinements of the receiver `a` and of the argument `b`, restated over
/// `r.appending(s)`'s record type `both`. The error is the record with a refinement that reads the
/// element other than through its fields ([`fields_read`]): over `both`, which has fields that
/// record lacks, such a predicate states something other than what it states of the record.
///
/// A field of `a` that `both` leaves out is one `s` also names, which the call is refused for
/// unless the join of the receivers lacks it ([`super::traits`]'s `copy_records`). A refinement
/// reading it is left out, which only widens the bound on `Output`.
pub(super) fn appended_refinements<'a>(
    a: &'a Type,
    b: &'a Type,
    both: &Type,
) -> Result<RefinementSet, &'a Type> {
    let Type::Record(fields) = both else {
        unreachable!("the record rule copies records, got {both}")
    };
    let mut refinements = RefinementSet::new();
    for record in [a, b] {
        for refinement in record.refinements() {
            let read = fields_read(refinement).ok_or(record)?;
            if read.iter().all(|l| fields.iter().any(|(f, _)| f == l)) {
                refinements.insert(restate(refinement, both));
            }
        }
    }
    Ok(refinements)
}

/// What `r.replacing(s)` checks for the copy to keep the receiver's type `receiver`, given the
/// argument's type `argument`: `Some((copy, scope))`, to be checked as `copy <: receiver` in
/// `scope`, or `None` when no whole-record refinement of `receiver` reads a field of `argument`,
/// since the copy holds the receiver's value at every field such a refinement reads.
///
/// `scope` binds a name `r` at `receiver` and a name `s` at `argument`. `copy` is the copy's
/// record type with each field refined to equal its read: `{𝑇 | __elem == s.𝑙}` for a field of
/// `argument`, `{𝑇 | __elem == r.𝑙}` for a field kept from `receiver`. A query reads a field of
/// `copy` through those equalities, so the receiver's refinements are assumed of the fields the
/// copy keeps, and the argument's of the fields it replaces.
pub(super) fn replaced_copy(receiver: &Type, argument: &Type) -> Option<(Type, CopyScope)> {
    let (Type::Record(old), Type::Record(new)) =
        (receiver.peel_refinements(), argument.peel_refinements())
    else {
        unreachable!("the record rule copies records, got {receiver} and {argument}")
    };
    let reads_replaced = |refinement: &Refinement| {
        fields_read(refinement).is_none_or(|read| new.iter().any(|(label, _)| read.contains(label)))
    };
    if !receiver.refinements().iter().any(reads_replaced) {
        return None;
    }
    let scope = CopyScope {
        receiver: (Name::fresh("__copied"), receiver.clone()),
        argument: (Name::fresh("__copying"), argument.clone()),
    };
    let fields = old
        .iter()
        .map(|(label, field)| {
            let (from, record, field) = match new.iter().find(|(l, _)| l == label) {
                Some((_, replaced)) => (&scope.argument.0, argument, replaced),
                None => (&scope.receiver.0, receiver, field),
            };
            let read = Expr::throwaway(TypedExprNode::Apply {
                function: Box::new(
                    Expr::throwaway(TypedExprNode::Proj(ProjKey::Field(label.clone())))
                        .with_ty(Type::fun(record.clone(), field.clone())),
                ),
                argument: Box::new(
                    Expr::throwaway(TypedExprNode::Var(from.clone())).with_ty(record.clone()),
                ),
            })
            .with_ty(field.peel_refinements().clone());
            let equal = crate::ccl::infer::solver::smt::equal_to(&read);
            (label.clone(), Type::refined_one(field.clone(), equal))
        })
        .collect();
    Some((Type::Record(fields), scope))
}

/// The scope [`replaced_copy`]'s check runs in: the receiver and the argument, each bound at its
/// type, and nothing else. A field type naming a binder of the call's scope is therefore read
/// with nothing known of that binder.
pub(super) struct CopyScope {
    receiver: (Name, Type),
    argument: (Name, Type),
}

impl ScopeEnv for CopyScope {
    fn binder_type(&self, _solver: &mut Solver, name: &Name) -> Option<Type> {
        [&self.receiver, &self.argument]
            .into_iter()
            .find(|(bound, _)| bound == name)
            .map(|(_, ty)| ty.clone())
    }
    fn is_skip_smt(&self) -> bool {
        false
    }
}

/// `refinement` with every read of the element typed from `base`, recorded as a copy of the
/// predicate, which the program's types keep.
fn restate(refinement: &Refinement, base: &Type) -> Refinement {
    let _g = crate::ccl::provenance::enter(
        refinement.predicate.node_id(),
        "infer.record_copy_refinement",
        crate::ccl::provenance::Nature::Machinery,
    );
    let mut predicate = refinement.predicate.copied(Ids::Fresh);
    crate::ccl::ccl_utils::type_element_reads_from_base(&mut predicate, base);
    Refinement::born(Rc::new(predicate))
}

/// Count the reads `__elem ▷ .𝑙` in `expr`, adding each `𝑙` to `read`. The walk stays in the
/// term: a read from a type the term holds is not one of these.
fn field_reads(expr: &Expr, read: &mut BTreeSet<Label>) -> usize {
    if let TypedExprNode::Apply { function, argument } = &expr.node
        && matches!(&argument.node, TypedExprNode::Var(n) if n.is_elem())
        && let TypedExprNode::Proj(ProjKey::Field(label)) = &function.node
    {
        read.insert(label.clone());
        return 1;
    }
    // A binder of the element's name makes the reads below it another variable's, as
    // `type_element_reads_from_base` reads them.
    let mut count = 0;
    for_each_scoped_item(expr, &mut |item| {
        if let ScopedItem::Child { expr, binders } = item
            && !binders.shadows(&Name::elem())
        {
            count += field_reads(expr, read);
        }
    });
    count
}
