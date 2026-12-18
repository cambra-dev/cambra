//! The refinements a copy of a record keeps (`docs/chl-spec.md`, "Replacing and appending
//! fields").
//!
//! `r.appending(s)` holds every field of `r` and of `s` unchanged, so the whole-record refinements
//! of both hold of it, restated over its record type ([`appended_refinements`]). `r.replacing(s)`
//! has the receiver's type, which the copy is checked against where coalescing builds it.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::ccl::expr::{Duplicate, Ids};
use crate::ccl::free_names::{self, EVERY_READ};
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::ops::CompareKind;
    use crate::ccl::{BinOpKind, Lit, Occurrence};

    /// `__elem ▷ .𝑙`.
    fn field(label: &str) -> Expr {
        Expr::apply(Expr::var(Name::elem()), Expr::proj_field(label))
    }

    fn refinement(predicate: Expr) -> Refinement {
        Refinement::born(Rc::new(predicate))
    }

    fn labels(read: &[&str]) -> Option<BTreeSet<Label>> {
        Some(read.iter().map(|l| Label::from(*l)).collect())
    }

    #[test]
    fn a_predicate_reading_the_element_through_fields_names_them() {
        let predicate = Expr::binop(
            field("price"),
            BinOpKind::Compare(CompareKind::GreaterOrEq),
            field("cost"),
        );
        assert_eq!(
            fields_read(&refinement(predicate)),
            labels(&["cost", "price"])
        );
    }

    /// `__elem == x` reads the element whole, which no set of fields states.
    #[test]
    fn a_predicate_reading_the_element_whole_names_no_fields() {
        let predicate = Expr::binop(
            Expr::var(Name::elem()),
            BinOpKind::Compare(CompareKind::Equals),
            Expr::var("x"),
        );
        assert_eq!(fields_read(&refinement(predicate)), None);
    }

    /// `__elem.a ▷ (λ __elem → __elem.b > 0)`: the reads below the lambda are its parameter's,
    /// so the predicate reads the element's `a` alone.
    #[test]
    fn a_read_below_a_binder_of_the_elements_name_is_not_the_elements() {
        let inner = Expr::binop(
            field("b"),
            BinOpKind::Compare(CompareKind::Greater),
            Expr::lit(Lit::int(0)),
        );
        let shadowing = Expr::lambda(Name::elem(), Occurrence::mint(), Type::Hole, inner);
        let predicate = Expr::apply(field("a"), shadowing);
        assert_eq!(fields_read(&refinement(predicate)), labels(&["a"]));
    }
}
