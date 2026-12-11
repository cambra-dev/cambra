//! Nodes whose children denote a set: the content hash is permutation-invariant over their
//! children, and the differ reports a permutation of them as neither an update nor a move.
//! See `src/ccl/design/diffing.md`, "Order-insensitivity where the language is".

use std::rc::Rc;

use cambra::ccl::content_hash::content_hash;
use cambra::ccl::diff::diff;
use cambra::ccl::{TypedExpr, TypedExprNode};

fn realized(legs: Vec<TypedExpr>) -> TypedExpr {
    TypedExpr::new(TypedExprNode::Realized {
        legs,
        staged: Rc::new(TypedExpr::var("staged")),
    })
}

fn assert_permutation_is_identical(ab: &TypedExpr, ba: &TypedExpr) {
    assert_eq!(content_hash(ab), content_hash(ba));
    let r = diff(ab, ba);
    assert!(r.is_identical(), "a permutation of a set is a no-op");
    assert_eq!(r.moved().count(), 0, "a permutation of a set is not a move");
}

#[test]
fn disjoint_join_operand_permutation_is_identical() {
    let ab = TypedExpr::disjoint_join(vec![TypedExpr::var("a"), TypedExpr::var("b")]);
    let ba = TypedExpr::disjoint_join(vec![TypedExpr::var("b"), TypedExpr::var("a")]);
    assert_permutation_is_identical(&ab, &ba);
}

#[test]
fn realized_leg_permutation_is_identical() {
    let ab = realized(vec![TypedExpr::var("a"), TypedExpr::var("b")]);
    let ba = realized(vec![TypedExpr::var("b"), TypedExpr::var("a")]);
    assert_permutation_is_identical(&ab, &ba);
}
