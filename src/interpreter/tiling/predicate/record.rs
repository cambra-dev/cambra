//! The two representations of a region of record keys.
use super::{Extent, HashMap, Predicate, RecordTrie, SmolStr, Value};

/// A [`RecordPredicate`] as a checkpoint encodes it. A factorized predicate is its fields in name
/// order, so equal predicates encode to equal bytes: a durable run compares a breaker's copies by
/// their bytes (`crate::interpreter::durability`).
#[derive(serde::Serialize, serde::Deserialize)]
enum RecordPredicateEncoding {
    Factorized(Vec<(SmolStr, Predicate)>),
    Indexed(RecordTrie),
}

impl From<RecordPredicate> for RecordPredicateEncoding {
    fn from(predicate: RecordPredicate) -> Self {
        match predicate {
            RecordPredicate::Factorized(fields) => {
                let mut fields: Vec<_> = fields.into_iter().collect();
                fields.sort_unstable_by(|(a, _), (b, _)| a.cmp(b));
                Self::Factorized(fields)
            }
            RecordPredicate::Indexed(trie) => Self::Indexed(trie),
        }
    }
}

impl From<RecordPredicateEncoding> for RecordPredicate {
    fn from(encoding: RecordPredicateEncoding) -> Self {
        match encoding {
            RecordPredicateEncoding::Factorized(fields) => {
                Self::Factorized(fields.into_iter().collect())
            }
            RecordPredicateEncoding::Indexed(trie) => Self::Indexed(trie),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(into = "RecordPredicateEncoding", from = "RecordPredicateEncoding")]
pub enum RecordPredicate {
    /// Every combination of the admitted field values is present.
    Factorized(HashMap<SmolStr, Predicate>),
    /// Ordered intervals for materialized record keys and indexed set operations.
    Indexed(RecordTrie),
}

impl RecordPredicate {
    pub(super) fn contains(&self, value: &Value) -> bool {
        match (self, value) {
            (Self::Factorized(predicates), Value::Record(fields)) => predicates
                .iter()
                .all(|(name, p)| fields.get(name).is_some_and(|v| p.contains(v))),
            (Self::Indexed(index), _) => index.contains(value),
            _ => false,
        }
    }

    pub(super) fn applicable(&self, extent: &Extent) -> bool {
        match (self, extent) {
            (Self::Factorized(predicates), Extent::Record(fields)) => {
                predicates.len() == fields.len()
                    && predicates
                        .iter()
                        .all(|(name, p)| fields.get(name).is_some_and(|e| p.is_applicable_to(e)))
            }
            (Self::Indexed(index), _) => index.applicable(extent),
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::Tile;

    #[test]
    fn an_index_covering_every_boolean_pair_is_universal() {
        use crate::interpreter::ColumnValue;
        let keys = |x, y| {
            Predicate::from_column_value(&Tile::record(HashMap::from([
                ("x".into(), Tile::Scalar(ColumnValue::Bools(x))),
                ("y".into(), Tile::Scalar(ColumnValue::Bools(y))),
            ])))
        };
        let full = keys(
            vec![false, false, true, true],
            vec![false, true, false, true],
        );
        assert!(matches!(
            full,
            Predicate::Record(RecordPredicate::Indexed(_))
        ));
        assert!(full.is_true());
        assert!(!keys(vec![false, true], vec![true, false]).is_true());
    }

    #[test]
    fn expanding_an_index_produces_disjoint_arms_and_reuses_an_explicit_union() {
        let tile = Tile::record(HashMap::from([
            ("customer".into(), Tile::from_uints(vec![7, 9])),
            ("order".into(), Tile::from_uints(vec![3, 4])),
        ]));
        let indexed = Predicate::from_column_value(&tile);
        let std::borrow::Cow::Owned(products) = indexed.alternatives().unwrap() else {
            panic!("index owns its products");
        };
        let explicit = indexed.structural_region();
        let std::borrow::Cow::Borrowed(arms) = explicit.alternatives().unwrap() else {
            panic!("Or borrows its arms");
        };
        assert_eq!(arms.len(), products.len());
        for customer in [7, 9] {
            for order in [3, 4] {
                let key = Value::Record(HashMap::from([
                    ("customer".into(), Value::UInt(customer)),
                    ("order".into(), Value::UInt(order)),
                ]));
                let present = matches!((customer, order), (7, 3) | (9, 4));
                assert_eq!(
                    arms.iter().filter(|arm| arm.contains(&key)).count(),
                    usize::from(present)
                );
            }
        }
    }

    #[test]
    fn disjoint_products_are_normalized_before_structural_algebra() {
        let p = Predicate::from_column_value(&Tile::record(HashMap::from([
            ("x".into(), Tile::from_uints(vec![1, 2, 3])),
            ("y".into(), Tile::from_uints(vec![7, 9, 7])),
        ])));
        assert_eq!(p.alternatives().unwrap().len(), 3);
        let explicit = p.structural_region();
        assert_eq!(explicit.alternatives().unwrap().len(), 2);
        assert!(super::super::same_region(&p, &explicit));
    }

    #[test]
    fn filling_the_missing_corner_keeps_the_index_and_allows_a_field_split() {
        let keys = |customers, orders| {
            Predicate::from_column_value(&Tile::record(HashMap::from([
                ("customer".into(), Tile::from_uints(customers)),
                ("order".into(), Tile::from_uints(orders)),
            ])))
        };
        let three = keys(vec![7, 7, 9], vec![3, 4, 4]);
        let four = keys(vec![7, 7, 9, 9], vec![3, 4, 4, 3]);
        assert!(matches!(
            three,
            Predicate::Record(RecordPredicate::Indexed(_))
        ));
        assert!(matches!(
            four,
            Predicate::Record(RecordPredicate::Indexed(_))
        ));
        let fields = HashMap::from([("customer".into(), ()), ("order".into(), ())]);
        let product = Predicate::record(four.split_record(&fields));
        assert!(super::super::same_region(&four, &product));
        let missing = Value::Record(HashMap::from([
            ("customer".into(), Value::UInt(9)),
            ("order".into(), Value::UInt(3)),
        ]));
        assert!(!three.contains(&missing));
        assert!(four.contains(&missing));
    }
}
