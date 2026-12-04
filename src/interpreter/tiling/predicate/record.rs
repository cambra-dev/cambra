//! The two representations of a region of record keys.
use super::{Extent, HashMap, Predicate, RecordTrie, SmolStr, Value};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RecordPredicate {
    /// Every combination of the admitted field values is present.
    Product(HashMap<SmolStr, Predicate>),
    /// Later field choices depend on earlier ones.
    Indexed(RecordTrie),
}

impl RecordPredicate {
    pub(super) fn from_index(index: RecordTrie) -> Self {
        match index.independent_fields() {
            Some(fields) => Self::Product(fields),
            None => Self::Indexed(index),
        }
    }

    pub(super) fn contains(&self, value: &Value) -> bool {
        match (self, value) {
            (Self::Product(predicates), Value::Record(fields)) => predicates
                .iter()
                .all(|(name, p)| fields.get(name).is_some_and(|v| p.contains(v))),
            (Self::Indexed(index), _) => index.contains(value),
            _ => false,
        }
    }

    pub(super) fn applicable(&self, extent: &Extent) -> bool {
        match (self, extent) {
            (Self::Product(predicates), Extent::Record(fields)) => {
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
    fn filling_the_missing_corner_makes_the_two_fields_independent() {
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
            Predicate::Record(RecordPredicate::Product(_))
        ));
        let missing = Value::Record(HashMap::from([
            ("customer".into(), Value::UInt(9)),
            ("order".into(), Value::UInt(3)),
        ]));
        assert!(!three.contains(&missing));
        assert!(four.contains(&missing));
    }
}
