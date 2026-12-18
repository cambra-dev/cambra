//! The values a scalar key of a domain takes.

use intervalsets::Interval;
use smol_str::SmolStr;
use std::sync::PoisonError;

use crate::{
    ccl::BaseType,
    interpreter::{Extent, Value},
};

/// The values a scalar key of a domain takes. A region of the domain is canonical against them:
/// a region holding every one of them is `True`, and a complement is taken within them.
///
/// The domain's extent supplies the range ([`KeyRange::of`]). A key's value does not: a value's
/// variant says how the value is held, and two domains can hold their keys alike while ranging
/// over different values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum KeyRange {
    Bool,
    Int,
    UInt,
    Text,
    /// A materialized collection, held as a [`Value::Function`] and ordered as [`Value`] orders
    /// it. Every collection of the domain's shape is a key.
    Collection,
}

impl KeyRange {
    /// The range of the scalar domain `extent`. A source's domain ranges as each of its keys
    /// does ([`element_extent`](crate::interpreter::DataSourceDomainExtentImpl::element_extent)).
    ///
    /// # Panics
    ///
    /// Where `extent` is no scalar domain. A record's or union's keys range per field or arm, and
    /// `Unit`'s one key is every key, which needs no range.
    pub fn of(extent: &Extent) -> KeyRange {
        Self::try_of(extent).unwrap_or_else(|| panic!("no scalar key ranges over {extent:?}"))
    }

    /// [`of`](Self::of), or `None` where `extent` is no scalar domain.
    pub(crate) fn try_of(extent: &Extent) -> Option<KeyRange> {
        Some(match extent {
            Extent::Base(BaseType::Bool) => Self::Bool,
            Extent::Base(BaseType::Int) => Self::Int,
            Extent::Base(BaseType::UInt) | Extent::UIntRange(_) => Self::UInt,
            Extent::Base(BaseType::String) => Self::Text,
            Extent::Function { .. } => Self::Collection,
            Extent::DataSourceDomain(source) => {
                return Self::try_of(
                    &source
                        .read()
                        .unwrap_or_else(PoisonError::into_inner)
                        .element_extent(),
                );
            }
            Extent::Restricted { base, .. } => return Self::try_of(base),
            Extent::Base(BaseType::Unit) | Extent::Record(_) | Extent::Union(_) => return None,
        })
    }

    /// Every value of the range, as one interval.
    pub(crate) fn bounds(self) -> Interval<Value> {
        match self {
            Self::Bool => Interval::closed(Value::Bool(false), Value::Bool(true)),
            Self::Int => Interval::unbounded(),
            Self::UInt => Interval::closed_unbound(Value::UInt(0)),
            Self::Text => Interval::closed_unbound(Value::String(SmolStr::default())),
            Self::Collection => Interval::unbounded(),
        }
    }

    /// Whether `value` is held as a value of this range.
    pub(crate) fn holds(self, value: &Value) -> bool {
        matches!(
            (self, value),
            (Self::Bool, Value::Bool(_))
                | (Self::Int, Value::Int(_))
                | (Self::UInt, Value::UInt(_))
                | (Self::Text, Value::String(_))
                | (Self::Collection, Value::Function(_))
        )
    }
}
