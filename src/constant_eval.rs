//! Outcomes and result limits shared by compile-time scalar evaluation.

pub(crate) const MAX_FOLDED_BYTES: usize = 64 * 1024;
pub(crate) const MAX_FOLDED_INT_BITS: u64 = 8 * MAX_FOLDED_BYTES as u64;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ConstEvalError {
    Undefined,
    Budget,
}

impl ConstEvalError {
    pub(crate) fn check_size(fits: bool) -> Result<(), Self> {
        if fits { Ok(()) } else { Err(Self::Budget) }
    }

    pub(crate) fn explanation(self) -> &'static str {
        match self {
            Self::Undefined => "has no value",
            Self::Budget => "is too large to compute at compile time",
        }
    }
}
