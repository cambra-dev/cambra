use std::borrow::Cow;
use std::fmt;
use std::mem::take;
use std::ops::Range;

use itertools::Either;

use crate::int::Int;
use crate::view::View;

use super::{RowIndex, column_value::retain_vec, column_view};

/// Storage for a column of integers. A new column uses machine integers while its values fit.
/// A promoted column retains its storage through row removal until it is cleared.
#[derive(Clone)]
pub struct IntColumn(Repr);

#[derive(Clone)]
enum Repr {
    Small(Vec<i64>),
    Exact(Vec<Int>),
}

impl fmt::Debug for IntColumn {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Repr::Small(v) => v.fmt(f),
            Repr::Exact(v) => v.fmt(f),
        }
    }
}

impl PartialEq for IntColumn {
    fn eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (Repr::Small(a), Repr::Small(b)) => a == b,
            (Repr::Exact(a), Repr::Exact(b)) => a == b,
            (Repr::Small(a), Repr::Exact(b)) | (Repr::Exact(b), Repr::Small(a)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| *a == *b)
            }
        }
    }
}

impl Eq for IntColumn {}

impl Default for IntColumn {
    fn default() -> Self {
        Self::small(Vec::new())
    }
}

impl IntColumn {
    pub fn small(values: Vec<i64>) -> Self {
        Self(Repr::Small(values))
    }

    pub fn from_values(values: Vec<Int>) -> Self {
        if values.iter().all(|v| v.as_i64().is_some()) {
            Self::small(values.iter().filter_map(Int::to_i64).collect())
        } else {
            Self(Repr::Exact(values))
        }
    }

    pub fn as_small(&self) -> Option<&[i64]> {
        match &self.0 {
            Repr::Small(values) => Some(values),
            Repr::Exact(_) => None,
        }
    }

    pub fn len(&self) -> usize {
        self.view().len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn get(&self, row: usize) -> Option<Int> {
        match &self.0 {
            Repr::Small(values) => values.get(row).copied().map(Int::small),
            Repr::Exact(values) => values.get(row).cloned(),
        }
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = Int> + '_ {
        self.view().iter()
    }

    pub fn view(&self) -> IntView<'_> {
        match &self.0 {
            Repr::Small(v) => IntView::Small(View::Slice(v)),
            Repr::Exact(v) => IntView::Exact(View::Slice(v)),
        }
    }

    pub(crate) fn reserve(&mut self, additional: usize) {
        match &mut self.0 {
            Repr::Small(v) => v.reserve_exact(additional),
            Repr::Exact(v) => v.reserve_exact(additional),
        }
    }

    pub(crate) fn clear(&mut self) {
        match &mut self.0 {
            Repr::Small(v) => v.clear(),
            Repr::Exact(_) => *self = Self::default(),
        }
    }

    pub(crate) fn retain(&mut self, mask: &[bool]) {
        match &mut self.0 {
            Repr::Small(v) => retain_vec(v, mask),
            Repr::Exact(v) => retain_vec(v, mask),
        }
    }

    pub(crate) fn rotate_suffix(&mut self, at: usize, added: usize) {
        match &mut self.0 {
            Repr::Small(v) => v[at..].rotate_right(added),
            Repr::Exact(v) => v[at..].rotate_right(added),
        }
    }

    pub(crate) fn into_values(self) -> impl ExactSizeIterator<Item = Int> {
        match self.0 {
            Repr::Small(v) => Either::Left(v.into_iter().map(Int::small)),
            Repr::Exact(v) => Either::Right(v.into_iter()),
        }
    }

    pub(crate) fn extend(&mut self, values: impl IntoIterator<Item = Int>) {
        let mut values = values.into_iter();
        match &mut self.0 {
            Repr::Exact(v) => v.extend(values),
            Repr::Small(v) => {
                for value in values.by_ref() {
                    if let Some(n) = value.to_i64() {
                        v.push(n);
                    } else {
                        let mut promoted = Vec::with_capacity(v.len() + 1 + values.size_hint().0);
                        promoted.extend(take(v).into_iter().map(Int::small));
                        promoted.push(value);
                        promoted.extend(values);
                        self.0 = Repr::Exact(promoted);
                        return;
                    }
                }
            }
        }
    }

    pub(crate) fn extend_view(&mut self, view: IntView<'_>) {
        if let (Repr::Small(out), IntView::Small(input)) = (&mut self.0, view) {
            column_view::extend(out, input);
        } else {
            self.extend(view.iter());
        }
    }

    pub(crate) fn append(&mut self, other: Self) {
        match (&mut self.0, other.0) {
            (Repr::Small(out), Repr::Small(mut input)) => out.append(&mut input),
            (Repr::Exact(out), Repr::Exact(mut input)) => out.append(&mut input),
            (Repr::Exact(out), Repr::Small(input)) => out.extend(input.into_iter().map(Int::small)),
            (Repr::Small(_), Repr::Exact(input)) => self.extend(input),
        }
    }

    pub(crate) fn gather(&mut self, view: IntView<'_>, positions: impl Iterator<Item = RowIndex>) {
        if let (Repr::Small(out), IntView::Small(input)) = (&mut self.0, view) {
            column_view::gather(input, positions, out);
        } else {
            self.extend(positions.map(|row| view.get(row)));
        }
    }

    pub(crate) fn scatter<'a>(
        &mut self,
        parts: impl Iterator<Item = (IntView<'a>, &'a [RowIndex])> + Clone,
        len: usize,
    ) {
        if len == 0 {
            return;
        }
        if let Repr::Small(out) = &mut self.0
            && parts.clone().all(|(v, _)| matches!(v, IntView::Small(_)))
        {
            let base = out.len();
            out.resize(base + len, 0);
            for (view, positions) in parts {
                let IntView::Small(view) = view else {
                    unreachable!()
                };
                debug_assert_eq!(view.len(), positions.len());
                for (value, &row) in view.iter().zip(positions) {
                    out[base + row] = *value;
                }
            }
        } else {
            let mut placed = vec![Int::ZERO; len];
            for (view, positions) in parts {
                debug_assert_eq!(view.len(), positions.len());
                for (value, &row) in view.iter().zip(positions) {
                    placed[row] = value;
                }
            }
            self.extend(placed);
        }
    }

    /// Try the machine kernel directly in the destination. On overflow it restores the original
    /// length. The exact kernel appends the same rows and can write in place after promotion.
    pub(crate) fn calculate(
        &mut self,
        len: usize,
        small: Option<impl FnOnce(&mut Vec<i64>) -> bool>,
        exact: impl FnOnce(&mut Vec<Int>),
    ) {
        match &mut self.0 {
            Repr::Exact(out) => exact(out),
            Repr::Small(out) => {
                if let Some(small) = small {
                    if small(out) {
                        return;
                    }
                    let mut promoted = Vec::with_capacity(out.len() + len);
                    promoted.extend(take(out).into_iter().map(Int::small));
                    exact(&mut promoted);
                    self.0 = Repr::Exact(promoted);
                } else {
                    let mut results = Vec::with_capacity(len);
                    exact(&mut results);
                    self.extend(results);
                }
            }
        }
    }

    /// Adds borrowed integers without constructing a column for the input.
    pub(crate) fn sum_values_into<'a>(&mut self, values: impl Iterator<Item = &'a Int>) {
        let mut small = 0i128;
        let mut total = self.view().get(0);
        for n in values {
            if let Some(i) = n.to_i64() {
                small += i128::from(i);
            } else {
                total += n;
            }
        }
        self.replace_single(total + Int::from(small));
    }

    pub(crate) fn sum_range_into(&mut self, values: &Self, range: Range<usize>) {
        match &values.0 {
            Repr::Small(values) => {
                let sum = values[range].iter().map(|&v| i128::from(v)).sum::<i128>();
                if let Repr::Small(acc) = &mut self.0
                    && let Ok(total) = i64::try_from(i128::from(acc[0]) + sum)
                {
                    acc[0] = total;
                    return;
                }
                self.replace_single(self.view().get(0) + Int::from(sum));
            }
            Repr::Exact(values) => {
                let total = values[range]
                    .iter()
                    .fold(self.view().get(0), |acc, v| acc + v);
                self.replace_single(total);
            }
        }
    }

    pub(crate) fn extreme_range_into(&mut self, values: &Self, range: Range<usize>, max: bool) {
        if let (Repr::Small(acc), Repr::Small(values)) = (&mut self.0, &values.0) {
            let values = &values[range];
            let best = if max {
                values.iter().max()
            } else {
                values.iter().min()
            };
            if let Some(&best) = best {
                acc[0] = if max {
                    acc[0].max(best)
                } else {
                    acc[0].min(best)
                };
            }
            return;
        }
        let mut best = Cow::Owned(self.view().get(0));
        for value in values.view().range(range).iter_ref() {
            if (max && value > best) || (!max && value < best) {
                best = value;
            }
        }
        self.replace_single(best.into_owned());
    }

    fn replace_single(&mut self, value: Int) {
        match (&mut self.0, value.to_i64()) {
            (Repr::Small(out), Some(value)) => out[0] = value,
            (Repr::Exact(out), None) => out[0] = value,
            (_, Some(value)) => self.0 = Repr::Small(vec![value]),
            (_, None) => self.0 = Repr::Exact(vec![value]),
        }
    }
}

/// A borrowed region of one integer column. Kernels dispatch on the representation once.
#[derive(Clone, Copy, Debug)]
pub enum IntView<'a> {
    Small(View<'a, i64>),
    Exact(View<'a, Int>),
}

impl<'a> IntView<'a> {
    pub fn repeated(value: &'a Int, len: usize) -> Self {
        match value.as_i64() {
            Some(value) => Self::Small(View::repeated(value, len)),
            None => Self::Exact(View::repeated(value, len)),
        }
    }

    pub fn len(self) -> usize {
        match self {
            Self::Small(v) => v.len(),
            Self::Exact(v) => v.len(),
        }
    }

    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    pub fn get(self, row: RowIndex) -> Int {
        match self {
            Self::Small(v) => Int::small(*v.get(row)),
            Self::Exact(v) => v.get(row).clone(),
        }
    }

    pub fn iter(self) -> impl ExactSizeIterator<Item = Int> + 'a {
        self.iter_ref().map(Cow::into_owned)
    }

    pub(crate) fn iter_ref(self) -> impl ExactSizeIterator<Item = Cow<'a, Int>> + 'a {
        match self {
            Self::Small(v) => Either::Left(v.iter().map(|&n| Cow::Owned(Int::small(n)))),
            Self::Exact(v) => Either::Right(v.iter().map(Cow::Borrowed)),
        }
    }

    pub fn range(self, range: Range<usize>) -> Self {
        match self {
            Self::Small(v) => Self::Small(v.range(range)),
            Self::Exact(v) => Self::Exact(v.range(range)),
        }
    }

    pub(crate) fn select(self, positions: &'a [RowIndex]) -> Option<Self> {
        Some(match self {
            Self::Small(v) => Self::Small(v.select(positions)?),
            Self::Exact(v) => Self::Exact(v.select(positions)?),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::it::alloc_probe::allocations;

    /// A group's exact sum adds each value into one total ([`Int`]'s `+=` on an unshared big
    /// value), so its allocations do not grow with the rows it adds.
    #[test]
    fn an_exact_sum_allocates_independent_of_the_rows_it_adds() {
        let sum_allocations = |rows: usize| {
            let values = IntColumn::from_values(vec![Int::from(1_u64 << 63); rows]);
            let mut total = IntColumn::from_values(vec![Int::ZERO]);
            allocations(|| total.sum_range_into(&values, 0..rows))
        };
        let (few, many) = (sum_allocations(64), sum_allocations(512));
        assert!(
            many < few * 2,
            "adding 64 rows allocated {few} times, 512 rows {many} times"
        );
    }
}
