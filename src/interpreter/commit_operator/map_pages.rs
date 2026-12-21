//! Published map roots share immutable pages with the moving base. A store can
//! keep writing without locking a reader or copying every binding.
use super::*;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::Arc;
type Page = HashMap<Value, Value>;
type Branch = Vec<Arc<Page>>;

#[derive(Clone, Debug)]
pub(crate) struct MapRoot {
    branches: Arc<Vec<Arc<Branch>>>,
    count: usize,
}
use crate::interpreter::FuncBinding;
impl PartialEq for MapRoot {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.branches, &other.branches)
            || self.count == other.count && self.iter().all(|(k, v)| other.get(k) == Some(v))
    }
}
impl Eq for MapRoot {}
impl From<Vec<FuncBinding>> for MapRoot {
    fn from(rows: Vec<FuncBinding>) -> Self {
        rows.into_iter().map(|b| (b.input, b.output)).collect()
    }
}
impl From<MapRoot> for Vec<FuncBinding> {
    fn from(map: MapRoot) -> Self {
        map.bindings()
    }
}
impl FromIterator<(Value, Value)> for MapRoot {
    fn from_iter<I: IntoIterator<Item = (Value, Value)>>(it: I) -> Self {
        let it = it.into_iter();
        let mut map = Self::empty(it.size_hint().0);
        for (k, v) in it {
            assert!(
                map.insert(k, v).is_none(),
                "a transaction map has one binding per input"
            );
        }
        map
    }
}
#[cfg(test)]
#[cfg(not(debug_assertions))]
thread_local! {
    pub(super) static MATERIALIZATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl MapRoot {
    pub(super) fn bindings(&self) -> Vec<FuncBinding> {
        #[cfg(all(test, not(debug_assertions)))]
        MATERIALIZATIONS.set(MATERIALIZATIONS.get() + 1);
        self.iter()
            .map(|(input, output)| FuncBinding {
                input: input.clone(),
                output: output.clone(),
            })
            .collect()
    }
    pub(crate) fn value(&self) -> Value {
        ordered_map(Value::Function(self.bindings()))
    }
    #[cfg(test)]
    pub(super) fn shares_root(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.branches, &other.branches)
    }
    fn empty(n: usize) -> Self {
        let width = (n.div_ceil(32).next_power_of_two().ilog2().div_ceil(2)).min(12);
        let side = 1usize << width;
        let empty = Arc::new(Page::new());
        let branch = Arc::new(vec![empty; side]);
        Self {
            branches: Arc::new(vec![branch; side]),
            count: 0,
        }
    }
    pub(super) fn len(&self) -> usize {
        self.count
    }
    pub(super) fn iter(&self) -> impl Iterator<Item = (&Value, &Value)> {
        self.branches
            .iter()
            .flat_map(|b| b.iter())
            .flat_map(|p| p.iter())
    }
    fn path(&self, k: &Value) -> (usize, usize) {
        let mut h = DefaultHasher::new();
        k.hash(&mut h);
        let bits = h.finish();
        let mask = self.branches.len() - 1;
        (bits as usize & mask, (bits >> 32) as usize & mask)
    }
    pub(crate) fn get(&self, k: &Value) -> Option<&Value> {
        let (i, j) = self.path(k);
        self.branches[i][j].get(k)
    }
    /// The root after a point edit inside a decision. Later reads of this value see the
    /// edit. Other uses of the snapshot keep the original pages.
    pub(crate) fn edited(&self, key: Value, value: Option<Value>) -> Self {
        let mut next = self.clone();
        match value {
            Some(value) => {
                next.insert(key, value);
            }
            None => {
                next.remove(&key);
            }
        }
        next
    }
    fn page_mut(&mut self, k: &Value) -> &mut Page {
        let (i, j) = self.path(k);
        let b = Arc::make_mut(&mut self.branches);
        let pages = Arc::make_mut(&mut b[i]);
        Arc::make_mut(&mut pages[j])
    }
    pub(super) fn insert(&mut self, k: Value, v: Value) -> Option<Value> {
        let prev = self.page_mut(&k).insert(k, v);
        self.count += usize::from(prev.is_none());
        // Small seeds can grow into large maps. Repartition only when the
        // average page exceeds twice the target occupancy.
        if self.len() > self.branches.len().pow(2) * 64 && self.branches.len() < 4096 {
            let mut larger = Self::empty(self.count);
            for (key, value) in self.iter() {
                larger.insert(key.clone(), value.clone());
            }
            *self = larger;
        }
        prev
    }
    pub(super) fn remove(&mut self, k: &Value) -> Option<Value> {
        let prev = self.page_mut(k).remove(k);
        self.count -= usize::from(prev.is_some());
        prev
    }
    pub(super) fn apply(&mut self, change: &Change) {
        match change {
            Change::Replace(Value::Function(rows)) => *self = Self::from(rows.clone()),
            Change::Entries(edits) => self.apply_entries(edits, |_, _, _| {}),
            _ => unreachable!("a transaction map receives map changes"),
        }
    }

    /// A composed edit has one binding per touched key. Return the displaced value
    /// directly from the mutation, so publishing a transition needs no second root.
    pub(super) fn apply_entries(
        &mut self,
        edits: &indexmap::IndexMap<Value, Change>,
        mut visit: impl FnMut(&Value, Option<&Value>, &Self),
    ) {
        for (key, change) in edits {
            let previous = match change {
                Change::Remove => self.remove(key),
                Change::Replace(value) => self.insert(key.clone(), value.clone()),
                _ => {
                    let next = change
                        .clone()
                        .apply(self.get(key).cloned())
                        .expect("a nested map edit has a parent");
                    self.insert(key.clone(), next)
                }
            };
            visit(key, previous.as_ref(), self);
        }
    }
}

/// A whole-value fold starts from the base. Point reads use the immutable
/// version at this publication, even while a later checkpoint is pending.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct MapSeed {
    pub(crate) base: MapRoot,
    pub(crate) current: MapRoot,
}
impl MapSeed {
    pub(crate) fn value(&self) -> Value {
        self.base.value()
    }
}
