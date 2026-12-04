//! An ordered interval decision tree for flat integer record keys. An absent edge
//! rejects the key. An edge at the last field accepts it. Edges are disjoint and
//! sorted, so lookup and binary operations never scan pairs of record arms.
use super::*;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    Int,
    UInt,
}

impl Kind {
    fn bounds(self) -> (i128, i128) {
        match self {
            Self::Int => (i128::from(i64::MIN), i128::from(i64::MAX) + 1),
            // UInt intervals use an open-ended domain in Predicate. Keep its
            // open tail distinct from a closed interval ending at u64::MAX.
            Self::UInt => (0, i128::from(u64::MAX) + 2),
        }
    }

    fn rank(self, value: &Value) -> Option<i128> {
        match (self, value) {
            (Self::UInt, Value::UInt(v)) => Some(i128::from(*v)),
            (Self::Int, Value::Int(v)) => Some(i128::from(*v)),
            _ => None,
        }
    }

    fn value(self, n: i128) -> Value {
        match self {
            Self::Int => Value::Int(n.try_into().unwrap()),
            Self::UInt => Value::UInt(n.try_into().unwrap()),
        }
    }

    fn interval(self, lo: i128, end: i128) -> Interval<Value> {
        if self == Self::UInt && end == self.bounds().1 {
            if lo > i128::from(u64::MAX) {
                Interval::open_unbound(Value::UInt(u64::MAX))
            } else {
                Interval::closed_unbound(self.value(lo))
            }
        } else {
            Interval::closed(self.value(lo), self.value(end - 1))
        }
    }

    fn predicate(self, lo: i128, end: i128) -> Predicate {
        if (lo, end) == self.bounds() {
            return Predicate::True;
        }
        Predicate::intervals(IntervalSet::new(vec![self.interval(lo, end)]))
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
struct Edge {
    lo: i128,
    end: i128,
    child: Node,
}
#[derive(Clone, Debug, Eq, PartialEq)]
enum Node {
    Accept,
    Branch(Branch),
}

// The cached digest rejects unequal children cheaply. A digest collision still
// checks all edges, so it cannot change the represented region.
#[derive(Clone, Debug)]
struct Branch {
    digest: u64,
    edges: Arc<[Edge]>,
}

impl PartialEq for Branch {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.edges, &other.edges)
            || self.digest == other.digest && self.edges == other.edges
    }
}
impl Eq for Branch {}
impl std::ops::Deref for Branch {
    type Target = [Edge];
    fn deref(&self) -> &[Edge] {
        &self.edges
    }
}
impl From<Vec<Edge>> for Branch {
    fn from(edges: Vec<Edge>) -> Self {
        let mut hash = std::collections::hash_map::DefaultHasher::new();
        edges.hash(&mut hash);
        Self {
            digest: hash.finish(),
            edges: edges.into(),
        }
    }
}
impl Hash for Node {
    fn hash<H: Hasher>(&self, h: &mut H) {
        match self {
            Node::Accept => 0u8.hash(h),
            Node::Branch(branch) => branch.digest.hash(h),
        }
    }
}

fn add(edges: &mut Vec<Edge>, lo: i128, end: i128, child: Node) {
    if let Some(last) = edges.last_mut()
        && last.end == lo
        && last.child == child
    {
        last.end = end;
    } else {
        edges.push(Edge { lo, end, child });
    }
}

#[derive(Clone, Copy)]
pub(super) enum Op {
    Join,
    Meet,
    Minus,
}

impl Op {
    // At each breakpoint, the active children are constant up to the next
    // start or end on either side. An uncovered side needs no recursion.
    fn apply(self, left: Option<&Node>, right: Option<&Node>) -> Option<Node> {
        match (left, right) {
            (None, r) => r.filter(|_| matches!(self, Self::Join)).cloned(),
            (l, None) => l.filter(|_| !matches!(self, Self::Meet)).cloned(),
            (Some(l), Some(r)) if l == r => (!matches!(self, Self::Minus)).then(|| l.clone()),
            (Some(Node::Branch(a)), Some(Node::Branch(b))) => {
                let (mut a, mut b) = (&a[..], &b[..]);
                let mut pos = a[0].lo.min(b[0].lo);
                let mut edges = Vec::new();
                loop {
                    if a.first().is_some_and(|e| e.end <= pos) {
                        a = &a[1..];
                    }
                    if b.first().is_some_and(|e| e.end <= pos) {
                        b = &b[1..];
                    }
                    let segment = |slice: &[Edge]| {
                        slice.first().map(|e| if pos < e.lo { e.lo } else { e.end })
                    };
                    let Some(end) = segment(a).into_iter().chain(segment(b)).min() else {
                        break;
                    };
                    let at = |e: &&Edge| e.lo <= pos;
                    if let Some(child) = self.apply(
                        a.first().filter(at).map(|e| &e.child),
                        b.first().filter(at).map(|e| &e.child),
                    ) {
                        add(&mut edges, pos, end, child);
                    }
                    pos = end;
                }
                (!edges.is_empty()).then(|| Node::Branch(edges.into()))
            }
            _ => unreachable!("one field order fixes the depth of both operands"),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecordTrie {
    fields: Arc<[(SmolStr, Kind)]>,
    root: Node,
}

impl RecordTrie {
    // A record box can omit the type of an unrestricted field. Collect the
    // missing types from its peers, or leave this union to the general form.
    pub(super) fn boxes(arms: &[Predicate]) -> Option<Predicate> {
        if arms.len() < 2 {
            return None;
        }
        let Predicate::Record(RecordPredicate::Product(first)) = &arms[0] else {
            return None;
        };
        let names = crate::interpreter::fields_in_order(first.keys());
        let schema = names
            .into_iter()
            .map(|name| {
                let kind = arms.iter().find_map(|arm| {
                    let Predicate::Record(RecordPredicate::Product(fields)) = arm else {
                        return None;
                    };
                    let Predicate::Intervals(set) = fields.get(name)? else {
                        return None;
                    };
                    match sample(set)? {
                        Value::UInt(_) => Some(Kind::UInt),
                        Value::Int(_) => Some(Kind::Int),
                        _ => None,
                    }
                })?;
                Some((name.clone(), kind))
            })
            .collect::<Option<Vec<_>>>()?;
        let mut trie = Self {
            fields: schema.into(),
            root: Node::Accept,
        };
        // Balance the reductions: adding one box at a time would walk the
        // accumulated tree for every new box.
        fn build(trie: &RecordTrie, boxes: &[Predicate]) -> Option<Option<Node>> {
            if let [one] = boxes {
                return trie.encode(one);
            }
            let (left, right) = boxes.split_at(boxes.len() / 2);
            Some(Op::Join.apply(build(trie, left)?.as_ref(), build(trie, right)?.as_ref()))
        }
        let Some(root) = build(&trie, arms)? else {
            return Some(Predicate::False);
        };
        trie.root = root;
        Some(trie.finish())
    }

    /// Enumerate products only for operators which change record field order
    /// or split the fields into distinct collection levels.
    pub(crate) fn products(&self) -> Vec<Predicate> {
        fn walk(
            fields: &[(SmolStr, Kind)],
            node: &Node,
            path: &mut HashMap<SmolStr, Predicate>,
            out: &mut Vec<Predicate>,
        ) {
            let Node::Branch(edges) = node else {
                out.push(Predicate::record(path.clone()));
                return;
            };
            let ((name, kind), rest) = fields.split_first().unwrap();
            for e in edges.iter() {
                path.insert(name.clone(), kind.predicate(e.lo, e.end));
                walk(rest, &e.child, path, out);
            }
            path.remove(name);
        }
        let mut out = Vec::new();
        walk(&self.fields, &self.root, &mut HashMap::new(), &mut out);
        out
    }

    pub(super) fn column(fields: &HashMap<SmolStr, Tile>, n: usize) -> Option<Predicate> {
        let names = crate::interpreter::fields_in_order(fields.keys());
        let schema = names
            .iter()
            .map(|&name| {
                let kind = match &fields[name] {
                    Tile::Scalar(ColumnValue::Ints(v)) if v.len() == n => Kind::Int,
                    Tile::Scalar(ColumnValue::UInts(v)) if v.len() == n => Kind::UInt,
                    _ => return None,
                };
                Some((name.clone(), kind))
            })
            .collect::<Option<Vec<_>>>()?;
        let columns: Vec<_> = names.into_iter().map(|name| &fields[name]).collect();
        let rank = |depth: usize, row: usize| match columns[depth] {
            Tile::Scalar(ColumnValue::Ints(v)) => i128::from(v[row]),
            Tile::Scalar(ColumnValue::UInts(v)) => i128::from(v[row]),
            _ => unreachable!(),
        };
        let mut order: Vec<_> = (0..n).collect();
        order.sort_unstable_by(|a, b| {
            (0..schema.len())
                .map(|d| rank(d, *a).cmp(&rank(d, *b)))
                .find(|o| !o.is_eq())
                .unwrap_or(Ordering::Equal)
        });
        fn build(
            order: &[usize],
            depth: usize,
            width: usize,
            rank: &impl Fn(usize, usize) -> i128,
        ) -> Node {
            if depth == width {
                return Node::Accept;
            }
            let mut edges = Vec::new();
            for run in order.chunk_by(|a, b| rank(depth, *a) == rank(depth, *b)) {
                let key = rank(depth, run[0]);
                add(&mut edges, key, key + 1, build(run, depth + 1, width, rank));
            }
            Node::Branch(edges.into())
        }
        let root = build(&order, 0, schema.len(), &rank);
        Some(
            Self {
                fields: schema.into(),
                root,
            }
            .finish(),
        )
    }

    fn finish(self) -> Predicate {
        Predicate::Record(RecordPredicate::from_index(self))
    }

    // Keep an ordinary product when the decision at every level is independent
    // of the chosen edge. Existing consumers can still split that product.
    pub(super) fn independent_fields(&self) -> Option<HashMap<SmolStr, Predicate>> {
        let mut node = &self.root;
        let mut product = Vec::new();
        for (_, kind) in self.fields.iter() {
            let Node::Branch(edges) = node else {
                unreachable!()
            };
            if edges[1..].iter().any(|e| e.child != edges[0].child) {
                return None;
            }
            product.push((*kind, edges));
            node = &edges[0].child;
        }
        Some(
            self.fields
                .iter()
                .zip(product)
                .map(|((name, _), (kind, edges))| {
                    let field = if edges.len() == 1 {
                        kind.predicate(edges[0].lo, edges[0].end)
                    } else {
                        Predicate::intervals(IntervalSet::new(
                            edges.iter().map(|e| kind.interval(e.lo, e.end)).collect(),
                        ))
                    };
                    (name.clone(), field)
                })
                .collect(),
        )
    }

    fn encode(&self, pred: &Predicate) -> Option<Option<Node>> {
        if let Predicate::Record(RecordPredicate::Indexed(other)) = pred {
            return (self.fields == other.fields).then(|| Some(other.root.clone()));
        }
        if pred == &Predicate::False {
            return Some(None);
        }
        if let Predicate::Or(arms) = pred {
            let mut root = None;
            for arm in arms {
                root = Op::Join.apply(root.as_ref(), self.encode(arm)?.as_ref());
            }
            return Some(root);
        }
        let record = match pred {
            Predicate::True => None,
            Predicate::Record(RecordPredicate::Product(fields))
                if fields.len() == self.fields.len() =>
            {
                Some(fields)
            }
            _ => return None,
        };
        let mut child = Node::Accept;
        for (name, kind) in self.fields.iter().rev() {
            let field = match record {
                Some(r) => r.get(name)?,
                None => &Predicate::True,
            };
            let (min, limit) = kind.bounds();
            let edges = match field {
                Predicate::True => vec![Edge {
                    lo: min,
                    end: limit,
                    child,
                }],
                Predicate::False => return Some(None),
                Predicate::Intervals(set) => {
                    let mut edges = Vec::new();
                    for iv in set.intervals() {
                        let lo = match iv.left() {
                            Some(b) => kind.rank(b.value())? + i128::from(b.is_open()),
                            None => min,
                        };
                        let end = match iv.right() {
                            Some(b) => kind.rank(b.value())? + i128::from(!b.is_open()),
                            None => limit,
                        };
                        if lo < end {
                            add(&mut edges, lo, end, child.clone());
                        }
                    }
                    if edges.is_empty() {
                        return Some(None);
                    }
                    edges
                }
                _ => return None,
            };
            child = Node::Branch(edges.into());
        }
        Some(Some(child))
    }

    pub(super) fn apply(&self, left: &Predicate, right: &Predicate, op: Op) -> Option<Predicate> {
        let result = op.apply(self.encode(left)?.as_ref(), self.encode(right)?.as_ref());
        Some(result.map_or(Predicate::False, |root| {
            Self {
                fields: self.fields.clone(),
                root,
            }
            .finish()
        }))
    }

    pub(super) fn contains(&self, value: &Value) -> bool {
        let Value::Record(values) = value else {
            return false;
        };
        let mut node = &self.root;
        for (name, kind) in self.fields.iter() {
            let Some(key) = values.get(name).and_then(|v| kind.rank(v)) else {
                return false;
            };
            let Node::Branch(edges) = node else {
                unreachable!()
            };
            let Some(e) = edges
                .get(edges.partition_point(|e| e.end <= key))
                .filter(|e| e.lo <= key)
            else {
                return false;
            };
            node = &e.child;
        }
        true
    }

    pub(super) fn applicable(&self, extent: &Extent) -> bool {
        let Extent::Record(fields) = extent else {
            return false;
        };
        fields.len() == self.fields.len()
            && self.fields.iter().all(|(name, kind)| {
                fields
                    .get(name)
                    .is_some_and(|e| Predicate::point(kind.value(0)).is_applicable_to(e))
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn rect(lo: u64, hi: u64, a: u64, b: u64) -> Predicate {
        let span = |x, y| {
            Predicate::intervals(IntervalSet::new(vec![Interval::closed(
                Value::UInt(x),
                Value::UInt(y),
            )]))
        };
        Predicate::normalized_record(HashMap::from([
            ("x".into(), span(lo, hi)),
            ("y".into(), span(a, b)),
        ]))
    }

    #[test]
    fn expanding_uint_edges_preserves_finite_and_open_upper_bounds() {
        let kind = Kind::UInt;
        let max = i128::from(u64::MAX);
        for (lo, end, interval) in [
            (
                3,
                max + 1,
                Interval::closed(Value::UInt(3), Value::UInt(u64::MAX)),
            ),
            (3, max + 2, Interval::closed_unbound(Value::UInt(3))),
            (
                max + 1,
                max + 2,
                Interval::open_unbound(Value::UInt(u64::MAX)),
            ),
        ] {
            assert_eq!(kind.interval(lo, end), interval);
        }
    }

    #[test]
    fn overlapping_boxes_and_their_points_have_one_spelling() {
        let boxes = [rect(0, 4, 0, 2), rect(1, 3, 2, 4), rect(2, 5, 1, 1)];
        let union = Predicate::union_all(boxes.to_vec());
        assert!(matches!(
            union,
            Predicate::Record(RecordPredicate::Indexed(_))
        ));
        assert_eq!(
            union,
            Predicate::union_all(boxes.iter().rev().cloned().collect())
        );
        let mut xs = vec![];
        let mut ys = vec![];
        let cut = rect(2, 4, 2, 3);
        let clipped = union.minus(&cut);
        let overlap = union.intersect(&cut);
        for x in 0..=6 {
            for y in 0..=6 {
                let key = Value::Record(HashMap::from([
                    ("x".into(), Value::UInt(x)),
                    ("y".into(), Value::UInt(y)),
                ]));
                let inside = boxes.iter().any(|b| b.contains(&key));
                if inside {
                    xs.push(x);
                    ys.push(y);
                }
                assert_eq!(union.contains(&key), inside);
                assert_eq!(clipped.contains(&key), inside && !cut.contains(&key));
                assert_eq!(overlap.contains(&key), inside && cut.contains(&key));
                assert_eq!(Predicate::True.minus(&union).contains(&key), !inside);
            }
        }
        let points = Tile::record(HashMap::from([
            ("x".into(), Tile::from_uints(xs)),
            ("y".into(), Tile::from_uints(ys)),
        ]));
        assert_eq!(union, Predicate::from_column_value(&points));
        assert_eq!(union, clipped.union(&overlap));
    }

    #[test]
    fn staggered_rectangles_split_leading_ranges_and_keep_the_suffix_holes() {
        // Each added rectangle contributes a separate suffix point. In the middle
        // all of those points coexist, which is the unfavorable interval order.
        for n in [8, 16, 32, 64] {
            let boxes = (0..n).map(|i| rect(i, i + n - 1, 2 * i, 2 * i)).collect();
            let Predicate::Record(RecordPredicate::Indexed(trie)) = Predicate::union_all(boxes)
            else {
                panic!("staggered boxes are correlated");
            };
            fn entries(node: &Node) -> usize {
                match node {
                    Node::Accept => 0,
                    Node::Branch(e) => {
                        e.len() + e.iter().map(|edge| entries(&edge.child)).sum::<usize>()
                    }
                }
            }
            assert_eq!(entries(&trie.root), (n * n + 2 * n - 1) as usize);
        }
    }
}
