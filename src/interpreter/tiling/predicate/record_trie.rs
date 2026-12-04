//! An ordered interval decision tree for flat ordered record keys. An absent edge
//! rejects the key. An edge at the last field accepts it. Edges are disjoint and
//! sorted, so lookup and binary operations never scan pairs of record arms.
use super::*;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    Bool,
    Int,
    UInt,
    Text,
}

/// A boundary between admitted and excluded values. A string point has a
/// distinct before and after cut, so no lexicographic successor is required.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
enum Cut {
    Bool(bool),
    Int(i64),
    UInt(u64),
    // UInt predicates distinguish a finite interval ending at MAX from an
    // open-ended one. This boundary comes after every materializable UInt.
    AfterUIntMax,
    Text(SmolStr, bool),
    End,
}

impl Kind {
    fn bounds(self) -> (Cut, Cut) {
        let start = match self {
            Self::Bool => Cut::Bool(false),
            Self::Int => Cut::Int(i64::MIN),
            Self::UInt => Cut::UInt(0),
            Self::Text => Cut::Text(SmolStr::default(), false),
        };
        (start, Cut::End)
    }

    fn cut(self, value: &Value, after: bool) -> Option<Cut> {
        Some(match (self, value) {
            (Self::Bool, Value::Bool(v)) => match (*v, after) {
                (true, true) => Cut::End,
                _ => Cut::Bool(*v || after),
            },
            (Self::Int, Value::Int(v)) if after => v.checked_add(1).map_or(Cut::End, Cut::Int),
            (Self::Int, Value::Int(v)) => Cut::Int(*v),
            (Self::UInt, Value::UInt(v)) if after => {
                v.checked_add(1).map_or(Cut::AfterUIntMax, Cut::UInt)
            }
            (Self::UInt, Value::UInt(v)) => Cut::UInt(*v),
            (Self::Text, Value::String(s)) => Cut::Text(s.clone(), after),
            _ => return None,
        })
    }

    fn sample(self) -> Value {
        match self {
            Self::Bool => Value::Bool(false),
            Self::Int => Value::Int(0),
            Self::UInt => Value::UInt(0),
            Self::Text => Value::String(SmolStr::default()),
        }
    }

    fn interval(self, lo: &Cut, end: &Cut) -> Interval<Value> {
        if let Cut::Text(start, open) = lo {
            let start = Value::String(start.clone());
            let left = if *open {
                intervalsets::Bound::open(start)
            } else {
                intervalsets::Bound::closed(start)
            };
            return match end {
                Cut::End => Interval::new_half_bounded(Side::Left, left),
                Cut::Text(s, after) => {
                    let end = Value::String(s.clone());
                    let right = if *after {
                        intervalsets::Bound::closed(end)
                    } else {
                        intervalsets::Bound::open(end)
                    };
                    Interval::new_finite(left, right)
                }
                _ => unreachable!(),
            };
        }
        match (lo, end) {
            (Cut::Bool(false), Cut::Bool(true)) => {
                Interval::closed(Value::Bool(false), Value::Bool(false))
            }
            (Cut::Bool(lo), Cut::End) => Interval::closed(Value::Bool(*lo), Value::Bool(true)),
            (Cut::Int(lo), Cut::Int(end)) => Interval::closed(Value::Int(*lo), Value::Int(end - 1)),
            (Cut::Int(lo), Cut::End) => Interval::closed(Value::Int(*lo), Value::Int(i64::MAX)),
            (Cut::UInt(lo), Cut::UInt(end)) => {
                Interval::closed(Value::UInt(*lo), Value::UInt(end - 1))
            }
            (Cut::UInt(lo), Cut::AfterUIntMax) => {
                Interval::closed(Value::UInt(*lo), Value::UInt(u64::MAX))
            }
            (Cut::UInt(lo), Cut::End) => Interval::closed_unbound(Value::UInt(*lo)),
            (Cut::AfterUIntMax, Cut::End) => Interval::open_unbound(Value::UInt(u64::MAX)),
            _ => unreachable!("both boundaries belong to one nonempty field interval"),
        }
    }

    fn predicate(self, lo: &Cut, end: &Cut) -> Predicate {
        let (min, limit) = self.bounds();
        if *lo == min && *end == limit {
            return Predicate::True;
        }
        Predicate::intervals(IntervalSet::new(vec![self.interval(lo, end)]))
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
struct Edge {
    lo: Cut,
    end: Cut,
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

fn add(edges: &mut Vec<Edge>, lo: Cut, end: Cut, child: Node) {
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
                let mut pos = std::cmp::min(&a[0].lo, &b[0].lo).clone();
                let mut edges = Vec::new();
                loop {
                    if a.first().is_some_and(|e| e.end <= pos) {
                        a = &a[1..];
                    }
                    if b.first().is_some_and(|e| e.end <= pos) {
                        b = &b[1..];
                    }
                    let segment = |slice: &[Edge]| {
                        slice.first().map(|e| {
                            if pos < e.lo {
                                e.lo.clone()
                            } else {
                                e.end.clone()
                            }
                        })
                    };
                    let Some(end) = segment(a).into_iter().chain(segment(b)).min() else {
                        break;
                    };
                    let at = |e: &&Edge| e.lo <= pos;
                    if let Some(child) = self.apply(
                        a.first().filter(at).map(|e| &e.child),
                        b.first().filter(at).map(|e| &e.child),
                    ) {
                        add(&mut edges, pos.clone(), end.clone(), child);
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
                        Value::Bool(_) => Some(Kind::Bool),
                        Value::UInt(_) => Some(Kind::UInt),
                        Value::Int(_) => Some(Kind::Int),
                        Value::String(_) => Some(Kind::Text),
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
                path.insert(name.clone(), kind.predicate(&e.lo, &e.end));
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
                    Tile::Scalar(ColumnValue::Bools(v)) if v.len() == n => Kind::Bool,
                    Tile::Scalar(ColumnValue::Ints(v)) if v.len() == n => Kind::Int,
                    Tile::Scalar(ColumnValue::UInts(v)) if v.len() == n => Kind::UInt,
                    Tile::Scalar(ColumnValue::Strings(v)) if v.len() == n => Kind::Text,
                    _ => return None,
                };
                Some((name.clone(), kind))
            })
            .collect::<Option<Vec<_>>>()?;
        let columns: Vec<_> = names.into_iter().map(|name| &fields[name]).collect();
        fn compare(col: &Tile, a: usize, b: usize) -> Ordering {
            match col {
                Tile::Scalar(ColumnValue::Bools(v)) => v[a].cmp(&v[b]),
                Tile::Scalar(ColumnValue::Ints(v)) => v[a].cmp(&v[b]),
                Tile::Scalar(ColumnValue::UInts(v)) => v[a].cmp(&v[b]),
                Tile::Scalar(ColumnValue::Strings(v)) => v[a].cmp(&v[b]),
                _ => unreachable!(),
            }
        }
        let mut order: Vec<_> = (0..n).collect();
        order.sort_unstable_by(|a, b| {
            columns
                .iter()
                .map(|col| compare(col, *a, *b))
                .find(|x| !x.is_eq())
                .unwrap_or(Ordering::Equal)
        });
        fn build(order: &[usize], columns: &[&Tile], fields: &[(SmolStr, Kind)]) -> Node {
            let Some((col, rest)) = columns.split_first() else {
                return Node::Accept;
            };
            let mut edges = Vec::new();
            for run in order.chunk_by(|a, b| compare(col, *a, *b).is_eq()) {
                let key = col.index_at(run[0]);
                let kind = fields[0].1;
                add(
                    &mut edges,
                    kind.cut(&key, false).unwrap(),
                    kind.cut(&key, true).unwrap(),
                    build(run, rest, &fields[1..]),
                );
            }
            Node::Branch(edges.into())
        }
        let root = build(&order, &columns, &schema);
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
                        kind.predicate(&edges[0].lo, &edges[0].end)
                    } else {
                        Predicate::intervals(IntervalSet::new(
                            edges.iter().map(|e| kind.interval(&e.lo, &e.end)).collect(),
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
                            Some(b) => kind.cut(b.value(), b.is_open())?,
                            None => min.clone(),
                        };
                        let end = match iv.right() {
                            Some(b) => kind.cut(b.value(), !b.is_open())?,
                            None => limit.clone(),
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
            let Some(key) = values.get(name).and_then(|v| kind.cut(v, false)) else {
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
                    .is_some_and(|e| Predicate::point(kind.sample()).is_applicable_to(e))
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
    fn boolean_record_sets_agree_with_their_truth_tables() {
        let keys: Vec<_> = [false, true]
            .into_iter()
            .flat_map(|x| {
                [false, true].into_iter().map(move |y| {
                    Value::Record(HashMap::from([
                        ("x".into(), Value::Bool(x)),
                        ("y".into(), Value::Bool(y)),
                    ]))
                })
            })
            .collect();
        let extent = Extent::Record(
            ["x", "y"]
                .map(|k| (k.into(), Extent::Base(BaseType::Bool)))
                .into(),
        );
        let sets: Vec<_> = (0u8..16)
            .map(|mask| {
                let values: Vec<_> = keys
                    .iter()
                    .enumerate()
                    .rev()
                    .filter(|(i, _)| mask & (1 << i) != 0)
                    .map(|(_, v)| v.clone())
                    .collect();
                let tile = Tile::from_values(values.clone(), &extent);
                let from_tile = Predicate::from_column_value(&tile);
                let from_points =
                    Predicate::union_all(values.into_iter().map(Predicate::point).collect());
                assert!(from_tile.is_applicable_to(&extent));
                for (i, key) in keys.iter().enumerate() {
                    assert_eq!(from_tile.contains(key), mask & (1 << i) != 0);
                    assert_eq!(from_points.contains(key), from_tile.contains(key));
                }
                if matches!(mask, 0b0110 | 0b1001) {
                    assert!(matches!(
                        from_tile,
                        Predicate::Record(RecordPredicate::Indexed(_))
                    ));
                    assert_eq!(from_points, from_tile);
                }
                from_tile
            })
            .collect();
        for (i, a) in sets.iter().enumerate() {
            for (j, b) in sets.iter().enumerate() {
                for (result, mask) in [
                    (a.union(b), i | j),
                    (a.intersect(b), i & j),
                    (a.minus(b), i & !j),
                ] {
                    for (k, key) in keys.iter().enumerate() {
                        assert_eq!(
                            result.contains(key),
                            mask & (1 << k) != 0,
                            "inputs {i} and {j}, key {key:?}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn text_cuts_keep_points_prefixes_and_open_tails_distinct() {
        let customers = Tile::strings(&["", "aa", "a", "a", "é"]);
        let items = Tile::strings(&["b", "a", "a", "c", "x"]);
        let table = Tile::record(HashMap::from([
            ("customer".into(), customers),
            ("item".into(), items),
        ]));
        let p = Predicate::from_column_value(&table);
        assert!(matches!(p, Predicate::Record(RecordPredicate::Indexed(_))));
        let v = |s: &str| Value::String(s.into());
        let keys = |c: &str, i: &str| {
            Value::Record(HashMap::from([
                ("customer".into(), v(c)),
                ("item".into(), v(i)),
            ]))
        };
        let span = Predicate::intervals(IntervalSet::new(vec![Interval::open_closed(
            v("a"),
            v("é"),
        )]));
        let cut = Predicate::normalized_record(HashMap::from([
            ("customer".into(), span),
            ("item".into(), Predicate::True),
        ]));
        for c in ["", "a", "a\0", "aa", "b", "é", "🦦"] {
            for i in ["a", "b", "c", "x"] {
                let key = keys(c, i);
                let held = (0..table.len()).any(|j| table.index_at(j) == key);
                assert_eq!(p.contains(&key), held);
                assert_eq!(p.minus(&cut).contains(&key), held && !(c > "a" && c <= "é"));
                assert_eq!(
                    p.intersect(&cut).contains(&key),
                    held && c > "a" && c <= "é"
                );
                assert_eq!(Predicate::True.minus(&p).contains(&key), !held);
            }
        }
        assert_eq!(p, p.intersect(&cut).union(&p.minus(&cut)));
    }

    #[test]
    fn text_and_integer_fields_share_one_ordered_path() {
        let table = Tile::record(HashMap::from([
            ("customer".into(), Tile::strings(&["a", "ab", "a"])),
            ("order".into(), Tile::from_uints(vec![1, 2, u64::MAX])),
        ]));
        let p = Predicate::from_column_value(&table);
        let clipped = p.minus(&Predicate::point(table.index_at(0)));
        assert!(matches!(p, Predicate::Record(RecordPredicate::Indexed(_))));
        assert!(!clipped.contains(&table.index_at(0)));
        assert!(clipped.contains(&table.index_at(1)));
        assert!(clipped.contains(&table.index_at(2)));
        assert_eq!(clipped.union(&Predicate::point(table.index_at(0))), p);
    }

    #[test]
    fn native_integer_cuts_round_trip_at_the_domain_edges() {
        let uint = Kind::UInt;
        let max = Value::UInt(u64::MAX);
        assert_eq!(uint.cut(&max, true), Some(Cut::AfterUIntMax));
        for (lo, end, interval) in [
            (
                Cut::UInt(3),
                Cut::AfterUIntMax,
                Interval::closed(Value::UInt(3), max.clone()),
            ),
            (
                Cut::UInt(3),
                Cut::End,
                Interval::closed_unbound(Value::UInt(3)),
            ),
            (Cut::AfterUIntMax, Cut::End, Interval::open_unbound(max)),
        ] {
            assert_eq!(uint.interval(&lo, &end), interval);
        }
        let signed = Kind::Int;
        assert_eq!(signed.cut(&Value::Int(i64::MAX), true), Some(Cut::End));
        for n in [i64::MIN, -1, 0, i64::MAX] {
            let v = Value::Int(n);
            let lo = signed.cut(&v, false).unwrap();
            let end = signed.cut(&v, true).unwrap();
            assert_eq!(signed.interval(&lo, &end), Interval::closed(v.clone(), v));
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
