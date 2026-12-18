//! An ordered interval decision tree for materialized record keys. An absent edge
//! rejects the key. An edge at the last field accepts it. Edges are disjoint and
//! sorted. Compatible tries combine by sweeping their edges.
use super::*;
use crate::int::Int;
use std::collections::HashSet;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
enum Kind {
    Bool,
    Int,
    UInt,
    Text,
}

/// A boundary between admitted and excluded values. A string point has a
/// distinct before and after cut, so no lexicographic successor is required.
#[derive(
    Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash, serde::Serialize, serde::Deserialize,
)]
enum Cut {
    Bool(bool),
    // `Int` has no least value: this boundary comes before every `Int`.
    BeforeInts,
    Int(Int),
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
            Self::Int => Cut::BeforeInts,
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
            (Self::Int, Value::Int(v)) if after => Cut::Int(v + &Int::from(1)),
            (Self::Int, Value::Int(v)) => Cut::Int(v.clone()),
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
            Self::Int => Value::Int(Int::from(0)),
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
            (Cut::BeforeInts, Cut::Int(end)) => {
                Interval::unbound_closed(Value::Int(end - &Int::from(1)))
            }
            (Cut::BeforeInts, Cut::End) => Interval::unbounded(),
            (Cut::Int(lo), Cut::Int(end)) => {
                Interval::closed(Value::Int(lo.clone()), Value::Int(end - &Int::from(1)))
            }
            (Cut::Int(lo), Cut::End) => Interval::closed_unbound(Value::Int(lo.clone())),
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

/// Keep equal suffixes in one allocation for the lifetime of a single construction.
#[derive(Default)]
struct Suffixes(HashSet<Node>);

impl Suffixes {
    fn intern(&mut self, node: Node) -> Node {
        if let Some(shared) = self.0.get(&node) {
            return shared.clone();
        }
        self.0.insert(node.clone());
        node
    }

    /// Suffixes copied from the operands can share descendants with each other or
    /// with newly computed branches. Reuse an operand's edges unless a child moves.
    fn adopt(&mut self, node: &Node) -> Node {
        let Node::Branch(branch) = node else {
            return Node::Accept;
        };
        if let Some(shared) = self.0.get(node) {
            return shared.clone();
        }
        let mut result = branch.clone();
        for (i, edge) in branch.iter().enumerate() {
            if let Node::Branch(old) = &edge.child {
                let child = self.adopt(&edge.child);
                if let Node::Branch(new) = &child
                    && !Arc::ptr_eq(&old.edges, &new.edges)
                {
                    Arc::make_mut(&mut result.edges)[i].child = child;
                }
            }
        }
        let node = Node::Branch(result);
        self.0.insert(node.clone());
        node
    }
}

impl Op {
    fn apply(self, left: Option<&Node>, right: Option<&Node>) -> Option<Node> {
        match (left, right) {
            (None, r) => r.filter(|_| matches!(self, Self::Join)).cloned(),
            (l, None) => l.filter(|_| !matches!(self, Self::Meet)).cloned(),
            (Some(l), Some(r)) if l == r => (!matches!(self, Self::Minus)).then(|| l.clone()),
            (Some(l), Some(r)) => self.sweep(l, r, &mut HashMap::new(), &mut Suffixes::default()),
        }
    }

    // At each breakpoint, the active children are constant up to the next start
    // or end. Nonadjacent intervals can reach the same pair of operand suffixes.
    fn sweep<'a>(
        self,
        left: &'a Node,
        right: &'a Node,
        results: &mut HashMap<(&'a Node, &'a Node), Option<Node>>,
        suffixes: &mut Suffixes,
    ) -> Option<Node> {
        if let Some(result) = results.get(&(left, right)) {
            return result.clone();
        }
        let (Node::Branch(a), Node::Branch(b)) = (left, right) else {
            unreachable!()
        };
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
            let left_child = a.first().filter(at).map(|e| &e.child);
            let right_child = b.first().filter(at).map(|e| &e.child);
            let child = match (left_child, right_child) {
                (Some(l), Some(r)) if l != r => self.sweep(l, r, results, suffixes),
                (l, r) => self.apply(l, r).map(|child| suffixes.adopt(&child)),
            };
            if let Some(child) = child {
                add(&mut edges, pos.clone(), end.clone(), child);
            }
            pos = end;
        }
        let result = (!edges.is_empty()).then(|| suffixes.intern(Node::Branch(edges.into())));
        results.insert((left, right), result.clone());
        result
    }
}

/// Internal total ordering for coordinates. A nominal tag and its payload
/// identify a key independently of declaration order and input row order.
#[derive(Eq, Ord, PartialEq, PartialOrd)]
enum Coordinate {
    Unit,
    Bool(bool),
    Int(Int),
    UInt(u64),
    Text(SmolStr),
    Record(Vec<(SmolStr, Coordinate)>),
    Tagged(FieldKey, Box<Coordinate>),
}

impl Coordinate {
    fn of(value: &Value) -> Option<Self> {
        Some(match value {
            Value::Store(_) => return None,
            Value::Unit => Self::Unit,
            Value::Bool(v) => Self::Bool(*v),
            Value::Int(v) => Self::Int(v.clone()),
            Value::UInt(v) => Self::UInt(*v),
            Value::String(v) => Self::Text(v.clone()),
            Value::Record(fields) => Self::Record(
                crate::interpreter::fields_in_order(fields.keys())
                    .into_iter()
                    .map(|name| Some((name.clone(), Self::of(&fields[name])?)))
                    .collect::<Option<_>>()?,
            ),
            Value::Union { tag, inner } => Self::Tagged(tag.clone(), Box::new(Self::of(inner)?)),
            Value::Function(_) | Value::ComputableFunction(_) => return None,
        })
    }
}

/// A dense, tile-local coordinate for a field without scalar interval cuts.
/// The original column keeps the distinction between tagged tiles and boxed variants
/// when a consumer asks for an ordinary predicate.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Dictionary {
    indices: HashMap<Value, u64>,
    values: Tile,
}

impl Dictionary {
    /// Each row is a distinct whole key. A product of Unit and Bool fields is covered
    /// exactly when its cardinality equals the row count, including all correlations.
    fn is_universal(&self) -> bool {
        // Divide out each field's size so even very wide products cannot overflow.
        fn remaining(rows: usize, shape: &Tile) -> Option<usize> {
            match shape {
                Tile::Record { fields, .. } => fields.values().try_fold(rows, remaining),
                Tile::Scalar(ColumnValue::Units(_)) => Some(rows),
                Tile::Scalar(ColumnValue::Bools(_)) if rows.is_multiple_of(2) => Some(rows / 2),
                // Boxed columns use point intervals. Only Bools can span their domain.
                Tile::Scalar(ColumnValue::Variants(values))
                    if rows.is_multiple_of(2)
                        && values.iter().all(|v| matches!(v, Value::Bool(_))) =>
                {
                    Some(rows / 2)
                }
                // Numeric and text domains exceed a materialized dictionary. A tagged
                // column names only occupied tags and rejects every unmentioned tag.
                _ => None,
            }
        }
        remaining(self.indices.len(), &self.values) == Some(1)
    }

    /// Selection retains empty union arms for typed columns. A key dictionary
    /// represents only its occupied values, including inside nested payloads.
    fn trim_empty_tags(tile: &mut Tile) {
        match tile {
            Tile::Union(arms) => {
                *arms = TagMap::from_arms(
                    std::mem::take(arms)
                        .into_iter()
                        .filter_map(|(tag, mut arm)| {
                            if arm.is_empty() {
                                return None;
                            }
                            Self::trim_empty_tags(&mut arm.tile);
                            Some((tag, arm))
                        })
                        .collect(),
                );
            }
            Tile::Record { fields, .. } => fields.values_mut().for_each(Self::trim_empty_tags),
            _ => {}
        }
    }

    fn encode(column: &Tile, n: usize) -> Option<(Self, Tile)> {
        let mut rows = HashMap::new();
        for row in 0..n {
            rows.entry(column.index_at(row)).or_insert(row);
        }
        let mut unique = rows
            .into_iter()
            .map(|(value, row)| Some((Coordinate::of(&value)?, value, row)))
            .collect::<Option<Vec<_>>>()?;
        unique.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        let mut values = column.select_indices(unique.iter().map(|item| item.2), unique.len());
        Self::trim_empty_tags(&mut values);
        let indices: HashMap<_, _> = unique
            .into_iter()
            .enumerate()
            .map(|(id, (_, value, _))| (value, id as u64))
            .collect();
        let ids = (0..n).map(|row| indices[&column.index_at(row)]).collect();
        Some((Self { indices, values }, Tile::from_uints(ids)))
    }

    fn extend(&mut self, other: &Self) {
        if other
            .indices
            .keys()
            .all(|key| self.indices.contains_key(key))
        {
            return;
        }
        let mut values = self.values.clone();
        values.append_column(other.values.clone());
        *self = Self::encode(&values, values.len())
            .expect("both dictionaries have ordered keys")
            .0;
    }

    fn decode(&self, spans: &[Edge]) -> Predicate {
        let rows = spans.iter().flat_map(|edge| {
            let (Cut::UInt(lo), Cut::UInt(end)) = (&edge.lo, &edge.end) else {
                unreachable!("dictionary edges contain only occupied slots");
            };
            *lo as usize..*end as usize
        });
        let len = rows.clone().count();
        Predicate::from_column_value(&self.values.select_indices(rows, len))
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Field {
    name: SmolStr,
    kind: Kind,
    dictionary: Option<Arc<Dictionary>>,
}

impl Field {
    fn region(&self, edges: &[Edge]) -> Predicate {
        match (&self.dictionary, edges) {
            (Some(dict), _) => dict.decode(edges),
            (None, [one]) => self.kind.predicate(&one.lo, &one.end),
            (None, many) => Predicate::intervals(IntervalSet::new(
                many.iter()
                    .map(|edge| self.kind.interval(&edge.lo, &edge.end))
                    .collect(),
            )),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(into = "TrieEncoding", try_from = "TrieEncoding")]
pub struct RecordTrie {
    fields: Arc<[Field]>,
    root: Node,
}

/// A [`RecordTrie`] as a checkpoint encodes it: each field's name, kind and dictionary values, and
/// the nodes. A branch's digest and a dictionary's index are computed again from them, so equal
/// tries encode to equal bytes where their dictionaries' values do.
///
/// Each distinct branch is encoded once, and an edge names its child by index into `branches`. A
/// trie shares a suffix among many edges ([`Suffixes`]), and an encoding that copied the suffix
/// per edge would grow exponentially with the number of fields.
#[derive(serde::Serialize, serde::Deserialize)]
struct TrieEncoding {
    fields: Vec<(SmolStr, Kind, Option<Tile>)>,
    /// Every distinct branch, each after the branches its edges lead to.
    branches: Vec<Vec<(Cut, Cut, NodeEncoding)>>,
    root: NodeEncoding,
}

#[derive(serde::Serialize, serde::Deserialize)]
enum NodeEncoding {
    Accept,
    /// The branch at this index of [`TrieEncoding::branches`].
    Branch(u64),
}

/// The encoding of `node`, with every branch beneath it and itself in `branches`, each once.
/// `indices` holds the index of each branch already in `branches`.
fn encode_node(
    node: &Node,
    branches: &mut Vec<Vec<(Cut, Cut, NodeEncoding)>>,
    indices: &mut HashMap<Node, u64>,
) -> NodeEncoding {
    let Node::Branch(branch) = node else {
        return NodeEncoding::Accept;
    };
    if let Some(&at) = indices.get(node) {
        return NodeEncoding::Branch(at);
    }
    let edges = branch
        .iter()
        .map(|edge| {
            let child = encode_node(&edge.child, branches, indices);
            (edge.lo.clone(), edge.end.clone(), child)
        })
        .collect();
    let at = branches.len() as u64;
    branches.push(edges);
    indices.insert(node.clone(), at);
    NodeEncoding::Branch(at)
}

impl From<RecordTrie> for TrieEncoding {
    fn from(trie: RecordTrie) -> Self {
        let mut branches = Vec::new();
        let root = encode_node(&trie.root, &mut branches, &mut Default::default());
        Self {
            fields: trie
                .fields
                .iter()
                .map(|field| {
                    let values = field.dictionary.as_ref().map(|d| d.values.clone());
                    (field.name.clone(), field.kind, values)
                })
                .collect(),
            branches,
            root,
        }
    }
}

impl TryFrom<TrieEncoding> for RecordTrie {
    type Error = String;

    /// Rebuild the trie, each branch once, so every edge that names a branch shares it. An edge
    /// may name only a branch before its own, which keeps the encoding acyclic.
    fn try_from(encoding: TrieEncoding) -> Result<Self, String> {
        let mut nodes: Vec<Node> = Vec::with_capacity(encoding.branches.len());
        let node = |encoded: NodeEncoding, nodes: &[Node]| match encoded {
            NodeEncoding::Accept => Ok(Node::Accept),
            NodeEncoding::Branch(at) => usize::try_from(at)
                .ok()
                .and_then(|at| nodes.get(at))
                .cloned()
                .ok_or_else(|| {
                    format!(
                        "a record trie's branch names branch {at}, of the {} before it",
                        nodes.len()
                    )
                }),
        };
        for edges in encoding.branches {
            let edges = edges
                .into_iter()
                .map(|(lo, end, child)| {
                    Ok(Edge {
                        lo,
                        end,
                        child: node(child, &nodes)?,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            nodes.push(Node::Branch(edges.into()));
        }
        let root = node(encoding.root, &nodes)?;
        let fields = encoding
            .fields
            .into_iter()
            .map(|(name, kind, values)| Field {
                name,
                kind,
                dictionary: values.map(|values| {
                    let indices = (0..values.len())
                        .map(|at| (values.index_at(at), at as u64))
                        .collect();
                    Arc::new(Dictionary { indices, values })
                }),
            })
            .collect();
        Ok(Self { fields, root })
    }
}

impl RecordTrie {
    // Prefer the schema of an existing trie. Otherwise a record box can omit the
    // type of an unrestricted field, so infer its type from a peer box.
    fn schema(arms: &[Predicate]) -> Option<Arc<[Field]>> {
        let indexed: Vec<_> = arms
            .iter()
            .filter_map(|arm| match arm {
                Predicate::Record(RecordPredicate::Indexed(t)) => Some(&t.fields),
                _ => None,
            })
            .collect();
        if !indexed.is_empty() {
            // Keep each dictionary on a logarithmic number of merge paths.
            fn combine(inputs: &[&Arc<[Field]>]) -> Option<Arc<[Field]>> {
                if let [one] = inputs {
                    return Some(Arc::clone(one));
                }
                let (left, right) = inputs.split_at(inputs.len() / 2);
                let mut fields = combine(left)?;
                RecordTrie::include(&mut fields, &combine(right)?)?;
                Some(fields)
            }
            return combine(&indexed);
        }
        let Predicate::Record(RecordPredicate::Factorized(first)) = &arms[0] else {
            return None;
        };
        let names = crate::interpreter::fields_in_order(first.keys());
        names
            .into_iter()
            .map(|name| {
                let kind = arms.iter().find_map(|arm| {
                    let Predicate::Record(RecordPredicate::Factorized(fields)) = arm else {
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
                Some(Field {
                    name: name.clone(),
                    kind,
                    dictionary: None,
                })
            })
            .collect()
    }

    fn include(fields: &mut Arc<[Field]>, other: &[Field]) -> Option<()> {
        if **fields == *other {
            return Some(());
        }
        if fields.len() != other.len() {
            return None;
        }
        for (field, peer) in Arc::make_mut(fields).iter_mut().zip(other) {
            if field.name != peer.name || field.kind != peer.kind {
                return None;
            }
            match (&mut field.dictionary, &peer.dictionary) {
                (Some(a), Some(b)) if a != b => Arc::make_mut(a).extend(b),
                (Some(_), Some(_)) | (None, None) => {}
                _ => return None,
            }
        }
        Some(())
    }

    /// Translate occupied dictionary slots before the ordinary interval sweep.
    /// Two deliveries may give the same number to completely different keys.
    fn reindex(&self, target: &[Field], clip: bool) -> Option<Option<Node>> {
        if std::ptr::eq(target, self.fields.as_ref()) || target == self.fields.as_ref() {
            return Some(Some(self.root.clone()));
        }
        if target.len() != self.fields.len() {
            return None;
        }
        let mut maps = Vec::new();
        for (field, src) in target.iter().zip(self.fields.iter()) {
            if field.name != src.name || field.kind != src.kind {
                return None;
            }
            maps.push(match (&field.dictionary, &src.dictionary) {
                (Some(dst), Some(src)) if dst != src => {
                    let mut slots = vec![None; src.indices.len()];
                    for (key, &id) in &src.indices {
                        slots[id as usize] = dst.indices.get(key).copied();
                    }
                    if !clip && slots.contains(&None) {
                        return None;
                    }
                    Some(slots)
                }
                (Some(_), Some(_)) | (None, None) => None,
                _ => return None,
            });
        }
        fn translate<'a>(
            node: &'a Node,
            maps: &[Option<Vec<Option<u64>>>],
            translated: &mut HashMap<&'a Node, Option<Node>>,
            suffixes: &mut Suffixes,
        ) -> Option<Node> {
            let Some((map, rest)) = maps.split_first() else {
                return Some(node.clone());
            };
            if let Some(result) = translated.get(node) {
                return result.clone();
            }
            let Node::Branch(branch) = node else {
                unreachable!()
            };
            let mut edges = Vec::new();
            for e in branch.iter() {
                let Some(child) = translate(&e.child, rest, translated, suffixes) else {
                    continue;
                };
                if let Some(slots) = map {
                    let (Cut::UInt(lo), Cut::UInt(end)) = (&e.lo, &e.end) else {
                        unreachable!()
                    };
                    for &slot in slots[*lo as usize..*end as usize].iter().flatten() {
                        edges.push(Edge {
                            lo: Cut::UInt(slot),
                            end: Cut::UInt(slot + 1),
                            child: child.clone(),
                        });
                    }
                } else {
                    edges.push(Edge {
                        lo: e.lo.clone(),
                        end: e.end.clone(),
                        child,
                    });
                }
            }
            // Both dictionaries follow the same value order. Translation preserves edge order.
            let mut joined = Vec::new();
            for e in edges {
                add(&mut joined, e.lo, e.end, e.child);
            }
            let result = (!joined.is_empty()).then(|| suffixes.intern(Node::Branch(joined.into())));
            translated.insert(node, result.clone());
            result
        }
        Some(translate(
            &self.root,
            &maps,
            &mut HashMap::new(),
            &mut Suffixes::default(),
        ))
    }

    pub(super) fn boxes(arms: &[Predicate]) -> Option<Predicate> {
        if arms.len() < 2 {
            return None;
        }
        let fields = Self::schema(arms)?;
        Some(match Self::encode_union(&fields, arms, false)? {
            Some(root) => Self { fields, root }.finish(),
            None => Predicate::False,
        })
    }

    fn encode_union(fields: &[Field], arms: &[Predicate], clip: bool) -> Option<Option<Node>> {
        match arms {
            [] => Some(None),
            [one] => Self::encode(fields, one, clip),
            many => {
                let (left, right) = many.split_at(many.len() / 2);
                Some(Op::Join.apply(
                    Self::encode_union(fields, left, clip)?.as_ref(),
                    Self::encode_union(fields, right, clip)?.as_ref(),
                ))
            }
        }
    }

    /// Materialize disjoint products in the original field domains for structural consumers.
    pub(crate) fn products(&self) -> Vec<Predicate> {
        fn walk(
            fields: &[Field],
            node: &Node,
            path: &mut HashMap<SmolStr, Predicate>,
            out: &mut Vec<Predicate>,
        ) {
            let Node::Branch(edges) = node else {
                out.push(Predicate::record(path.clone()));
                return;
            };
            let (field, rest) = fields.split_first().unwrap();
            for e in edges.iter() {
                path.insert(field.name.clone(), field.region(std::slice::from_ref(e)));
                walk(rest, &e.child, path, out);
            }
            path.remove(&field.name);
        }
        let mut out = Vec::new();
        walk(&self.fields, &self.root, &mut HashMap::new(), &mut out);
        out
    }

    pub(super) fn column(fields: &HashMap<SmolStr, Tile>, n: usize) -> Option<Predicate> {
        let names = crate::interpreter::fields_in_order(fields.keys());
        let mut schema = Vec::with_capacity(names.len());
        use std::borrow::Cow;
        let mut encoded = Vec::with_capacity(names.len());
        for name in names {
            let column = &fields[name];
            if column.len() != n {
                return None;
            }
            let (kind, dictionary, column) = match column {
                Tile::Scalar(ColumnValue::Bools(_)) => (Kind::Bool, None, Cow::Borrowed(column)),
                Tile::Scalar(ColumnValue::Ints(_)) => (Kind::Int, None, Cow::Borrowed(column)),
                Tile::Scalar(ColumnValue::UInts(_)) => (Kind::UInt, None, Cow::Borrowed(column)),
                Tile::Scalar(ColumnValue::Strings(_)) => (Kind::Text, None, Cow::Borrowed(column)),
                Tile::Record { .. } | Tile::Union(_) | Tile::Scalar(_) => {
                    let (dictionary, ids) = Dictionary::encode(column, n)?;
                    (Kind::UInt, Some(Arc::new(dictionary)), Cow::Owned(ids))
                }
                _ => return None,
            };
            schema.push(Field {
                name: name.clone(),
                kind,
                dictionary,
            });
            encoded.push(column);
        }
        let columns: Vec<_> = encoded.iter().map(|column| column.as_ref()).collect();
        fn compare(col: &Tile, a: usize, b: usize) -> Ordering {
            match col {
                Tile::Scalar(ColumnValue::Bools(v)) => v[a].cmp(&v[b]),
                Tile::Scalar(ColumnValue::Ints(v)) => v.get(a).cmp(&v.get(b)),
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
        fn build(
            order: &[usize],
            columns: &[&Tile],
            fields: &[Field],
            suffixes: &mut Suffixes,
        ) -> Node {
            let Some((col, rest)) = columns.split_first() else {
                return Node::Accept;
            };
            let mut edges = Vec::new();
            for run in order.chunk_by(|a, b| compare(col, *a, *b).is_eq()) {
                let key = col.index_at(run[0]);
                let kind = fields[0].kind;
                add(
                    &mut edges,
                    kind.cut(&key, false).unwrap(),
                    kind.cut(&key, true).unwrap(),
                    build(run, rest, &fields[1..], suffixes),
                );
            }
            suffixes.intern(Node::Branch(edges.into()))
        }
        let root = build(&order, &columns, &schema, &mut Default::default());
        Some(
            Self {
                fields: schema.into(),
                root,
            }
            .finish(),
        )
    }

    fn finish(mut self) -> Predicate {
        if self.fields.iter().any(|field| field.dictionary.is_some()) {
            let mut used: Vec<_> = self
                .fields
                .iter()
                .map(|field| {
                    field
                        .dictionary
                        .as_ref()
                        .map(|d| vec![false; d.indices.len()])
                })
                .collect();
            fn visit(node: &Node, used: &mut [Option<Vec<bool>>]) {
                let Node::Branch(branch) = node else { return };
                let (here, rest) = used.split_first_mut().unwrap();
                for edge in branch.iter() {
                    if let Some(slots) = here {
                        let (Cut::UInt(lo), Cut::UInt(end)) = (&edge.lo, &edge.end) else {
                            unreachable!()
                        };
                        slots[*lo as usize..*end as usize].fill(true);
                    }
                    visit(&edge.child, rest);
                }
            }
            visit(&self.root, &mut used);
            if used.iter().flatten().any(|slots| slots.contains(&false)) {
                let mut fields = self.fields.to_vec();
                for (field, slots) in fields.iter_mut().zip(used) {
                    if let Some(slots) = slots
                        && slots.contains(&false)
                    {
                        let dict = field.dictionary.as_ref().unwrap();
                        let selected: Vec<_> = (0..slots.len()).filter(|&i| slots[i]).collect();
                        let mut values = dict
                            .values
                            .select_indices(selected.iter().copied(), selected.len());
                        Dictionary::trim_empty_tags(&mut values);
                        let indices = (0..values.len())
                            .map(|i| (values.index_at(i), i as u64))
                            .collect();
                        field.dictionary = Some(Arc::new(Dictionary { indices, values }));
                    }
                }
                let mut compact = Self {
                    fields: fields.into(),
                    root: Node::Accept,
                };
                compact.root = self
                    .reindex(&compact.fields, true)
                    .expect("same fields with only reachable coordinates")
                    .expect("nonempty result");
                self = compact;
            }
        }
        Predicate::Record(RecordPredicate::Indexed(self))
    }

    /// A universal index has one full-domain edge at every field. Adjacent edges
    /// with the same suffix were coalesced when the tree was built.
    pub(super) fn is_universal(&self) -> bool {
        let mut node = &self.root;
        for field in self.fields.iter() {
            let Node::Branch(branch) = node else {
                unreachable!()
            };
            let [edge] = &branch[..] else { return false };
            let whole = match &field.dictionary {
                Some(dict) => {
                    edge.lo == Cut::UInt(0)
                        && edge.end == Cut::UInt(dict.indices.len() as u64)
                        && dict.is_universal()
                }
                None => {
                    let (lo, end) = field.kind.bounds();
                    edge.lo == lo && edge.end == end
                }
            };
            if !whole {
                return false;
            }
            node = &edge.child;
        }
        true
    }

    // A field split is exact only when every edge at a level admits the same suffix.
    pub(super) fn independent_fields(&self) -> Option<HashMap<SmolStr, Predicate>> {
        let mut node = &self.root;
        let mut product = Vec::new();
        for field in self.fields.iter() {
            let Node::Branch(edges) = node else {
                unreachable!()
            };
            if edges[1..].iter().any(|e| e.child != edges[0].child) {
                return None;
            }
            product.push((field, edges));
            node = &edges[0].child;
        }
        Some(
            product
                .into_iter()
                .map(|(field, edges)| (field.name.clone(), field.region(edges)))
                .collect(),
        )
    }

    fn encode(schema: &[Field], pred: &Predicate, clip: bool) -> Option<Option<Node>> {
        if let Predicate::Record(RecordPredicate::Indexed(other)) = pred {
            return other.reindex(schema, clip);
        }
        if pred == &Predicate::False {
            return Some(None);
        }
        if let Predicate::Or(arms) = pred {
            return Self::encode_union(schema, arms, clip);
        }
        let record = match pred {
            Predicate::True => None,
            Predicate::Record(RecordPredicate::Factorized(fields))
                if fields.len() == schema.len() =>
            {
                Some(fields)
            }
            _ => return None,
        };
        let mut child = Node::Accept;
        for coordinate in schema.iter().rev() {
            let kind = coordinate.kind;
            let field = match record {
                Some(r) => r.get(&coordinate.name)?,
                None => &Predicate::True,
            };
            if let Some(dict) = &coordinate.dictionary {
                let mut edges = Vec::new();
                for i in 0..dict.values.len() {
                    if field.contains(&dict.values.index_at(i)) {
                        add(
                            &mut edges,
                            Cut::UInt(i as u64),
                            Cut::UInt(i as u64 + 1),
                            child.clone(),
                        );
                    }
                }
                // Meet and the right operand of minus may discard unknown values.
                // For a union (or a minuend) prove that every value was represented.
                if !clip && (edges.is_empty() || !dict.decode(&edges).subsumes(field)) {
                    return None;
                }
                if edges.is_empty() {
                    return Some(None);
                }
                child = Node::Branch(edges.into());
                continue;
            }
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

    pub(super) fn apply(&self, left: &Predicate, right: &Predicate, op: Op) -> Predicate {
        let mut fields = self.fields.clone();
        if let (
            Predicate::Record(RecordPredicate::Indexed(a)),
            Predicate::Record(RecordPredicate::Indexed(b)),
        ) = (left, right)
            && matches!(op, Op::Join)
            && a.fields != b.fields
        {
            // Only reuse a merged coordinate system if every dimension is compatible.
            let mut merged = fields.clone();
            if Self::include(&mut merged, &b.fields).is_some() {
                fields = merged;
            }
        }
        if let (Some(a), Some(b)) = (
            Self::encode(&fields, left, matches!(op, Op::Meet)),
            Self::encode(&fields, right, !matches!(op, Op::Join)),
        ) {
            return op
                .apply(a.as_ref(), b.as_ref())
                .map_or(Predicate::False, |root| Self { root, fields }.finish());
        }
        // A general region can admit values outside the materialized dictionary.
        let left = left.structural_region();
        let right = right.structural_region();
        match op {
            Op::Join => left.union(&right),
            Op::Meet => left.intersect(&right),
            Op::Minus => left.minus(&right),
        }
    }

    pub(super) fn contains(&self, value: &Value) -> bool {
        let Value::Record(values) = value else {
            return false;
        };
        let mut node = &self.root;
        for field in self.fields.iter() {
            let Some(key) = values
                .get(&field.name)
                .and_then(|v| match &field.dictionary {
                    Some(dict) => dict.indices.get(v).copied().map(Cut::UInt),
                    None => field.kind.cut(v, false),
                })
            else {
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
            && self.fields.iter().all(|field| {
                fields
                    .get(&field.name)
                    .is_some_and(|e| match &field.dictionary {
                        Some(dict) => {
                            Predicate::from_column_value(&dict.values).is_applicable_to(e)
                        }
                        // A scalar field needs only its type. A dictionary's UInt IDs
                        // describe its encoding, so the branch above checks its values.
                        None => e.check_element(|element| {
                            value_is_of_extent(&field.kind.sample(), element)
                        }),
                    })
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A trie of one box over a field it leaves unrestricted names that field's kind nowhere in
    /// its region, and its encoding keeps it.
    #[test]
    fn a_trie_of_one_box_decodes_to_itself() {
        let field = |name: &str| Field {
            name: name.into(),
            kind: Kind::UInt,
            dictionary: None,
        };
        let edge = |lo, end, child| Edge { lo, end, child };
        let trie = RecordTrie {
            fields: vec![field("a"), field("b")].into(),
            root: Node::Branch(
                vec![edge(
                    Cut::UInt(0),
                    Cut::UInt(3),
                    Node::Branch(vec![edge(Cut::UInt(0), Cut::End, Node::Accept)].into()),
                )]
                .into(),
            ),
        };
        let predicate = Predicate::Record(RecordPredicate::Indexed(trie));
        let bytes = postcard::to_stdvec(&predicate).unwrap();
        assert_eq!(
            postcard::from_bytes::<Predicate>(&bytes).unwrap(),
            predicate
        );
    }
    /// A trie whose every branch has two edges to one shared child encodes each branch once, so
    /// its encoding grows linearly with its depth, and decodes with the child shared again.
    #[test]
    fn a_deep_shared_trie_encodes_each_branch_once() {
        let encoded = |depth: usize| {
            let fields: Vec<Field> = (0..depth)
                .map(|at| Field {
                    name: format!("f{at}").into(),
                    kind: Kind::UInt,
                    dictionary: None,
                })
                .collect();
            let root = (0..depth).fold(Node::Accept, |child, _| {
                Node::Branch(
                    vec![
                        Edge {
                            lo: Cut::UInt(0),
                            end: Cut::UInt(1),
                            child: child.clone(),
                        },
                        Edge {
                            lo: Cut::UInt(2),
                            end: Cut::UInt(3),
                            child,
                        },
                    ]
                    .into(),
                )
            });
            let predicate = Predicate::Record(RecordPredicate::Indexed(RecordTrie {
                fields: fields.into(),
                root,
            }));
            let bytes = postcard::to_stdvec(&predicate).unwrap();
            let decoded = postcard::from_bytes::<Predicate>(&bytes).unwrap();
            // `==` on two tries that share nothing walks every path, 2^depth of them, so the
            // round trip compares encodings.
            assert_eq!(
                postcard::to_stdvec(&decoded).unwrap(),
                bytes,
                "depth {depth}"
            );
            let Predicate::Record(RecordPredicate::Indexed(trie)) = &decoded else {
                panic!("an indexed record predicate decodes to one")
            };
            let Node::Branch(root) = &trie.root else {
                panic!("a branch at the root")
            };
            let (Node::Branch(first), Node::Branch(second)) = (&root[0].child, &root[1].child)
            else {
                panic!("a branch beneath each edge at depth {depth}")
            };
            assert!(
                Arc::ptr_eq(&first.edges, &second.edges),
                "the decoded edges share their child"
            );
            bytes.len()
        };
        // A level encodes its field and one branch of two edges, under 32 bytes. A copy of the
        // shared child per edge would encode 2^64 branches.
        let deep = encoded(64);
        assert!(deep < 64 * 32, "{deep} bytes at depth 64");
    }

    /// An encoding whose edge names a branch at or after its own is refused, not decoded.
    #[test]
    fn an_encoding_that_names_a_later_branch_is_refused() {
        let encoding = TrieEncoding {
            fields: vec![("a".into(), Kind::UInt, None)],
            branches: vec![vec![(Cut::UInt(0), Cut::End, NodeEncoding::Branch(0))]],
            root: NodeEncoding::Branch(0),
        };
        assert!(RecordTrie::try_from(encoding).is_err());
    }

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
    fn nested_regions_are_canonical_across_deliveries_and_releases() {
        let keys = |ids: &[u64], ys: &[u64]| {
            Tile::record(HashMap::from([
                (
                    "x".into(),
                    Tile::record(HashMap::from([(
                        "id".into(),
                        Tile::from_uints(ids.to_vec()),
                    )])),
                ),
                ("y".into(), Tile::from_uints(ys.to_vec())),
            ]))
        };
        let region = |ids: &[u64], ys: &[u64]| Predicate::from_column_value(&keys(ids, ys));
        let a = region(&[1, 2], &[3, 4]);
        let b = region(&[5, 6], &[6, 7]);
        assert_eq!(a, region(&[2, 1], &[4, 3]));
        assert_eq!(a.minus(&b), a);
        assert_eq!(a.intersect(&b), Predicate::False);
        let all = region(&[6, 1, 5, 2], &[7, 3, 6, 4]);
        assert_eq!(a.union(&b), all);
        assert_eq!(b.union(&a), all);
        assert_eq!(all.intersect(&a), a);
        assert_eq!(all.minus(&b), a);
        let c = region(&[1, 2, 3], &[3, 4, 3]);
        let point = region(&[1], &[3]);
        assert_eq!(c.union(&point), c);
        assert_eq!(c.minus(&point), region(&[2, 3], &[4, 3]));
        let span = Predicate::record(HashMap::from([
            ("x".into(), Predicate::True),
            ("y".into(), Predicate::point(Value::UInt(3))),
        ]));
        assert_eq!(c.intersect(&span), region(&[1, 3], &[3, 3]));
        assert_eq!(c.minus(&span), region(&[2], &[4]));
        fn assert_shared(p: &Predicate) {
            let Predicate::Record(RecordPredicate::Indexed(t)) = p else {
                panic!("indexed keys")
            };
            let Node::Branch(branch) = &t.root else {
                unreachable!()
            };
            let (Node::Branch(first), Node::Branch(last)) = (&branch[0].child, &branch[2].child)
            else {
                unreachable!()
            };
            assert!(Arc::ptr_eq(&first.edges, &last.edges));
        }
        assert_shared(&c);
        // Both outer keys gain the same second suffix value in a union.
        let joined = c.union(&region(&[1, 3], &[8, 8]));
        assert_eq!(joined, region(&[1, 1, 2, 3, 3], &[3, 8, 4, 3, 8]));
        assert_shared(&joined);
        // A new dictionary coordinate shifts the old slots. Removing it compacts them again.
        let extra = region(&[0], &[11]);
        let compacted = joined.union(&extra).minus(&extra);
        assert_eq!(compacted, joined);
        assert_shared(&compacted);
    }

    #[test]
    fn union_with_an_unrepresented_point_normalizes_the_index_products() {
        let index = Predicate::from_column_value(&Tile::record(HashMap::from([
            ("x".into(), Tile::from_uints(vec![1, 2, 3])),
            (
                "y".into(),
                Tile::record(HashMap::from([(
                    "id".into(),
                    Tile::from_uints(vec![7, 9, 7]),
                )])),
            ),
        ])));
        let point = |x, y| {
            Predicate::record(HashMap::from([
                ("x".into(), Predicate::point(Value::UInt(x))),
                (
                    "y".into(),
                    Predicate::record(HashMap::from([(
                        "id".into(),
                        Predicate::point(Value::UInt(y)),
                    )])),
                ),
            ]))
        };
        let outside = point(4, 11);
        for sum in [index.union(&outside), outside.union(&index)] {
            let Predicate::Or(arms) = &sum else {
                panic!("outside the index dictionary")
            };
            assert_eq!(arms.len(), 3);
            for (i, arm) in arms.iter().enumerate() {
                assert!(arms[i + 1..].iter().all(|other| join(arm, other).is_none()));
            }
            for (x, y) in [(1, 7), (2, 9), (3, 7), (4, 11)] {
                assert!(sum.subsumes(&point(x, y)));
            }
            assert!(sum.intersect(&point(2, 7)).is_false());
        }
    }

    #[test]
    fn bulk_union_preserves_correlations_across_singleton_dictionaries() {
        let keys = |ids: Vec<u64>| {
            Tile::record(HashMap::from([
                (
                    "x".into(),
                    Tile::record(HashMap::from([(
                        "id".into(),
                        Tile::from_uints(ids.clone()),
                    )])),
                ),
                (
                    "y".into(),
                    Tile::from_uints(ids.iter().map(|id| id % 7).collect()),
                ),
            ]))
        };
        let expected = Predicate::from_column_value(&keys((0..129).collect()));
        let arms = (0..129)
            .rev()
            .map(|id| Predicate::from_column_value(&keys(vec![id])))
            .collect();
        assert_eq!(Predicate::union_all(arms), expected);
    }

    #[test]
    fn dictionary_coverage_requires_every_boolean_pair() {
        let pairs = [(false, false), (false, true), (true, false), (true, true)];
        for mask in 1u8..16 {
            // Duplicate each pair. The dictionary must count distinct whole records.
            let rows: Vec<_> = (0..4)
                .filter(|i| mask & (1 << i) != 0)
                .flat_map(|i| [pairs[i]; 2])
                .collect();
            let inner = Tile::record(HashMap::from([
                (
                    "a".into(),
                    Tile::Scalar(ColumnValue::Bools(rows.iter().map(|p| p.0).collect())),
                ),
                (
                    "b".into(),
                    Tile::Scalar(ColumnValue::Bools(rows.iter().map(|p| p.1).collect())),
                ),
                ("unit".into(), Tile::Scalar(ColumnValue::Units(rows.len()))),
            ]));
            let keys = Tile::record(HashMap::from([("pair".into(), inner)]));
            assert_eq!(Predicate::from_column_value(&keys).is_true(), mask == 15);
        }
    }

    #[test]
    fn dictionary_coverage_preserves_unseen_tags() {
        let tagged_key = |tag: usize| {
            Value::Record(HashMap::from([(
                "tagged".into(),
                Value::Union {
                    tag: FieldKey::Index(tag),
                    inner: Box::new(Value::Unit),
                },
            )]))
        };
        // The second declared arm has no rows. The third tag never appears in the column.
        let tags = Tile::positional_union(
            &[0],
            vec![
                Tile::Scalar(ColumnValue::Units(1)),
                Tile::Scalar(ColumnValue::Units(0)),
            ],
        );
        let keys = Tile::record(HashMap::from([("tagged".into(), tags)]));
        let p = Predicate::from_column_value(&keys);
        assert!(p.contains(&tagged_key(0)));
        assert!(!p.contains(&tagged_key(1)));
        assert!(!p.contains(&tagged_key(2)));
        assert!(!p.is_true());
    }

    #[test]
    fn boxed_scalar_dictionary_coverage_agrees_with_its_point_intervals() {
        for values in [
            vec![Value::Bool(true), Value::Bool(false)],
            vec![Value::Bool(false)],
            vec![Value::Unit],
            vec![Value::UInt(0)],
        ] {
            let boxed = Tile::Scalar(ColumnValue::Variants(values));
            let expected = Predicate::from_column_value(&boxed).is_true();
            let keys = Tile::record(HashMap::from([("boxed".into(), boxed)]));
            assert_eq!(Predicate::from_column_value(&keys).is_true(), expected);
        }
    }

    #[test]
    fn dictionary_coverage_tracks_the_domain_through_union_and_compaction() {
        let region = |flags| {
            Predicate::from_column_value(&Tile::record(HashMap::from([(
                "nested".into(),
                Tile::record(HashMap::from([(
                    "flag".into(),
                    Tile::Scalar(ColumnValue::Bools(flags)),
                )])),
            )])))
        };
        let yes = region(vec![true]);
        let no = region(vec![false]);
        let both = yes.union(&no);
        assert!(both.is_true());
        assert!(!both.is_false());
        assert!(!yes.is_true());
        assert_eq!(both.minus(&yes), no);
        assert!(!both.minus(&yes).is_true());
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
    fn a_disjoint_tag_leaves_no_empty_payload_in_the_result() {
        let keys = |tag, ys: Vec<u64>| {
            let n = ys.len();
            Predicate::from_column_value(&Tile::record(HashMap::from([
                (
                    "tagged".into(),
                    Tile::Union(TagMap::from_arms(vec![(
                        FieldKey::Index(tag),
                        UnionArm::new((0..n).collect(), Tile::from_uints((0..n as u64).collect())),
                    )])),
                ),
                ("y".into(), Tile::from_uints(ys)),
            ])))
        };
        let a = keys(0, vec![2, 3]);
        let b = keys(1, vec![4, 5]);
        assert_eq!(a.union(&b).minus(&b), a);
        assert_eq!(a.union(&b).intersect(&a), a);
    }

    #[test]
    fn separate_batches_keep_nested_and_tagged_keys_correlated() {
        // Both tags carry the same nested record. Only the tag distinguishes them.
        let payload = |ids: &[u64]| {
            Tile::record(HashMap::from([(
                "site".into(),
                Tile::from_uints(ids.to_vec()),
            )]))
        };
        let tags = Tile::Union(TagMap::from_arms(vec![
            (
                FieldKey::Index(0),
                UnionArm::new(vec![0, 2], payload(&[7, 9])),
            ),
            (
                FieldKey::Index(1),
                UnionArm::new(vec![1, 3], payload(&[7, 9])),
            ),
        ]));
        let nested = payload(&[0, 1, 2, 3]);
        let records = |x: Tile, y: Tile| {
            Tile::record(HashMap::from([("customer".into(), x), ("order".into(), y)]))
        };
        let batch = |customers: &[usize], orders: &[usize]| {
            Predicate::from_column_value(&records(
                tags.select_indices(customers.iter().copied(), customers.len()),
                nested.select_indices(orders.iter().copied(), orders.len()),
            ))
        };
        let a = batch(&[0, 1, 2, 0], &[0, 1, 2, 0]);
        let b = batch(&[2, 1, 3], &[2, 0, 3]);
        assert!(
            matches!(a, Predicate::Record(RecordPredicate::Indexed(_)))
                && matches!(b, Predicate::Record(RecordPredicate::Indexed(_)))
        );
        assert_eq!(Predicate::True.intersect(&a), a);
        let joined = Predicate::union_all(vec![a.clone(), b.clone()]);
        let Predicate::Record(RecordPredicate::Indexed(joint)) = &joined else {
            panic!("batches of the same key type must share one index");
        };
        let products = joint.products();
        let intersection = a.intersect(&b);
        let remaining = joined.minus(&a);
        let complement = Predicate::True.minus(&a);
        let binary_union = a.union(&b);
        let expanded = joined.structural_region();
        for x in 0..4 {
            for y in 0..4 {
                let key = records(tags.slice(x..x + 1), nested.slice(y..y + 1)).index_at(0);
                let in_a = x < 3 && x == y;
                let in_b = [(2, 2), (1, 0), (3, 3)].contains(&(x, y));
                assert_eq!(a.contains(&key), in_a);
                assert_eq!(joined.contains(&key), in_a || in_b);
                assert_eq!(binary_union.contains(&key), in_a || in_b);
                assert_eq!(expanded.contains(&key), in_a || in_b);
                assert_eq!(
                    products.iter().filter(|p| p.contains(&key)).count(),
                    usize::from(in_a || in_b)
                );
                assert_eq!(intersection.contains(&key), in_a && in_b);
                assert_eq!(remaining.contains(&key), in_b && !in_a);
                assert_eq!(complement.contains(&key), !in_a);
            }
        }
        assert!(remaining.minus(&b).is_false());
        let tag_zero = a.minus(&batch(&[1, 3], &[1, 0]));
        let site = Extent::Record(HashMap::from([(
            "site".into(),
            Extent::Base(BaseType::UInt),
        )]));
        let narrowed = Extent::Record(HashMap::from([
            (
                "customer".into(),
                Extent::Union(TagMap::from_arms(vec![(FieldKey::Index(0), site.clone())])),
            ),
            ("order".into(), site),
        ]));
        assert!(matches!(
            tag_zero,
            Predicate::Record(RecordPredicate::Indexed(_))
        ));
        assert!(tag_zero.is_applicable_to(&narrowed));
        assert!(!a.is_applicable_to(&narrowed));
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
    fn indexed_scalar_fields_accept_the_same_extents_as_their_points() {
        let source = crate::interpreter::TestDataSource::new(
            "source",
            crate::ccl::Type::Base(BaseType::Int),
            Extent::Base(BaseType::Int),
        );
        for (kind, column) in [
            (
                Kind::Bool,
                Tile::Scalar(ColumnValue::Bools(vec![false, true])),
            ),
            (Kind::Int, Tile::from_ints(vec![-1, 2])),
            (Kind::UInt, Tile::from_uints(vec![7, 9])),
            (Kind::Text, Tile::strings(&["a", "b"])),
        ] {
            let keys = Tile::record(HashMap::from([
                ("step".into(), Tile::from_uints(vec![0, 1])),
                ("item".into(), column),
            ]));
            let region = Predicate::from_column_value(&keys);
            assert!(
                matches!(region, Predicate::Record(RecordPredicate::Indexed(_))),
                "the paired keys exercise indexed record validation"
            );
            for item in [
                Extent::Base(BaseType::Bool),
                Extent::Base(BaseType::Int),
                Extent::Base(BaseType::UInt),
                Extent::Base(BaseType::String),
                Extent::uint_range_interval(5, 10),
                Extent::restricted(Extent::Base(BaseType::UInt)),
                Extent::DataSourceDomain(source.runtime()),
            ] {
                let expected = Predicate::point(kind.sample()).is_applicable_to(&item);
                let extent = Extent::record(HashMap::from([
                    ("step".into(), Extent::Base(BaseType::UInt)),
                    ("item".into(), item),
                ]));
                assert_eq!(
                    region.is_applicable_to(&extent),
                    expected,
                    "an indexed {kind:?} field and its point agree on {extent:?}"
                );
            }
        }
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
        let beyond = Int::from(i64::MAX) + Int::from(1);
        assert_eq!(
            signed.cut(&Value::int(i64::MAX), true),
            Some(Cut::Int(beyond))
        );
        let least = Value::Int(Int::from(i64::MIN) - Int::from(1));
        for v in [
            least,
            Value::int(i64::MIN),
            Value::int(-1),
            Value::int(0),
            Value::int(i64::MAX),
        ] {
            let lo = signed.cut(&v, false).unwrap();
            let end = signed.cut(&v, true).unwrap();
            assert_eq!(signed.interval(&lo, &end), Interval::closed(v.clone(), v));
        }
        assert_eq!(signed.bounds(), (Cut::BeforeInts, Cut::End));
        assert_eq!(
            signed.interval(&Cut::BeforeInts, &Cut::End),
            Interval::unbounded()
        );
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
