//! The bookkeeping of a memoized walk over a graph that may cycle, which finishes each strongly
//! connected component it discovers before any result inside the component is final.
//!
//! The solver's walks over the bound graph ([`super::compact`]'s `compact_go` and
//! [`super::spec_key`]'s `key_go`) each compute one value per key, and a key's value is computed
//! from the values of the keys its bounds reach. The graph cycles:
//! inference records `?a <: ?b` and `?b <: ?a` alike, and a data domain is drawn in both
//! directions. A key reached again while it is being expanded is a **back edge**.
//!
//! A value computed from back edges depends on the path that reached it unless the walk knows
//! what each back edge stands for. This walk keeps, for each key, its value from the previous
//! round of its component, and a back edge reads that value. So a key's value depends only on
//! the key and the previous round, which a whole round shares. The walk memoizes a value inside
//! a component that is still open (**pending**), and a reuse joins the reusing key to that
//! component.
//!
//! A key whose expansion reached no key entered before it is the **root** of a component
//! (Tarjan's algorithm, run online: the graph is discovered by the walk). The component is
//! every key finished since the root was entered that is still pending. A component with no
//! cycle is final at once. A cyclic one is walked again from its root until a round leaves
//! every member's value unchanged; the first round reads nothing at a back edge. The members'
//! values are then final.
//!
//! The values must form a fixpoint that a round reaches, which holds where a key's value
//! merges what its bounds contribute by an operation where merging a value again changes
//! nothing. A component still changing after the walk's bound on rounds is unsettled
//! ([`Exit::Unsettled`]), and the caller decides what that means.
//!
//! A back edge reads its target's value from the last round, so a contribution travels one
//! back edge per round, and a component that is a long chain takes as many rounds as it is
//! long. A **uniform** key is one whose value is the merge of its bounds' values, each carried
//! unchanged ([`ComponentWalk::exit`]'s caller says which keys are). In a component of uniform
//! keys every member reaches every contribution the root's first round merged and adds
//! nothing. The second round starts every back edge from the root's value, so each member's
//! value holds all of it. The second round checks each member's own merge against the seed. A
//! merge that records which contribution it met first keeps that member's first contribution.
//!
//! A back edge through a structural intermediary is a recursive type rather than a cycle of
//! one value, and the walk does not iterate over it: the caller answers it with a placeholder
//! or truncates it, and [`ComponentWalk::recursive_edge`] keeps every key above its target from
//! being memoized ([`ComponentWalk::taint_from`] in general).
//!
//! A return along the chain under a different substitution also reads nothing. The result
//! depends on the expansion that cut off that edge. The same cutoff applies throughout the
//! parent expansion. Within it, subsequent paths can share the result, subject to the same
//! round checks as an ordinary read. It expires as soon as the parent returns.

use std::collections::HashMap;
use std::hash::Hash;

/// Where a key entered at some index stands.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Status {
    /// Being expanded.
    Expanding,
    /// Finished, in a component that is still open.
    Pending,
    /// Finished in a finished component.
    Final,
    /// Finished in a round its component has since discarded.
    Stale,
}

/// A key being expanded.
struct Frame<K> {
    key: (K, usize),
    index: usize,
    /// The lowest index of a key in an open component that this expansion reached.
    low: usize,
    /// The lowest index of a key a recursive edge or a truncation below this expansion keeps
    /// from being memoized: this key's value is memoizable if its index is lower.
    tainted_from: usize,
    /// First index above a back edge reached under a different context.
    scoped_from: usize,
    /// Whether a back edge returned to this key itself.
    self_edge: bool,
}

/// How a key's expansion finished ([`ComponentWalk::exit`]).
pub(super) enum Exit {
    /// The value is final, or pending in an open component; memoize it under `index` unless
    /// `memoizable` is false: a recursive edge or a truncation below it reached above it.
    Done { index: usize, memoizable: bool },
    /// The key is the root of a cyclic component whose round changed a value: expand it again.
    Rerun,
    /// The key is the root of a cyclic component still changing after the walk's bound on
    /// rounds. Its members' values are discarded.
    Unsettled { limit: usize },
}

/// One completed visit whose component is still open. A later visit may use
/// the same key before this visit's component consumes its value.
struct Pending<K, V> {
    index: usize,
    key: (K, usize),
    uniform: bool,
    value: V,
}

/// The previous round belongs to its component. A nested component can finish a visit
/// to the same key without finishing its enclosing component's round.
struct Round<K, V> {
    previous: HashMap<(K, usize), V>,
    attempts: usize,
}

/// The state of one walk ([`self`](self)).
pub(super) struct ComponentWalk<K, V, C = ()> {
    status: Vec<Status>,
    /// A read depending on a truncated back edge is local to its parent expansion.
    scoped: HashMap<usize, usize>,
    frames: Vec<Frame<K>>,
    expanding: HashMap<K, (usize, usize)>,
    /// The contexts in which a variable has been expanded. Interned per variable because
    /// substitutions have equality but no hash. Entering a key scans its contexts, so entering
    /// one key under N distinct contexts takes O(N²) comparisons. Context IDs must stay stable
    /// across rounds while an open component can still refer to them.
    contexts: HashMap<K, Vec<C>>,
    /// Finished keys in open components, in entry order, each with whether it is uniform:
    /// Tarjan's stack.
    open: Vec<Pending<K, V>>,
    rounds: HashMap<(K, usize), Round<K, V>>,
    /// The enclosing component roots that have a previous round, in entry order.
    active_rounds: Vec<(usize, (K, usize))>,
    /// The bound on [`rounds`](Self::rounds).
    max_rounds: usize,
}

impl<K: Clone + Eq + Hash, V: Clone + PartialEq, C: Clone + PartialEq> ComponentWalk<K, V, C> {
    /// A walk that walks a cyclic component at most `max_rounds` times.
    pub(super) fn new(max_rounds: usize) -> Self {
        ComponentWalk {
            status: Vec::new(),
            scoped: HashMap::new(),
            frames: Vec::new(),
            expanding: HashMap::new(),
            contexts: HashMap::new(),
            open: Vec::new(),
            rounds: HashMap::new(),
            active_rounds: Vec::new(),
            max_rounds,
        }
    }

    /// Whether `key` is being expanded.
    pub(super) fn expanding(&self, key: &K) -> bool {
        self.expanding.contains_key(key)
    }

    /// The keys being expanded.
    pub(super) fn expanding_keys(&self) -> impl Iterator<Item = &K> {
        self.expanding.keys()
    }

    /// Start expanding `key`, which is not being expanded.
    pub(super) fn enter(&mut self, key: K, context: &C) {
        let contexts = self.contexts.entry(key.clone()).or_default();
        let context_id = contexts
            .iter()
            .position(|c| c == context)
            .unwrap_or_else(|| {
                let id = contexts.len();
                contexts.push(context.clone());
                id
            });
        let index = self.status.len();
        self.status.push(Status::Expanding);
        let previous = self.expanding.insert(key.clone(), (index, context_id));
        debug_assert!(
            previous.is_none(),
            "a key entered while it is being expanded"
        );
        let key = (key, context_id);
        if self.rounds.contains_key(&key) {
            self.active_rounds.push((index, key.clone()));
        }
        self.frames.push(Frame {
            key,
            index,
            low: index,
            tainted_from: usize::MAX,
            scoped_from: usize::MAX,
            self_edge: false,
        });
    }

    /// The value a back edge to `key`, which is being expanded, reads: `key`'s value in its
    /// component's last round, `None` in the first.
    pub(super) fn back_edge(&mut self, key: &K, context: &C) -> Option<V> {
        let (index, context_id) = self.expanding[key];
        let top = self
            .frames
            .last_mut()
            .expect("a back edge is read inside an expansion");
        if &self.contexts[key][context_id] != context {
            top.scoped_from = top.scoped_from.min(index + 1);
            return None;
        }
        top.low = top.low.min(index);
        if index == top.index {
            top.self_edge = true;
        }
        let member = (key.clone(), context_id);
        self.active_rounds
            .iter()
            .rev()
            .filter(|(root, _)| *root <= index)
            .find_map(|(_, root)| self.rounds[root].previous.get(&member).cloned())
    }

    /// Record an edge to `key`, which is being expanded, that the caller answers as a
    /// recursive type: no key entered after `key` and above this edge is memoized.
    pub(super) fn recursive_edge(&mut self, key: &K) {
        let (index, _) = self.expanding[key];
        self.taint_from(index + 1);
    }

    /// The index of the innermost key being expanded.
    pub(super) fn innermost(&self) -> Option<usize> {
        self.frames.last().map(|f| f.index)
    }

    /// The index the next key entered takes: every key entered from here on has this index or
    /// a higher one.
    pub(super) fn next_index(&self) -> usize {
        self.status.len()
    }

    /// The index `key`, which is being expanded, was entered at.
    pub(super) fn entered_at(&self, key: &K) -> usize {
        self.expanding[key].0
    }

    /// Keep every key being expanded whose index is `index` or higher from being memoized.
    pub(super) fn taint_from(&mut self, index: usize) {
        if let Some(top) = self.frames.last_mut() {
            top.tainted_from = top.tainted_from.min(index);
        }
    }

    /// Whether a value memoized under `index` may be reused here. A value in an open component
    /// joins the current key to that component.
    pub(super) fn reuse(&mut self, index: usize) -> bool {
        let status = self.status[index];
        match status {
            Status::Expanding => unreachable!("a value is memoized only once its key finishes"),
            Status::Stale => return false,
            Status::Pending | Status::Final => {}
        }
        if let Some(&parent) = self.scoped.get(&index) {
            if self.status[parent] != Status::Expanding {
                return false;
            }
            // The parent already inherited every cutoff when the child returned.
            // Reads between here and that parent must stay local to it as well.
            let top = self.frames.last_mut().expect("the parent is active");
            top.scoped_from = top.scoped_from.min(parent + 1);
        }
        if status == Status::Pending {
            let top = self.frames.last_mut().expect("a component is open");
            top.low = top.low.min(index);
        }
        true
    }

    /// Finish expanding the innermost key, whose value is `value`. `uniform` says the value is
    /// the merge of its bounds' values, each carried unchanged ([`self`](self)).
    pub(super) fn exit(&mut self, value: &V, uniform: bool) -> Exit {
        let frame = self.frames.pop().expect("an exit matches an enter");
        self.expanding.remove(&frame.key.0);
        if let Some(parent) = self.frames.last_mut() {
            parent.low = parent.low.min(frame.low);
            parent.tainted_from = parent.tainted_from.min(frame.tainted_from);
            parent.scoped_from = parent.scoped_from.min(frame.scoped_from);
            if frame.index >= frame.scoped_from && frame.index < frame.tainted_from {
                self.scoped.insert(frame.index, parent.index);
            }
        }
        let index = frame.index;
        let continuing = self
            .active_rounds
            .last()
            .is_some_and(|(root, _)| *root == index);
        if continuing {
            self.active_rounds.pop();
        }
        let memoizable = index < frame.tainted_from;
        if frame.low < index {
            if continuing {
                self.rounds.remove(&frame.key);
            }
            self.status[index] = Status::Pending;
            self.open.push(Pending {
                index,
                key: frame.key,
                uniform,
                value: value.clone(),
            });
            return Exit::Done { index, memoizable };
        }
        let first = self.open.partition_point(|member| member.index < index);
        if first == self.open.len() && !frame.self_edge {
            if continuing {
                self.rounds.remove(&frame.key);
            }
            self.status[index] = Status::Final;
            return Exit::Done { index, memoizable };
        }
        let member_count = self.open.len() - first;
        let mut members = Vec::with_capacity(member_count);
        let mut current = HashMap::with_capacity(member_count + 1);
        let mut all_uniform = uniform;
        for member in self.open.drain(first..) {
            members.push(member.index);
            current.insert(member.key, member.value);
            all_uniform &= member.uniform;
        }
        current.insert(frame.key.clone(), value.clone());
        let round = self
            .rounds
            .entry(frame.key.clone())
            .or_insert_with(|| Round {
                previous: HashMap::new(),
                attempts: 0,
            });
        let settled = current
            .iter()
            .all(|(key, value)| round.previous.get(key) == Some(value));
        let seed = round.attempts == 0 && all_uniform;
        round.attempts += 1;
        // A contribution can cross only one back edge per round. A long component
        // needs its own length in rounds before the bound on additional rounds applies.
        let limit = self.max_rounds.saturating_add(members.len());
        let unsettled = !settled && round.attempts >= limit;
        let settles = if settled {
            Status::Final
        } else {
            Status::Stale
        };
        for member in members {
            self.status[member] = settles;
        }
        self.status[index] = if unsettled { Status::Final } else { settles };
        if !settled && !unsettled {
            if seed {
                round
                    .previous
                    .extend(current.into_keys().map(|key| (key, value.clone())));
            } else {
                round.previous.extend(current);
            }
        }
        if settled || unsettled {
            self.rounds.remove(&frame.key);
        }
        if settled {
            Exit::Done { index, memoizable }
        } else if unsettled {
            Exit::Unsettled { limit }
        } else {
            Exit::Rerun
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn a_context_dependent_read_expires_with_the_expansion_it_met() {
        let mut walk = ComponentWalk::new(4);
        let finish = |walk: &mut ComponentWalk<&str, u32, u32>| {
            let Exit::Done {
                index,
                memoizable: true,
            } = walk.exit(&1, false)
            else {
                panic!("a change of context truncates the edge without starting another round");
            };
            index
        };
        walk.enter("outer", &0);
        walk.enter("inner", &0);
        walk.enter("shared", &0);
        assert_eq!(walk.back_edge(&"outer", &1), None);
        assert_eq!(walk.back_edge(&"inner", &1), None);
        let shared = finish(&mut walk);
        walk.enter("other path", &0);
        assert!(walk.reuse(shared));
        let other = finish(&mut walk);
        let inner = finish(&mut walk);
        assert!(!walk.reuse(shared));
        assert!(!walk.reuse(other));
        assert!(walk.reuse(inner));
        walk.enter("inner", &0);
        assert!(!walk.reuse(shared), "a new expansion of the same key");
        finish(&mut walk);
        let outer = finish(&mut walk);
        assert!(!walk.reuse(inner));
        assert!(walk.reuse(outer));
    }

    #[test]
    fn a_structural_cycle_still_prevents_reuse() {
        let mut walk = ComponentWalk::new(4);
        walk.enter("outer", &0);
        walk.enter("inner", &0);
        walk.recursive_edge(&"outer");
        assert!(matches!(
            walk.exit(&1, false),
            Exit::Done {
                memoizable: false,
                ..
            }
        ));
    }

    #[test]
    fn a_nested_component_keeps_the_enclosing_rounds_values() {
        let visit_member = |walk: &mut ComponentWalk<&str, u32>, expected| {
            walk.enter("shared", &());
            assert_eq!(walk.back_edge(&"outer", &()), expected);
            assert!(matches!(walk.exit(&1, false), Exit::Done { .. }));
        };
        let visit_nested = |walk: &mut ComponentWalk<&str, u32>| {
            walk.enter("shared", &());
            assert_eq!(walk.back_edge(&"shared", &()), Some(1));
            assert!(matches!(walk.exit(&2, false), Exit::Rerun));
            walk.enter("shared", &());
            assert_eq!(walk.back_edge(&"shared", &()), Some(2));
            assert!(matches!(walk.exit(&2, false), Exit::Done { .. }));
        };
        for nested_first in [true, false] {
            let mut walk = ComponentWalk::new(4);
            walk.enter("outer", &());
            visit_member(&mut walk, None);
            assert!(matches!(walk.exit(&1, false), Exit::Rerun));

            walk.enter("outer", &());
            // A separate nested cycle visits the same key as the outer component.
            if nested_first {
                visit_nested(&mut walk);
                visit_member(&mut walk, Some(1));
            } else {
                visit_member(&mut walk, Some(1));
                visit_nested(&mut walk);
            }
            assert!(matches!(walk.exit(&1, false), Exit::Done { .. }));
        }
    }

    /// A graph whose nodes each hold labels, every edge carrying a node's labels to its
    /// predecessor through a map of labels, `None` for the identity; a node's value is its
    /// labels and every successor's value carried back through the edge.
    struct Graph {
        labels: Vec<BTreeSet<u32>>,
        edges: Vec<Vec<Edge>>,
    }

    /// The node an edge reaches and the map it carries labels through.
    type Edge = (usize, Option<fn(u32) -> u32>);

    struct Walk<'g> {
        graph: &'g Graph,
        walk: ComponentWalk<usize, BTreeSet<u32>>,
        memo: HashMap<usize, (BTreeSet<u32>, usize)>,
        expansions: usize,
    }

    impl Walk<'_> {
        fn value(&mut self, node: usize) -> BTreeSet<u32> {
            if self.walk.expanding(&node) {
                return self.walk.back_edge(&node, &()).unwrap_or_default();
            }
            if let Some((value, index)) = self.memo.get(&node)
                && self.walk.reuse(*index)
            {
                return value.clone();
            }
            let graph = self.graph;
            // Every edge out of the node carries labels unchanged.
            let uniform = graph.edges[node].iter().all(|(_, f)| f.is_none());
            loop {
                self.walk.enter(node, &());
                self.expansions += 1;
                let mut value = graph.labels[node].clone();
                for (to, f) in &graph.edges[node] {
                    let below = self.value(*to);
                    value.extend(below.into_iter().map(|l| f.map_or(l, |f| f(l))));
                }
                match self.walk.exit(&value, uniform) {
                    Exit::Done { index, .. } => {
                        self.memo.insert(node, (value.clone(), index));
                        return value;
                    }
                    Exit::Rerun => {}
                    Exit::Unsettled { .. } => panic!("the toy graph's values settle"),
                }
            }
        }
    }

    fn walk(graph: &Graph) -> Walk<'_> {
        Walk {
            graph,
            walk: ComponentWalk::new(64),
            memo: HashMap::new(),
            expansions: 0,
        }
    }

    /// Two nodes per level, each reaching both nodes of the level below and of the level
    /// above: one component, reached along `2ⁿ` paths. Every node's value is every label, and
    /// each node is expanded in the first round and the second, and no more.
    #[test]
    fn a_uniform_component_settles_in_two_rounds_whatever_its_paths() {
        let levels = 24;
        let nodes = 2 * levels;
        let mut edges = vec![Vec::new(); nodes];
        for level in 0..levels - 1 {
            for from in [2 * level, 2 * level + 1] {
                for to in [2 * level + 2, 2 * level + 3] {
                    edges[from].push((to, None));
                    edges[to].push((from, None));
                }
            }
        }
        let labels = (0..nodes as u32).map(|n| BTreeSet::from([n])).collect();
        let graph = Graph { labels, edges };
        let mut w = walk(&graph);
        let every: BTreeSet<u32> = (0..nodes as u32).collect();
        assert_eq!(w.value(0), every);
        assert_eq!(w.expansions, 2 * nodes, "two rounds of {nodes} nodes");
        for node in 0..nodes {
            assert_eq!(w.value(node), every, "node {node}, reached after the walk");
        }
        assert_eq!(
            w.expansions,
            2 * nodes,
            "every later read is the memoized value"
        );
    }

    #[test]
    fn a_nonuniform_chain_can_need_more_than_sixty_four_rounds() {
        fn id(label: u32) -> u32 {
            label
        }
        let n = 70;
        let mut edges = vec![Vec::new(); n];
        for i in 0..n - 1 {
            edges[i].push((i + 1, Some(id as fn(u32) -> u32)));
            edges[i + 1].push((i, Some(id as fn(u32) -> u32)));
        }
        let labels = (0..n as u32).map(|label| BTreeSet::from([label])).collect();
        let graph = Graph { labels, edges };
        assert_eq!(walk(&graph).value(0), (0..n as u32).collect());
    }

    /// Round a cycle whose edge renames, a label comes back as its image, which the node then
    /// holds too, until a round adds nothing.
    #[test]
    fn a_renaming_cycle_iterates_until_nothing_new_arrives() {
        fn next(label: u32) -> u32 {
            (label + 1) % 5
        }
        let graph = Graph {
            labels: vec![BTreeSet::from([0]), BTreeSet::new()],
            edges: vec![vec![(1, None)], vec![(0, Some(next as fn(u32) -> u32))]],
        };
        let mut w = walk(&graph);
        assert_eq!(w.value(0), (0..5).collect());
        assert_eq!(w.value(1), (1..5).chain(0..1).collect());
    }
}
