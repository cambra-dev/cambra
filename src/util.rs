//! General-purpose utilities shared across the crate's modules.

use std::collections::HashMap;

use log::{debug, trace};
use smol_str::SmolStr;

use crate::interpreter::tuple_field;

/// Run one level of program-dependent recursion. The red zone covers the frames between checks.
#[inline]
pub(crate) fn ensure_sufficient_stack<R>(f: impl FnOnce() -> R) -> R {
    const RED_ZONE: usize = 512 * 1024;
    const STACK_PER_RECURSION: usize = 1024 * 1024;
    stacker::maybe_grow(RED_ZONE, STACK_PER_RECURSION, f)
}

/// Format a map of named fields as either a positional tuple or a named record.
///
/// If every key is a dense `_0`…`_n` sequence, emits `{v0, v1, …}`; otherwise
/// emits `{name: value, …}` with fields sorted alphabetically.
pub(crate) fn fmt_record<V: std::fmt::Display>(
    f: &mut std::fmt::Formatter<'_>,
    fields: &HashMap<SmolStr, V>,
) -> std::fmt::Result {
    let is_tuple = (0..fields.len()).all(|i| fields.contains_key(&tuple_field(i)));
    if is_tuple {
        let mut ordered: Vec<(usize, &V)> = fields
            .iter()
            .map(|(k, v)| (k[1..].parse::<usize>().unwrap(), v))
            .collect();
        ordered.sort_by_key(|(i, _)| *i);
        let strs: Vec<String> = ordered.iter().map(|(_, v)| format!("{v}")).collect();
        write!(f, "{{{}}}", strs.join(", "))
    } else {
        let mut field_strs: Vec<String> = fields
            .iter()
            .map(|(name, v)| format!("{name}: {v}"))
            .collect();
        field_strs.sort();
        write!(f, "{{{}}}", field_strs.join(", "))
    }
}

/// Format the arms of a tagged sum in CHL's surface syntax:
/// `` {`arm₀{P₀} | `arm₁{P₁}} ``.
///
/// `arms` supplies each tag with its payload **already rendered**, or `None`
/// when the arm stores nothing — the nullary constructor, whose payload type is
/// `Unit`. A nullary arm is written bare (`` `abort ``), matching the surface
/// spelling `` {`arm} `` rather than an explicit `` `abort{Unit} ``.
///
/// A payload that already renders brace-delimited — a record, or a nested sum —
/// **reuses those braces** instead of doubling them, which is the surface rule
/// that a nested type inside an arm omits its own: `` `arm{a: Int, b: Int} ``,
/// not `` `arm{{a: Int, b: Int}} ``. Nothing is lost to the collapse, because an
/// arm always begins with a backtick — so a brace body that does not is a
/// payload, never an arm list.
///
/// Shared by `Type` and `Extent`, which render the same sums either side of the
/// compile/runtime boundary and must agree: a tag spelled two ways reads as two
/// different things in a tiling-mismatch panic, which is where these strings are
/// most often compared.
/// `open` marks an arm set that commits only to the arms it lists — the demand a
/// `match` with a default arm makes. It renders a trailing `| …` so a demand
/// never reads as an exact sum. Only a *demand* is ever open; every producer of
/// a sum is closed, and the runtime `Extent` cannot be open at all.
pub(crate) fn fmt_variant_arms(
    f: &mut std::fmt::Formatter<'_>,
    arms: impl Iterator<Item = (String, Option<String>)>,
    open: bool,
) -> std::fmt::Result {
    let parts: Vec<String> = arms
        .map(|(tag, payload)| match payload {
            None => format!("`{tag}"),
            // Already `{…}` — a record or a nested sum — so the arm's braces and
            // the payload's are the same pair.
            Some(p) if p.starts_with('{') && p.ends_with('}') => format!("`{tag}{p}"),
            Some(p) => format!("`{tag}{{{p}}}"),
        })
        .collect();
    let ellipsis = if open { " | …" } else { "" };
    write!(f, "{{{}{ellipsis}}}", parts.join(" | "))
}

/// A stack of named-binding scopes supporting lexical shadowing.
///
/// Scopes are entered and exited exclusively through `enter_scope`,
/// which returns a `ScopeGuard` that pops the scope automatically on drop.
/// [`bind`](Self::bind) records a name→value mapping in the innermost scope;
/// [`lookup`](Self::lookup) searches from innermost to outermost, returning the first match.
///
/// This type is generic over the key `K` and the stored value `V` (the example runs as
/// `tests::a_scope_shadows_and_pops_on_drop`; the library builds no doctests, `Cargo.toml`):
/// ```ignore
/// use cambra::util::ScopeStack;
///
/// let mut stack: ScopeStack<String, i32> = ScopeStack::new();
///
/// {
///     let mut scope = stack.enter_scope();
///     scope.bind("x".to_string(), 1);
///     assert_eq!(scope.lookup("x"), Some(&1));
///
///     // Inner scope shadows "x".
///     let mut inner = scope.enter_scope();
///     inner.bind("x".to_string(), 2);
///     assert_eq!(inner.lookup("x"), Some(&2));
///     // `inner` drops here, popping the inner scope.
/// }
/// // `scope` drops here, popping the outer scope.
/// // The stack is now empty; `stack` can be dropped cleanly.
/// ```
pub(crate) struct ScopeStack<K, V> {
    /// Scope stack; innermost scope is last.
    scopes: Vec<HashMap<K, V>>,
}

/// An RAII guard that pops a scope from its [`ScopeStack`] when dropped.
///
/// This struct is created by the [`enter_scope`](ScopeStack::enter_scope) method
/// on [`ScopeStack`]. See its documentation for usage examples.
///
/// `&mut ScopeGuard<'_, V>` deref-coerces to `&mut ScopeStack<V>`, so a guard can
/// be passed wherever a mutable reference to the underlying stack is expected.
///
/// # Warning
///
/// Must be bound to a variable; if dropped immediately (e.g. used as a
/// temporary), the scope opens and closes before any bindings are added,
/// silently falling back to the outer scope.
#[cfg(test)]
#[must_use = "ScopeGuard pops the scope on drop; if unused, the scope closes immediately"]
pub(crate) struct ScopeGuard<'a, K: Eq + std::hash::Hash + std::fmt::Debug, V> {
    stack: &'a mut ScopeStack<K, V>,
}

#[cfg(test)]
impl<'a, K: Eq + std::hash::Hash + std::fmt::Debug, V> std::ops::Deref for ScopeGuard<'a, K, V> {
    type Target = ScopeStack<K, V>;
    fn deref(&self) -> &Self::Target {
        self.stack
    }
}

#[cfg(test)]
impl<'a, K: Eq + std::hash::Hash + std::fmt::Debug, V> std::ops::DerefMut for ScopeGuard<'a, K, V> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.stack
    }
}

#[cfg(test)]
impl<'a, K: Eq + std::hash::Hash + std::fmt::Debug, V> Drop for ScopeGuard<'a, K, V> {
    fn drop(&mut self) {
        // Invariant: `enter_scope` always pushes before handing out this guard,
        // and `scopes` is private, so underflow is impossible in correct code.
        // Avoid double-panic during unwinding for the same reason as `ScopeStack::drop`.
        self.stack.pop_scope();
    }
}

impl<K: Eq + std::hash::Hash + std::fmt::Debug, V> ScopeStack<K, V> {
    /// Create a new, empty scope stack.
    pub(crate) fn new() -> Self {
        ScopeStack { scopes: Vec::new() }
    }

    /// Enter a fresh scope, returning a guard that pops it on drop.
    ///
    /// The scope is pushed immediately and popped when the returned [`ScopeGuard`]
    /// goes out of scope. `&mut guard` deref-coerces to `&mut ScopeStack<V>`, so
    /// the guard can be passed directly to functions expecting `&mut ScopeStack<V>`.
    #[cfg(test)]
    pub(crate) fn enter_scope(&mut self) -> ScopeGuard<'_, K, V> {
        self.push_scope();
        ScopeGuard { stack: self }
    }

    /// Push a fresh scope without returning a guard.
    ///
    /// Prefer `enter_scope` when possible; this is a lower-level
    /// escape hatch for wrapper types (e.g. [`OpConversionContext`](crate::interpreter::operator_conversion::OpConversionContext))
    /// that need to manage scopes on a field while the wrapper itself is borrowed.
    pub(crate) fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    /// Pop the innermost scope.
    ///
    /// Panics on underflow (unless already panicking).  Prefer the drop of a
    /// `ScopeGuard` over calling this directly.
    pub(crate) fn pop_scope(&mut self) {
        if !std::thread::panicking() {
            let popped = self
                .scopes
                .pop()
                .expect("ScopeStack: scope underflow in pop_scope");
            trace!("ScopeStack: pop_scope; popped={:?}", popped.keys());
        } else {
            self.scopes.pop();
        }
    }

    /// Bind `name` to `value` in the innermost scope.
    ///
    /// # Panics
    ///
    /// Panics if called outside of an active scope (no scopes pushed).
    /// In debug builds, also panics if `name` is already bound in the current scope.
    pub(crate) fn bind(&mut self, name: impl Into<K>, value: V) {
        let name = name.into();
        debug!("Binding '{name:?}' in scope");
        let scope = self
            .scopes
            .last_mut()
            .expect("ScopeStack::bind called with no active scope");
        debug_assert!(
            !scope.contains_key(&name),
            "ScopeStack::bind: '{name:?}' already bound in the current scope"
        );
        scope.insert(name, value);
    }

    /// How many scopes are open.
    pub(crate) fn depth(&self) -> usize {
        self.scopes.len()
    }

    /// Bind `name` to `value` in the scope at `depth`, counted from the outermost: a binding
    /// that belongs to an enclosing scope while inner ones are open.
    ///
    /// # Panics
    ///
    /// Panics if no scope is open at `depth`. In debug builds, also panics if `name` is
    /// already bound there.
    pub(crate) fn bind_at(&mut self, depth: usize, name: impl Into<K>, value: V) {
        let name = name.into();
        let scope = self
            .scopes
            .get_mut(depth)
            .expect("ScopeStack::bind_at called with no scope at that depth");
        debug_assert!(
            !scope.contains_key(&name),
            "ScopeStack::bind_at: '{name:?}' already bound in that scope"
        );
        scope.insert(name, value);
    }

    /// Set aside every scope deeper than `depth`, innermost last, for [`resume`](Self::resume)
    /// to reopen: the scope at `depth` is then the innermost.
    pub(crate) fn suspend_above(&mut self, depth: usize) -> Vec<HashMap<K, V>> {
        self.scopes.split_off(depth)
    }

    /// Reopen the scopes [`suspend_above`](Self::suspend_above) set aside.
    pub(crate) fn resume(&mut self, suspended: Vec<HashMap<K, V>>) {
        self.scopes.extend(suspended);
    }

    /// Look up `name` from innermost scope outward, returning the first match.
    pub(crate) fn lookup<Q>(&self, name: &Q) -> Option<&V>
    where
        K: std::borrow::Borrow<Q>,
        Q: Eq + std::hash::Hash + ?Sized,
    {
        self.scopes.iter().rev().find_map(|s| s.get(name))
    }
}

impl<K, V> Drop for ScopeStack<K, V> {
    fn drop(&mut self) {
        // If we are already panicking, don't double-panic (which aborts).
        if !std::thread::panicking() && !self.scopes.is_empty() {
            panic!(
                "ScopeStack dropped with {} active scopes! This indicates a scope-management bug (missing pop/drop).",
                self.scopes.len()
            );
        }
    }
}

impl<K: Eq + std::hash::Hash + std::fmt::Debug, V> Default for ScopeStack<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

/// The strongly connected components of `successors` that contain a cycle:
/// every component with more than one vertex, plus every vertex with a
/// self-loop. They come out in [`strongly_connected`]'s order.
pub(crate) fn cyclic_components(successors: &[Vec<usize>]) -> Vec<Vec<usize>> {
    strongly_connected(successors)
        .into_iter()
        .filter(|c| c.len() > 1 || successors[c[0]].contains(&c[0]))
        .collect()
}

/// The strongly connected components of the graph `successors`, by Tarjan's
/// algorithm. Components come out in reverse topological order of the
/// condensation: a component comes out after every component it reaches.
/// Components that neither reaches come out in the order the depth-first
/// search, which takes roots by ascending vertex and successors in list order,
/// finishes them. A component's members come out in stack-pop order, not
/// sorted.
fn strongly_connected(successors: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct Tarjan<'a> {
        successors: &'a [Vec<usize>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        components: Vec<Vec<usize>>,
    }

    impl Tarjan<'_> {
        fn visit(&mut self, v: usize) {
            self.index[v] = Some(self.next);
            self.low[v] = self.next;
            self.next += 1;
            self.stack.push(v);
            self.on_stack[v] = true;
            for &w in &self.successors[v] {
                match self.index[w] {
                    None => {
                        self.visit(w);
                        self.low[v] = self.low[v].min(self.low[w]);
                    }
                    Some(w_index) if self.on_stack[w] => {
                        self.low[v] = self.low[v].min(w_index);
                    }
                    Some(_) => {}
                }
            }
            if Some(self.low[v]) == self.index[v] {
                let mut component = Vec::new();
                loop {
                    let w = self.stack.pop().expect("v is on the stack");
                    self.on_stack[w] = false;
                    component.push(w);
                    if w == v {
                        break;
                    }
                }
                self.components.push(component);
            }
        }
    }

    let n = successors.len();
    let mut tarjan = Tarjan {
        successors,
        index: vec![None; n],
        low: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        next: 0,
        components: Vec::new(),
    };
    for v in 0..n {
        if tarjan.index[v].is_none() {
            tarjan.visit(v);
        }
    }
    tarjan.components
}

/// The TCP port `server` is listening on, or `requested` for a server that is
/// not on one.
///
/// The inspector's and the control port's startup lines both print this
/// rather than the port asked for: they differ under port `0`, where the OS
/// picks a free port, and printing `0` would leave nothing able to reach the
/// server.
pub(crate) fn bound_port(server: &tiny_http::Server, requested: u16) -> u16 {
    server
        .server_addr()
        .to_ip()
        .map_or(requested, |addr| addr.port())
}

#[cfg(test)]
mod tests {
    use super::cyclic_components;

    #[test]
    fn a_scope_shadows_and_pops_on_drop() {
        use super::ScopeStack;

        let mut stack: ScopeStack<String, i32> = ScopeStack::new();
        {
            let mut scope = stack.enter_scope();
            scope.bind("x".to_string(), 1);
            assert_eq!(scope.lookup("x"), Some(&1));

            // Inner scope shadows "x".
            let mut inner = scope.enter_scope();
            inner.bind("x".to_string(), 2);
            assert_eq!(inner.lookup("x"), Some(&2));
            // `inner` drops here, popping the inner scope.
        }
        // `scope` drops here, popping the outer scope.
        // The stack is now empty; `stack` can be dropped cleanly.
    }

    /// `0 ↔ 1` is a two-vertex cycle, `2` a self-loop, and `3` a vertex on no
    /// cycle.
    #[test]
    fn cyclic_components_keeps_cycles_and_self_loops_only() {
        let successors = vec![vec![1], vec![0], vec![2], vec![]];
        let mut components = cyclic_components(&successors);
        for component in &mut components {
            component.sort_unstable();
        }
        components.sort();
        assert_eq!(components, vec![vec![0, 1], vec![2]]);
    }
}
