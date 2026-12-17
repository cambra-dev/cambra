//! Which cell a path through a reference names (`docs/chl-spec.md`, "Discharging requirements
//! and effects"): the one it selects when its function starts, or when the transaction reading it
//! starts.
//!
//! A function body records each read through a reference at a [`ReadPoint`], and each write that
//! can change what a later read selects: a write or a loan of a cell's part, a call, and a
//! collection built in the body, which runs there. Once
//! inference settles what each call writes, the edge from the body to its function's type
//! restates each read's key ([`ReadPoints::settled`]). A read that no write it can overlap
//! precedes names its path. A read right after the write of exactly its place names the value
//! written there. Any other read's key widens to a wildcard (`src/ccl/design/mutability.md`, "A
//! path through a reference reads it when the function starts").

use std::cell::{Cell, OnceCell};
use std::collections::HashMap;
use std::rc::Rc;

use crate::ccl::Type;
use crate::ccl::capabilities::{Capability, CapabilityVar, Effect, Family};
use crate::ccl::infer::solver::Vars;
use crate::ccl::place::{Footprint, FootprintKey, FootprintRoot, FootprintStep, ReadPoint};
use crate::ccl::provenance::NodeId;

/// A construct a read or a write stands in, which decides what precedes what.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Scope {
    /// A loop's body: a write in it precedes every read in it, on the next iteration.
    Loop(u32),
    /// One arm of a `match` or an `if`: a write in it precedes no read in another arm of the
    /// same, unless a loop around both runs the two in turn.
    Arm { case: u32, arm: u32 },
    /// A transaction's body: a read in it names what it selects when the transaction starts.
    Transaction(u32),
}

/// A read through a reference: the number of writes recorded before it, and the constructs it
/// stands in.
#[derive(Debug)]
struct Point {
    writes: usize,
    scopes: Rc<[Scope]>,
}

/// What a write changes.
#[derive(Debug, Clone)]
enum Change {
    /// A write or a loan of `region`, with the key of the value a write stores there.
    Region {
        region: Footprint,
        value: Option<FootprintKey>,
    },
    /// A call, or a collection built here, which writes what its variable holds once inference
    /// settles it.
    Call(Rc<CapabilityVar>),
}

#[derive(Debug, Clone)]
struct Write {
    change: Change,
    scopes: Rc<[Scope]>,
}

/// One function body's reads through references and the writes that may change what they
/// select.
pub struct ReadPoints {
    /// The lambda whose body this is.
    body: NodeId,
    points: Vec<Point>,
    writes: Vec<Write>,
    /// The constructs open where emission stands.
    open: Vec<Scope>,
    next_scope: u32,
    /// What each call writes, by its index in `writes`, read the first time a key is resolved
    /// once inference has settled the capabilities' types.
    calls: OnceCell<HashMap<usize, Vec<Capability>>>,
    /// Whether `calls` is being read: a call whose capabilities reach back through this body's
    /// own edge sees its reads unresolved.
    settling: Cell<bool>,
}

impl std::fmt::Debug for ReadPoints {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "ReadPoints(body {:?})", self.body)
    }
}

impl PartialEq for ReadPoints {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self, other)
    }
}

impl Eq for ReadPoints {}

impl ReadPoints {
    /// The reads of the body of the lambda `body`, none recorded yet.
    pub fn new(body: NodeId) -> Self {
        ReadPoints {
            body,
            points: Vec::new(),
            writes: Vec::new(),
            open: Vec::new(),
            next_scope: 0,
            calls: OnceCell::new(),
            settling: Cell::new(false),
        }
    }

    fn scopes(&self) -> Rc<[Scope]> {
        match self.points.last() {
            Some(point) if *point.scopes == *self.open => Rc::clone(&point.scopes),
            _ => self.open.as_slice().into(),
        }
    }

    /// The point a read standing here reads at. Two reads with no write between them read at
    /// one point, so they read the same value.
    pub fn point(&mut self) -> ReadPoint {
        let writes = self.writes.len();
        if let Some(last) = self.points.last()
            && last.writes == writes
            && *last.scopes == *self.open
        {
            return ReadPoint {
                body: self.body,
                point: u32::try_from(self.points.len() - 1).expect("a body's reads fit a u32"),
            };
        }
        let scopes = self.scopes();
        self.points.push(Point { writes, scopes });
        ReadPoint {
            body: self.body,
            point: u32::try_from(self.points.len() - 1).expect("a body's reads fit a u32"),
        }
    }

    /// Record a write or a loan of `region` standing here, a write storing the value `value`
    /// keys.
    pub fn write(&mut self, region: Footprint, value: Option<FootprintKey>) {
        let scopes = self.scopes();
        self.writes.push(Write {
            change: Change::Region { region, value },
            scopes,
        });
    }

    /// Record a call standing here, or a collection built here, whose capabilities `var` holds.
    pub fn call(&mut self, var: Rc<CapabilityVar>) {
        let scopes = self.scopes();
        self.writes.push(Write {
            change: Change::Call(var),
            scopes,
        });
    }

    fn fresh_scope(&mut self) -> u32 {
        self.next_scope += 1;
        self.next_scope
    }

    /// Enter a loop's body, until [`Self::leave`].
    pub fn enter_loop(&mut self) {
        let id = self.fresh_scope();
        self.open.push(Scope::Loop(id));
    }

    /// Enter a transaction's body, until [`Self::leave`].
    pub fn enter_transaction(&mut self) {
        let id = self.fresh_scope();
        self.open.push(Scope::Transaction(id));
    }

    /// A `match` or an `if` whose arms [`Self::enter_arm`] enters.
    pub fn case(&mut self) -> u32 {
        self.fresh_scope()
    }

    /// Enter arm `arm` of `case`, until [`Self::leave`].
    pub fn enter_arm(&mut self, case: u32, arm: u32) {
        self.open.push(Scope::Arm { case, arm });
    }

    /// Leave the construct entered last.
    pub fn leave(&mut self) {
        self.open.pop().expect("a construct entered is left once");
    }

    /// What each call writes, read once inference has settled the capabilities' types
    /// ([`crate::ccl::capabilities::capability_types_settled`]): `None` before then, and while
    /// it is being read.
    fn calls(&self, vars: &mut dyn Vars) -> Option<&HashMap<usize, Vec<Capability>>> {
        if let Some(calls) = self.calls.get() {
            return Some(calls);
        }
        let solver = vars.run_mut()?;
        if !crate::ccl::capabilities::capability_types_are_settled(solver) || self.settling.get() {
            return None;
        }
        self.settling.set(true);
        let calls = self
            .writes
            .iter()
            .enumerate()
            .filter_map(|(i, write)| match &write.change {
                Change::Call(var) => Some((
                    i,
                    var.resolved(solver)
                        .into_iter()
                        .map(|located| located.item)
                        .collect(),
                )),
                Change::Region { .. } => None,
            })
            .collect();
        self.settling.set(false);
        Some(self.calls.get_or_init(|| calls))
    }

    /// The variables of the calls this body makes, in order.
    pub fn calls_made(&self) -> impl Iterator<Item = &Rc<CapabilityVar>> {
        self.writes.iter().filter_map(|write| match &write.change {
            Change::Call(var) => Some(var),
            Change::Region { .. } => None,
        })
    }

    /// These reads at a copy of the body, whose capabilities name the copy's binders: each
    /// write's region and value restated by `rename`, and each call's variable the next of
    /// `calls`, the copy's for [`Self::calls_made`].
    pub fn renamed(
        &self,
        rename: &mut impl FnMut(&FootprintKey) -> FootprintKey,
        calls: Vec<Rc<CapabilityVar>>,
    ) -> Self {
        let mut calls = calls.into_iter();
        let rename_region =
            |region: &Footprint, rename: &mut dyn FnMut(&FootprintKey) -> FootprintKey| {
                let mut region = region.clone();
                if let FootprintRoot::Cell { key: Some(key), .. } = &mut region.root {
                    *key = rename(key);
                }
                region
            };
        ReadPoints {
            body: self.body,
            points: self
                .points
                .iter()
                .map(|p| Point {
                    writes: p.writes,
                    scopes: Rc::clone(&p.scopes),
                })
                .collect(),
            writes: self
                .writes
                .iter()
                .map(|write| Write {
                    change: match &write.change {
                        Change::Region { region, value } => Change::Region {
                            region: rename_region(region, rename),
                            value: value.as_ref().map(&mut *rename),
                        },
                        Change::Call(_) => Change::Call(
                            calls.next().expect("a copy names a variable for each call"),
                        ),
                    },
                    scopes: Rc::clone(&write.scopes),
                })
                .collect(),
            open: Vec::new(),
            next_scope: self.next_scope,
            calls: OnceCell::new(),
            settling: Cell::new(false),
        }
    }

    /// These reads as [`Settled::resolve`] restates keys by them.
    ///
    /// Until inference settles what the body's calls write, a read keeps its point: this answers
    /// `None` then.
    pub fn settled(&self, vars: &mut dyn Vars) -> Option<Settled<'_>> {
        Some(Settled {
            reads: self,
            calls: self.calls(vars)?,
        })
    }

    fn resolve_in(
        &self,
        calls: &HashMap<usize, Vec<Capability>>,
        key: &FootprintKey,
    ) -> Option<FootprintKey> {
        key.mapped_terms(&mut |term| self.resolve_read(calls, term))
    }

    /// `term` restated where it is a read of this body, with the projections that select the
    /// place it reads: `(*r).target` in `r->target`.
    fn resolve_read(
        &self,
        calls: &HashMap<usize, Vec<Capability>>,
        term: &FootprintKey,
    ) -> Option<Option<FootprintKey>> {
        let mut steps = Vec::new();
        let mut base = term;
        while let FootprintKey::Project(value, step) = base {
            steps.push(step.as_ref().clone());
            base = value;
        }
        let FootprintKey::Deref(reference, Some(at)) = base else {
            return None;
        };
        if at.body != self.body {
            return None;
        }
        steps.reverse();
        let point = &self.points[at.point as usize];
        let place = Footprint {
            root: FootprintRoot::Cell {
                binding: None,
                addresses: Box::new(Type::Hole),
                key: Some(reference.as_ref().clone()),
            },
            path: steps.clone(),
        };
        let mut before = self
            .writes
            .iter()
            .enumerate()
            .filter(|(i, write)| precedes(*i, write, point))
            .filter(|(i, write)| may_change(&write.change, calls.get(i), &place));
        let resolved = match (before.next(), before.next()) {
            (None, _) => self.resolve_in(calls, reference).map(|reference| {
                steps.into_iter().fold(
                    FootprintKey::Deref(Box::new(reference), None),
                    |value, step| FootprintKey::Project(Box::new(value), Box::new(step)),
                )
            }),
            (Some((i, write)), None) if dominates(i, write, point) => match &write.change {
                Change::Region {
                    region,
                    value: Some(value),
                } if is_place(region, reference, &steps) => self.resolve_in(calls, value),
                _ => None,
            },
            _ => None,
        };
        Some(resolved)
    }
}

/// A body's reads once inference has settled what its calls write ([`ReadPoints::settled`]).
pub struct Settled<'a> {
    reads: &'a ReadPoints,
    calls: &'a HashMap<usize, Vec<Capability>>,
}

impl Settled<'_> {
    /// `key` with each read of this body restated as the cell it names: its path when the
    /// function starts, the value a write right before it stored, or `None`, a wildcard, where
    /// no path names it. A key read in another body is its own.
    pub fn resolve(&self, key: &FootprintKey) -> Option<FootprintKey> {
        if !key.has_read_point() {
            return Some(key.clone());
        }
        self.reads.resolve_in(self.calls, key)
    }
}

/// Whether the write numbered `i` may run before a read at `point`: before it in the body, or
/// after it in a loop around both, which runs it on the iteration before. A read in a
/// transaction sees only that transaction's writes.
fn precedes(i: usize, write: &Write, point: &Point) -> bool {
    let transaction = point
        .scopes
        .iter()
        .rposition(|s| matches!(s, Scope::Transaction(_)));
    if let Some(t) = transaction
        && !write.scopes.contains(&point.scopes[t])
    {
        return false;
    }
    let inside = transaction.map_or(0, |t| t + 1);
    let shared_loop = point.scopes[inside..]
        .iter()
        .any(|s| matches!(s, Scope::Loop(_)) && write.scopes.contains(s));
    if i >= point.writes {
        return shared_loop;
    }
    let other_arm = write.scopes.iter().any(|s| {
        matches!(s, Scope::Arm { case, arm } if point.scopes.iter().any(
            |p| matches!(p, Scope::Arm { case: c, arm: a } if c == case && a != arm)
        ))
    });
    shared_loop || !other_arm
}

/// Whether the write numbered `i` runs before every read at `point`: before it, in every
/// construct it stands in.
fn dominates(i: usize, write: &Write, point: &Point) -> bool {
    i < point.writes && point.scopes.starts_with(&write.scopes)
}

/// Whether `change` may write part of `place`. A call that writes a top, or what a clause
/// variable holds, may write anything.
fn may_change(change: &Change, called: Option<&Vec<Capability>>, place: &Footprint) -> bool {
    match change {
        Change::Region { region, .. } => region.overlaps(place),
        Change::Call(_) => called.is_none_or(|items| {
            items.iter().any(|item| match item {
                Capability::Causes(Effect::WriteCell(region)) => region.overlaps(place),
                Capability::Every(top) => {
                    top.of_causes && top.family.is_none_or(|family| family == Family::WriteCell)
                }
                Capability::Param(param) => param.of_causes,
                _ => false,
            })
        }),
    }
}

/// Whether `region` is the part of the cell `reference` names that `path` selects.
fn is_place(region: &Footprint, reference: &FootprintKey, path: &[FootprintStep]) -> bool {
    matches!(&region.root, FootprintRoot::Cell { binding: None, key: Some(key), .. } if key == reference)
        && region.path == path
}
