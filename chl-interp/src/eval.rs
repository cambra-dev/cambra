//! Evaluating a CHL program to what each of its sinks received.
//!
//! A trailing bare expression is evaluated and observed by nothing: a program's observable is
//! its sinks.
//!
//! # Passes
//!
//! A read of a channel denotes its whole collection, which evaluation in program order may not
//! have built yet: a feed that runs later, such as one in a function called later, is part of
//! it. So a program runs in passes, each in program order.
//!
//! - A pass answers a read of a channel an earlier pass completed with that channel's final
//!   contents, and a read of any other channel with [`Value::Pending`].
//! - Pending absorbs. A value computed from a pending one is pending, a write of one leaves the
//!   variable pending for every later read, and a branch, arm, loop body or operand whose
//!   running depends on one runs speculatively: every effect it has is pending, since it may
//!   not happen.
//! - At the end of a pass, a channel with no pending contribution is complete, and the next
//!   pass reads its final contents.
//!
//! The pass that reads no incomplete channel is the program's answer. A pass that completes no
//! channel leaves every remaining read depending on its own channel's contents, a cycle, and is
//! refused. A read of a mutable variable sees the latest write before it in program order on
//! every pass, so the order a pass runs in is the program's own.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use chl_parser::ast::{
    ArmPattern, AssignTarget, AugOp, BinOp, BoolOp, CmpOp, CompClause, ConstructorPattern,
    ExceptClause, Expr, IfBranch, Lit, PayloadPattern, QualifiedName, Spanned, Stmt,
    TypeAnnotation, TypeDeclBody, UnaryOp, VariantPayload,
};

use crate::value::{Collection, Value};
use chl_parser::SurfaceBuiltin;
use chl_parser::places::{Place, places, site_tag};
use num_bigint::BigInt;
use num_traits::{One, Pow, Signed, ToPrimitive, Zero};

#[derive(Clone, Debug, PartialEq)]
pub enum Error {
    /// The program's answer is undefined or not judgeable, for this reason.
    Message(String),
    /// An exception a `raise` raised, on its way to the `try` that catches it
    /// (`docs/chl-spec.md`, "Exceptions").
    Raised(Value),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Message(why) => write!(f, "{why}"),
            Error::Raised(exception) => write!(f, "the exception {exception} escaped the program"),
        }
    }
}

fn err<T>(msg: impl Into<String>) -> Result<T, Error> {
    Err(Error::Message(msg.into()))
}

/// What each sink observed.
pub type Observations = BTreeMap<String, Value>;

/// A mutable variable's storage.
///
/// Shared by reference: a write inside a loop body lands in the cell its declaration made,
/// which outlives the iteration's scope, and a `Mut` parameter aliases its argument's cell.
struct MutCell {
    value: Value,
    /// Sequenced by `Txn` rather than by an induction extent, which decides where a read
    /// of it is determinate (`docs/chl-spec.md`, "8.3 Reads").
    txn: bool,
    /// The cell's creation order among all cells, so a loop can tell a cell it outlives from
    /// one an iteration made.
    born: u64,
    declared: chl_parser::ast::Span,
    /// The `with` block that has written this `Txn` cell, by its source position.
    writer_site: Option<usize>,
}

impl MutCell {
    fn address(&self) -> String {
        format!("{:?}:{}", self.declared.file, self.declared.start)
    }
}

/// A mutable variable or a path lent by its caller. Keys are evaluated when lent.
#[derive(Clone)]
struct MutPlace {
    cell: Rc<RefCell<MutCell>>,
    path: Vec<ValueProjection>,
    borrowed: bool,
}

/// What a name is bound to. Every binding form lives in [`Interp::scopes`], so a function
/// or a channel is shadowed and captured by the same rules a value is: names resolve
/// statically (`docs/chl-spec.md`, "3.2 Names").
#[derive(Clone)]
enum Slot {
    Val(Value),
    Mut(MutPlace),
    Fn(Rc<Function>),
    /// A channel a feed declaration or `test_sink()` opened; its state is in [`Interp::channels`]
    /// under this key ([`Interp::channel_key`]).
    Chan(String),
    /// The instance a requirement names, `a` in `requires a: Area(S)`, by its trait, bound
    /// under `a::` so that no value's name reaches it. `a::f` dispatches through the trait
    /// by its arguments, as `summon(Area(_))::f` does (`docs/chl-spec.md`, "Summoning an
    /// instance").
    Instance(String),
}

type Scope = Vec<(String, Slot)>;

/// A user function: its parameters, its body, and the scopes it captured at its definition,
/// which its body resolves names against.
#[derive(Clone)]
struct Function {
    params: Vec<(String, bool)>,
    body: Vec<Spanned<Stmt>>,
    env: Vec<Scope>,
}

/// A `with begin():` block in progress.
///
/// A block that neither writes nor replies is a denial; `wrote` records whether it wrote.
struct TxnFrame {
    /// The block's source position, which identifies it as a writer of a `Txn` cell.
    site: usize,
    wrote: bool,
    /// Cells named statically by writes in the block or reached by its evaluated writes,
    /// by creation order. A read of a cell outside this set depends on the transaction's place
    /// in the commit order, which the interpreter does not judge.
    writes: BTreeSet<u64>,
    /// Reads are checked after the body runs: a reference can select a written cell at run time.
    reads: BTreeMap<u64, String>,
    /// Replies fed inside the block, each with its channel, its site and the key of the
    /// iteration that fed it, held until the transaction commits.
    replies: Vec<(String, String, Value, Value)>,
    /// Each cell the block writes with the value it held before the block, which an
    /// exception escaping the block restores.
    before: Vec<(Rc<RefCell<MutCell>>, Value)>,
    /// Whether the block wrote or replied speculatively, which leaves whether it commits
    /// undecided.
    uncertain: bool,
}

/// An open channel: what a feed declaration or `test_sink()` made.
///
/// A feed nests: `target << value` appends `value` as one element (`docs/chl-spec.md`, "3.7
/// Feed operator `<<`"), keyed by its site's iteration domain (`docs/chl-spec.md`, "8.4 Deferred collections"). So `out << [2, 4, 6]` is one contribution holding a
/// three-element collection, and `for x in xs: out << e` is one contribution per iteration,
/// under the key `x` was drawn from.
#[derive(Default)]
struct Channel {
    /// The name its declaration binds, which a sink reports under.
    name: String,
    /// Contributions: the tag of the feed site that made each ([`Interp::feed_site`]), its
    /// key, and its value.
    fed: Vec<(String, Value, Value)>,
    /// The value a `<<=` defined the channel as.
    defined: Option<Value>,
    /// Every feed site naming this channel.
    ///
    /// A channel fed from more than one place is a union (`++`) of those places
    /// (`docs/chl-spec.md`, "8.4 Deferred collections"), and its keys are
    /// tagged by which one. The tagging is a property of the program text, so a site that
    /// never fires still counts. A site reached through a call joins when it first fires.
    sites: Vec<FeedPath>,
    /// How many calls and comprehension elements were running where the channel was
    /// declared, below which a feed's calls make its site ([`FeedPath`]).
    calls_at: usize,
}

/// Where a contribution comes from: the source position of each call between the channel's
/// declaration and the feed, outermost first, then the feed's own target's. A feed in a
/// function a program calls twice is two sites, as the compiler's two inlined copies of it are.
type FeedPath = Vec<usize>;

impl Channel {
    /// The channel's contents, if this pass made them final: no contribution is pending.
    fn complete(&self) -> Option<Result<Value, Error>> {
        let pending = matches!(self.defined, Some(Value::Pending))
            || self
                .fed
                .iter()
                .any(|(_, k, v)| matches!(k, Value::Pending) || matches!(v, Value::Pending));
        (!pending).then(|| channel_value(self))
    }
}

/// A position has a unique reference answer for one transaction and for a
/// single site repeated with identical inputs. Distinct sites and different
/// loop inputs can interleave, so their position keys are not judgeable.
#[derive(Default)]
struct Histories {
    requested: BTreeMap<String, Vec<(Value, Value)>>,
    discovered: bool,
    read: bool,
    site: Option<usize>,
    position: u64,
    ambiguous: bool,
}

impl Histories {
    fn advance(&mut self, frame: &TxnFrame, committed: bool) {
        if self.requested.is_empty() {
            return;
        }
        self.ambiguous |= self
            .site
            .replace(frame.site)
            .is_some_and(|s| s != frame.site);
        self.position += 1;
        if !committed {
            return;
        }
        for (cell, _) in &frame.before {
            let cell = cell.borrow();
            if cell.txn
                && let Some(entries) = self.requested.get_mut(&cell.address())
            {
                entries.push((Value::Int(self.position.into()), cell.value.clone()));
            }
        }
    }
}

pub(crate) struct Interp {
    /// Lexical scopes, innermost last.
    scopes: Vec<Scope>,
    /// Root cells, keyed by the opaque address a reference holds.
    root_cells: BTreeMap<String, (String, MutPlace)>,
    /// The open channels, by [`Interp::channel_key`].
    channels: BTreeMap<String, Channel>,
    /// The channels a `test_sink()` opened, by key, which are what `run` answers with.
    observed: BTreeSet<String>,
    /// Feed sites per channel name, collected from the program text before it runs.
    feed_sites: BTreeMap<String, Vec<usize>>,
    /// The place of each feed and named call, by the source position of its span
    /// ([`chl_parser::places::places`]).
    places: Rc<HashMap<usize, Place>>,
    /// The values a generator has yielded, while one is running.
    yielded: Option<Vec<(Value, Value)>>,
    /// The final contents of each channel an earlier pass completed.
    finals: BTreeMap<String, Value>,
    /// The channels this pass read before they were complete.
    waited_on: BTreeSet<String>,
    /// How many enclosing constructs run speculatively.
    speculating: usize,
    /// [`Self::speculating`] where the running function was entered: a `return` above it is
    /// under a speculative branch of the function's own, so whether it leaves is undecided.
    speculating_at_call: usize,
    /// Why this pass lost track of an effect: a speculative construct failed partway, so what
    /// it would have done after the failure is unknown.
    lost: Option<Error>,
    /// The block in progress, while one is.
    txn: Option<TxnFrame>,
    histories: Histories,
    /// The keys of the loops enclosing the current statement, outermost first.
    loop_keys: Vec<Value>,
    /// The calls and comprehension elements running, outermost first, each by its source
    /// position, the key it runs under ([`Self::at_position`]), and whether it is a call.
    calls: Vec<(usize, Value, bool)>,
    /// How many mutable cells the program has made, which stamps each cell's
    /// [`MutCell::born`].
    cells_made: u64,
    /// One watch per running loop over a collection not keyed by position, innermost last.
    order_watches: Vec<OrderWatch>,
    /// What the module declares of each nominal type, by the type's name. Collected before
    /// the program runs, since a declaration is in scope throughout its module.
    types: Rc<BTreeMap<String, TypeMembers>>,
    /// The traits' functions and the module's instances, which a trait function's call
    /// picks among by its arguments.
    traits: Rc<Traits>,
    /// Every instance function bound so far, by its bound name. A call inside an instance's
    /// function reaches the functions of that instance through it, its own included, since
    /// each `def` of the block captures its scope before the block's names are bound
    /// (`docs/chl-spec.md`, "Declaring an instance").
    instance_functions: BTreeMap<String, Rc<Function>>,
    /// The prefixes of the instances whose functions are running, innermost last.
    running_instances: Vec<String>,
}

/// What dispatch reads of the traits a module names and the instances it declares
/// (`docs/chl-spec.md`, "Declaring a trait").
#[derive(Default)]
struct Traits {
    /// Each trait function, by trait and name: for each value parameter, the operand its
    /// annotation names, if it names one.
    functions: BTreeMap<(String, String), Vec<Option<usize>>>,
    instances: Vec<InstanceShape>,
    /// Each nominal type's parameters and each of its constructors' parameter types, by the
    /// type's name: what reading a head's arguments off a value needs.
    declared: BTreeMap<String, DeclaredType>,
    /// The requirements each trait's `requires` clause names, by the trait's name, which its
    /// instances' functions read.
    named: BTreeMap<String, Scope>,
    /// The order of each constructor's argument, by its type and its name, as the declaration
    /// writes it (`docs/chl-spec.md`, "Equality and order").
    orders: BTreeMap<(String, String), ValueOrder>,
}

/// How a value of a type a declaration writes is ordered: each product by its fields in the
/// order the declaration writes them, a tuple's being `_0`, `_1`, ….
#[derive(Clone, PartialEq)]
enum ValueOrder {
    /// By the value's own order.
    Whole,
    Fields(Vec<(String, ValueOrder)>),
}

impl ValueOrder {
    /// The order of the type `ty` a declaration writes.
    fn written(ty: &Expr) -> ValueOrder {
        match ty {
            Expr::BraceRefinement { base, .. } => ValueOrder::written(&base.node),
            Expr::BraceRecord(fields) => ValueOrder::Fields(
                fields
                    .iter()
                    .map(|f| (f.name.to_string(), ValueOrder::written(&f.value.node)))
                    .collect(),
            ),
            Expr::BraceGroup(parts) if !parts.is_empty() => ValueOrder::positions(parts),
            _ => ValueOrder::Whole,
        }
    }

    /// The order of a tuple of the types `parts` a declaration writes.
    fn positions(parts: &[Spanned<Expr>]) -> ValueOrder {
        ValueOrder::Fields(
            parts
                .iter()
                .enumerate()
                .map(|(i, p)| (format!("_{i}"), ValueOrder::written(&p.node)))
                .collect(),
        )
    }
}

/// A nominal type as its declaration writes it.
#[derive(Default)]
struct DeclaredType {
    params: Vec<String>,
    ctors: BTreeMap<String, Vec<Expr>>,
}

/// An instance a module declares: the pattern at each of its operands, and the prefix its
/// functions are bound under.
struct InstanceShape {
    trait_: String,
    heads: Vec<TypePattern>,
    bound: String,
}

/// A type as dispatch reads it off a value: an instance's head, or a declaration's parameter
/// type at the head's arguments. The interpreter has no types, so it reads them off the
/// values, and a value that does not show one, an element of an empty collection, is
/// [`Tells::Unknown`].
#[derive(Clone)]
enum TypePattern {
    /// A type variable, one type wherever the head names it.
    Var(String),
    Base(String),
    Nominal(String, Vec<TypePattern>),
    Tuple(Vec<TypePattern>),
    Record(Vec<(String, TypePattern)>),
    /// A collection's elements, each of the pattern.
    Elements(Box<TypePattern>),
    /// A type whose values show nothing to tell, a function's.
    Opaque,
}

/// Whether a value is of a [`TypePattern`].
#[derive(Clone, Copy, PartialEq)]
enum Tells {
    Yes,
    No,
    Unknown,
}

impl Tells {
    fn and(self, other: Tells) -> Tells {
        match (self, other) {
            (Tells::No, _) | (_, Tells::No) => Tells::No,
            (Tells::Unknown, _) | (_, Tells::Unknown) => Tells::Unknown,
            _ => Tells::Yes,
        }
    }
}

impl Traits {
    /// The pattern `ty`, a type written in a head or a declaration, names, with `vars` its
    /// variables and `env` what the declaration's parameters stand for.
    fn pattern(
        &self,
        ty: &Expr,
        vars: &[String],
        env: &BTreeMap<String, TypePattern>,
    ) -> TypePattern {
        match ty {
            Expr::Name(n) if env.contains_key(n.as_str()) => env[n.as_str()].clone(),
            Expr::Name(n) if vars.iter().any(|v| v == n.as_str()) => {
                TypePattern::Var(n.to_string())
            }
            Expr::Name(n) if self.declared.contains_key(n.as_str()) => {
                TypePattern::Nominal(n.to_string(), Vec::new())
            }
            Expr::Name(n) => TypePattern::Base(n.to_string()),
            Expr::Call { func, args } => match &func.node {
                Expr::Name(n) if self.declared.contains_key(n.as_str()) => TypePattern::Nominal(
                    n.to_string(),
                    args.iter()
                        .map(|a| self.pattern(&a.node, vars, env))
                        .collect(),
                ),
                Expr::Name(n) if matches!(n.as_str(), "List" | "Set" | "Collection") => {
                    match args.first() {
                        Some(a) => {
                            TypePattern::Elements(Box::new(self.pattern(&a.node, vars, env)))
                        }
                        None => TypePattern::Opaque,
                    }
                }
                _ => TypePattern::Opaque,
            },
            Expr::BraceGroup(parts) => TypePattern::Tuple(
                parts
                    .iter()
                    .map(|p| self.pattern(&p.node, vars, env))
                    .collect(),
            ),
            Expr::BraceRecord(fields) => TypePattern::Record(
                fields
                    .iter()
                    .map(|f| (f.name.to_string(), self.pattern(&f.value.node, vars, env)))
                    .collect(),
            ),
            Expr::BraceRefinement { base, .. } => self.pattern(&base.node, vars, env),
            _ => TypePattern::Opaque,
        }
    }

    /// Whether `v` is of `p`, with each variable standing for one type throughout, `bound`
    /// recording what each stands for where a value shows it.
    fn tells(&self, p: &TypePattern, v: &Value, bound: &mut BTreeMap<String, String>) -> Tells {
        match (p, v) {
            (_, Value::Pending) => Tells::Unknown,
            (TypePattern::Opaque, _) => Tells::Yes,
            (TypePattern::Var(x), v) => match (describe(v), bound.get(x)) {
                (Some(d), Some(b)) if d != *b => Tells::No,
                (Some(d), None) => {
                    bound.insert(x.clone(), d);
                    Tells::Yes
                }
                _ => Tells::Yes,
            },
            (TypePattern::Base(b), Value::Int(_)) => tell(b == "Int"),
            (TypePattern::Base(b), Value::Str(_)) => tell(b == "String"),
            (TypePattern::Base(b), Value::Bool(_)) => tell(b == "Bool"),
            (TypePattern::Base(b), Value::Unit) => tell(b == "Unit"),
            (TypePattern::Nominal(name, args), Value::Nominal { ty, ctor, payload }) => {
                if name != ty {
                    return Tells::No;
                }
                if args.is_empty() {
                    return Tells::Yes;
                }
                let Some(decl) = self.declared.get(name) else {
                    return Tells::Unknown;
                };
                let env: BTreeMap<String, TypePattern> = decl
                    .params
                    .iter()
                    .cloned()
                    .zip(args.iter().cloned())
                    .collect();
                let Some(params) = decl.ctors.get(ctor) else {
                    return Tells::Unknown;
                };
                let patterns: Vec<TypePattern> =
                    params.iter().map(|t| self.pattern(t, &[], &env)).collect();
                match patterns.as_slice() {
                    [] => Tells::Yes,
                    [one] => self.tells(one, payload, bound),
                    several => self.tells(&TypePattern::Tuple(several.to_vec()), payload, bound),
                }
            }
            // A tuple's width is part of its type, so a tuple of another width is not one
            // of the pattern's (`docs/chl-spec.md`, "Tuple width").
            (TypePattern::Tuple(parts), Value::Record(fields)) if fields.len() != parts.len() => {
                Tells::No
            }
            (TypePattern::Tuple(parts), Value::Record(fields)) => {
                let mut out = Tells::Yes;
                for (i, p) in parts.iter().enumerate() {
                    out = out.and(match fields.iter().find(|(n, _)| *n == format!("_{i}")) {
                        Some((_, f)) => self.tells(p, f, bound),
                        None => Tells::No,
                    });
                }
                out
            }
            (TypePattern::Record(parts), Value::Record(fields)) => {
                let mut out = Tells::Yes;
                for (name, p) in parts {
                    out = out.and(match fields.iter().find(|(n, _)| n == name) {
                        Some((_, f)) => self.tells(p, f, bound),
                        None => Tells::No,
                    });
                }
                out
            }
            (TypePattern::Elements(p), Value::Collection(c)) => {
                let mut out = Tells::Unknown;
                for (_, e) in c.entries() {
                    out = match out {
                        Tells::Unknown => self.tells(p, e, bound),
                        known => known.and(self.tells(p, e, bound)),
                    };
                }
                out
            }
            _ => Tells::No,
        }
    }

    /// The instances of `trait_` whose operands admit `values` at the operands `params` name,
    /// with whether each is sure to.
    fn admitting(
        &self,
        trait_: &str,
        params: &[Option<usize>],
        values: &[Value],
    ) -> Vec<(&InstanceShape, Tells)> {
        self.instances
            .iter()
            .filter(|i| i.trait_ == trait_)
            .map(|i| {
                let mut bound = BTreeMap::new();
                let mut out = Tells::Yes;
                for (operand, v) in params.iter().zip(values) {
                    if let Some(h) = operand.and_then(|o| i.heads.get(o)) {
                        out = out.and(self.tells(h, v, &mut bound));
                    }
                }
                (i, out)
            })
            .filter(|(_, t)| *t != Tells::No)
            .collect()
    }
}

fn tell(yes: bool) -> Tells {
    if yes { Tells::Yes } else { Tells::No }
}

/// The type a value shows, where it shows one: what a type variable standing for it is
/// compared by.
fn describe(v: &Value) -> Option<String> {
    Some(match v {
        Value::Int(_) => "Int".into(),
        Value::Str(_) => "String".into(),
        Value::Bool(_) => "Bool".into(),
        Value::Unit => "Unit".into(),
        Value::Nominal { ty, .. } => ty.clone(),
        Value::Record(fields) => {
            let parts: Option<Vec<String>> = fields
                .iter()
                .map(|(n, f)| describe(f).map(|d| format!("{n}: {d}")))
                .collect();
            format!("{{{}}}", parts?.join(", "))
        }
        _ => return None,
    })
}

/// The compiler's traits and their functions, each with the operand its parameters are at.
const BUILTIN_FUNCTIONS: &[(&str, &str, &[usize])] = &[
    ("Addable", "add", &[0, 1]),
    ("Subtractable", "sub", &[0, 1]),
    ("Multipliable", "mul", &[0, 1]),
    ("Divisible", "div", &[0, 1]),
    ("Exponentiable", "pow", &[0, 1]),
    ("Negatable", "neg", &[0]),
    ("Iterable", "elements", &[0]),
    ("Indexable", "values", &[0]),
];

/// The function of an operator's trait an arithmetic operator calls (`docs/chl-spec.md`,
/// "Trait requirements"). `^+` calls none: its trait declares none. `^-` and `^*` call what
/// `-` and `*` call, their trait being the same.
fn arithmetic_function(op: BinOp) -> Option<(&'static str, &'static str)> {
    Some(match op {
        BinOp::Add => ("Addable", "add"),
        BinOp::Sub | BinOp::SubRefined => ("Subtractable", "sub"),
        BinOp::Mul | BinOp::MulRefined => ("Multipliable", "mul"),
        BinOp::FloorDiv => ("Divisible", "div"),
        BinOp::Pow => ("Exponentiable", "pow"),
        _ => return None,
    })
}

/// The traits `body` declares, the compiler's, and the instances `body` declares of them.
fn collect_traits(body: &[Spanned<Stmt>]) -> Traits {
    let mut functions: BTreeMap<(String, String), Vec<Option<usize>>> = BUILTIN_FUNCTIONS
        .iter()
        .map(|(t, f, params)| {
            (
                (t.to_string(), f.to_string()),
                params.iter().map(|p| Some(*p)).collect(),
            )
        })
        .collect();
    let mut named = BTreeMap::new();
    for stmt in body {
        let Stmt::TraitDecl(decl) = &stmt.node else {
            continue;
        };
        named.insert(decl.name.node.to_string(), instance_names(&decl.requires));
        for item in &decl.items {
            let chl_parser::ast::TraitItem::Function(sig) = item else {
                continue;
            };
            let params = sig
                .node
                .params
                .iter()
                .map(|p| match p.annotation.as_ref().map(|a| &a.ty.node) {
                    Some(Expr::Name(n)) => decl.params.iter().position(|o| o.node == *n),
                    _ => None,
                })
                .collect();
            functions.insert(
                (decl.name.node.to_string(), sig.node.name.node.to_string()),
                params,
            );
        }
    }
    let mut declared = BTreeMap::from([(
        OPTION.to_string(),
        DeclaredType {
            params: vec!["T".to_string()],
            ctors: BTreeMap::from([
                ("none".to_string(), Vec::new()),
                ("some".to_string(), vec![Expr::Name("T".into())]),
            ]),
        },
    )]);
    let mut orders: BTreeMap<(String, String), ValueOrder> = BTreeMap::new();
    for stmt in body {
        if let Stmt::TypeDecl(decl) = &stmt.node {
            let ty = decl.name.node.to_string();
            match &decl.body {
                TypeDeclBody::Single(t) => {
                    orders.insert(
                        (ty.clone(), "new".to_string()),
                        ValueOrder::written(&t.node),
                    );
                }
                TypeDeclBody::Constructors(ctors) => {
                    for c in ctors {
                        let order = match c.params.as_slice() {
                            [one] => ValueOrder::written(&one.ty.node),
                            several => ValueOrder::Fields(
                                several
                                    .iter()
                                    .enumerate()
                                    .map(|(i, p)| {
                                        (format!("_{i}"), ValueOrder::written(&p.ty.node))
                                    })
                                    .collect(),
                            ),
                        };
                        orders.insert((ty.clone(), c.name.node.to_string()), order);
                    }
                }
            }
            let ctors = match &decl.body {
                chl_parser::ast::TypeDeclBody::Single(ty) => {
                    BTreeMap::from([("new".to_string(), vec![ty.node.clone()])])
                }
                chl_parser::ast::TypeDeclBody::Constructors(lines) => lines
                    .iter()
                    .map(|c| {
                        (
                            c.name.node.to_string(),
                            c.params.iter().map(|p| p.ty.node.clone()).collect(),
                        )
                    })
                    .collect(),
            };
            declared.insert(
                decl.name.node.to_string(),
                DeclaredType {
                    params: decl.params.iter().map(|p| p.name.to_string()).collect(),
                    ctors,
                },
            );
        }
    }
    let mut traits = Traits {
        functions,
        instances: Vec::new(),
        declared,
        named,
        orders,
    };
    for stmt in body {
        let Stmt::Instance(block) = &stmt.node else {
            continue;
        };
        let trait_ = block.ty.node.to_string();
        if !traits.functions.keys().any(|(t, _)| *t == trait_) {
            continue;
        }
        let vars: Vec<String> = block.vars.iter().map(|v| v.node.to_string()).collect();
        let heads = block
            .args
            .iter()
            .map(|a| traits.pattern(&a.node, &vars, &BTreeMap::new()))
            .collect();
        traits.instances.push(InstanceShape {
            bound: instance_prefix(&trait_, stmt.span.start),
            trait_,
            heads,
        });
    }
    traits
}

/// The scope binding the instances a `requires` clause names, each under its name and `::`.
fn instance_names(requires: &[Spanned<chl_parser::ast::Requirement>]) -> Scope {
    requires
        .iter()
        .filter_map(|r| match &r.node {
            chl_parser::ast::Requirement::Trait {
                binder: Some(binder),
                ty,
            } => Some((
                format!("{}::", binder.node),
                Slot::Instance(ty.name.to_string()),
            )),
            _ => None,
        })
        .collect()
}

/// The prefix the functions of the instance `instance T(…)` at `at` are bound under.
fn instance_prefix(trait_: &str, at: usize) -> String {
    format!("instance {trait_}@{at}")
}

/// A loop over a collection not keyed by position, whose iteration order is not defined
/// (`docs/chl-spec.md`, "Ordered loops").
///
/// An iteration's effects that outlive it make the loop's result depend on that order: a write
/// to a cell made before the loop began, and a commit, which a later transaction reads. The
/// watch records whether any happened, however the body reached them, through a call included.
struct OrderWatch {
    /// [`Interp::cells_made`] when the loop began: a cell born earlier outlives the loop.
    cells_before: u64,
    /// Whether an iteration has had an effect that outlives it.
    moved: bool,
}

impl Interp {
    fn new(
        feed_sites: BTreeMap<String, Vec<usize>>,
        places: Rc<HashMap<usize, Place>>,
        finals: BTreeMap<String, Value>,
    ) -> Self {
        Self {
            scopes: vec![Vec::new()],
            root_cells: BTreeMap::new(),
            channels: BTreeMap::new(),
            observed: BTreeSet::new(),
            feed_sites,
            places,
            yielded: None,
            finals,
            waited_on: BTreeSet::new(),
            speculating: 0,
            speculating_at_call: 0,
            lost: None,
            txn: None,
            histories: Histories::default(),
            loop_keys: Vec::new(),
            calls: Vec::new(),
            types: Rc::default(),
            traits: Rc::default(),
            instance_functions: BTreeMap::new(),
            running_instances: Vec::new(),
            cells_made: 0,
            order_watches: Vec::new(),
        }
    }

    fn slot(&self, name: &str) -> Option<&Slot> {
        self.scopes
            .iter()
            .rev()
            .find_map(|s| s.iter().rev().find(|(n, _)| n == name).map(|(_, v)| v))
    }

    /// The cell `name` resolves to, when its innermost binding is a mutable variable.
    fn mut_place(&self, name: &str) -> Option<MutPlace> {
        match self.slot(name)? {
            Slot::Mut(cell) => Some(cell.clone()),
            _ => None,
        }
    }

    fn root_cell_of_ref(&self, name: &str) -> Result<MutPlace, Error> {
        match self.mut_place(name) {
            Some(place) if !place.borrowed && place.cell.borrow().txn => Ok(place),
            _ => err(format!(
                "`{name}` must name a root cell to take its reference"
            )),
        }
    }

    fn observed_cell(&mut self, arg: &Spanned<Expr>) -> Result<Option<MutPlace>, Error> {
        if let Expr::Name(name) = &arg.node
            && let Ok(place) = self.root_cell_of_ref(name)
        {
            return Ok(Some(place));
        }
        let value = self.eval(arg)?;
        if matches!(value, Value::Pending) {
            return Ok(None);
        }
        self.resolve_reference(value).map(|(_, place)| Some(place))
    }

    fn resolve_reference(&self, value: Value) -> Result<(String, MutPlace), Error> {
        let Value::Nominal { ty, ctor, payload } = value else {
            return err("dereference requires a Ref value");
        };
        if ty != "Ref" || ctor != "address" {
            return err("dereference requires a Ref value");
        }
        let Value::Str(address) = *payload else {
            return err("a reference must carry an address");
        };
        self.root_cells
            .get(&address)
            .cloned()
            .ok_or_else(|| Error::Message("a reference does not name a live root cell".into()))
    }

    fn bind(&mut self, name: impl Into<String>, slot: Slot) {
        self.scopes
            .last_mut()
            .expect("at least one scope")
            .push((name.into(), slot));
    }

    fn scoped<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.scopes.push(Vec::new());
        let out = f(self);
        self.scopes.pop();
        out
    }

    /// The key a feed or a yield contributes under: the enclosing loops' keys.
    fn site_key(&self) -> Value {
        tuple_key(&self.loop_keys)
    }

    /// Run `f` as the call at source position `at`, which keys a channel the call declares
    /// ([`Self::channel_key`]).
    fn at_call<T>(&mut self, at: usize, f: impl FnOnce(&mut Self) -> T) -> T {
        self.calls.push((at, self.site_key(), true));
        let out = f(self);
        self.calls.pop();
        out
    }

    /// Run `f` as a comprehension's element at source position `at` under `key`, the
    /// comprehension's key.
    fn at_position<T>(&mut self, at: usize, key: Value, f: impl FnOnce(&mut Self) -> T) -> T {
        self.calls.push((at, key, false));
        let out = f(self);
        self.calls.pop();
        out
    }

    /// Run `f` speculatively: whether it runs at all depends on a pending value.
    fn speculate<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.speculating += 1;
        let out = f(self);
        self.speculating -= 1;
        out
    }

    /// Record that a speculative construct failed, keeping the first reason.
    fn lose(&mut self, why: Error) {
        self.lost.get_or_insert(why);
    }
}

/// Whether any of `values` is pending, which makes a value built from them pending.
fn any_pending<'a>(values: impl IntoIterator<Item = &'a Value>) -> bool {
    values.into_iter().any(|v| matches!(v, Value::Pending))
}

/// Unit for no key, the key itself for one, and the tuple of them for several — the
/// iteration domain of a site under that many loops.
fn tuple_key(keys: &[Value]) -> Value {
    if any_pending(keys) {
        return Value::Pending;
    }
    match keys {
        [] => Value::Unit,
        [k] => k.clone(),
        ks => Value::Record(
            ks.iter()
                .enumerate()
                .map(|(i, k)| (format!("_{i}"), k.clone()))
                .collect(),
        ),
    }
}

fn collection(entries: Vec<(Value, Value)>) -> Result<Collection, Error> {
    Collection::try_from_entries(entries)
        .map_err(|key| Error::Message(format!("two entries share the key {key}")))
}

/// Run `source`, answering what each sink observed.
pub fn run(source: &str) -> Result<Observations, Error> {
    let root = chl_parser::FileId::ROOT;
    let module = chl_parser::parse_module(root, source)
        .into_result()
        .map_err(|errors| Error::Message(format!("parse error: {errors:?}")))?;
    let mut feed_sites = BTreeMap::new();
    collect_feed_sites(&module.body, &mut feed_sites);
    let places: Rc<HashMap<usize, Place>> = Rc::new(
        places(&[], &module.body)
            .into_iter()
            .map(|(span, place)| (span.start, place))
            .collect(),
    );
    let types = Rc::new(collect_types(&module.body));
    let traits = Rc::new(collect_traits(&module.body));

    // Each pass discovers another requested history, completes a channel or ends the run.
    // Replaying after discovery retains versions only for cells whose history is read.
    let mut histories = BTreeSet::<String>::new();
    let mut finals: BTreeMap<String, Value> = BTreeMap::new();
    loop {
        let mut interp = Interp::new(feed_sites.clone(), Rc::clone(&places), finals.clone());
        interp.histories.requested = histories.iter().map(|k| (k.clone(), Vec::new())).collect();
        interp.types = Rc::clone(&types);
        interp.traits = Rc::clone(&traits);
        // A failure outside speculation is on the path the program takes, whatever a later
        // pass would read, so it is the program's.
        interp.exec_block(&module.body)?;
        if interp.histories.discovered {
            histories.extend(interp.histories.requested.into_keys());
            continue;
        }
        if interp.waited_on.is_empty() {
            debug_assert!(
                finals.iter().all(|(n, v)| interp.channels[n]
                    .complete()
                    .and_then(Result::ok)
                    .as_ref()
                    == Some(v)),
                "a channel's final contents are what the last pass built"
            );
            return interp
                .channels
                .iter()
                .filter(|(key, _)| interp.observed.contains(*key))
                .map(|(_, channel)| Ok((channel.name.clone(), channel_value(channel)?)))
                .collect();
        }
        if let Some(why) = interp.lost {
            return err(format!(
                "{why}, in code that runs only if a channel still being built has particular \
                 contents, so its effects could not be followed, which is not judgeable"
            ));
        }
        let mut completed = Vec::new();
        for (name, channel) in &interp.channels {
            if !finals.contains_key(name)
                && let Some(value) = channel.complete()
            {
                completed.push((name.clone(), value?));
            }
        }
        if completed.is_empty() {
            let waited: BTreeSet<String> = interp
                .waited_on
                .iter()
                .map(|key| format!("`{}`", interp.channels[key].name))
                .collect();
            let waited: Vec<String> = waited.into_iter().collect();
            return err(format!(
                "no read of {} can be answered: the contents of each depend on a read of one \
                 of them, a cycle, which is not judgeable",
                waited.join(", ")
            ));
        }
        finals.extend(completed);
    }
}

/// Whether a walk enters a lambda body. Its statements run where it is called rather than
/// where it stands, so a question about what runs here skips them and a question about the
/// program text enters them. No walk enters a `def`'s body: a question about the text asks it
/// of each function's text on its own ([`collect_feed_sites`]).
#[derive(Clone, Copy, PartialEq)]
enum Bodies {
    Enter,
    Skip,
}

/// Call `f` on every statement in `body` and every statement nested in it, outermost first:
/// the bodies of `if`, `match`, `for` and `with`, every block in expression position, and a
/// lambda body when `bodies` enters them. A `def`'s body is not entered ([`Bodies`]).
///
/// The one walk every question about the program text asks, so that no question enters a
/// construct another one skips.
fn for_each_stmt<'a>(
    body: &'a [Spanned<Stmt>],
    bodies: Bodies,
    f: &mut dyn FnMut(&'a Spanned<Stmt>),
) {
    for s in body {
        f(s);
        match &s.node {
            Stmt::If {
                branches,
                else_body,
            } => {
                for b in branches {
                    for_each_block(&b.cond, bodies, f);
                    for_each_stmt(&b.body, bodies, f);
                }
                if let Some(body) = else_body {
                    for_each_stmt(body, bodies, f);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                for_each_block(scrutinee, bodies, f);
                for a in arms {
                    for_each_stmt(&a.body, bodies, f);
                }
            }
            Stmt::For { iter, body, .. } => {
                for_each_block(iter, bodies, f);
                for_each_stmt(body, bodies, f);
            }
            Stmt::With { body, .. } => for_each_stmt(body, bodies, f),
            Stmt::Try { body, handlers } => {
                for_each_stmt(body, bodies, f);
                for h in handlers {
                    for_each_stmt(&h.body, bodies, f);
                }
            }
            Stmt::AugAssign { target, value, .. } | Stmt::MutAssign { target, value, .. } => {
                if let AssignTarget::Projected(path) = &target.node {
                    for_each_block(path, bodies, f);
                }
                for_each_block(value, bodies, f);
            }
            Stmt::Expr(e)
            | Stmt::Raise(e)
            | Stmt::Return(Some(e))
            | Stmt::Assign { value: e, .. }
            | Stmt::AnnAssign { value: e, .. }
            | Stmt::Define { value: e, .. } => for_each_block(e, bodies, f),
            _ => {}
        }
    }
}

/// [`for_each_stmt`] over every block in expression position inside `e`.
fn for_each_block<'a>(e: &'a Spanned<Expr>, bodies: Bodies, f: &mut dyn FnMut(&'a Spanned<Stmt>)) {
    let mut sub = |c: &'a Spanned<Expr>| for_each_block(c, bodies, f);
    match &e.node {
        Expr::Block(stmt) => for_each_stmt(std::slice::from_ref(&**stmt), bodies, f),
        Expr::Lambda { body, .. } => {
            if bodies == Bodies::Enter {
                sub(body);
            }
        }
        Expr::BinOp { left, right, .. } => {
            sub(left);
            sub(right);
        }
        Expr::Borrow(operand) | Expr::UnaryOp { operand, .. } => sub(operand),
        Expr::BoolOp { operands, .. } => operands.iter().for_each(sub),
        Expr::Compare {
            left, comparators, ..
        } => {
            sub(left);
            comparators.iter().for_each(sub);
        }
        Expr::Call { func, args } => {
            sub(func);
            args.iter().for_each(sub);
        }
        Expr::List(items) | Expr::Tuple(items) | Expr::BraceGroup(items) => {
            items.iter().for_each(sub)
        }
        Expr::Record(fields) | Expr::BraceRecord(fields) => {
            fields.iter().for_each(|field| sub(&field.value))
        }
        Expr::Subscript { target, index, .. } => {
            sub(target);
            sub(index);
        }
        Expr::Attribute { target, .. } => sub(target),
        Expr::VariantCtor {
            payload: Some(VariantPayload::Term(inner)),
            ..
        }
        | Expr::Yield(inner)
        | Expr::Unwrap(inner) => sub(inner),
        Expr::IfExp {
            cond,
            then_expr,
            else_expr,
        } => {
            sub(cond);
            sub(then_expr);
            sub(else_expr);
        }
        Expr::ListComp(comp) | Expr::GenExp(comp) => {
            for clause in &comp.clauses {
                match clause {
                    CompClause::For { iter, .. } => sub(iter),
                    CompClause::If(guard) => sub(guard),
                }
            }
            sub(&comp.element);
        }
        Expr::Feed { target, value } => {
            sub(target);
            sub(value);
        }
        // Literals, names and type syntax hold no statement.
        _ => {}
    }
}

/// A member a `type` declaration declares.
#[derive(Clone, Copy)]
enum Member {
    /// A constructor, with its number of parameters.
    Constructor(usize),
    /// A method the compiler provides.
    Builtin(BuiltinMethod),
}

/// A method the compiler provides with a declaration, rather than one its source declares.
#[derive(Clone, Copy)]
enum BuiltinMethod {
    /// The `extract` of the single-constructor form.
    Extract,
    /// `Option::is_none`, which `std` declares with `Option`
    /// (`stdlib/src/std.cambra`).
    IsNone,
    /// `Option::unwrap_or`, which `std` declares with `Option` (`stdlib/src/std.cambra`).
    UnwrapOr,
    /// `Option::value`, which `std` declares with `Option` and `x!` calls
    /// (`stdlib/src/std.cambra`).
    Value,
}

impl BuiltinMethod {
    /// The name the method is called by.
    fn name(self) -> &'static str {
        match self {
            BuiltinMethod::Extract => "extract",
            BuiltinMethod::IsNone => "is_none",
            BuiltinMethod::UnwrapOr => "unwrap_or",
            BuiltinMethod::Value => "value",
        }
    }

    /// The number of arguments the method takes after its receiver.
    fn arity(self) -> usize {
        match self {
            BuiltinMethod::Extract | BuiltinMethod::IsNone | BuiltinMethod::Value => 0,
            BuiltinMethod::UnwrapOr => 1,
        }
    }

    /// The method applied to a value built by the constructor `ctor` from `payload`, and to
    /// the arguments `args` after it, or `None` for `value` of a `none`. The compiler refuses a
    /// program that calls `value` of an `Option` not proven `some`, so a `none` there is a
    /// program the two disagree on.
    fn apply(self, ctor: &str, payload: &Value, args: &[Value]) -> Option<Value> {
        Some(match (self, args) {
            (BuiltinMethod::Extract, []) => payload.clone(),
            (BuiltinMethod::IsNone, []) => Value::Bool(ctor == "none"),
            (BuiltinMethod::UnwrapOr, [default]) if ctor == "none" => default.clone(),
            (BuiltinMethod::UnwrapOr, [_]) => payload.clone(),
            (BuiltinMethod::Value, []) if ctor == "some" => payload.clone(),
            (BuiltinMethod::Value, []) => return None,
            _ => unreachable!("the caller checks `{}`'s arity", self.name()),
        })
    }
}

/// `Option` (`docs/chl-spec.md`, "9.16 The std root"), the type of a checked lookup's answer.
/// The compiler reaches `std`'s declaration (`stdlib/src/std.cambra`) through the
/// prelude, and this interpreter, which loads one file, declares the same members itself.
const OPTION: &str = "Option";

/// What the module declares of one nominal type.
#[derive(Default)]
struct TypeMembers {
    /// Its constructors and the methods the compiler provides, by name.
    members: BTreeMap<String, Member>,
    /// Its methods: the associated functions whose first parameter is `self`, and the methods
    /// the compiler provides.
    methods: BTreeSet<String>,
}

impl TypeMembers {
    /// Add the method `method` the compiler provides.
    fn add_builtin(&mut self, method: BuiltinMethod) {
        self.members
            .insert(method.name().to_string(), Member::Builtin(method));
        self.methods.insert(method.name().to_string());
    }
}

/// What `body` declares of each nominal type, by the type's name: each `type` declaration's
/// members, the methods the associated functions of the type declare, and `Option`'s
/// constructors, `is_none`, `value` and `unwrap_or` ([`OPTION`]).
fn collect_types(body: &[Spanned<Stmt>]) -> BTreeMap<String, TypeMembers> {
    let mut option = TypeMembers {
        members: BTreeMap::from([
            ("none".to_string(), Member::Constructor(0)),
            ("some".to_string(), Member::Constructor(1)),
        ]),
        methods: BTreeSet::new(),
    };
    option.add_builtin(BuiltinMethod::IsNone);
    option.add_builtin(BuiltinMethod::UnwrapOr);
    option.add_builtin(BuiltinMethod::Value);
    let mut out = BTreeMap::from([(OPTION.to_string(), option)]);
    let mut add_function = |ty: &str, name: &str, params: &[chl_parser::ast::Param]| {
        if params.first().is_some_and(|p| p.name == "self") {
            out.entry(ty.to_string())
                .or_default()
                .methods
                .insert(name.to_string());
        }
    };
    for stmt in body {
        match &stmt.node {
            Stmt::FunctionDef {
                owner: Some(owner),
                name,
                params,
                ..
            } => add_function(&owner.node, &name.node, params),
            Stmt::Impl(block) => {
                for def in &block.defs {
                    if let Stmt::FunctionDef { name, params, .. } = &unwrap_pub(def).node {
                        add_function(&block.ty.node, &name.node, params);
                    }
                }
            }
            _ => {}
        }
    }
    for stmt in body {
        let Stmt::TypeDecl(decl) = &stmt.node else {
            continue;
        };
        let ty = out.entry(decl.name.node.to_string()).or_default();
        match &decl.body {
            TypeDeclBody::Single(_) => {
                ty.members.insert("new".into(), Member::Constructor(1));
                ty.add_builtin(BuiltinMethod::Extract);
            }
            TypeDeclBody::Constructors(ctors) => {
                for ctor in ctors {
                    ty.members.insert(
                        ctor.name.node.to_string(),
                        Member::Constructor(ctor.params.len()),
                    );
                }
            }
        }
    }
    out
}

/// The statement a `pub` marks, or `stmt` itself.
fn unwrap_pub(stmt: &Spanned<Stmt>) -> &Spanned<Stmt> {
    match &stmt.node {
        Stmt::Pub { stmt, .. } => stmt,
        _ => stmt,
    }
}

/// Every `<<` site in `body` into `feeds`, by the channel name each names, in source order.
///
/// A `def`'s body contributes the sites feeding a name the body binds itself. A site feeding a
/// name bound outside the `def` runs once per call, as the compiler's inlined copies of it do,
/// so it is a site of each call ([`FeedPath`]) and joins its channel when it first fires.
fn collect_feed_sites(body: &[Spanned<Stmt>], feeds: &mut BTreeMap<String, Vec<usize>>) {
    collect_function_feed_sites(body, None, feeds);
}

/// [`collect_feed_sites`] over one function's text: the top level's (`local` absent), or a
/// `def`'s body, which records only the sites feeding a name in `local`.
fn collect_function_feed_sites(
    body: &[Spanned<Stmt>],
    local: Option<&BTreeSet<String>>,
    feeds: &mut BTreeMap<String, Vec<usize>>,
) {
    for_each_stmt(body, Bodies::Enter, &mut |s| match &s.node {
        Stmt::Expr(e) => {
            if let Expr::Feed { target, .. } = &e.node
                && let Expr::Name(n) = &target.node
                && local.is_none_or(|names| names.contains(n.as_str()))
            {
                feeds
                    .entry(n.to_string())
                    .or_default()
                    .push(target.span.start);
            }
        }
        Stmt::FunctionDef { body, .. } => {
            let mut bound = BTreeSet::new();
            for_each_stmt(body, Bodies::Enter, &mut |s| {
                if let Stmt::Declare { target, .. }
                | Stmt::Assign { target, .. }
                | Stmt::AnnAssign { target, .. } = &s.node
                    && let AssignTarget::Name(n) = &target.node
                {
                    bound.insert(n.to_string());
                }
            });
            collect_function_feed_sites(body, Some(&bound), feeds);
        }
        _ => {}
    });
}

/// Whether `body` contains a write, and which of its writes name a cell statically.
fn written_names(body: &[Spanned<Stmt>], out: &mut BTreeSet<String>) -> bool {
    let mut has_writes = false;
    for_each_stmt(body, Bodies::Skip, &mut |s| {
        if let Stmt::MutAssign { target, .. } | Stmt::AugAssign { target, .. } = &s.node {
            has_writes = true;
            match &target.node {
                AssignTarget::Name(n) => {
                    out.insert(n.to_string());
                }
                AssignTarget::Projected(path) => {
                    if let Some(name) = path.node.place_root_name() {
                        out.insert(name.to_string());
                    }
                }
                _ => {}
            }
        }
    });
    has_writes
}

/// Whether some statement `body` runs satisfies `pred`.
fn runs_any(body: &[Spanned<Stmt>], pred: impl Fn(&Stmt) -> bool) -> bool {
    let mut found = false;
    for_each_stmt(body, Bodies::Skip, &mut |s| found |= pred(&s.node));
    found
}

/// Whether the declaration introduces a cell sequenced by the commit order.
fn is_txn_annotation(annotation: &TypeAnnotation) -> bool {
    matches!(&annotation.ty.node, Expr::Call { func, .. }
        if matches!(&func.node, Expr::Name(n) if n == "Cell"))
}

fn is_place_annotation(annotation: &TypeAnnotation) -> bool {
    matches!(&annotation.ty.node, Expr::Call { func, .. }
        if matches!(&func.node, Expr::Name(n) if n == "Mut" || n == "Feed"))
}

impl Interp {
    fn exec_block(&mut self, stmts: &[Spanned<Stmt>]) -> Result<Option<Value>, Error> {
        for s in stmts {
            if let Some(v) = self.exec(s)? {
                return Ok(Some(v));
            }
        }
        Ok(None)
    }

    /// Run one statement. While speculating, a failure is not the program's, since the
    /// statement may not run at all, so the pass records that it lost the statement's effects.
    /// A `return` under a speculative branch of its own function is lost the same way: whether
    /// the function leaves there is undecided.
    fn exec(&mut self, stmt: &Spanned<Stmt>) -> Result<Option<Value>, Error> {
        let ran = self.exec_stmt(stmt);
        if self.speculating == 0 {
            return ran;
        }
        match ran {
            Err(why) => {
                self.lose(why);
                Ok(None)
            }
            Ok(Some(_)) if self.speculating > self.speculating_at_call => {
                self.lose(Error::Message(
                    "a `return` whose branch depends on a channel still being built".into(),
                ));
                Ok(None)
            }
            ran => ran,
        }
    }

    /// Bind each name the pattern `target` binds to its position of `value`, `_` excepted.
    fn bind_pattern(&mut self, target: &Spanned<AssignTarget>, value: Value) -> Result<(), Error> {
        let names = target.node.bound_names();
        if let Some(twice) = names
            .iter()
            .enumerate()
            .find_map(|(i, n)| names[..i].contains(n).then_some(n))
        {
            return err(format!("`{twice}` is bound twice in this pattern"));
        }
        for (n, v) in tuple_binds(target, value)? {
            if n != "_" {
                self.bind(n, Slot::Val(v));
            }
        }
        Ok(())
    }

    /// Where the channel `name`, declared at source position `at`, keeps its state.
    ///
    /// A declaration in a loop body or a function body runs once per iteration or call, and
    /// each run opens a channel of its own (`docs/chl-spec.md`, "Declaring a feed"). So a
    /// channel is keyed by its declaration, the calls running and the keys of the loops around
    /// each. A pass keys a channel the same way whichever branches it runs speculatively, which
    /// an earlier pass's [`Self::finals`] rely on.
    fn channel_key(&self, name: &str, at: usize) -> String {
        let mut key = format!("{name}@{at}");
        for (at, under, _) in &self.calls {
            key.push_str(&format!(" in @{at}[{under}]"));
        }
        key.push_str(&format!(" [{}]", self.site_key()));
        key
    }

    /// Bind `name` to a new channel declared at source position `at`, which the program's
    /// output reports when `observed`.
    fn declare_channel(&mut self, name: String, at: usize, observed: bool) -> Result<(), Error> {
        let key = self.channel_key(&name, at);
        if self.channels.contains_key(&key) {
            // A lambda a builtin applies runs once per element under one key.
            return err(format!(
                "`{name}` is declared again at one position of the loops, comprehensions and \
                 calls around it, which the interpreter cannot tell apart"
            ));
        }
        let sites = self
            .feed_sites
            .get(&name)
            .map(|at| at.iter().map(|&at| vec![at]).collect())
            .unwrap_or_default();
        self.channels.insert(
            key.clone(),
            Channel {
                name: name.clone(),
                sites,
                calls_at: self.calls.len(),
                ..Channel::default()
            },
        );
        self.bind(name, Slot::Chan(key.clone()));
        if observed {
            self.observed.insert(key);
        }
        Ok(())
    }

    /// The key of the channel `name` resolves to, if it resolves to one.
    fn channel_of(&self, name: &str) -> Option<String> {
        match self.slot(name)? {
            Slot::Chan(key) => Some(key.clone()),
            _ => None,
        }
    }

    fn exec_stmt(&mut self, stmt: &Spanned<Stmt>) -> Result<Option<Value>, Error> {
        match &stmt.node {
            // `out = test_sink()` declares a sink; any other assignment binds a value. An
            // opaque binding (`^=`) binds the same value, since its opacity only affects typing.
            // `Price::new(r) = p` binds the parameters of the one constructor `p`'s type
            // declares.
            Stmt::Assign {
                target:
                    Spanned {
                        node: AssignTarget::Constructor(pattern),
                        ..
                    },
                value,
                ..
            } => {
                let v = self.eval(value)?;
                for (n, v) in constructor_value_binds(pattern, v)? {
                    self.bind(n, Slot::Val(v));
                }
                Ok(None)
            }
            // `a, (b, c) = v` binds each name to its position of `v`.
            Stmt::Assign {
                target:
                    target @ Spanned {
                        node: AssignTarget::Tuple(_),
                        ..
                    },
                value,
                ..
            } => {
                let v = self.eval(value)?;
                self.bind_pattern(target, v)?;
                Ok(None)
            }
            Stmt::Assign { target, value, .. } => {
                let name = name_of(target)?;
                if is_zero_arg_call(&value.node, SurfaceBuiltin::TestSink) {
                    self.declare_channel(name, stmt.span.start, true)?;
                    return Ok(None);
                }
                let slot = self.binding_of(value)?;
                self.bind(name, slot);
                Ok(None)
            }

            // `out: Feed(T)` declares a channel. The annotation's argument states a type,
            // which nothing here reads. A `@Builtin` declaration's value is the compiler's, which
            // nothing here models.
            Stmt::Declare {
                target,
                annotation,
                builtin: None,
            } => {
                let name = name_of(target)?;
                let is_feed = matches!(&annotation.ty.node, Expr::Call { func, .. }
                    if matches!(&func.node, Expr::Name(n) if n.as_str() == "Feed"));
                if !is_feed {
                    return err(format!(
                        "`{name}` is declared with no value, which only a feed is"
                    ));
                }
                self.declare_channel(name, stmt.span.start, false)?;
                Ok(None)
            }

            // The annotation states a type; nothing here reads types.
            Stmt::AnnAssign { target, value, .. } => {
                let name = name_of(target)?;
                let slot = self.binding_of(value)?;
                self.bind(name, slot);
                Ok(None)
            }

            // `x := e` writes the mutable variable `x` resolves to, or declares one in the
            // current scope when `x` resolves to none; `m[k] := e` writes one entry of one.
            // Inside a transaction the write is immediately visible to later reads in the same
            // transaction, which is what read-your-writes means, and it is what decides the
            // transaction commits.
            Stmt::MutAssign {
                target,
                annotation,
                value,
            } => {
                match &target.node {
                    AssignTarget::Name(n) => {
                        let v = self.eval(value)?;
                        match self.mut_place(n) {
                            Some(cell) => self.write(n, &cell, v)?,
                            None => {
                                let txn = annotation.as_ref().is_some_and(is_txn_annotation);
                                self.cells_made += 1;
                                let cell = Rc::new(RefCell::new(MutCell {
                                    value: v,
                                    txn,
                                    born: self.cells_made,
                                    declared: target.span,
                                    writer_site: None,
                                }));
                                let place = MutPlace {
                                    cell,
                                    path: Vec::new(),
                                    borrowed: false,
                                };
                                if txn {
                                    let address = place.cell.borrow().address();
                                    self.root_cells
                                        .insert(address, (n.to_string(), place.clone()));
                                }
                                self.bind(n.to_string(), Slot::Mut(place));
                            }
                        }
                    }
                    AssignTarget::Projected(path) => {
                        write_spelling(path, chl_parser::ast::WriteForm::Assign)?;
                        let (name, place) = self.eval_mut_place_path(path)?;
                        let value = self.eval(value)?;
                        self.write(&name, &place, value)?;
                    }
                    other => return err(format!("unsupported write target: {other:?}")),
                }
                Ok(None)
            }

            // `x += e` is the compound form of `x := x + e`, so it writes a mutable variable
            // and nothing else.
            Stmt::AugAssign { target, op, value } => {
                let (name, place) = match &target.node {
                    AssignTarget::Projected(path) => {
                        write_spelling(path, chl_parser::ast::WriteForm::Compound)?;
                        self.eval_mut_place_path(path)?
                    }
                    _ => {
                        let name = name_of(target)?;
                        let Some(place) = self.mut_place(&name) else {
                            return err(format!("`{name}` is not a mutable variable"));
                        };
                        (name, place)
                    }
                };
                let current = self.read_mut(&name, &place)?;
                let rhs = self.eval(value)?;
                // The operator is the one `x := x op e` applies, an instance's included.
                let updated = self.arithmetic(
                    match op {
                        AugOp::Add => BinOp::Add,
                        AugOp::Sub => BinOp::Sub,
                        AugOp::Mul => BinOp::Mul,
                        AugOp::FloorDiv => BinOp::FloorDiv,
                    },
                    current,
                    rhs,
                )?;
                self.write(&name, &place, updated)?;
                Ok(None)
            }

            // `out <<= e` defines the channel as `e` outright, rather than contributing
            // one entry to it.
            Stmt::Define { target, value } => {
                let name = name_of(target)?;
                let v = self.eval(value)?;
                let Some(key) = self.channel_of(&name) else {
                    self.bind(name, Slot::Val(v));
                    return Ok(None);
                };
                let speculating = self.speculating > 0;
                let channel = self
                    .channels
                    .get_mut(&key)
                    .expect("a channel slot names an open channel");
                // A `<<=` that may not run, or one after one that may not have, leaves the
                // channel's value undecided rather than defined twice.
                if speculating || matches!(channel.defined, Some(Value::Pending)) {
                    channel.defined = Some(Value::Pending);
                    return Ok(None);
                }
                if channel.defined.is_some() || !channel.sites.is_empty() {
                    return err(format!(
                        "`{name}` is defined twice, or both fed and defined"
                    ));
                }
                channel.defined = Some(v);
                Ok(None)
            }

            // A branch is a block with its own scope, as a `match` arm is: "each branch's
            // block is itself a statement block" (`docs/chl-spec.md`, "4.5 `if` / `elif` /
            // `else`"), so a binding made in a branch is not visible after the `if`.
            Stmt::If {
                branches,
                else_body,
            } => match self.select_branch(branches, else_body)? {
                Taken::Body(body) => self.scoped(|me| me.exec_block(&body)),
                Taken::Nothing => Ok(None),
                Taken::Undecided(bodies) => self.speculate(|me| {
                    for body in &bodies {
                        me.scoped(|me| me.exec_block(body))?;
                    }
                    Ok(None)
                }),
            },

            // Tag dispatch: the first arm whose tag matches, or a wildcard arm.
            Stmt::Match { scrutinee, arms } => match self.match_arm(scrutinee, arms)? {
                Chosen::Arm(bound, body) => self.scoped(|me| {
                    for (n, v) in bound {
                        me.bind(n, Slot::Val(v));
                    }
                    me.exec_block(body)
                }),
                Chosen::Undecided(arms) => self.speculate(|me| {
                    for (bound, body) in arms {
                        me.scoped(|me| {
                            for n in bound {
                                me.bind(n, Slot::Val(Value::Pending));
                            }
                            me.exec_block(body)
                        })?;
                    }
                    Ok(None)
                }),
            },

            // An exception travels as an error until the `try` that catches it
            // (`docs/chl-spec.md`, "Exceptions").
            Stmt::Raise(e) => {
                let exception = self.eval(e)?;
                Err(Error::Raised(exception))
            }
            Stmt::Try { body, handlers } => {
                self.run_try(body, handlers, |me, block| me.exec_block(block))
            }

            // An instance binds each `def` under its own prefix, which dispatch names. Its
            // functions read the requirements its trait names and those the block names.
            Stmt::Instance(block)
                if self
                    .traits
                    .functions
                    .keys()
                    .any(|(t, _)| *t == block.ty.node) =>
            {
                let prefix = instance_prefix(&block.ty.node, stmt.span.start);
                let mut names = self
                    .traits
                    .named
                    .get(block.ty.node.as_str())
                    .cloned()
                    .unwrap_or_default();
                names.extend(instance_names(&block.requires));
                for def in &block.defs {
                    let Stmt::FunctionDef {
                        name, params, body, ..
                    } = &def.node
                    else {
                        return err("an `instance` block holds `def`s");
                    };
                    let mut env = self.captured_scopes();
                    env.push(names.clone());
                    let function = Rc::new(Function {
                        params: params.iter().map(|p| (p.name.to_string(), false)).collect(),
                        body: body.clone(),
                        env,
                    });
                    let bound = format!("{prefix}::{}", name.node);
                    self.instance_functions
                        .insert(bound.clone(), Rc::clone(&function));
                    self.bind(bound, Slot::Fn(function));
                }
                Ok(None)
            }

            // An instance of a trait that declares no function, `Equatable` or `Orderable`,
            // binds nothing: values compare by value.
            Stmt::Instance(_) => Ok(None),

            // `impl N:` binds each `def` as `def N::f` does.
            Stmt::Impl(block) => {
                for def in &block.defs {
                    let Stmt::FunctionDef {
                        name, params, body, ..
                    } = &unwrap_pub(def).node
                    else {
                        return err("an `impl` block holds `def`s");
                    };
                    self.bind_associated(&block.ty.node, &name.node, params, body);
                }
                Ok(None)
            }

            Stmt::FunctionDef {
                owner: Some(owner),
                name,
                params,
                body,
                ..
            } => {
                self.bind_associated(&owner.node, &name.node, params, body);
                Ok(None)
            }

            Stmt::FunctionDef {
                owner: None,
                name,
                params,
                requires,
                body,
                ..
            } => {
                let name = name.node.to_string();
                let mut env = self.captured_scopes();
                env.push(instance_names(&requires.items));
                let function = Function {
                    params: params
                        .iter()
                        .map(|p| {
                            let borrows = p.annotation.as_ref().is_some_and(is_place_annotation);
                            (p.name.to_string(), borrows)
                        })
                        .collect(),
                    body: body.clone(),
                    env,
                };
                self.bind(name, Slot::Fn(Rc::new(function)));
                Ok(None)
            }

            Stmt::Return(value) => match value {
                Some(e) => Ok(Some(self.eval(e)?)),
                None => Ok(Some(Value::Unit)),
            },

            Stmt::For {
                target, iter, body, ..
            } => {
                let source = self.eval_loop_source(iter)?;
                // A pending collection has pending keys and elements, so the body runs once,
                // speculatively, over a pending element under a pending key.
                if matches!(source, Value::Pending) {
                    return self.speculate(|me| {
                        me.loop_keys.push(Value::Pending);
                        let ran = me.scoped(|me| {
                            me.bind_pattern(target, Value::Pending)?;
                            me.exec_block(body)
                        });
                        me.loop_keys.pop();
                        ran.map(|_| None)
                    });
                }
                let Value::Collection(c) = source else {
                    return err("a `for` loop iterates a collection");
                };
                // An ordered loop runs in its source's position order (`docs/chl-spec.md`,
                // "Ordered loops"). Both sides run a list in index order, so a loop runs over
                // integer keys ascending. Over any other key it runs under an
                // [`OrderWatch`], and is refused if an iteration had an effect that outlives
                // it, or returned while another iteration might have returned first. The
                // compiler refuses an accumulating loop over an integer-keyed collection that
                // is not a list, so that answer is never compared.
                let mut entries = c.entries().to_vec();
                let positional = entries.iter().all(|(k, _)| matches!(k, Value::Int(_)));
                if positional {
                    entries.sort_by(|(a, _), (b, _)| match (a, b) {
                        (Value::Int(a), Value::Int(b)) => a.cmp(b),
                        _ => unreachable!("checked above"),
                    });
                } else {
                    self.order_watches.push(OrderWatch {
                        cells_before: self.cells_made,
                        moved: false,
                    });
                }
                let several = entries.len() > 1;
                let distinct = !self.histories.requested.is_empty()
                    && entries.windows(2).any(|w| w[0].1 != w[1].1);
                let before = self.histories.position;
                let mut ran = Ok(None);
                for (key, elem) in entries {
                    // The loop's key extends the feed site's key: a contribution from inside
                    // this body lands under the position its element came from.
                    self.loop_keys.push(key);
                    ran = self.scoped(|me| {
                        me.bind_pattern(target, elem)?;
                        me.exec_block(body)
                    });
                    self.loop_keys.pop();
                    if !matches!(ran, Ok(None)) {
                        break;
                    }
                }
                self.histories.ambiguous |= distinct && self.histories.position > before + 1;
                if !positional {
                    let watch = self.order_watches.pop().expect("pushed above");
                    let returned_early = several && matches!(ran, Ok(Some(_)));
                    let raised = several && matches!(ran, Err(Error::Raised(_)));
                    if (ran.is_ok() && (watch.moved || returned_early)) || raised {
                        return err(
                            "a loop whose result may depend on its iteration order iterates a \
                             collection not keyed by position, whose order is not defined, \
                             which is not judgeable",
                        );
                    }
                }
                ran
            }

            Stmt::Expr(e) => {
                // A feed and a `yield` are the expression statements that do anything; a
                // trailing bare expression is not an observable.
                if let Expr::Feed { target, value } = &e.node {
                    self.feed(target, value)?;
                    return Ok(None);
                }
                if let Expr::Yield(inner) = &e.node {
                    if self.yielded.is_none() {
                        return err("`yield` outside a generator");
                    }
                    let key = self.site_key();
                    let v = self.eval(inner)?;
                    // A yield that may not run leaves the generator's collection undecided.
                    let v = if self.speculating > 0 {
                        Value::Pending
                    } else {
                        v
                    };
                    self.yielded.as_mut().expect("checked").push((key, v));
                    return Ok(None);
                }
                self.eval(e).map(|_| None)
            }

            // `with begin():` — one commit record per transaction, at the next commit time, or
            // none if the transaction denied.
            Stmt::With { .. } => self.transaction(stmt, false).map(|_| None),

            // A declaration binds no value; its members were collected before the run.
            Stmt::Pass | Stmt::TypeDecl(_) | Stmt::TraitDecl(_) => Ok(None),
            other => err(format!("unsupported statement: {other:?}")),
        }
    }

    /// Run the `with begin():` block `stmt`: one commit record, at the next commit time, or
    /// none where the transaction denied. A block in value position (`valued`) answers its value,
    /// and `Unit` otherwise.
    fn transaction(&mut self, stmt: &Spanned<Stmt>, valued: bool) -> Result<Value, Error> {
        let Stmt::With {
            binding,
            context,
            body,
        } = &stmt.node
        else {
            unreachable!("called on a `with` statement")
        };
        if binding.is_some() {
            return err("the `with t = begin():` transaction handle is not supported");
        }
        if !is_zero_arg_call(&context.node, SurfaceBuiltin::Begin) {
            return err("the only transaction context is `begin()`");
        }
        if self.txn.is_some() {
            return err("nested `with begin():` transactions are not supported");
        }
        if self.histories.read {
            return err("a transaction after a history read is not judgeable");
        }
        let mut written = BTreeSet::new();
        let has_explicit_writes = written_names(body, &mut written);
        let writes = written
            .iter()
            .filter_map(|name| self.mut_place(name))
            .map(|place| place.cell.borrow().born)
            .collect();
        self.txn = Some(TxnFrame {
            site: stmt.span.start,
            wrote: false,
            writes,
            reads: BTreeMap::new(),
            replies: Vec::new(),
            before: Vec::new(),
            uncertain: false,
        });
        // A block in value position ends in its value, and commits on every path where it
        // writes anywhere: a path that writes nothing commits its reads.
        let outcome = self.scoped(|me| {
            if valued {
                me.block_value(body, false)
            } else {
                me.exec_block(body).map(|_| Value::Unit)
            }
        });
        let frame = self.txn.take().expect("installed above");
        for (cell, name) in &frame.reads {
            if !frame.writes.contains(cell) {
                return err(format!(
                    "`{name}` is read at the place the commit order gives its transaction, \
                     which is not judgeable"
                ));
            }
        }
        // An exception escaping the block aborts the transaction: no write commits and no reply
        // is sent (`docs/chl-spec.md`, "Exceptions"). A transaction that writes takes its place
        // in the commit order all the same, as a path of a block in value position that writes
        // nothing does.
        if let Err(Error::Raised(_)) = &outcome {
            for (cell, value) in &frame.before {
                cell.borrow_mut().value = value.clone();
            }
            if !frame.uncertain && has_explicit_writes {
                self.histories.advance(&frame, false);
                for watch in &mut self.order_watches {
                    watch.moved = true;
                }
            }
            return outcome;
        }
        let value = outcome?;
        let valued_commit = valued && has_explicit_writes;

        // A transaction that may or may not commit may or may not send its replies.
        if frame.uncertain {
            for (channel, site, _, _) in frame.replies {
                self.contribute(&channel)
                    .push((site, Value::Pending, Value::Pending));
            }
            return Ok(if valued { Value::Pending } else { value });
        }
        if !frame.wrote && frame.replies.is_empty() && !valued_commit {
            // Denied: no write, no reply. The position is still decided.
            if has_explicit_writes {
                self.histories.advance(&frame, false);
            }
            return Ok(value);
        }
        self.histories.advance(&frame, true);
        // A commit takes the next place in the commit order, so a loop around it takes its
        // commits in iteration order.
        for watch in &mut self.order_watches {
            watch.moved = true;
        }
        for (channel, site, key, reply) in frame.replies {
            self.contribute(&channel).push((site, key, reply));
        }
        Ok(value)
    }

    /// Bind an associated function at its qualified name.
    fn bind_associated(
        &mut self,
        ty: &str,
        name: &str,
        params: &[chl_parser::ast::Param],
        body: &[Spanned<Stmt>],
    ) {
        let function = Function {
            params: params
                .iter()
                .map(|p| {
                    (
                        p.name.to_string(),
                        p.annotation.as_ref().is_some_and(is_place_annotation),
                    )
                })
                .collect(),
            body: body.to_vec(),
            env: self.captured_scopes(),
        };
        self.bind(format!("{ty}::{name}"), Slot::Fn(Rc::new(function)));
    }

    /// The collection a loop over `iter` walks: `Iterable`'s `elements` of its value
    /// (`docs/chl-spec.md`, "4.6 `for` — iteration"). A collection is its own, and a nominal
    /// value's is what its type's instance returns.
    fn eval_loop_source(&mut self, iter: &Spanned<Expr>) -> Result<Value, Error> {
        match self.eval(iter)? {
            v @ Value::Nominal { .. } => self.dispatch("Iterable", "elements", vec![v]),
            v => Ok(v),
        }
    }

    /// The trait function `trait_::function` at `values`: the function of the one instance
    /// whose operands admit the arguments their parameters are annotated with.
    fn dispatch(
        &mut self,
        trait_: &str,
        function: &str,
        values: Vec<Value>,
    ) -> Result<Value, Error> {
        if any_pending(values.iter()) {
            return Ok(Value::Pending);
        }
        let Some(params) = self
            .traits
            .functions
            .get(&(trait_.to_string(), function.to_string()))
            .cloned()
        else {
            return err(format!("`{trait_}` declares no function `{function}`"));
        };
        let admitting = self.traits.admitting(trait_, &params, &values);
        let (instance, bound) = match admitting.as_slice() {
            [(one, Tells::Yes)] => (one.bound.clone(), format!("{}::{function}", one.bound)),
            [] => {
                if let Some(answer) = builtin_function(trait_, function, &values) {
                    return answer;
                }
                return err(format!(
                    "no instance of `{trait_}` admits the arguments of `{trait_}::{function}`"
                ));
            }
            several => {
                return err(format!(
                    "{} instances of `{trait_}` may admit the arguments of \
                     `{trait_}::{function}`; the interpreter reads types off values, and these \
                     do not tell the instances apart",
                    several.len()
                ));
            }
        };
        let f = match self.slot(&bound) {
            Some(Slot::Fn(f)) => Rc::clone(f),
            _ => match self.instance_functions.get(&bound) {
                Some(f) if self.running_instances.contains(&instance) => Rc::clone(f),
                _ => {
                    return err(format!(
                        "`{trait_}::{function}` is answered by an instance declared after the call"
                    ));
                }
            },
        };
        self.running_instances.push(instance);
        let answer = self.call_with_values(&bound, &f, values);
        self.running_instances.pop();
        answer
    }

    /// Whether a module declares an instance of `trait_` that may admit `values`, the
    /// arguments of its function `function`.
    fn declares_instance_for(&self, trait_: &str, function: &str, values: &[Value]) -> bool {
        self.traits
            .functions
            .get(&(trait_.to_string(), function.to_string()))
            .is_some_and(|params| !self.traits.admitting(trait_, params, values).is_empty())
    }

    /// `l op r` for an arithmetic operator: the call of its trait's function, which an
    /// instance a module declares answers when one admits the operands, and the compiler's
    /// otherwise.
    fn arithmetic(&mut self, op: BinOp, l: Value, r: Value) -> Result<Value, Error> {
        if let Some((trait_, function)) = arithmetic_function(op)
            && !any_pending([&l, &r])
            && self.declares_instance_for(trait_, function, &[l.clone(), r.clone()])
        {
            return self.dispatch(trait_, function, vec![l, r]);
        }
        binop(op, l, r)
    }

    /// `l op r` for a comparison, by value (`docs/chl-spec.md`, "Equality and order"): equal
    /// values are the same value, and an ordering compares by [`Self::order`].
    fn comparison(&mut self, op: CmpOp, l: Value, r: Value) -> Result<Value, Error> {
        if any_pending([&l, &r]) {
            return Ok(Value::Pending);
        }
        let ord = match op.unrefined() {
            CmpOp::Eq => return Ok(Value::Bool(l == r)),
            CmpOp::NotEq => return Ok(Value::Bool(l != r)),
            _ => self.order(&l, &r)?,
        };
        Ok(Value::Bool(match op.unrefined() {
            CmpOp::Lt => ord.is_lt(),
            CmpOp::LtE => ord.is_le(),
            CmpOp::Gt => ord.is_gt(),
            CmpOp::GtE => ord.is_ge(),
            _ => unreachable!("`unrefined` answers an unrefined comparison"),
        }))
    }

    /// The order of two values: a base's own, a tuple's lexicographically by position, and a
    /// nominal value's by its constructor's argument in the order its declaration writes it.
    fn order(&self, l: &Value, r: &Value) -> Result<std::cmp::Ordering, Error> {
        match (l, r) {
            (Value::Int(a), Value::Int(b)) => Ok(a.cmp(b)),
            (Value::Str(a), Value::Str(b)) => Ok(a.cmp(b)),
            (Value::Bool(a), Value::Bool(b)) => Ok(a.cmp(b)),
            (Value::Record(a), Value::Record(_)) => {
                let positions = (0..a.len()).map(|i| (format!("_{i}"), ValueOrder::Whole));
                self.order_by(l, r, &ValueOrder::Fields(positions.collect()))
            }
            (
                Value::Nominal {
                    ty,
                    ctor,
                    payload: a,
                },
                Value::Nominal {
                    ty: other_ty,
                    ctor: other,
                    payload: b,
                },
            ) if ty == other_ty && ctor == other => {
                match self.traits.orders.get(&(ty.clone(), ctor.clone())) {
                    Some(order) => self.order_by(a, b, order),
                    None => self.order(a, b),
                }
            }
            _ => err(format!("{l} and {r} have no order")),
        }
    }

    /// The order of `l` and `r` by `order`: each field in turn, until one differs.
    fn order_by(
        &self,
        l: &Value,
        r: &Value,
        order: &ValueOrder,
    ) -> Result<std::cmp::Ordering, Error> {
        let ValueOrder::Fields(fields) = order else {
            return self.order(l, r);
        };
        let (Value::Record(a), Value::Record(b)) = (l, r) else {
            return err(format!(
                "{l} and {r} are not the products their order reads"
            ));
        };
        let field = |v: &[(String, Value)], name: &str| {
            v.iter()
                .find(|(n, _)| n == name)
                .map(|(_, x)| x.clone())
                .ok_or_else(|| Error::Message(format!("a product has no field `{name}`")))
        };
        for (name, inner) in fields {
            match self.order_by(&field(a, name)?, &field(b, name)?, inner)? {
                std::cmp::Ordering::Equal => continue,
                other => return Ok(other),
            }
        }
        Ok(std::cmp::Ordering::Equal)
    }

    /// The greatest value of collection `c`'s, or the least, by [`Self::order`]. Not defined
    /// for an empty collection (`docs/chl-spec.md`, "7.1 Aggregates").
    fn extreme(&self, c: &Collection, greatest: bool, name: &str) -> Result<Value, Error> {
        let mut best: Option<Value> = None;
        for (_, v) in c.entries() {
            best = Some(match best {
                None => v.clone(),
                Some(b) => {
                    let beyond = if greatest {
                        std::cmp::Ordering::Greater
                    } else {
                        std::cmp::Ordering::Less
                    };
                    if self.order(v, &b)? == beyond {
                        v.clone()
                    } else {
                        b
                    }
                }
            });
        }
        best.ok_or_else(|| {
            Error::Message(format!("`{name}` of an empty collection is not defined"))
        })
    }

    /// `receiver.method(args)`: the method of the one type that declares it and has the
    /// receiver's constructor, called with the receiver as `self`.
    fn call_method(
        &mut self,
        receiver: &Spanned<Expr>,
        method: &str,
        args: &[Spanned<Expr>],
    ) -> Result<Value, Error> {
        let receiver = self.call_operand(receiver)?;
        // Select by nominal identity, without replacing a lent receiver by its value.
        let v = match &receiver {
            Slot::Val(v) => v.clone(),
            Slot::Mut(place) => read_path(place.cell.borrow().value.clone(), &place.path)?,
            _ => return err(format!("`.{method}(…)` needs a nominal receiver")),
        };
        let Value::Nominal { ty, ctor, payload } = &v else {
            return match v {
                Value::Pending => Ok(Value::Pending),
                other => err(format!(
                    "`.{method}(…)` on {other}, which is not a nominal value"
                )),
            };
        };
        // A nominal value names its type, which is the one whose method this is.
        let Some(members) = self
            .types
            .get(ty.as_str())
            .filter(|t| t.methods.contains(method))
        else {
            return err(format!("`{ty}` declares no method `{method}`"));
        };
        let bound = format!("{ty}::{method}");
        if self.slot(&bound).is_none()
            && let Some(Member::Builtin(builtin)) = members.members.get(method)
        {
            let builtin = *builtin;
            if matches!(receiver, Slot::Mut(_)) {
                return err(format!(
                    "`.{method}(…)` takes a value receiver, not a borrow"
                ));
            }
            if args.len() != builtin.arity() {
                return err(format!(
                    "`.{method}(…)` takes {} arguments, got {}",
                    builtin.arity(),
                    args.len()
                ));
            }
            let (ctor, payload) = (ctor.clone(), payload.clone());
            let mut values = Vec::with_capacity(args.len());
            for a in args {
                values.push(self.eval(a)?);
            }
            if any_pending(values.iter()) {
                return Ok(Value::Pending);
            }
            return builtin
                .apply(&ctor, &payload, &values)
                .map_or_else(|| err(format!("`.{method}()` takes an `Option::some`")), Ok);
        }
        let Some(Slot::Fn(function)) = self.slot(&bound) else {
            return err(format!("`{bound}` is not bound"));
        };
        let function = function.clone();
        self.call_with_receiver(&bound, &function, Some(receiver), args)
    }

    /// The member `q` names.
    fn member(&self, q: &QualifiedName) -> Result<Member, Error> {
        let [ty] = q.qualifier.as_slice() else {
            return err(format!("unsupported qualified name: {q:?}"));
        };
        self.types
            .get(ty.node.as_str())
            .and_then(|t| t.members.get(q.name.node.as_str()))
            .copied()
            .ok_or_else(|| {
                Error::Message(format!(
                    "`{}::{}` is not a declared member",
                    ty.node, q.name.node
                ))
            })
    }

    /// The number of parameters of the constructor `q` names.
    fn constructor_arity(&self, q: &QualifiedName) -> Result<usize, Error> {
        match self.member(q)? {
            Member::Constructor(arity) => Ok(arity),
            Member::Builtin(_) => err(format!(
                "`{}` as a function value is not supported",
                q.name.node
            )),
        }
    }

    /// A constructor applied to its arguments: the value named by the constructor, holding
    /// the argument, or the tuple of several (`docs/chl-spec.md`, "Declaring a nominal
    /// type").
    fn construct(&mut self, q: &QualifiedName, args: &[Spanned<Expr>]) -> Result<Value, Error> {
        // An associated function, `N::f(args)`, is bound under its qualified name.
        if let [ty] = q.qualifier.as_slice() {
            let bound = format!("{}::{}", ty.node, q.name.node);
            if let Some(Slot::Fn(function)) = self.slot(&bound) {
                let function = function.clone();
                return self.call_user(&bound, &function, args);
            }
        }
        // `N::extract(n)` is the payload of `n`'s one constructor `new`,
        // `Option::is_none(o)` whether `o` is `none`, `Option::value(o)` the payload of a
        // `some`, and `Option::unwrap_or(o, w)` the payload of `o` or `w`.
        if let Member::Builtin(method) = self.member(q)? {
            let name = method.name();
            let Some((arg, rest)) = args
                .split_first()
                .filter(|_| args.len() == method.arity() + 1)
            else {
                return err(format!("`{name}` takes {} arguments", method.arity() + 1));
            };
            let mut values = Vec::with_capacity(rest.len());
            for a in rest {
                values.push(self.eval(a)?);
            }
            return match self.eval(arg)? {
                Value::Pending => Ok(Value::Pending),
                _ if any_pending(values.iter()) => Ok(Value::Pending),
                Value::Nominal { ty, ctor, payload }
                    if q.qualifier.last().is_some_and(|t| t.node == ty) =>
                {
                    method
                        .apply(&ctor, &payload, &values)
                        .map_or_else(|| err(format!("`{name}` takes an `Option::some`")), Ok)
                }
                other => err(format!("`{name}` takes a nominal value, got {other}")),
            };
        }
        let arity = self.constructor_arity(q)?;
        if arity == 0 || arity != args.len() {
            return err(format!(
                "`{}` takes {arity} arguments, got {}",
                q.name.node,
                args.len()
            ));
        }
        let mut values = Vec::with_capacity(args.len());
        for arg in args {
            values.push(self.eval(arg)?);
        }
        if any_pending(values.iter()) {
            return Ok(Value::Pending);
        }
        let payload = match <[Value; 1]>::try_from(values) {
            Ok([only]) => only,
            Err(values) => Value::Record(
                values
                    .into_iter()
                    .enumerate()
                    .map(|(i, v)| (format!("_{i}"), v))
                    .collect(),
            ),
        };
        Ok(Value::Nominal {
            ty: q.qualifier[0].node.to_string(),
            ctor: q.name.node.to_string(),
            payload: Box::new(payload),
        })
    }

    /// The scopes a function defined here closes over: every value as it stands now
    /// (`docs/chl-spec.md`, "4.1 `def` — function definition" captures values at definition
    /// time), except a `Txn` store, which a function reaches through the store itself.
    fn captured_scopes(&self) -> Vec<Scope> {
        self.scopes
            .iter()
            .map(|scope| {
                scope
                    .iter()
                    .map(|(n, slot)| {
                        let captured = match slot {
                            Slot::Mut(place) if !place.cell.borrow().txn => Slot::Val(
                                read_path(place.cell.borrow().value.clone(), &place.path)
                                    .expect("a lent path names a present value"),
                            ),
                            other => other.clone(),
                        };
                        (n.clone(), captured)
                    })
                    .collect()
            })
            .collect()
    }

    /// Write `value` to the cell `name` resolves to.
    ///
    /// Two `with` blocks writing one `Txn` variable commit in an order the program does not
    /// determine (`docs/chl-spec.md`, "8.5 Ordering and concurrency"), so every read and reply
    /// downstream of them has more than one right answer, and the second block's write is
    /// refused.
    fn write(&mut self, name: &str, place: &MutPlace, value: Value) -> Result<(), Error> {
        let cell = &place.cell;
        if cell.borrow().txn && self.txn.is_none() {
            return err(format!(
                "`{name}` is a `Txn` variable written outside a block"
            ));
        }
        if let Some(frame) = self.txn.as_mut()
            && !frame.before.iter().any(|(c, _)| Rc::ptr_eq(c, cell))
        {
            frame
                .before
                .push((Rc::clone(cell), cell.borrow().value.clone()));
        }
        // A write that may not happen leaves the variable's value undecided for every later
        // read, and the transaction around it undecided about whether it commits.
        if self.speculating > 0 {
            cell.borrow_mut().value = Value::Pending;
            if let Some(frame) = self.txn.as_mut() {
                frame.uncertain = true;
            }
            return Ok(());
        }
        let mut c = cell.borrow_mut();
        if c.txn
            && let Some(frame) = self.txn.as_mut()
        {
            frame.writes.insert(c.born);
            match c.writer_site {
                Some(site) if site != frame.site => {
                    return err(format!(
                        "`{name}` is written by more than one `with` block, whose commit order \
                         is not determined, which is not judgeable"
                    ));
                }
                _ => c.writer_site = Some(frame.site),
            }
        }
        c.value = replace_path(c.value.clone(), &place.path, value)?;
        for watch in &mut self.order_watches {
            if c.born <= watch.cells_before {
                watch.moved = true;
            }
        }
        if let Some(frame) = self.txn.as_mut() {
            frame.wrote = true;
        }
        Ok(())
    }

    /// The name a projected write's path starts at, and the slot it selects.
    fn eval_place_path(&mut self, expr: &Spanned<Expr>) -> Result<(String, Slot), Error> {
        match &expr.node {
            Expr::Name(name) => {
                let slot = self
                    .slot(name)
                    .cloned()
                    .ok_or_else(|| Error::Message(format!("`{name}` does not name a place")))?;
                Ok((name.to_string(), slot))
            }
            Expr::UnaryOp {
                op: UnaryOp::Deref,
                operand,
            } => {
                let reference = self.eval(operand)?;
                let (name, place) = self.resolve_reference(reference)?;
                Ok((name, Slot::Mut(place)))
            }
            Expr::Borrow(place) => self.eval_place_path(place),
            Expr::Attribute {
                target,
                attr,
                attr_qualifier,
                ..
            } => {
                unqualified(attr_qualifier, "field label")?;
                let (name, mut place) = self.eval_mut_place_path(target)?;
                let field = match attr.parse::<usize>() {
                    Ok(i) => format!("_{i}"),
                    Err(_) => attr.to_string(),
                };
                place.path.push(ValueProjection::Field(field));
                Ok((name, Slot::Mut(place)))
            }
            Expr::Subscript { target, index, .. } => {
                let (name, mut place) = self.eval_mut_place_path(target)?;
                place.path.push(ValueProjection::Index(self.eval(index)?));
                Ok((name, Slot::Mut(place)))
            }
            // `c[k]!` names the entry `c[k]` reads; `write_spelling` checks the `!`.
            Expr::Unwrap(index) if matches!(index.node, Expr::Subscript { .. }) => {
                self.eval_place_path(index)
            }
            _ => err("a projected write must name a place variable"),
        }
    }

    fn eval_mut_place_path(&mut self, expr: &Spanned<Expr>) -> Result<(String, MutPlace), Error> {
        let (name, slot) = self.eval_place_path(expr)?;
        match slot {
            Slot::Mut(place) => Ok((name, place)),
            _ => err(format!("`{name}` is not a mutable variable")),
        }
    }

    /// Read a mutable variable where `docs/chl-spec.md`, "8.3 Reads" makes the read
    /// determinate, and refuse where it does not: a `Txn` variable outside a block, or inside
    /// one that does not write it.
    fn read_mut(&mut self, name: &str, place: &MutPlace) -> Result<Value, Error> {
        let cell = place.cell.borrow();
        if cell.txn {
            let Some(frame) = self.txn.as_mut() else {
                return err(format!("`{name}` is a `Txn` variable read outside a block"));
            };
            frame
                .reads
                .entry(cell.born)
                .or_insert_with(|| name.to_string());
        }
        read_path(cell.value.clone(), &place.path)
    }

    /// The body an `if`/`elif`/`else` chain selects, if any.
    ///
    /// A pending condition leaves undecided which of its branch and every later one runs. The
    /// later conditions are evaluated speculatively, for their effects.
    fn select_branch(
        &mut self,
        branches: &[IfBranch],
        else_body: &Option<Vec<Spanned<Stmt>>>,
    ) -> Result<Taken, Error> {
        for (i, branch) in branches.iter().enumerate() {
            match self.eval(&branch.cond)? {
                Value::Bool(true) => return Ok(Taken::Body(branch.body.clone())),
                Value::Bool(false) => {}
                Value::Pending => {
                    let rest = &branches[i..];
                    self.speculate(|me| {
                        for later in &rest[1..] {
                            me.eval(&later.cond)?;
                        }
                        Ok::<_, Error>(())
                    })?;
                    let mut bodies: Vec<Vec<Spanned<Stmt>>> =
                        rest.iter().map(|b| b.body.clone()).collect();
                    bodies.extend(else_body.clone());
                    return Ok(Taken::Undecided(bodies));
                }
                _ => return err("an `if` condition is a boolean"),
            }
        }
        Ok(match else_body {
            Some(body) => Taken::Body(body.clone()),
            None => Taken::Nothing,
        })
    }

    fn feed(&mut self, target: &Spanned<Expr>, value: &Spanned<Expr>) -> Result<(), Error> {
        let Expr::Name(name) = &target.node else {
            return err("a feed's target is a name");
        };
        let Some(channel) = self.channel_of(name) else {
            return err(format!("`{name}` is not a channel"));
        };
        let contributed = self.eval(value)?;
        // A contribution that may not happen is pending whatever its value.
        let speculating = self.speculating > 0;
        let contributed = if speculating {
            Value::Pending
        } else {
            contributed
        };
        // The feed's source position and the calls it is reached through identify the site:
        // two `<<` in one program are two places whatever they write, and so is one `<<`
        // reached through two calls.
        let site = self.feed_site(&channel, target.span.start);
        let key = self.site_key();
        if let Some(frame) = self.txn.as_mut() {
            // A reply rides its transaction's commit and is keyed by the iteration that fed it.
            // It is sent only if the transaction commits, so it waits here.
            frame.replies.push((channel, site, key, contributed));
            frame.uncertain |= speculating;
            return Ok(());
        }
        self.contribute(&channel).push((site, key, contributed));
        Ok(())
    }

    /// The tag of a feed at source position `at` into the open channel `key`, whose site
    /// ([`FeedPath`]) the channel's sites take in when it first fires.
    ///
    /// The tag spells every named call running, outermost first, then the feed's place
    /// ([`site_tag`]): the calls the compiler's inlining copied the feed through.
    fn feed_site(&mut self, key: &str, at: usize) -> String {
        let channel = self
            .channels
            .get_mut(key)
            .expect("a contribution names an open channel");
        let mut site: FeedPath = self.calls[channel.calls_at..]
            .iter()
            .filter(|(_, _, call)| *call)
            .map(|(at, _, _)| *at)
            .collect();
        site.push(at);
        if !channel.sites.contains(&site) {
            channel.sites.push(site);
        }
        let place = |at: &usize| self.places.get(at);
        let calls = self
            .calls
            .iter()
            .filter(|(_, _, call)| *call)
            .filter_map(|(at, _, _)| place(at));
        let fed = place(&at).expect("a feed's target is a place");
        site_tag("", calls, fed)
    }

    /// The contributions of the open channel `key`.
    fn contribute(&mut self, key: &str) -> &mut Vec<(String, Value, Value)> {
        &mut self
            .channels
            .get_mut(key)
            .expect("a contribution names an open channel")
            .fed
    }
}

/// What an `if`/`elif`/`else` chain selects.
enum Taken {
    Body(Vec<Spanned<Stmt>>),
    Nothing,
    /// A condition is pending, so any of these bodies may run.
    Undecided(Vec<Vec<Spanned<Stmt>>>),
}

impl Interp {
    /// The value a block denotes: its statements run, and its last one is an expression
    /// whose value is the block's, or an `if`/`else` or `match` whose taken branch denotes
    /// it (`docs/chl-spec.md`, "4.1 `def` — function definition"; `docs/chl-spec.md`, "4.10
    /// `match` — tag dispatch"). `return` is the other way out.
    ///
    /// With `effects_denote_unit`, a block ending in a statement that denotes no value (a
    /// write through a `Mut` parameter, a feed) runs for its effects and denotes unit, which
    /// is what a function body ending that way returns. Without it, such a block is refused,
    /// which is what a block in expression position requires.
    /// `try: body except T as e: …`: `run` over the body, and where the body raises an
    /// exception a clause catches, `run` over the first such clause with the exception bound
    /// (`docs/chl-spec.md`, "Exceptions"). An exception no clause catches passes on.
    fn run_try<T>(
        &mut self,
        body: &[Spanned<Stmt>],
        handlers: &[ExceptClause],
        mut run: impl FnMut(&mut Self, &[Spanned<Stmt>]) -> Result<T, Error>,
    ) -> Result<T, Error> {
        let exception = match self.scoped(|me| run(me, body)) {
            Err(Error::Raised(exception)) => exception,
            ran => return ran,
        };
        if matches!(exception, Value::Pending) {
            return err(
                "an exception whose value depends on a channel still being built, so the clause \
                 catching it is not judgeable",
            );
        }
        for h in handlers {
            if self.catches(&h.ty, &exception)? {
                return self.scoped(|me| {
                    if let Some(name) = &h.binding {
                        me.bind(name.node.to_string(), Slot::Val(exception));
                    }
                    run(me, &h.body)
                });
            }
        }
        Err(Error::Raised(exception))
    }

    /// Whether `except ty` catches `exception`.
    ///
    /// The compiler decides catching by the raised expression's type, which a value does not
    /// carry. For a primitive type or a nominal type's name the value decides it: every value
    /// of such a type has a type below it, and no value of another type does. Any other type,
    /// a refinement above all, could catch a value whose expression's type it does not, so the
    /// interpreter refuses it.
    fn catches(&self, ty: &Spanned<Expr>, exception: &Value) -> Result<bool, Error> {
        let Expr::Name(name) = &ty.node else {
            return err(
                "an `except` naming a type other than a primitive or a nominal type, whose \
                 catching the interpreter cannot decide from the value",
            );
        };
        Ok(match (name.as_str(), exception) {
            ("Int", Value::Int(_)) | ("String", Value::Str(_)) | ("Bool", Value::Bool(_)) => true,
            ("Int" | "String" | "Bool", _) => false,
            (name, Value::Nominal { ty, .. }) if self.types.contains_key(name) => ty == name,
            (name, _) if self.types.contains_key(name) => false,
            (name, _) => {
                return err(format!(
                    "an `except {name}`, a type whose catching the interpreter cannot decide \
                     from the value"
                ));
            }
        })
    }

    fn block_value(
        &mut self,
        body: &[Spanned<Stmt>],
        effects_denote_unit: bool,
    ) -> Result<Value, Error> {
        let Some((last, rest)) = body.split_last() else {
            return err("an empty block has no value");
        };
        if let Some(v) = self.exec_block(rest)? {
            return Ok(v);
        }
        match &last.node {
            Stmt::Expr(e) if !matches!(e.node, Expr::Feed { .. } | Expr::Yield(_)) => self.eval(e),
            Stmt::Return(Some(e)) => self.eval(e),
            Stmt::If {
                else_body: Some(_), ..
            }
            | Stmt::Match { .. }
            | Stmt::Try { .. }
            | Stmt::With { .. } => self.branch_value(last, effects_denote_unit),
            // A path that raises contributes no value: the exception leaves the block, or a
            // speculative one loses its effects and is pending.
            Stmt::Raise(_) => self.exec(last).map(|_| Value::Pending),
            _ if effects_denote_unit => self
                .exec(last)
                .map(|returned| returned.unwrap_or(Value::Unit)),
            other => err(format!(
                "a block ends with {other:?}, which denotes no value"
            )),
        }
    }

    /// The value an `if`/`else` chain or a `match` denotes: its taken branch's.
    fn branch_value(
        &mut self,
        stmt: &Spanned<Stmt>,
        effects_denote_unit: bool,
    ) -> Result<Value, Error> {
        match &stmt.node {
            Stmt::Match { scrutinee, arms } => match self.match_arm(scrutinee, arms)? {
                Chosen::Arm(bound, body) => self.scoped(|me| {
                    for (n, v) in bound {
                        me.bind(n, Slot::Val(v));
                    }
                    me.block_value(body, effects_denote_unit)
                }),
                Chosen::Undecided(arms) => self.speculate(|me| {
                    for (bound, body) in arms {
                        me.scoped(|me| {
                            for n in bound {
                                me.bind(n, Slot::Val(Value::Pending));
                            }
                            me.block_value(body, effects_denote_unit)
                        })?;
                    }
                    Ok(Value::Pending)
                }),
            },
            Stmt::If {
                branches,
                else_body,
            } => match self.select_branch(branches, else_body)? {
                Taken::Body(body) => self.scoped(|me| me.block_value(&body, effects_denote_unit)),
                Taken::Nothing => err("an `if` with no `else` denotes no value"),
                Taken::Undecided(bodies) => self.speculate(|me| {
                    for body in &bodies {
                        me.scoped(|me| me.block_value(body, effects_denote_unit))?;
                    }
                    Ok(Value::Pending)
                }),
            },
            Stmt::Try { body, handlers } => self.run_try(body, handlers, |me, block| {
                me.block_value(block, effects_denote_unit)
            }),
            Stmt::With { .. } => self.transaction(stmt, true),
            other => err(format!("{other:?} in expression position")),
        }
    }

    /// The arm a `match` selects, with its payload bound. A pending scrutinee leaves every arm
    /// possible.
    fn match_arm<'a>(
        &mut self,
        scrutinee: &Spanned<Expr>,
        arms: &'a [chl_parser::ast::MatchArm],
    ) -> Result<Chosen<'a>, Error> {
        for pattern in arms.iter().filter_map(|arm| arm.pattern.as_ref()) {
            match pattern {
                ArmPattern::Tag(p) => unqualified(&p.tag_qualifier, "tag")?,
                ArmPattern::Constructor(p) => {
                    unqualified(&p.type_path[..p.type_path.len() - 1], "type")?
                }
            }
        }
        let names = |arm: &chl_parser::ast::MatchArm| -> Vec<String> {
            match &arm.pattern {
                Some(ArmPattern::Tag(p)) => match &p.payload {
                    PayloadPattern::Named(n) => vec![n.node.to_string()],
                    PayloadPattern::Ignored | PayloadPattern::Absent => Vec::new(),
                },
                Some(ArmPattern::Constructor(p)) => p
                    .binders
                    .iter()
                    .flatten()
                    .filter_map(|b| b.node.as_ref().map(|n| n.to_string()))
                    .collect(),
                None => Vec::new(),
            }
        };
        let v = self.eval(scrutinee)?;
        if matches!(v, Value::Pending) {
            return Ok(Chosen::Undecided(
                arms.iter().map(|arm| (names(arm), &arm.body[..])).collect(),
            ));
        }
        // A variant matches tag arms and a nominal value constructor arms of its own type:
        // a tag never matches a constructor, nor a constructor a tag.
        let (nominal, tag, payload) = match v {
            Value::Variant { tag, payload } => (None, tag, payload),
            Value::Nominal { ty, ctor, payload } => (Some(ty), ctor, payload),
            _ => return err("`match` dispatches on a variant or a nominal value"),
        };
        for arm in arms {
            let bound = match (&arm.pattern, &nominal) {
                (Some(ArmPattern::Tag(p)), None) if p.tag.as_str() != tag => continue,
                (Some(ArmPattern::Constructor(p)), Some(ty)) if !is_constructor(p, ty, &tag) => {
                    continue;
                }
                (Some(ArmPattern::Constructor(p)), Some(_)) => constructor_binds(p, &payload)?,
                (Some(ArmPattern::Tag(p)), Some(ty)) => {
                    return err(format!(
                        "the tag arm `{} does not match a value of the nominal type `{ty}`",
                        p.tag
                    ));
                }
                (Some(ArmPattern::Constructor(p)), None) => {
                    return err(format!(
                        "the constructor arm `{}` does not match the variant `{tag}",
                        p.ctor.node
                    ));
                }
                (Some(ArmPattern::Tag(_)), None) | (None, _) => names(arm)
                    .into_iter()
                    .map(|n| (n, (*payload).clone()))
                    .collect(),
            };
            return Ok(Chosen::Arm(bound, &arm.body));
        }
        err(format!("no `match` arm for `{tag}`"))
    }
}

/// Refuse a module qualifier on a label or a tag. A program is one module, and a
/// qualified label is a different label from the unqualified one it spells
/// (`docs/chl-spec.md`, "9.12 Field labels and tags belong to a module"), so
/// reading past the qualifier would answer for a program the compiler refuses.
fn unqualified<Segment>(qualifier: &[Segment], what: &str) -> Result<(), Error> {
    if qualifier.is_empty() {
        Ok(())
    } else {
        err(format!("a qualified {what} is not supported"))
    }
}

/// What a channel holds: the value a `<<=` defined it as, or its contributions keyed as
/// the channel's domain keys them.
///
/// One feed site leaves the keys alone. Several make the channel a union (`++`) of them, so
/// each key is tagged by its site's tag ([`Interp::feed_site`]).
fn channel_value(channel: &Channel) -> Result<Value, Error> {
    if let Some(v) = &channel.defined {
        return Ok(v.clone());
    }
    let mut entries = Vec::with_capacity(channel.fed.len());
    for (tag, key, value) in &channel.fed {
        let key = if channel.sites.len() > 1 {
            Value::Variant {
                tag: tag.clone(),
                payload: Box::new(key.clone()),
            }
        } else {
            key.clone()
        };
        entries.push((key, value.clone()));
    }
    Ok(Value::Collection(collection(entries)?))
}

/// What a `match` selects.
enum Chosen<'a> {
    /// The arm that runs: the names it binds, and its body.
    Arm(Vec<(String, Value)>, &'a [Spanned<Stmt>]),
    /// The scrutinee is pending, so any arm may run: each arm's binders and body.
    Undecided(Vec<(Vec<String>, &'a [Spanned<Stmt>])>),
}

/// Whether `pattern` names the constructor `ctor` of the type `ty`.
fn is_constructor(pattern: &ConstructorPattern, ty: &str, ctor: &str) -> bool {
    pattern.ctor.node == ctor && pattern.type_path.last().is_some_and(|t| t.node == ty)
}

/// The names the constructor pattern `pattern` binds from `value`, which its constructor built.
/// A pending value leaves every name pending.
fn constructor_value_binds(
    pattern: &ConstructorPattern,
    value: Value,
) -> Result<Vec<(String, Value)>, Error> {
    match value {
        Value::Pending => Ok(pattern
            .binders
            .iter()
            .flatten()
            .filter_map(|b| b.node.as_ref().map(|n| (n.to_string(), Value::Pending)))
            .collect()),
        Value::Nominal { ty, ctor, payload } if is_constructor(pattern, &ty, &ctor) => {
            constructor_binds(pattern, &payload)
        }
        other => err(format!("`{}` does not match {other}", pattern.ctor.node)),
    }
}

/// The names a constructor pattern binds from a value's payload: the payload itself for
/// one parameter, and its positions for several.
fn constructor_binds(
    pattern: &ConstructorPattern,
    payload: &Value,
) -> Result<Vec<(String, Value)>, Error> {
    let binders = pattern.binders.as_deref().unwrap_or(&[]);
    if binders.is_empty() {
        return Ok(Vec::new());
    }
    if let [only] = binders {
        return Ok(only
            .node
            .iter()
            .map(|n| (n.to_string(), payload.clone()))
            .collect());
    }
    let Value::Record(fields) = payload else {
        return err("a constructor of several parameters holds their tuple");
    };
    let mut out = Vec::new();
    for (i, b) in binders.iter().enumerate() {
        if let Some(n) = &b.node {
            let key = format!("_{i}");
            let v = fields
                .iter()
                .find(|(k, _)| *k == key)
                .map(|(_, v)| v.clone())
                .ok_or_else(|| {
                    Error::Message(format!("no position {i} in a constructor's tuple"))
                })?;
            out.push((n.to_string(), v));
        }
    }
    Ok(out)
}

/// The names a tuple pattern binds, each with its position of `value`, in order. A pending
/// value leaves every name pending.
fn tuple_binds(
    target: &Spanned<AssignTarget>,
    value: Value,
) -> Result<Vec<(String, Value)>, Error> {
    match &target.node {
        AssignTarget::Name(n) => Ok(vec![(n.to_string(), value)]),
        AssignTarget::Constructor(pattern) => constructor_value_binds(pattern, value),
        AssignTarget::Tuple(elts) => {
            if let Value::Record(fields) = &value
                && fields.len() != elts.len()
            {
                return err(format!(
                    "a pattern of {} components does not match {value}",
                    elts.len()
                ));
            }
            let mut out = Vec::new();
            for (i, elt) in elts.iter().enumerate() {
                let component = match &value {
                    Value::Pending => Value::Pending,
                    Value::Record(fields) => {
                        let key = format!("_{i}");
                        match fields.iter().find(|(k, _)| *k == key) {
                            Some((_, v)) => v.clone(),
                            None => return err(format!("a tuple pattern does not match {value}")),
                        }
                    }
                    other => return err(format!("a tuple pattern does not match {other}")),
                };
                out.extend(tuple_binds(elt, component)?);
            }
            Ok(out)
        }
        other => err(format!(
            "{} is not a component of a tuple pattern",
            target_form(other)
        )),
    }
}

/// Evaluated keys are shared by a compound write's read and its replacement.
#[derive(Clone)]
enum ValueProjection {
    Field(String),
    Index(Value),
}

fn read_path(value: Value, path: &[ValueProjection]) -> Result<Value, Error> {
    let Some((step, rest)) = path.split_first() else {
        return Ok(value);
    };
    if matches!(value, Value::Pending) {
        return Ok(value);
    }
    let child = match (step, value) {
        (ValueProjection::Field(field), Value::Record(fields)) => fields
            .into_iter()
            .find(|(key, _)| key == field)
            .map(|(_, v)| v)
            .ok_or_else(|| Error::Message(format!("no field `{field}`")))?,
        (ValueProjection::Index(Value::Pending), _) => Value::Pending,
        (ValueProjection::Index(key), Value::Collection(c)) => c
            .entries()
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, value)| value.clone())
            .ok_or_else(|| Error::Message("a projected read requires a present key".to_string()))?,
        _ => return err("a projection does not match its containing value"),
    };
    read_path(child, rest)
}

fn replace_path(current: Value, path: &[ValueProjection], value: Value) -> Result<Value, Error> {
    let Some((step, rest)) = path.split_first() else {
        return Ok(value);
    };
    if any_pending([&current, &value]) {
        return Ok(Value::Pending);
    }
    match (step, current) {
        (ValueProjection::Field(field), Value::Record(mut fields)) => {
            let entry = fields
                .iter_mut()
                .find(|(key, _)| key == field)
                .ok_or_else(|| Error::Message(format!("no field `{field}`")))?;
            entry.1 = replace_path(entry.1.clone(), rest, value)?;
            if matches!(entry.1, Value::Pending) {
                return Ok(Value::Pending);
            }
            Ok(Value::Record(fields))
        }
        (ValueProjection::Index(Value::Pending), _) => Ok(Value::Pending),
        (ValueProjection::Index(key), Value::Collection(c)) => {
            let mut entries = c.entries().to_vec();
            match entries.iter_mut().find(|(k, _)| k == key) {
                Some(entry) => {
                    entry.1 = replace_path(entry.1.clone(), rest, value)?;
                    if matches!(entry.1, Value::Pending) {
                        return Ok(Value::Pending);
                    }
                }
                None if rest.is_empty() => entries.push((key.clone(), value)),
                None => return err("a projected write requires a present intermediate key"),
            }
            Ok(Value::Collection(collection(entries)?))
        }
        _ => err("a projection does not match its containing value"),
    }
}

/// The single name an assignment target binds.
fn name_of(target: &Spanned<AssignTarget>) -> Result<String, Error> {
    match &target.node {
        AssignTarget::Name(n) => Ok(n.to_string()),
        other => err(format!(
            "{} is not supported here, where an assignment binds one name",
            target_form(other)
        )),
    }
}

/// An assignment target's form, as an error names it.
fn target_form(target: &AssignTarget) -> &'static str {
    match target {
        AssignTarget::Name(_) => "a name",
        AssignTarget::Tuple(_) => "a tuple pattern",
        AssignTarget::Constructor(_) => "a constructor pattern",
        AssignTarget::Projected(_) => "a projected write",
        AssignTarget::Qualified(_) => "another module's variable",
    }
}

fn is_zero_arg_call(e: &Expr, builtin: SurfaceBuiltin) -> bool {
    matches!(e, Expr::Call { func, args }
        if args.is_empty()
            && matches!(&func.node, Expr::Name(n) if SurfaceBuiltin::from_name(n) == Some(builtin)))
}

/// Whether a body yields, which is what makes a `def` a generator.
fn contains_yield(body: &[Spanned<Stmt>]) -> bool {
    runs_any(
        body,
        |s| matches!(s, Stmt::Expr(e) if matches!(e.node, Expr::Yield(_))),
    )
}

impl Interp {
    /// Evaluate `e`. While speculating, a failure is not the program's, since `e` may not run
    /// at all, so it answers pending and the pass records that it lost `e`'s effects.
    fn eval(&mut self, e: &Spanned<Expr>) -> Result<Value, Error> {
        match self.eval_expr(e) {
            Err(why) if self.speculating > 0 => {
                self.lose(why);
                Ok(Value::Pending)
            }
            evaluated => evaluated,
        }
    }

    fn eval_expr(&mut self, e: &Spanned<Expr>) -> Result<Value, Error> {
        match &e.node {
            Expr::Lit(Lit::Int(i)) => Ok(Value::Int(BigInt::from(i))),
            Expr::Lit(Lit::String(s)) => Ok(Value::Str(s.to_string())),
            Expr::Lit(Lit::Bool(b)) => Ok(Value::Bool(*b)),

            Expr::MethodCall {
                receiver,
                method,
                args,
            } => self.at_call(method.span.start, |me| {
                me.call_method(receiver, &method.node, args)
            }),

            // A constructor that declares no parameters is a value, held as its name.
            Expr::Qualified(q) => {
                let arity = self.constructor_arity(q)?;
                if arity != 0 {
                    return err(format!(
                        "the constructor `{}` as a function value is not supported",
                        q.name.node
                    ));
                }
                Ok(Value::Nominal {
                    ty: q.qualifier[0].node.to_string(),
                    ctor: q.name.node.to_string(),
                    payload: Box::new(Value::Unit),
                })
            }

            Expr::Name(n) => match self.slot(n) {
                Some(Slot::Val(v)) => Ok(v.clone()),
                Some(Slot::Mut(cell)) => {
                    let cell = cell.clone();
                    self.read_mut(n, &cell)
                }
                // The read denotes the whole collection: its final contents once an earlier pass
                // completed it, and pending until then.
                Some(Slot::Chan(key)) => match self.finals.get(key) {
                    Some(v) => Ok(v.clone()),
                    None => {
                        self.waited_on.insert(key.clone());
                        Ok(Value::Pending)
                    }
                },
                Some(Slot::Fn(_)) => err(format!("`{n}` is a function, which is not a value")),
                Some(Slot::Instance(_)) => unreachable!("an instance is bound under `{n}::`"),
                None => err(format!("unbound name: {n}")),
            },

            Expr::List(items) => {
                let mut out = Vec::with_capacity(items.len());
                for it in items {
                    out.push(self.eval(it)?);
                }
                if any_pending(&out) {
                    return Ok(Value::Pending);
                }
                Ok(Value::Collection(Collection::from_list(out)))
            }

            Expr::Record(fields) => {
                let mut out = Vec::with_capacity(fields.len());
                for f in fields {
                    unqualified(&f.qualifier, "record field label")?;
                    out.push((f.name.to_string(), self.eval(&f.value)?));
                }
                if any_pending(out.iter().map(|(_, v)| v)) {
                    return Ok(Value::Pending);
                }
                Ok(Value::Record(out))
            }

            Expr::Attribute {
                target,
                attr,
                attr_qualifier,
                ..
            } => {
                unqualified(attr_qualifier, "field label")?;
                let v = self.eval(target)?;
                if matches!(v, Value::Pending) {
                    return Ok(Value::Pending);
                }
                let Value::Record(fields) = v else {
                    return err(format!("field access `.{attr}` on a non-record"));
                };
                // A positional component is the field the tuple stored it under.
                let wanted = match attr.parse::<usize>() {
                    Ok(i) => format!("_{i}"),
                    Err(_) => attr.to_string(),
                };
                fields
                    .into_iter()
                    .find(|(n, _)| *n == wanted)
                    .map(|(_, v)| v)
                    .ok_or_else(|| Error::Message(format!("no field `{attr}`")))
            }

            Expr::VariantCtor {
                tag,
                tag_qualifier,
                payload,
                ..
            } => {
                unqualified(tag_qualifier, "tag")?;
                let inner = match payload {
                    None => Value::Unit,
                    Some(VariantPayload::Term(inner)) => self.eval(inner)?,
                    Some(p) => return err(format!("unsupported variant payload: {p:?}")),
                };
                if matches!(inner, Value::Pending) {
                    return Ok(Value::Pending);
                }
                Ok(Value::Variant {
                    tag: tag.to_string(),
                    payload: Box::new(inner),
                })
            }

            // `x!`: the payload of an `Option::some`. The compiler refuses a program whose `x`
            // is not proven `some`, so a `none` here is a program the two disagree on.
            Expr::Unwrap(operand) => match self.eval(operand)? {
                Value::Pending => Ok(Value::Pending),
                Value::Nominal { ty, ctor, payload } if ty == OPTION && ctor == "some" => {
                    Ok(*payload)
                }
                other => err(format!("`!` takes an `Option::some`, got {other}")),
            },

            Expr::UnaryOp {
                op: UnaryOp::Deref,
                operand,
            } => {
                let reference = self.eval(operand)?;
                if matches!(reference, Value::Pending) {
                    return Ok(Value::Pending);
                }
                let (name, place) = self.resolve_reference(reference)?;
                self.read_mut(&name, &place)
            }
            Expr::UnaryOp { op, operand } => {
                let v = self.eval(operand)?;
                if let UnaryOp::Neg = op
                    && self.declares_instance_for("Negatable", "neg", std::slice::from_ref(&v))
                {
                    return self.dispatch("Negatable", "neg", vec![v]);
                }
                match (op.unrefined(), v) {
                    (_, Value::Pending) => Ok(Value::Pending),
                    (UnaryOp::Neg, Value::Int(i)) => Ok(Value::Int(-i)),
                    (UnaryOp::Not, Value::Bool(b)) => Ok(Value::Bool(!b)),
                    (op, v) => err(format!("unsupported unary {op:?} on {v}")),
                }
            }

            Expr::BinOp { op, left, right } => {
                let (l, r) = (self.eval(left)?, self.eval(right)?);
                self.arithmetic(*op, l, r)
            }

            Expr::Compare {
                left,
                ops,
                comparators,
            } => {
                let mut prev = self.eval(left)?;
                for (i, (op, rhs)) in ops.iter().zip(comparators).enumerate() {
                    let next = self.eval(rhs)?;
                    match self.comparison(*op, prev, next.clone())? {
                        Value::Bool(true) => {}
                        Value::Bool(false) => return Ok(Value::Bool(false)),
                        // Whether the chain stops here is undecided, so the comparands after
                        // it run speculatively.
                        Value::Pending => {
                            self.speculate(|me| {
                                for later in &comparators[i + 1..] {
                                    me.eval(later)?;
                                }
                                Ok::<_, Error>(())
                            })?;
                            return Ok(Value::Pending);
                        }
                        _ => return err("a comparison answers a boolean"),
                    }
                    prev = next;
                }
                Ok(Value::Bool(true))
            }

            // Short-circuiting, so an operand past the decisive one is never evaluated.
            Expr::BoolOp { op, operands } => {
                let op = op.unrefined();
                let mut last = matches!(op, BoolOp::And);
                for (i, operand) in operands.iter().enumerate() {
                    let b = match self.eval(operand)? {
                        Value::Bool(b) => b,
                        // Whether the operands after it run is undecided.
                        Value::Pending => {
                            self.speculate(|me| {
                                for later in &operands[i + 1..] {
                                    me.eval(later)?;
                                }
                                Ok::<_, Error>(())
                            })?;
                            return Ok(Value::Pending);
                        }
                        _ => return err("a boolean operator takes booleans"),
                    };
                    last = b;
                    match op {
                        BoolOp::And if !b => return Ok(Value::Bool(false)),
                        BoolOp::Or if b => return Ok(Value::Bool(true)),
                        _ => {}
                    }
                }
                Ok(Value::Bool(last))
            }

            Expr::IfExp {
                cond,
                then_expr,
                else_expr,
            } => {
                let c = match self.eval(cond)? {
                    Value::Bool(c) => c,
                    Value::Pending => {
                        self.speculate(|me| {
                            me.eval(then_expr)?;
                            me.eval(else_expr)
                        })?;
                        return Ok(Value::Pending);
                    }
                    _ => return err("a conditional's test is a boolean"),
                };
                if c {
                    self.eval(then_expr)
                } else {
                    self.eval(else_expr)
                }
            }

            Expr::ListComp(comp) => {
                let mut out = Vec::new();
                self.comprehend(&comp.clauses, &comp.element, &mut Vec::new(), &mut out)?;
                if any_pending(out.iter().flat_map(|(k, v)| [k, v])) {
                    return Ok(Value::Pending);
                }
                Ok(Value::Collection(collection(out)?))
            }

            // A tuple is a record over positional names, which is how the compiler spells
            // one too (`tuple_field(0)` is `_0`).
            Expr::Tuple(items) => {
                let mut fields = Vec::with_capacity(items.len());
                for (i, it) in items.iter().enumerate() {
                    fields.push((format!("_{i}"), self.eval(it)?));
                }
                if any_pending(fields.iter().map(|(_, v)| v)) {
                    return Ok(Value::Pending);
                }
                Ok(Value::Record(fields))
            }

            // `c[k]` answers `Option::some(v)` for an entry and `Option::none` for an absent key.
            Expr::Subscript { target, index } => {
                let t = self.eval(target)?;
                let k = self.eval(index)?;
                if any_pending([&t, &k]) {
                    return Ok(Value::Pending);
                }
                let t = match t {
                    v @ Value::Nominal { .. } => self.dispatch("Indexable", "values", vec![v])?,
                    other => other,
                };
                if matches!(t, Value::Pending) {
                    return Ok(Value::Pending);
                }
                match t {
                    Value::Collection(c) => {
                        let found = c.entries().iter().find(|(key, _)| *key == k);
                        let (ctor, payload) = match found {
                            Some((_, value)) => ("some", value.clone()),
                            None => ("none", Value::Unit),
                        };
                        Ok(Value::Nominal {
                            ty: OPTION.to_string(),
                            ctor: ctor.to_string(),
                            payload: Box::new(payload),
                        })
                    }
                    Value::Record(_) => {
                        err("a subscript of a product is not defined; use a projection")
                    }
                    other => err(format!("cannot subscript {other}")),
                }
            }

            // A statement in expression position: `match` and `if`/`else` denote the value
            // of the branch they take.
            Expr::Block(stmt) => self.branch_value(stmt, false),

            Expr::Call { func, args } => self.at_call(func.span.start, |me| me.call(func, args)),

            other => err(format!("unsupported expression: {other:?}")),
        }
    }

    /// The builtins the differential suite reaches.
    ///
    /// A lambda is applied where it is written rather than becoming a value: nothing in
    /// CHL observes a function, so the comparison domain has no reason to carry one.
    fn call(&mut self, func: &Spanned<Expr>, args: &[Spanned<Expr>]) -> Result<Value, Error> {
        if let Some((trait_, function)) = self.instance_function(func)? {
            let mut values = Vec::with_capacity(args.len());
            for a in args {
                values.push(self.eval(a)?);
            }
            return self.dispatch(&trait_, &function, values);
        }
        if let Expr::Qualified(q) = &func.node {
            return self.construct(q, args);
        }
        let Expr::Name(name) = &func.node else {
            return err("only a named function can be called");
        };
        // A user function shadows a builtin of the same name: the nearest binding wins
        // (`docs/chl-spec.md`, "3.2 Names").
        if let Some(Slot::Fn(function)) = self.slot(name) {
            let function = function.clone();
            return self.call_user(name, &function, args);
        }

        // A call whose arity the table does not accept is not a builtin call, and reaches
        // the unknown-function refusal below.
        let builtin = SurfaceBuiltin::from_name(name).filter(|b| b.arity().accepts(args.len()));
        match builtin {
            Some(SurfaceBuiltin::Ref) => {
                let Expr::Name(name) = &args[0].node else {
                    return err("`ref` takes a root cell by name");
                };
                let place = self.root_cell_of_ref(name)?;
                let cell = place.cell.borrow();
                let address = cell.address();
                Ok(Value::Nominal {
                    ty: "Ref".into(),
                    ctor: "address".into(),
                    payload: Box::new(Value::Str(address)),
                })
            }
            // `await_final` consumes its variable (`docs/chl-spec.md`, "8.6 `await_final`"): no
            // write may name it afterwards, so its current value is its final one.
            Some(SurfaceBuiltin::SourceVersion) => err(
                "the applied position of a deferred view requires a scheduled transaction history",
            ),
            Some(SurfaceBuiltin::History) => {
                let Some(place) = self.observed_cell(&args[0])? else {
                    return Ok(Value::Pending);
                };
                if self.txn.is_some() || !place.cell.borrow().txn {
                    return err("history reads a root cell outside a transaction");
                }
                if self.histories.ambiguous {
                    return err(
                        "the order of commits from different sites or iterations is not judgeable",
                    );
                }
                self.histories.read = true;
                let key = place.cell.borrow().address();
                let Some(entries) = self.histories.requested.get(&key) else {
                    self.histories.discovered = true;
                    self.histories.requested.insert(key, Vec::new());
                    return Ok(Value::Pending);
                };
                Ok(Value::Collection(collection(entries.clone())?))
            }
            Some(SurfaceBuiltin::AwaitFinal) => {
                let Some(cell) = self.observed_cell(&args[0])? else {
                    return Ok(Value::Pending);
                };
                read_path(cell.cell.borrow().value.clone(), &cell.path)
            }

            // A map is written as its entries; `box` marks a value as a whole rather than
            // a collection to iterate, which changes nothing about what it is.
            Some(SurfaceBuiltin::Map) => {
                let pairs = match self.eval(&args[0])? {
                    Value::Collection(pairs) => pairs,
                    Value::Pending => return Ok(Value::Pending),
                    _ => return err("`map` takes a collection of pairs"),
                };
                let mut entries = Vec::with_capacity(pairs.len());
                for (_, pair) in pairs.entries() {
                    let Value::Record(fields) = pair else {
                        return err("`map` takes a collection of pairs");
                    };
                    let get = |n: &str| {
                        fields
                            .iter()
                            .find(|(f, _)| f == n)
                            .map(|(_, v)| v.clone())
                            .ok_or_else(|| Error::Message(format!("a pair has no component {n}")))
                    };
                    entries.push((get("_0")?, get("_1")?));
                }
                Ok(Value::Collection(collection(entries)?))
            }

            Some(SurfaceBuiltin::Box) => self.eval(&args[0]),

            // `max` of an empty collection is not defined
            // (`docs/chl-spec.md`, "7.1 Aggregates").
            Some(SurfaceBuiltin::Max) => {
                let c = match self.eval(&args[0])? {
                    Value::Collection(c) => c,
                    Value::Pending => return Ok(Value::Pending),
                    _ => return err("`max` takes a collection"),
                };
                self.extreme(&c, true, "max")
            }

            // `min` of an empty collection is not defined, as for `max`.
            Some(SurfaceBuiltin::Min) => {
                let c = match self.eval(&args[0])? {
                    Value::Collection(c) => c,
                    Value::Pending => return Ok(Value::Pending),
                    _ => return err("`min` takes a collection"),
                };
                self.extreme(&c, false, "min")
            }

            Some(SurfaceBuiltin::Sum) => {
                let c = match self.eval(&args[0])? {
                    Value::Collection(c) => c,
                    Value::Pending => return Ok(Value::Pending),
                    _ => return err("`sum` takes a collection"),
                };
                let mut total = Value::Int(BigInt::from(0));
                for (_, v) in c.entries() {
                    let Value::Int(_) = v else {
                        return err("`sum` takes a collection of integers");
                    };
                    total = binop(BinOp::Add, total, v.clone())?;
                }
                Ok(total)
            }

            // `groupby(xs, f)` is keyed by the group key, and each group holds its members
            // under the keys they had in `xs`.
            Some(SurfaceBuiltin::Groupby) => {
                let c = match self.eval(&args[0])? {
                    Value::Collection(c) => c,
                    // The key function runs over elements that are pending, so it runs once,
                    // speculatively, for its effects.
                    Value::Pending => {
                        self.speculate(|me| me.apply(&args[1], Value::Pending))?;
                        return Ok(Value::Pending);
                    }
                    _ => return err("`groupby` takes a collection"),
                };
                let mut groups: Vec<(Value, Vec<(Value, Value)>)> = Vec::new();
                for (key, elem) in c.entries().to_vec() {
                    let gk = self.apply(&args[1], elem.clone())?;
                    if matches!(gk, Value::Pending) {
                        return Ok(Value::Pending);
                    }
                    match groups.iter_mut().find(|(k, _)| *k == gk) {
                        Some((_, members)) => members.push((key, elem)),
                        None => groups.push((gk, vec![(key, elem)])),
                    }
                }
                let mut entries = Vec::with_capacity(groups.len());
                for (k, members) in groups {
                    entries.push((k, Value::Collection(collection(members)?)));
                }
                Ok(Value::Collection(collection(entries)?))
            }

            // An instance stands only before `::` (`docs/chl-spec.md`, "Summoning an instance").
            Some(SurfaceBuiltin::Summon) => {
                err("`summon(T)` is an instance, which stands only before `::`")
            }

            // Builtins the differential suite does not reach, the ones recognized by the
            // statement that holds them, and every other name.
            Some(
                SurfaceBuiltin::Set
                | SurfaceBuiltin::EmptyMap
                | SurfaceBuiltin::Begin
                | SurfaceBuiltin::TestSink,
            )
            | None => err(format!(
                "unknown function `{name}` of {} argument(s)",
                args.len()
            )),
        }
    }

    /// Evaluate a call operand once. A marked operand lends an evaluated place path;
    /// an unmarked operand denotes a value or function.
    fn call_operand(&mut self, arg: &Spanned<Expr>) -> Result<Slot, Error> {
        if !arg.node.is_borrowed_path() {
            return self.binding_of(arg);
        }
        let (name, slot) = self.eval_place_path(arg)?;
        match slot {
            Slot::Mut(mut place) => {
                place.borrowed = true;
                read_path(place.cell.borrow().value.clone(), &place.path)?;
                Ok(Slot::Mut(place))
            }
            slot @ Slot::Chan(_) => Ok(slot),
            _ => err(format!("`{name}` does not name a place")),
        }
    }

    /// Ordinary and associated functions bind their operands the same way.
    fn call_user(
        &mut self,
        name: &str,
        function: &Function,
        args: &[Spanned<Expr>],
    ) -> Result<Value, Error> {
        self.call_with_receiver(name, function, None, args)
    }

    /// The method receiver has already been evaluated to select the function. Bind that
    /// operand first, then evaluate and bind the remaining arguments in order.
    fn call_with_receiver(
        &mut self,
        name: &str,
        function: &Function,
        receiver: Option<Slot>,
        args: &[Spanned<Expr>],
    ) -> Result<Value, Error> {
        let count = args.len() + usize::from(receiver.is_some());
        if function.params.len() != count {
            return err(format!(
                "`{name}` takes {} argument(s), given {count}",
                function.params.len(),
            ));
        }
        let mut params = Scope::with_capacity(count);
        let mut written = args.iter();
        let mut receiver = receiver;
        for (param, borrows) in &function.params {
            let missing_borrow = || {
                Error::Message(format!(
                    "`{param}` borrows a place; mark the argument with `&`"
                ))
            };
            let slot = if let Some(slot) = receiver.take() {
                if *borrows && !matches!(slot, Slot::Mut(_) | Slot::Chan(_)) {
                    return Err(missing_borrow());
                }
                slot
            } else {
                let arg = written.next().expect("call arity checked");
                if *borrows && !arg.node.is_borrowed_path() {
                    return Err(missing_borrow());
                }
                self.call_operand(arg)?
            };
            params.push((param.clone(), slot));
        }
        self.run_call(function, params)
    }

    /// Bind a trait instance's already evaluated value operands.
    fn call_with_values(
        &mut self,
        name: &str,
        function: &Function,
        values: Vec<Value>,
    ) -> Result<Value, Error> {
        if function.params.len() != values.len() {
            return err(format!(
                "`{name}` takes {} argument(s), given {}",
                function.params.len(),
                values.len()
            ));
        }
        let params = function
            .params
            .iter()
            .zip(values)
            .map(|((param, _), v)| (param.clone(), Slot::Val(v)))
            .collect();
        self.run_call(function, params)
    }

    /// Run `function`'s body with `params` bound.
    fn run_call(&mut self, function: &Function, params: Scope) -> Result<Value, Error> {
        let mut env = function.env.clone();
        env.push(params);
        let caller = std::mem::replace(&mut self.scopes, env);
        // The function's own branches decide whether its `return`s run.
        let caller_speculating_at =
            std::mem::replace(&mut self.speculating_at_call, self.speculating);
        let outcome = if contains_yield(&function.body) {
            // A generator denotes the collection of what it yielded, keyed by its own
            // loops' positions.
            let outer_yielded = self.yielded.replace(Vec::new());
            let outer_keys = std::mem::take(&mut self.loop_keys);
            let ran = self.exec_block(&function.body);
            let collected =
                std::mem::replace(&mut self.yielded, outer_yielded).expect("installed above");
            self.loop_keys = outer_keys;
            ran.and_then(|_| {
                if any_pending(collected.iter().flat_map(|(k, v)| [k, v])) {
                    return Ok(Value::Pending);
                }
                collection(collected).map(Value::Collection)
            })
        } else {
            self.block_value(&function.body, true)
        };
        self.scopes = caller;
        self.speculating_at_call = caller_speculating_at;
        outcome
    }

    /// What a binding of `e` holds: the function `e` denotes, or else its value.
    ///
    /// A function is held by its binding rather than as a [`Value`]. A name or a parameter
    /// bound to one is called by name, as a `def` is, and no value observes it. A lambda
    /// denotes a function value (`docs/chl-spec.md`, "3.10 Lambda") and captures its free names
    /// where it is written, as a `def` does (`docs/chl-spec.md`, "4.1 `def` — function
    /// definition"). A name bound to a function denotes that function.
    fn binding_of(&mut self, e: &Spanned<Expr>) -> Result<Slot, Error> {
        match &e.node {
            Expr::Lambda { params, body } => Ok(Slot::Fn(Rc::new(Function {
                params: params.iter().map(|p| (p.name.to_string(), false)).collect(),
                body: vec![Spanned {
                    span: body.span,
                    node: Stmt::Expr((**body).clone()),
                }],
                env: self.captured_scopes(),
            }))),
            Expr::Name(n) if let Some(Slot::Fn(function)) = self.slot(n) => {
                Ok(Slot::Fn(function.clone()))
            }
            // A function of an instance: the function that calls it with its arguments
            // (`docs/chl-spec.md`, "Summoning an instance").
            _ if let Some((trait_, function)) = self.instance_function(e)? => {
                let arity = self
                    .traits
                    .functions
                    .get(&(trait_.clone(), function.clone()))
                    .map_or(0, |params| params.len());
                let params: Vec<String> = (0..arity).map(|i| format!("__arg{i}")).collect();
                let call = Expr::Call {
                    func: Box::new(e.clone()),
                    args: params
                        .iter()
                        .map(|p| Spanned {
                            span: e.span,
                            node: Expr::Name(p.as_str().into()),
                        })
                        .collect(),
                };
                Ok(Slot::Fn(Rc::new(Function {
                    params: params.into_iter().map(|p| (p, false)).collect(),
                    body: vec![Spanned {
                        span: e.span,
                        node: Stmt::Expr(Spanned {
                            span: e.span,
                            node: call,
                        }),
                    }],
                    env: self.captured_scopes(),
                })))
            }
            _ => Ok(Slot::Val(self.eval(e)?)),
        }
    }

    /// The trait and the function `e` reads from an instance, if it reads one:
    /// `summon(Area(_))::area`, or `a::area` where a requirement names `a`. The interpreter
    /// reads types off values, so dispatch picks the instance by the arguments.
    fn instance_function(&self, e: &Spanned<Expr>) -> Result<Option<(String, String)>, Error> {
        let (trait_, function) = match &e.node {
            Expr::Summon {
                trait_type,
                function,
            } => (trait_type.node.name.to_string(), function),
            Expr::Qualified(q) => {
                let Some(first) = q.qualifier.first() else {
                    return Ok(None);
                };
                let Some(Slot::Instance(trait_)) = self.slot(&format!("{}::", first.node)) else {
                    return Ok(None);
                };
                if q.qualifier.len() > 1 {
                    return err(format!(
                        "`{}` is an instance of `{trait_}`, which shows only its trait's functions",
                        first.node
                    ));
                }
                (trait_.clone(), &q.name)
            }
            _ => return Ok(None),
        };
        if !self
            .traits
            .functions
            .contains_key(&(trait_.clone(), function.node.to_string()))
        {
            return err(format!(
                "`{trait_}` declares no function `{}`",
                function.node
            ));
        }
        Ok(Some((trait_, function.node.to_string())))
    }

    /// Apply a lambda written at the call site.
    fn apply(&mut self, lambda: &Spanned<Expr>, arg: Value) -> Result<Value, Error> {
        let Expr::Lambda { params, body } = &lambda.node else {
            return err("expected a lambda");
        };
        let [param] = params.as_slice() else {
            return err("expected a one-parameter lambda");
        };
        let name = param.name.to_string();
        self.scoped(|me| {
            me.bind(name, Slot::Val(arg));
            me.eval(body)
        })
    }

    /// Walk a comprehension's clauses, collecting `(key, element)` for each surviving
    /// binding. The key is the position the element came from — the tuple of positions
    /// under several `for` clauses — so a filter keeps the positions of its survivors
    /// rather than renumbering them.
    fn comprehend(
        &mut self,
        clauses: &[CompClause],
        element: &Spanned<Expr>,
        keys: &mut Vec<Value>,
        out: &mut Vec<(Value, Value)>,
    ) -> Result<(), Error> {
        match clauses.split_first() {
            None => {
                let key = tuple_key(keys);
                let v = self.at_position(element.span.start, key.clone(), |me| me.eval(element))?;
                out.push((key, v));
                Ok(())
            }
            Some((CompClause::If(guard), rest)) => match self.eval(guard)? {
                Value::Bool(true) => self.comprehend(rest, element, keys, out),
                Value::Bool(false) => Ok(()),
                // Whether this binding survives is undecided, so the rest runs speculatively
                // and its entry is pending.
                Value::Pending => {
                    self.speculate(|me| me.comprehend(rest, element, keys, out))?;
                    out.push((Value::Pending, Value::Pending));
                    Ok(())
                }
                _ => err("a comprehension guard is a boolean"),
            },
            Some((CompClause::For { target, iter }, rest)) => {
                let c = match self.eval_loop_source(iter)? {
                    Value::Collection(c) => c,
                    // A pending source has pending bindings, so the rest runs once,
                    // speculatively, over a pending one.
                    Value::Pending => {
                        keys.push(Value::Pending);
                        let walked = self.speculate(|me| {
                            me.scoped(|me| {
                                me.bind_pattern(target, Value::Pending)?;
                                me.comprehend(rest, element, keys, out)
                            })
                        });
                        keys.pop();
                        walked?;
                        out.push((Value::Pending, Value::Pending));
                        return Ok(());
                    }
                    _ => return err("a comprehension iterates a collection"),
                };
                // An exception escapes from the first raising position, which only positions
                // the interpreter orders as the compiler does decide, as a loop's
                // ([`Stmt::For`]).
                let entries = c.entries().to_vec();
                let ordered =
                    entries.len() < 2 || entries.iter().all(|(k, _)| matches!(k, Value::Int(_)));
                for (key, elem) in entries {
                    keys.push(key);
                    let walked = self.scoped(|me| {
                        me.bind_pattern(target, elem)?;
                        me.comprehend(rest, element, keys, out)
                    });
                    keys.pop();
                    if !ordered && matches!(walked, Err(Error::Raised(_))) {
                        return err(
                            "an exception escapes a comprehension over a collection not keyed \
                             by position, whose order is not defined, which is not judgeable",
                        );
                    }
                    walked?;
                }
                Ok(())
            }
        }
    }
}

/// Integer division rounding toward negative infinity, the `//` of `docs/chl-spec.md`, "3.3
/// Arithmetic and logical operators", or `None` for a zero divisor.
fn floor_div(a: &BigInt, b: &BigInt) -> Option<BigInt> {
    if b.is_zero() {
        return None;
    }
    let q = a / b;
    let rounds_down = !(a % b).is_zero() && (a.is_negative() != b.is_negative());
    Some(if rounds_down { q - 1 } else { q })
}

/// `base ** exponent`, or `None` where it has no value the interpreter can compute: a negative
/// exponent, or a power past a `u32` exponent of a base other than `0`, `1` and `-1`, too large
/// to hold. The exponent is taken whole, so `1 ** 5000000000` is `1`.
fn int_pow(base: &BigInt, exponent: &BigInt) -> Option<BigInt> {
    if exponent.is_negative() {
        return None;
    }
    if let Some(e) = exponent.to_u32() {
        return Some(Pow::pow(base, e));
    }
    if base.is_zero() || base.is_one() {
        Some(base.clone())
    } else if *base == BigInt::from(-1) {
        Some(if (exponent % 2u8).is_zero() {
            BigInt::from(1)
        } else {
            base.clone()
        })
    } else {
        None
    }
}

/// Apply a binary operator. A division by zero is an [`Error`]: the spec leaves it undefined
/// (`docs/chl-spec.md`, "Partiality is not yet defined \[Open\]"). Integer arithmetic is exact.
fn binop(op: BinOp, l: Value, r: Value) -> Result<Value, Error> {
    if any_pending([&l, &r]) {
        return Ok(Value::Pending);
    }
    let int = |v: Option<BigInt>| {
        v.map(Value::Int)
            .ok_or_else(|| Error::Message(format!("{l} {op:?} {r} is not defined")))
    };
    match (op, &l, &r) {
        (BinOp::Add | BinOp::AddRefined, Value::Int(a), Value::Int(b)) => Ok(Value::Int(a + b)),
        (BinOp::Add, Value::Str(a), Value::Str(b)) => Ok(Value::Str(format!("{a}{b}"))),
        (BinOp::Sub | BinOp::SubRefined, Value::Int(a), Value::Int(b)) => Ok(Value::Int(a - b)),
        (BinOp::Mul | BinOp::MulRefined, Value::Int(a), Value::Int(b)) => Ok(Value::Int(a * b)),
        (BinOp::FloorDiv, Value::Int(a), Value::Int(b)) => int(floor_div(a, b)),
        // The interpreter discharges no refinement, so a negative exponent the compiler rejects
        // where it is written (`docs/chl-spec.md`, "3.3 Arithmetic and logical operators")
        // arrives here and is refused.
        (BinOp::Pow, Value::Int(a), Value::Int(b)) => int(int_pow(a, b)),
        (BinOp::LogicalAnd, Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(*a && *b)),
        (BinOp::LogicalOr, Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(*a || *b)),
        (BinOp::LogicalXor, Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(a != b)),
        (BinOp::CollectionUnion, Value::Collection(a), Value::Collection(b)) => {
            let tagged = |i: usize, c: &Collection| {
                c.entries()
                    .iter()
                    .map(|(k, v)| {
                        (
                            Value::Variant {
                                tag: i.to_string(),
                                payload: Box::new(k.clone()),
                            },
                            v.clone(),
                        )
                    })
                    .collect::<Vec<_>>()
            };
            let mut out = tagged(0, a);
            out.extend(tagged(1, b));
            Ok(Value::Collection(collection(out)?))
        }
        _ => err(format!("unsupported {op:?} on {l} and {r}")),
    }
}

/// A compiler instance's function at `values`, or `None` for a function no compiler instance
/// of an operator's trait has at them.
fn builtin_function(
    trait_: &str,
    function: &str,
    values: &[Value],
) -> Option<Result<Value, Error>> {
    let pair = |values: &[Value]| match values {
        [l, r] => Some((l.clone(), r.clone())),
        _ => None,
    };
    Some(match (trait_, function) {
        ("Addable", "add") => pair(values).map(|(l, r)| binop(BinOp::Add, l, r))?,
        ("Subtractable", "sub") => pair(values).map(|(l, r)| binop(BinOp::Sub, l, r))?,
        ("Multipliable", "mul") => pair(values).map(|(l, r)| binop(BinOp::Mul, l, r))?,
        ("Divisible", "div") => pair(values).map(|(l, r)| binop(BinOp::FloorDiv, l, r))?,
        ("Exponentiable", "pow") => pair(values).map(|(l, r)| binop(BinOp::Pow, l, r))?,
        // A structural collection is its own `Elements` and `Values`.
        ("Iterable", "elements") | ("Indexable", "values") => match values {
            [c @ Value::Collection(_)] => Ok(c.clone()),
            _ => return None,
        },
        ("Negatable", "neg") => match values {
            [Value::Int(i)] => Ok(Value::Int(-i)),
            _ => return None,
        },
        _ => return None,
    })
}

/// Refuse a projected write whose indices are spelled against the `!` rule
/// (`chl_parser::ast::check_write_spelling`).
fn write_spelling(path: &Spanned<Expr>, form: chl_parser::ast::WriteForm) -> Result<(), Error> {
    match chl_parser::ast::check_write_spelling(path, form) {
        Ok(()) => Ok(()),
        Err((_, message)) => err(message),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use indoc::indoc;

    fn out(source: &str) -> Value {
        run(source)
            .expect("the program runs")
            .remove("out")
            .expect("sink `out`")
    }

    fn refused(source: &str) -> String {
        run(source).expect_err("the program is refused").to_string()
    }

    /// Catching is decided by the raised expression's type, which a value does not carry,
    /// so an `except` naming a refinement is refused rather than decided by the value.
    #[test]
    fn an_except_naming_a_refinement_is_refused() {
        let why = refused(indoc! {"
            out = test_sink()
            y = try:
                    raise 2
                except {Int where _ > 0}:
                    1
            out << y
        "});
        assert!(why.contains("cannot decide from the value"), "{why}");
    }

    /// An exception escapes from the first raising position, and the interpreter orders
    /// only positions keyed by integers as the compiler does.
    #[test]
    fn an_exception_escaping_a_loop_over_unordered_keys_is_refused() {
        let why = refused(indoc! {"
            out = test_sink()
            r = try:
                    for v in map([\"a\": 1, \"b\": 2]):
                        raise v
                    0
                except Int as e:
                    e
            out << r
        "});
        assert!(why.contains("whose order is not defined"), "{why}");
    }

    /// A function whose body ends in a `with begin():` block returns the block's value, as the
    /// block does on an assignment's right-hand side (`docs/chl-spec.md`, "4.1 `def` — function
    /// definition").
    #[test]
    fn a_function_ending_in_a_block_returns_its_value() {
        let v = out(indoc! {"
            pool: Cell(Int) := 100
            def take(n: Int):
                with begin():
                    pool := pool - n
                    pool
            out = test_sink()
            out << take(10)
        "});
        assert_eq!(v.to_string(), "[(): 90]");
    }

    #[test]
    fn floor_division_rounds_toward_negative_infinity() {
        let div = |a: i64, b: i64| floor_div(&a.into(), &b.into());
        assert_eq!(div(7, 2), Some(3.into()));
        assert_eq!(div(7, -2), Some((-4).into()));
        assert_eq!(div(-7, 2), Some((-4).into()));
        assert_eq!(div(-7, -2), Some(3.into()));
        assert_eq!(div(6, -2), Some((-3).into()));
        assert_eq!(div(1, 0), None);
    }

    /// A qualified label or tag is a different one from the unqualified label or
    /// tag it spells, so reading past the qualifier would answer for another program.
    #[test]
    fn a_qualified_label_or_tag_is_refused() {
        let cases = [
            (
                indoc! {"
                    out = test_sink()
                    r = (mod2::f1=1, f1=2)
                    out << r.f1
                "},
                "a qualified record field label is not supported",
            ),
            (
                indoc! {"
                    out = test_sink()
                    r = (f1=2)
                    out << r.mod2::f1
                "},
                "a qualified field label is not supported",
            ),
            (
                indoc! {"
                    out = test_sink()
                    out << mod2::`some(1)
                "},
                "a qualified tag is not supported",
            ),
            (
                indoc! {"
                    out = test_sink()
                    o = `some(1)
                    match o:
                        case mod2::`some(v):
                            out << v
                        case `none:
                            out << 0
                "},
                "a qualified tag is not supported",
            ),
        ];
        for (source, message) in cases {
            assert_eq!(refused(source), message, "{source}");
        }
    }

    /// A requirement's name reads its instance in the definition that states it, and a
    /// trait's in each instance's functions; a name reads only its own trait's functions
    /// (`docs/chl-spec.md`, "Summoning an instance").
    #[test]
    fn a_requirement_s_name_reads_its_instance() {
        let v = out(indoc! {r#"
            out = test_sink()
            type M = Int
            trait Left(A):
                def name(a: A) => Int
            trait Right(A):
                def name(a: A) => Int
            trait Both(A) requires l: Left(A), r: Right(A):
                def sum(a: A) => Int
            instance Left(M):
                def name(a):
                    1
            instance Right(M):
                def name(a):
                    2
            instance Both(M):
                def sum(a):
                    10 * l::name(a) + r::name(a)
            def twice(A, a: A) => Int requires b: Both(A):
                f = b::sum
                b::sum(a) + f(a)
            out << twice(M::new(0))
        "#});
        assert_eq!(v.to_string(), "[(): 24]");
        let refused = run(indoc! {r#"
            out = test_sink()
            type M = Int
            trait Left(A):
                def name(a: A) => Int
            trait Both(A) requires l: Left(A):
                def sum(a: A) => Int
            instance Left(M):
                def name(a):
                    1
            instance Both(M):
                def sum(a):
                    l::name(a)
            def f(A, a: A) => Int requires b: Both(A):
                b::l::name(a)
            out << f(M::new(0))
        "#})
        .expect_err("the program is refused")
        .to_string();
        assert!(
            refused
                .contains("`b` is an instance of `Both`, which shows only its trait's functions"),
            "{refused}"
        );
    }

    /// A trait function's call runs the instance its arguments' constructors and base
    /// types pick, however the call is written.
    #[test]
    fn a_trait_function_runs_the_instance_its_arguments_pick() {
        let v = out(indoc! {r#"
            out = test_sink()
            type Circle:
                circle(r: Int)
            type Bag(T):
                bag(xs: List(T))
            trait Area(S):
                def area(s: S) => Int
            trait Join(A, B):
                def join(a: A, other: B) => Int
            instance Area(Circle):
                def area(s):
                    Circle::circle(r) = s
                    3 * r
            instance Join(Circle, Int):
                def join(a, other):
                    Circle::circle(r) = a
                    r + other
            instance Join(Circle, String):
                def join(a, other):
                    0
            trait Sized(C):
                def size(c: C) => Int
            instance forall (T) Sized(Bag(T)):
                def size(c):
                    Bag::bag(xs) = c
                    sum([1 for x in xs]) + 100
            def double(s):
                2 * summon(Area(_))::area(s)
            c = Circle::circle(2)
            out << (
                summon(Area(_))::area(c),
                double(c),
                summon(Join(_, _))::join(c, 5),
                summon(Join(_, _))::join(c, "x"),
                summon(Sized(_))::size(Bag::bag([1, 2]))
            )
        "#});
        assert_eq!(
            v.to_string(),
            "[(): (_0: 6, _1: 12, _2: 7, _3: 0, _4: 102)]"
        );
    }

    /// An instance's function calls its own instance at a smaller type, and a function of
    /// the block declared after it (`docs/chl-spec.md`, "Declaring an instance").
    #[test]
    fn an_instance_s_functions_reach_their_own_instance() {
        let v = out(indoc! {r#"
            out = test_sink()
            type Circle = Int
            type One(T) = T
            trait Area(S):
                def area(s: S) => Int
                def twice(s: S) => Int
            instance Area(Circle):
                def area(s):
                    s.extract()
                def twice(s):
                    2 * summon(Area(_))::area(s)
            instance forall (T) Area(One(T)) requires Area(T):
                def area(s):
                    summon(Area(_))::twice(s) - summon(Area(_))::area(s.extract()) + 1
                def twice(s):
                    summon(Area(_))::twice(s.extract())
            o = One::new(One::new(Circle::new(1)))
            out << (summon(Area(_))::area(o), summon(Area(_))::twice(Circle::new(4)))
        "#});
        assert_eq!(v.to_string(), "[(): (_0: 1, _1: 8)]");
    }

    /// Instances of one nominal type at different arguments: the arguments are read off the
    /// value's payload through the type's declaration.
    #[test]
    fn an_instance_is_picked_by_its_head_s_arguments() {
        let v = out(indoc! {r#"
            out = test_sink()
            type Two(T) = {T, T}
            type Bag(T):
                bag(xs: List(T))
            trait Describe(C):
                def code(c: C) => Int
            instance Describe(Two(Int)):
                def code(c):
                    1
            instance Describe(Two(String)):
                def code(c):
                    2
            instance forall (T) Describe(Two(Two(T))):
                def code(c):
                    3
            instance Describe(Bag(Int)):
                def code(c):
                    4
            instance Describe(Bag(Bool)):
                def code(c):
                    5
            out << (
                summon(Describe(_))::code(Two::new((1, 2))),
                summon(Describe(_))::code(Two::new(("a", "b"))),
                summon(Describe(_))::code(Two::new((Two::new((1, 1)), Two::new((2, 2))))),
                summon(Describe(_))::code(Bag::bag([True]))
            )
        "#});
        assert_eq!(v.to_string(), "[(): (_0: 1, _1: 2, _2: 3, _3: 5)]");
    }

    /// A type variable standing as a whole operand admits any value, so its method is every
    /// value's.
    #[test]
    fn a_blanket_method() {
        let v = out(indoc! {r#"
            out = test_sink()
            type Vec2 = {Int, Int}
            trait Scales(V, F):
                def scale(v: V, f: F) => V
                def times(f: F, v: V) => V
            instance forall (F) Scales(Vec2, F) requires r: Multipliable(Int, F), r::Output <: Int:
                def scale(v, f):
                    Vec2::new((v.extract().0 * f, v.extract().1 * f))
                def times(f, v):
                    summon(Scales(_, _))::scale(v, f)
            out << summon(Scales(_, _))::times(3, Vec2::new((1, 2))).extract().1
        "#});
        assert_eq!(v.to_string(), "[(): 6]");
    }

    /// An arithmetic operator on nominal values calls its instance's function, and a
    /// comparison compares by value (`docs/chl-spec.md`, "Equality and order").
    #[test]
    fn an_operator_on_nominal_values() {
        let v = out(indoc! {r#"
            out = test_sink()
            type Money = Int
            instance Addable(Money, Money):
                Output = Money
                def add(x, other):
                    Money::new(x.extract() + other.extract())
            instance Negatable(Money):
                Output = Money
                def neg(x):
                    Money::new(0 - x.extract())
            instance Equatable(Money, Money)
            instance Orderable(Money, Money)
            m = Money::new(1) + Money::new(2)
            out << (m.extract(), (-m).extract(), m == Money::new(3), m < Money::new(2), max([m, Money::new(9)]).extract())
        "#});
        assert_eq!(
            v.to_string(),
            "[(): (_0: 3, _1: -3, _2: true, _3: false, _4: 9)]"
        );
    }

    /// A nominal value orders by its constructor's argument, a record its declaration writes
    /// by its fields as written, and a tuple lexicographically by position.
    #[test]
    fn a_nominal_value_orders_as_its_declaration_writes() {
        let v = out(indoc! {r#"
            out = test_sink()
            type Person = {age: Int, name: String}
            type Version:
                version(major: Int, minor: Int)
            instance Equatable(Person, Person)
            instance Orderable(Person, Person)
            instance Equatable(Version, Version)
            instance Orderable(Version, Version)
            a = Person::new((age=3, name="b"))
            b = Person::new((age=4, name="a"))
            out << (a < b, max([a, b]).extract().name, Version::version(1, 9) < Version::version(2, 0), (1, 2) < (1, 3))
        "#});
        assert_eq!(
            v.to_string(),
            "[(): (_0: true, _1: \"a\", _2: true, _3: true)]"
        );
    }

    /// Two single-constructor types share the constructor `new`, and a value names its type,
    /// which chooses the instance.
    #[test]
    fn instances_of_two_types_sharing_a_constructor_name() {
        let v = out(indoc! {r#"
            out = test_sink()
            type Circle = Int
            type Square = Int
            trait Area(S):
                def area(s: S) => Int
            instance Area(Circle):
                def area(s):
                    1
            instance Area(Square):
                def area(s):
                    2
            out << (summon(Area(_))::area(Circle::new(2)), summon(Area(_))::area(Square::new(3)))
        "#});
        assert_eq!(v.to_string(), "[(): (_0: 1, _1: 2)]");
    }

    #[test]
    fn exponentiation_takes_a_non_negative_exponent() {
        let v = out(indoc! {r#"
            out = test_sink()
            out << 2 ** 10 + 0 ** 0 + (-3) ** 3
        "#});
        assert_eq!(v.to_string(), "[(): 998]");
        let v = out(indoc! {r#"
            out = test_sink()
            out << 2 ** 64
        "#});
        assert_eq!(v.to_string(), "[(): 18446744073709551616]");
        let e = refused(indoc! {r#"
            out = test_sink()
            out << 2 ** (0 - 3)
        "#});
        assert!(e.contains("is not defined"), "{e}");
    }

    /// A `for` binder and a comprehension binder take a pattern as an assignment does.
    #[test]
    fn a_binder_pattern_binds_each_position() {
        let v = out(indoc! {r#"
            out = test_sink()
            for k, (_, v) in [(1, (0, 10)), (2, (0, 20))]:
                out << k + v
            out << sum([a * b for a, b in [(1, 10), (2, 20)]])
        "#});
        assert_eq!(
            v.to_string(),
            "[`out<<(0): 11, `out<<(1): 22, `out<<#1(()): 50]"
        );
    }

    /// A pattern binds each name once, at every binder.
    #[test]
    fn a_pattern_binding_a_name_twice_is_refused() {
        for body in [
            indoc::indoc! {r#"
                a, a = (1, 2)
                out << a"#},
            indoc::indoc! {r#"
                for a, a in [(1, 2)]:
                    out << a"#},
            "out << sum([a for a, a in [(1, 2)]])",
        ] {
            let e = refused(&indoc::formatdoc!(
                r#"
                out = test_sink()
                {body}
                "#
            ));
            assert!(e.contains("`a` is bound twice"), "{body}: {e}");
        }
    }

    /// A loop walks its source's `Elements`: an instance's `elements` for a nominal type, and
    /// the collection itself for a structural one.
    #[test]
    fn a_loop_walks_its_sources_elements() {
        let v = out(indoc! {r#"
            out = test_sink()
            type Bag = List(Int)
            instance Iterable(Bag):
                Elements = List(Int)
                def elements(b):
                    b.extract()
            def total(c):
                sum([x for x in c])
            n := 0
            for x in Bag::new(box([1, 2])):
                n += x
            out << sum([x + 1 for x in Bag::new(box([1, 2, 3]))])
            out << sum(summon(Iterable(_))::elements([4, 5])) + n
            out << total(Bag::new(box([1, 2, 3]))) + total([4, 5])
        "#});
        assert_eq!(
            v.to_string(),
            "[`out<<(()): 9, `out<<#1(()): 12, `out<<#2(()): 15]"
        );
    }

    #[test]
    fn indexable_reads_the_structural_values() {
        let v = out(indoc! {r#"
            out = test_sink()
            type Wrapped = List(Int)
            instance Indexable(Wrapped):
                Values = List(Int)
                def values(c):
                    c.extract()
            def total(c):
                sum(summon(Indexable(_))::values(c))
            out << total([1, 2, 3]) + total(Wrapped::new(box([4, 5])))
        "#});
        assert_eq!(v.to_string(), "[(): 15]");
    }

    #[test]
    fn subscripts_read_indexable_values() {
        let v = out(indoc! {r#"
            out = test_sink()
            type Wrapped = List(Int)
            instance Indexable(Wrapped):
                Values = List(Int)
                def values(c):
                    c.extract()
            w = Wrapped::new(box([4, 5]))
            out << (w[1] == Option::some(5) and w[1]! == 5 and (w[1])! == 5)
        "#});
        assert_eq!(v.to_string(), "[(): true]");
    }

    /// A `for` binder takes a constructor pattern apart, as the compiler does.
    #[test]
    fn a_for_binder_takes_a_constructor_apart() {
        let v = out(indoc! {r#"
            out = test_sink()
            type Price = Int
            total := 0
            for Price::new(c) in [Price::new(3), Price::new(4)]:
                total += c
            out << total
        "#});
        assert_eq!(v.to_string(), "[(): 7]");
    }

    /// A tuple pattern binds each name to its position, reading every element before any name
    /// binds, and refuses a tuple of another length.
    #[test]
    fn a_tuple_pattern_binds_each_position() {
        let v = out(indoc! {r#"
            out = test_sink()
            a, (b, c) = (1, (2, 3))
            b, a = (a, b)
            out << a * 100 + b * 10 + c
        "#});
        assert_eq!(v.to_string(), "[(): 213]");
        let e = refused(indoc! {r#"
            out = test_sink()
            a, b = (1, 2, 3)
            out << a
        "#});
        assert!(
            e.contains("a pattern of 2 components does not match"),
            "{e}"
        );
    }

    /// A constructor pattern takes its component of a tuple pattern apart.
    #[test]
    fn a_tuple_pattern_holds_a_constructor_pattern() {
        let v = out(indoc! {r#"
            out = test_sink()
            type Price = Int
            (Price::new(p), q) = (Price::new(3), 4)
            out << p * 10 + q
        "#});
        assert_eq!(v.to_string(), "[(): 34]");
    }

    /// An exponent past `u32` has a value for a base of `-1`, `0` or `1`, whose powers stay
    /// that small.
    #[test]
    fn a_large_exponent_of_a_unit_base_is_defined() {
        let v = out(indoc! {r#"
            out = test_sink()
            out << 1 ** 5000000000 + (-1) ** 5000000001 + 0 ** 5000000000
        "#});
        assert_eq!(v.to_string(), "[(): 0]");
    }

    /// Integer arithmetic is exact at every size, and a literal may lie past `i64`.
    #[test]
    fn integer_arithmetic_is_exact() {
        let v = out(indoc! {r#"
            out = test_sink()
            out << (9223372036854775807 + 1, 2 ** 64 - 18446744073709551616, (0 - 9223372036854775808) // (0 - 1), -(0 - 9223372036854775808))
        "#});
        assert_eq!(
            v.to_string(),
            "[(): (_0: 9223372036854775808, _1: 0, _2: 9223372036854775808, _3: 9223372036854775808)]"
        );
    }

    #[test]
    fn a_zero_divisor_is_not_defined() {
        let e = refused(indoc! {r#"
            out = test_sink()
            out << 1 // (1 - 1)
        "#});
        assert!(e.contains("is not defined"), "{e}");
    }

    #[test]
    fn a_two_clause_comprehension_is_keyed_by_the_pair() {
        let v = out(indoc! {r#"
            out = test_sink()
            out << [x * 10 + y for x in [1, 2] for y in [1, 2]]
        "#});
        assert_eq!(
            v.to_string(),
            "[(): [(_0: 0, _1: 0): 11, (_0: 0, _1: 1): 12, \
             (_0: 1, _1: 0): 21, (_0: 1, _1: 1): 22]]"
        );
    }

    #[test]
    fn two_straight_line_yields_share_a_key_and_are_refused() {
        let e = refused(indoc! {r#"
            def g():
                yield 1
                yield 2

            out = test_sink()
            out << max(g())
        "#});
        assert!(e.contains("share the key"), "{e}");
    }

    #[test]
    fn a_define_is_the_channel_value() {
        let v = out(indoc! {r#"
            out = test_sink()
            out <<= [1, 2, 3]
        "#});
        assert_eq!(v.to_string(), "[1, 2, 3]");
    }

    /// Tagging is a property of the program text: the untaken site still makes the
    /// channel a union.
    #[test]
    fn a_site_that_never_fires_still_tags_the_channel() {
        let v = out(indoc! {r#"
            out = test_sink()
            out << 1
            if 1 > 2:
                out << 2
        "#});
        assert_eq!(v.to_string(), "[`out<<(()): 1]");
    }

    #[test]
    fn an_augmented_write_is_a_write() {
        let v = out(indoc! {r#"
            out = test_sink()
            b: Cell(Int) := 0
            for r in [2, 3]:
                with begin():
                    b += r
                    out << b
        "#});
        assert_eq!(v.to_string(), "[2, 5]");
    }

    /// An exception escaping a `with begin():` block aborts its transaction: none of its writes
    /// commits, including one made before the raise, and none of its outputs is sent. Here the
    /// exception also escapes the loop, so no later iteration runs.
    #[test]
    fn an_exception_escaping_a_block_aborts_it() {
        let got = out(indoc! {"
            def check(v):
                if v > 15:
                    raise v
                v
            out = test_sink()
            pool: Cell(Int) := 100
            y = try:
                    for r in [10, 20, 5]:
                        with begin():
                            pool := pool - r
                            out << pool
                            check(r)
                    0
                except Int as e:
                    e
            out << y
            out << await_final(pool)
        "});
        assert_eq!(
            got.to_string(),
            "[`out<<(()): 20, `out<<#1(()): 90, `y.out<<(0): 90]"
        );
    }

    #[test]
    fn two_with_sites_writing_one_variable_are_refused() {
        let e = refused(indoc! {r#"
            out = test_sink()
            b: Cell(Int) := 0
            for r in [2, 3]:
                with begin():
                    b += r
            with begin():
                b := b
                out << b
        "#});
        assert!(e.contains("more than one `with` block"), "{e}");
    }

    /// A binding made in an `if` branch is not visible after the `if`, as one made in a
    /// `match` arm is not.
    #[test]
    fn an_if_branch_binding_does_not_escape() {
        let e = refused(indoc! {r#"
            if 3 > 2:
                y = 1
            else:
                y = 2
            out = test_sink()
            out << y
        "#});
        assert!(e.contains("unbound name: y"), "{e}");
    }

    /// A feed inside a block in expression position is a site of its channel like any other.
    #[test]
    fn a_feed_in_an_expression_block_is_a_site() {
        let v = out(indoc! {r#"
            out = test_sink()
            out << 1
            y = if 2 > 1:
                    out << 2
                    3
                else:
                    4
            out << y
        "#});
        assert_eq!(
            v.to_string(),
            "[`out<<(()): 1, `out<<#1(()): 3, `y.out<<(()): 2]"
        );
    }

    /// Two equal maps written in different orders would give 12 and 21.
    #[test]
    fn an_accumulating_loop_over_a_keyed_collection_is_refused() {
        let e = refused(indoc! {r#"
            acc := 0
            for v in map([("b", 1), ("a", 2)]):
                acc := acc * 10 + v
            out = test_sink()
            out << acc
        "#});
        assert!(e.contains("may depend on its iteration order"), "{e}");
    }

    /// The accumulation happens in a called function, through a `Mut` parameter.
    #[test]
    fn an_accumulating_call_in_a_loop_over_a_keyed_collection_is_refused() {
        let e = refused(indoc! {r#"
            def step(acc: Mut(Int), v):
                acc := acc * 10 + v
            acc := 0
            for v in map([("b", 1), ("a", 2)]):
                step(&acc, v)
            out = test_sink()
            out << acc
        "#});
        assert!(e.contains("may depend on its iteration order"), "{e}");
    }

    /// The commit happens in a called function, and each commit takes the next commit time.
    #[test]
    fn a_commit_in_a_call_in_a_loop_over_a_keyed_collection_is_refused() {
        let e = refused(indoc! {r#"
            out = test_sink()
            pool: Cell(Int) := 0
            def take(r):
                with begin():
                    pool := r
                    out << pool
                0
            for v in map([("b", 1), ("a", 2)]):
                take(v)
        "#});
        assert!(e.contains("may depend on its iteration order"), "{e}");
    }

    /// A mutable variable each iteration makes for itself does not outlive the iteration, so
    /// writing it does not make the loop depend on its order.
    #[test]
    fn a_loop_over_a_keyed_collection_may_write_its_own_variables() {
        let v = out(indoc! {r#"
            out = test_sink()
            for v in map([("b", 1), ("a", 2)]):
                t := v
                t := t * 10
                out << t
        "#});
        assert_eq!(v.to_string(), "[\"a\": 20, \"b\": 10]");
    }

    /// Integer keys run in ascending order whatever order the entries were written in, so two
    /// equal collections give one answer.
    #[test]
    fn an_accumulating_loop_over_integer_keys_runs_in_key_order() {
        let program = |pairs: &str| {
            indoc::formatdoc! {r#"
                acc := 0
                for v in map([{pairs}]):
                    acc := acc * 10 + v
                out = test_sink()
                out << acc
            "#}
        };
        assert_eq!(out(&program("(2, 6), (1, 5)")).to_string(), "[(): 56]");
        assert_eq!(out(&program("(1, 5), (2, 6)")).to_string(), "[(): 56]");
    }

    /// A declaration opens a channel each time it runs: one per call and one per iteration,
    /// apart from a channel of the same name elsewhere.
    #[test]
    fn a_declaration_opens_a_channel_each_time_it_runs() {
        let program = indoc! {r#"
            ch: Feed(_)
            ch << 100
            def tens(x):
                ch: Feed(_)
                ch << x * 10
                sum(ch)
            out = test_sink()
            for x in [1, 2]:
                h: Feed(_)
                h << x
                out << tens(x) + sum(h) + sum(ch)
            out << sum([tens(x) for x in [3, 4]])
        "#};
        assert_eq!(
            out(program).to_string(),
            "[`out<<(0): 111, `out<<(1): 122, `out<<#1(()): 70]"
        );
    }

    /// A branch ending in a nested `if`/`else` denotes that `if`'s taken branch.
    #[test]
    fn a_block_ending_in_a_nested_conditional_has_its_branch_value() {
        let v = out(indoc! {r#"
            def f(n):
                if n > 0:
                    if n > 5:
                        2
                    else:
                        1
                else:
                    0
            out = test_sink()
            out << f(3)
        "#});
        assert_eq!(v.to_string(), "[(): 1]");
    }

    /// A feed reached through two calls of one function is two sites, so the channel is the
    /// union of what each call feeds, as the compiler's inlined copies make it.
    #[test]
    fn a_feed_reached_through_two_calls_is_two_sites() {
        let v = out(indoc! {r#"
            def g(o, x):
                o << x
            h: Feed(_)
            g(&h, 4)
            g(&h, 3)
            out = test_sink()
            out << sum(h)
        "#});
        assert_eq!(v.to_string(), "[(): 7]");
    }

    /// A feed that never runs adds nothing, so a read before it sees the whole collection.
    #[test]
    fn a_channel_read_before_a_feed_that_never_runs_is_the_whole_collection() {
        let v = out(indoc! {r#"
            ch: Feed(_)
            out = test_sink()
            out << sum(ch)
            if 1 > 2:
                ch << 5
        "#});
        assert_eq!(v.to_string(), "[(): 0]");
    }

    /// The first block writes `pool` through a call.
    #[test]
    fn two_with_sites_writing_one_variable_through_a_call_are_refused() {
        let e = refused(indoc! {r#"
            out = test_sink()
            pool: Cell(Int) := 0
            def set(p: Mut(Int), r):
                p := r
            for r in [2, 3]:
                with begin():
                    set(&pool, r)
            with begin():
                pool := pool + 1
                out << pool
        "#});
        assert!(e.contains("more than one `with` block"), "{e}");
    }

    /// A read denotes the whole collection, so one before the `<<=` sees what it defines.
    #[test]
    fn a_channel_read_before_its_define_runs_sees_it() {
        let v = out(indoc! {r#"
            ch: Feed(_)
            out = test_sink()
            out << sum(ch)
            ch <<= [1, 2]
        "#});
        assert_eq!(v.to_string(), "[(): 3]");
    }

    #[test]
    fn a_channel_read_before_its_feeds_run_sees_them() {
        let v = out(indoc! {r#"
            ch: Feed(_)
            out = test_sink()
            out << sum(ch)
            for x in [1, 2, 3]:
                ch << x
        "#});
        assert_eq!(v.to_string(), "[(): 6]");
    }

    /// The feed runs when `push` is called, after the read, and is part of what the read
    /// denotes.
    #[test]
    fn a_channel_read_sees_a_feed_in_a_function_called_later() {
        let v = out(indoc! {r#"
            ch: Feed(_)
            def push(n):
                ch << n
                0
            out = test_sink()
            out << sum(ch)
            out << push(5)
        "#});
        assert_eq!(v.to_string(), "[`out<<(()): 5, `out<<#1(()): 0]");
    }

    /// A channel whose contents depend on a read of itself has no one answer: any `n` solves
    /// `ch = [n]` with `n = sum(ch)`.
    #[test]
    fn a_channel_fed_from_a_read_of_itself_is_refused() {
        let e = refused(indoc! {r#"
            ch: Feed(_)
            ch << sum(ch)
            out = test_sink()
            out << 1
        "#});
        assert!(e.contains("a cycle"), "{e}");
    }

    /// The cycle runs through a mutable variable: `ch`'s contribution is `x`, and `x` is
    /// written from a read of `ch`.
    #[test]
    fn a_cycle_through_a_mutable_variable_is_refused() {
        let e = refused(indoc! {r#"
            ch: Feed(_)
            x := sum(ch)
            ch << x
            out = test_sink()
            out << 1
        "#});
        assert!(e.contains("a cycle"), "{e}");
    }

    /// The cycle runs through control: whether `ch` is fed depends on a read of `ch`.
    #[test]
    fn a_cycle_through_a_branch_is_refused() {
        let e = refused(indoc! {r#"
            ch: Feed(_)
            if sum(ch) > 0:
                ch << 1
            out = test_sink()
            out << 1
        "#});
        assert!(e.contains("a cycle"), "{e}");
    }

    /// `b`'s contribution is `x`, written from a read of `a`, which is fed after it; the reads
    /// of `a` and `b` both run before the feeds they depend on, and neither depends on itself.
    #[test]
    fn reads_that_depend_on_each_other_through_a_mutable_variable_resolve_in_order() {
        let v = out(indoc! {r#"
            a: Feed(_)
            b: Feed(_)
            out = test_sink()
            out << sum(b)
            x := sum(a)
            b << x
            a << 5
        "#});
        assert_eq!(v.to_string(), "[(): 5]");
    }

    /// Whether the branch writes `x` depends on a read of `ch`, which is fed later; the read of
    /// `x` after the branch sees the write it made.
    #[test]
    fn a_branch_on_a_channel_read_decides_a_later_read_of_a_mutable_variable() {
        let v = out(indoc! {r#"
            ch: Feed(_)
            x := 1
            out = test_sink()
            if sum(ch) > 3:
                x := 10
            out << x
            ch << 5
        "#});
        assert_eq!(v.to_string(), "[(): 10]");
    }

    #[test]
    fn a_function_writing_through_a_mut_parameter_denotes_unit() {
        let v = out(indoc! {r#"
            def bump(c: Mut(Int)):
                c += 1

            n := 1
            bump(&n)
            bump(&n)
            out = test_sink()
            out << n
        "#});
        assert_eq!(v.to_string(), "[(): 3]");
    }

    #[test]
    fn an_augmented_write_to_an_immutable_name_is_refused() {
        let e = refused(indoc! {r#"
            x = 1
            x += 1
        "#});
        assert!(e.contains("not a mutable variable"), "{e}");
    }

    #[test]
    fn a_function_resolves_names_where_it_was_defined() {
        let v = out(indoc! {r#"
            base = 10

            def bump(n):
                n + base

            base = 20
            out = test_sink()
            for base in [100]:
                out << bump(3)
        "#});
        assert_eq!(v.to_string(), "[13]");
    }

    #[test]
    fn a_function_captures_a_mutable_variable_s_value_at_definition() {
        let v = out(indoc! {r#"
            c := 1

            def f(n):
                n + c

            c := 5
            out = test_sink()
            out << f(0)
        "#});
        assert_eq!(v.to_string(), "[(): 1]");
    }

    #[test]
    fn references_select_the_cell_through_values_and_borrows() {
        let value = out(indoc! {"
            a: Cell({qty: Int, other: Int}) := (qty=1, other=10)
            b: Cell({qty: Int, other: Int}) := (qty=2, other=20)
            def increase(p: Mut(Int)):
                p += 4
            def update(r: Ref({qty: Int, other: Int})):
                r->qty += 1
                increase(&r->other)
            for i in [0, 1]:
                with begin():
                    r = ref(a) if i == 0 else ref(b)
                    update(r)
                    snapshot = *r
                    r->qty := snapshot.qty + snapshot.other
            out = test_sink()
            av = await_final(a)
            bv = await_final(b)
            out << av.qty * 1000 + bv.qty
        "});
        assert_eq!(value.to_string(), "[(): 16027]");
    }

    #[test]
    fn a_reference_read_from_a_cell_names_the_original_target_after_a_write() {
        let value = out(indoc! {"
            a: Cell(Int) := 1
            b: Cell(Int) := 20
            selection: Cell(Ref(Int)) := ref(a)
            with begin():
                previous = *ref(selection)
                *ref(selection) := ref(b)
                *previous += 4
                *(*ref(selection)) += 3
            out = test_sink()
            out << await_final(a) * 100 + await_final(b)
        "});
        assert_eq!(value.to_string(), "[(): 523]");
    }

    #[test]
    fn a_reference_does_not_supply_a_transaction() {
        for body in ["*r", "*r := 1"] {
            let source = indoc! {"
                root: Cell(Int) := 0
                r = ref(root)
            "};
            let message = refused(&format!("{source}{body}\n"));
            assert!(message.contains("outside a block"), "{message}");
        }
    }

    #[test]
    fn a_reference_to_a_cell_read_by_a_different_block_is_not_judgeable() {
        let message = refused(indoc! {"
            a: Cell(Int) := 0
            r = ref(a)
            with begin():
                *r += 1
            out = test_sink()
            with begin():
                out << *r
        "});
        assert!(message.contains("not judgeable"), "{message}");
    }

    #[test]
    fn a_txn_variable_read_in_a_block_that_does_not_write_it_is_refused() {
        let e = refused(indoc! {r#"
            out = test_sink()
            pool: Cell(Int) := 100
            for r in [1]:
                with begin():
                    out << pool
        "#});
        assert!(e.contains("not judgeable"), "{e}");
    }

    #[test]
    fn an_associated_function_borrows_its_caller_s_parameter() {
        for decl in [
            indoc! {r#"
                def Price::add(self, total: Mut(Int)):
                    total += self.extract()"#},
            indoc! {r#"
                impl Price:
                    def add(self, total: Mut(Int)):
                        total += self.extract()"#},
        ] {
            let v = out(&indoc::formatdoc!(
                r#"
                type Price = Int
                {decl}
                total := 1
                Price::new(2).add(&total)
                out = test_sink()
                out << total
            "#
            ));
            assert_eq!(v.to_string(), "[(): 3]");
        }
    }

    #[test]
    fn a_parse_error_is_refused_rather_than_recovered() {
        let e = refused(indoc! {r#"
            out = test_sink()
            out << (1 +
        "#});
        assert!(e.contains("parse error"), "{e}");
    }
}
