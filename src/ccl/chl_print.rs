//! Types written in CHL, for a reader of the language rather than of the checker
//! (`src/ccl/design/diagnostics.md`, "How a diagnostic writes a type").
//!
//! [`Display for Type`](crate::ccl::Type) writes the checker's own notation: `⤇` for a
//! collection, a `Σ` for a sum, `Int@1` for a singleton, a refinement predicate as a
//! CCL term. [`chl_type`] writes the same type the way CHL writes types. A collection is
//! one of the collection types of `docs/chl-spec.md`, "6.3 Direction: collection types
//! \[Decided\]", over its domain; a sum over named alternatives is a `Box`; a predicate is
//! the CHL expression that lowers to it.
//!
//! A diagnostic can describe types beyond the annotation syntax, including a source's rows.
//! What the notation has no form for at all is described between
//! `‹…›`, never dropped and never written with a name the program did not write: an
//! inference variable as `‹?1›`, numbered within its message ([`Writer`]), an argument outside
//! the written type as [`OUTER_ARGUMENT`], and
//! anything else as [`NOT_PRINTABLE`].

use crate::ccl::infer::solver::Closed;
use std::cell::RefCell;
use std::collections::HashSet;
use std::fmt;
use std::rc::Rc;

use smol_str::SmolStr;

use crate::ccl::names::SyntheticKind;
use crate::ccl::ty::{FunKind, PolyType, RenderCtx, TypeKind};
use crate::ccl::{BaseType, BinOpKind, Builtin, Expr, HistoryKind, Lit, Name, Type, TypedExprNode};
use crate::ccl::{FieldKey, FunBinder, ProjKey, UnaryOpKind};

mod native;
use native::NativeNames;

/// What a written type says for a part CHL has no spelling for and no description fits.
pub const NOT_PRINTABLE: &str = "‹not printable yet›";

/// An argument bound outside the written type, which reads a function's parameter or a
/// collection's key without its binder in scope.
pub const OUTER_ARGUMENT: &str = "‹outer argument›";

/// The key type of a collection outside the written type.
pub const OUTER_KEYS: &str = "‹outer keys›";

/// `ty` written in CHL, numbering inference variables from 1 on each call. A message
/// writing several types uses one [`Writer`] to keep their numbering consistent.
pub fn chl_type(ty: &Type) -> String {
    Writer::default().ty(ty)
}

/// Write a type whose variables belong to an active inference run.
pub(crate) fn chl_type_in_run(solver: &mut crate::ccl::infer::solver::Solver, ty: &Type) -> String {
    Writer::default().ty_with(&RenderCtx::new(solver), ty)
}

/// Write a conditional ordering requirement, keeping its position type under the
/// same binders as in the scheme.
pub(crate) fn ordering_requirement(
    ctx: &RenderCtx<'_>,
    positions: &Type,
    capabilities: &crate::ccl::capabilities::Capabilities,
) -> String {
    ordering_requirement_with_member(ctx, positions, capabilities, None)
}

fn ordering_requirement_with_member(
    ctx: &RenderCtx<'_>,
    positions: &Type,
    capabilities: &crate::ccl::capabilities::Capabilities,
    member: Option<&crate::ccl::ty::TypeParam>,
) -> String {
    let mut printer = Printer {
        ctx: Some(ctx),
        ..Printer::for_type(positions)
    };
    let requirement = |printer: &mut Printer<'_, '_>, positions: &Type| {
        let capabilities = printer.clause_keys_in(capabilities, None);
        let clause = ctx.clauses(Vec::new(), &capabilities);
        let effects = clause.strip_prefix(" causes ").unwrap_or("nothing");
        let ty = printer.ty(positions);
        format!("OrderableIfRequiredBy({ty}, {effects})")
    };
    if let Type::Family { binders, body } = positions {
        if let Some(member) = member {
            let (name, _) = binders
                .last()
                .expect("the collection binder follows the proof's scope");
            let name = name
                .as_ref()
                .map_or_else(|| "_".to_string(), |name| printer.binder(name, "c"));
            printer.binders.push(Crossing::Whole(Some(name.clone())));
            return format!(
                "forall ({name}: {}) {}",
                member.spelling,
                requirement(&mut printer, body)
            );
        }
        let (binders, written) =
            printer.with_family_binders(binders, |printer| requirement(printer, body));
        return format!("forall ({}) {written}", binders.join(", "));
    }
    requirement(&mut printer, positions)
}

/// Types written for one message. Each inference variable is numbered `‹?1›`, `‹?2›`, … in
/// the order the message first writes it, so one variable reads the same in every type
/// the message writes.
#[derive(Default)]
pub struct Writer {
    /// Each variable written so far, by its checker's spelling, in the order first written.
    variables: Rc<RefCell<Vec<String>>>,
}

impl Writer {
    /// `ty` written in CHL ([`chl_type`]).
    pub fn ty(&self, ty: &Type) -> String {
        self.ty_in(ty, None)
    }

    fn ty_in(&self, ty: &Type, home: Option<&[SmolStr]>) -> String {
        Printer {
            home: home.map(<[SmolStr]>::to_vec),
            variables: Rc::clone(&self.variables),
            ..Printer::for_type(ty)
        }
        .annotation(ty)
    }

    /// `ty` written in CHL, reading its variables through `ctx`: a type a run renders while
    /// it holds the run's variables.
    pub fn ty_with(&self, ctx: &RenderCtx<'_>, ty: &Type) -> String {
        Printer {
            ctx: Some(ctx),
            variables: Rc::clone(&self.variables),
            ..Printer::for_type(ty)
        }
        .annotation(ty)
    }
}

/// An operator as a diagnostic names it: its CHL spelling, in backticks.
pub fn chl_operator(op: &BinOpKind) -> String {
    format!("`{}`", op.chl_sym())
}

/// Whether two types have the same diagnostic text, including any descriptions that hide
/// structural differences. This compares what the reader sees, not type equality.
pub fn renders_alike(a: &Type, b: &Type) -> bool {
    let w = Writer::default();
    w.ty(a) == w.ty(b)
}

/// A refinement predicate written in CHL, `_` for the refined value.
pub fn chl_predicate(predicate: &Expr) -> String {
    let mut taken = HashSet::new();
    expr_spellings(predicate, &mut taken);
    Printer {
        taken,
        ..Printer::default()
    }
    .expr(predicate, Prec::Lowest, &Vec::new())
}

/// `ty` written in the interface of the module at `home`: its own nominal types and labels by
/// their names alone, and each nominal type's anonymous arguments after its written ones, past a
/// `;`.
pub fn chl_type_in(ty: &Type, home: &[SmolStr]) -> String {
    written_in(ty, Some(home))
}

fn written_in(ty: &Type, home: Option<&[SmolStr]>) -> String {
    Writer::default().ty_in(ty, home)
}

#[derive(Default)]
struct Printer<'c, 'r> {
    native: NativeNames,
    /// Printed names of this scheme's trait premises in proof-index order.
    requirement_names: Vec<Option<String>>,
    /// The type parameters bound by the enclosing `forall`s.
    type_parameters: Vec<crate::ccl::ty::TypeParamId>,
    /// Associated types applied implicitly to the enclosing function's parameters.
    call_members: Vec<CallMember>,
    /// What the text reads a variable through: a run's solver, or a scratch one outside every
    /// run ([`RenderCtx`]).
    ctx: Option<&'c RenderCtx<'r>>,
    /// The functions the walk has descended into the codomain of, innermost last: the
    /// spelling of each one's binder, or `None` for one that names none. A reference
    /// `index` crossings out reads entry `len - 1 - index`, as
    /// `symbolic::PiBinderEnv` does.
    binders: Vec<Crossing>,
    /// Every binder the printed text introduces and is inside of, innermost last, with
    /// the spelling it is written with. A reference by name reads its spelling here.
    spelled: Vec<(Name, String)>,
    /// Every binder the compiler minted that a family is applied at outside of it, with the
    /// spelling it is written with ([`Printer::family_arg`]).
    free_spelled: Vec<(Name, String)>,
    /// Every spelling a name in the printed type has, so a binder the compiler minted is
    /// given one that no other name in the text reads as.
    taken: HashSet<String>,
    /// The path of the module the text is written in, whose own nominal types are written
    /// by their names alone ([`chl_type_in`]). A module's interface is written there, and it
    /// writes each nominal type's anonymous arguments after its written ones, past a `;`
    /// (`src/ccl/design/nominal-types.md`, "Anonymous parameters"). Elsewhere a nominal type's
    /// anonymous arguments are left out.
    home: Option<Vec<SmolStr>>,
    /// The variables of the message the text is part of ([`Writer`]).
    variables: Rc<RefCell<Vec<String>>>,
    /// The definitions of the type `let`s the walk is inside of, innermost last, each with how
    /// many of [`Self::binders`] stood around its `let`: a read of a binder the compiler minted
    /// is written as its definition, which reads those binders.
    lets: Vec<(Name, Rc<crate::ccl::ty::HeldTerm>, usize)>,
    /// Associated member applications that are implicit in the enclosing requirement scopes.
    premise_members: Vec<crate::ccl::ty::FamilyApp>,
}

/// What one crossing of [`Printer::binders`] binds, as the text spells it.
#[derive(Clone)]
enum Crossing {
    /// The whole input, by its spelling, or `None` for a binder that names none.
    Whole(Option<String>),
    /// Each component of a product input, by its spelling where it has one.
    Components(Vec<Option<String>>),
}

impl Crossing {
    fn names(&self) -> impl Iterator<Item = &String> {
        let names = match self {
            Self::Whole(name) => std::slice::from_ref(name),
            Self::Components(names) => names,
        };
        names.iter().flatten()
    }

    /// Whether the crossing spells `candidate`.
    fn spells(&self, candidate: &str) -> bool {
        match self {
            Crossing::Whole(s) => s.as_deref() == Some(candidate),
            Crossing::Components(cs) => cs.iter().flatten().any(|s| s == candidate),
        }
    }

    /// How a reference to this crossing's input, or its component `component`, reads.
    fn reference(&self, component: Option<u32>) -> Option<String> {
        match (self, component) {
            (Crossing::Whole(s), None) => s.clone(),
            (Crossing::Whole(s), Some(j)) => s.as_ref().map(|s| format!("{s}.{j}")),
            (Crossing::Components(cs), Some(j)) => cs.get(j as usize).cloned().flatten(),
            (Crossing::Components(_), None) => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FollowingClauses {
    None,
    Present,
    ReadArguments,
}

impl FollowingClauses {
    fn for_suffix(caps: &crate::ccl::capabilities::Capabilities, present: bool) -> Self {
        if caps.has_argument_key() {
            Self::ReadArguments
        } else {
            present.into()
        }
    }
}

struct CallMember {
    parameter: crate::ccl::ty::TypeParamId,
    depth: usize,
    components: Vec<Option<u32>>,
}

impl CallMember {
    fn of(ty: &Type, depth: usize, poly: &PolyType) -> Option<Self> {
        let Type::FamilyApp(app) = ty else {
            return None;
        };
        if !poly.is_member(&app.param) {
            return None;
        }
        let components = app
            .args
            .iter()
            .map(|arg| match &arg.term.node {
                TypedExprNode::Var(Name::PiBound(r)) if r.index == 0 => Some(r.component),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Self {
            parameter: app.param.id,
            depth,
            components,
        })
    }

    fn matches(&self, app: &crate::ccl::ty::FamilyApp, depth: usize) -> bool {
        self.parameter == app.param.id
            && self.components.len() == app.args.len()
            && depth.checked_sub(self.depth + 1).is_some_and(|index| {
                app.args.iter().zip(&self.components).all(|(a, component)| {
                    matches!(&a.term.node, TypedExprNode::Var(Name::PiBound(r))
                        if r.index as usize == index && r.component == *component)
                })
            })
    }
}

impl From<bool> for FollowingClauses {
    fn from(follows: bool) -> Self {
        if follows { Self::Present } else { Self::None }
    }
}

/// The number of components of `ty`, a product.
fn product_width(ty: &Type) -> Option<usize> {
    match ty.lets_distributed().peel_refinements() {
        Type::Tuple(ts) => Some(ts.len()),
        Type::DepTuple(cs) => Some(cs.len()),
        _ => None,
    }
}

/// Whether a component after component `k` of a dependent tuple reads it: closed, component
/// `𝑗` reaches component `𝑘` at index `𝑗 − 1 − 𝑘`, and open, by its name.
fn read_by_later(components: &[(Option<Name>, Type)], k: usize) -> bool {
    let name = &components[k].0;
    components
        .iter()
        .enumerate()
        .skip(k + 1)
        .any(|(j, (_, t))| {
            let at = (j - k) as u32;
            (crate::ccl::subst::references_binder_within(t, at)
                && !crate::ccl::subst::references_binder_within(t, at - 1))
                || name
                    .as_ref()
                    .is_some_and(|n| crate::ccl::subst::type_free_vars(t).contains(n))
        })
}

/// Binding tightness of a CHL expression, loosest first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Prec {
    Lowest,
    Or,
    And,
    Not,
    Cmp,
    Xor,
    Add,
    Mul,
    Pow,
    Unary,
    Postfix,
    Atom,
}

/// A name bound to the expression it stands for while a lambda's body is written, and the
/// depth of the environment that expression is written in.
type Env<'a> = Vec<(&'a Name, &'a Expr, usize)>;

/// The type `let`s a printed term stands under ([`Printer::lets`]) as the environment it starts
/// in: a literal a definition holds is read through, as a lambda's argument is.
fn let_env(held: &[(Name, Rc<crate::ccl::ty::HeldTerm>, usize)]) -> Env<'_> {
    held.iter()
        .enumerate()
        .map(|(i, (name, definition, _))| (name, definition.term(), i))
        .collect()
}

impl Printer<'_, '_> {
    /// Ask the context's rendering questions, or a detached context's where there is none
    /// ([`RenderCtx::detached`](RenderCtx::detached)).
    fn with_ctx<R>(&self, f: impl FnOnce(&RenderCtx<'_>) -> R) -> R {
        match self.ctx {
            Some(ctx) => f(ctx),
            None => f(&RenderCtx::detached()),
        }
    }

    /// Restate closed capability keys using the same binder spellings as the arrow.
    fn clause_keys(
        &self,
        caps: &crate::ccl::capabilities::Capabilities,
        crossing: &Crossing,
    ) -> crate::ccl::capabilities::Capabilities {
        self.clause_keys_in(caps, Some(crossing))
    }

    fn clause_keys_in(
        &self,
        caps: &crate::ccl::capabilities::Capabilities,
        crossing: Option<&Crossing>,
    ) -> crate::ccl::capabilities::Capabilities {
        use crate::ccl::place::EvaluatedKey;
        caps.restate_keys(&|name| {
            let spelling = name.pi_bound_index().and_then(|index| {
                let binder = crossing
                    .into_iter()
                    .chain(self.binders.iter().rev())
                    .nth(index as usize)?;
                binder.reference(name.pi_bound_component())
            });
            Some(EvaluatedKey::Value(
                spelling.map_or_else(|| name.clone(), Name::raw),
            ))
        })
    }

    /// A printer for `ty`, holding the spellings its names have.
    fn for_type(ty: &Type) -> Self {
        let mut taken = HashSet::new();
        type_spellings(ty, &mut taken);
        Printer {
            taken,
            ..Printer::default()
        }
    }

    /// The spelling a binder the printed text introduces is written with: its own, or,
    /// for one the compiler minted, `preferred` or `preferred` numbered, whichever no
    /// other name in the type or binder in scope reads as.
    fn binder(&self, name: &Name, preferred: &str) -> String {
        match spelling(name) {
            Some(own) => own,
            None => self.fresh(preferred),
        }
    }

    /// `preferred`, or `preferred` numbered, whichever no other name in the type or binder
    /// in scope reads as.
    fn fresh(&self, preferred: &str) -> String {
        let free = |candidate: &String| {
            !self.taken.contains(candidate)
                && !self.spelled.iter().any(|(_, s)| s == candidate)
                && !self.free_spelled.iter().any(|(_, s)| s == candidate)
                && !self.binders.iter().any(|c| c.spells(candidate))
        };
        std::iter::once(preferred.to_string())
            .chain((1..).map(|i| format!("{preferred}{i}")))
            .find(free)
            .expect("an unbounded sequence of spellings has one not taken")
    }

    /// `ty` as a whole annotation: a bounded one is written as the bound it states, `<: T`
    /// (`docs/chl-spec.md`, "Two annotation forms: exact and bounded"). Inside another type a
    /// bound has no form, so [`ty`](Self::ty) writes it in the checker's notation.
    fn annotation(&mut self, ty: &Type) -> String {
        match ty {
            Type::BoundedHole(bound) => format!("<: {}", self.ty(bound)),
            _ => self.ty(ty),
        }
    }

    /// An inference variable, numbered within its message ([`Writer`]): its occurrences
    /// are one type, which `_` would not say.
    fn variable(&mut self, ty: &Type) -> String {
        let key = ty.to_string();
        let mut variables = self.variables.borrow_mut();
        let number = match variables.iter().position(|v| *v == key) {
            Some(i) => i + 1,
            None => {
                variables.push(key);
                variables.len()
            }
        };
        format!("‹?{number}›")
    }

    /// `forall (T, U <: B) V requires …`.
    fn poly(&mut self, poly: &PolyType) -> String {
        if poly.is_trivial() {
            return self.ty(&poly.body);
        }
        if self.native.active() || poly.has_native_premises() {
            return self.native_poly(poly);
        }
        let outer_requirements =
            std::mem::replace(&mut self.requirement_names, poly.requirement_names());
        let poly = &mut poly.with_member_names();
        let outer_parameters = self.type_parameters.len();
        let outer_call_members = self.call_members.len();
        self.type_parameters
            .extend(poly.params.iter().map(|p| p.param.id));
        let reads_arguments = poly.requirements_read_argument();
        for r in &poly.requires {
            if r.reads_function_argument() && r.binders.is_empty() {
                self.call_members.extend(
                    r.assoc
                        .iter()
                        .filter_map(|(_, ty)| CallMember::of(ty, self.binders.len(), poly)),
                );
            }
        }
        // A family parameter is written with its kind, `V: K => Type`, and a bound on its
        // values as a requirement, `forall (k: K) V(k) <: U`, whose binders the kind keeps no
        // names for, so they are spelled `k`, `k1`, ….
        let mut family_bounds: Vec<String> = Vec::new();
        let params: Vec<String> = poly
            .params
            .iter()
            .filter(|p| !poly.is_member(&p.param))
            .map(|p| match p.kind.family_domains() {
                Some(domains) => {
                    let shown: Vec<String> = domains.iter().map(|d| self.ty(d)).collect();
                    let clause =
                        crate::ccl::infer::solver::scheme::ParameterValue::clause_direction(
                            p.kind.family_bound(),
                        );
                    let result = match clause {
                        Some(true) => "Effect",
                        Some(false) => "Context",
                        None => "Type",
                    };
                    let kind = match shown.as_slice() {
                        [one] => format!("{one} => {result}"),
                        many => format!("{{{}}} => {result}", many.join(", ")),
                    };
                    if clause.is_none()
                        && let Some(bound) = p.kind.family_bound()
                    {
                        let names: Vec<String> = (0..domains.len())
                            .map(|i| {
                                if i == 0 {
                                    "k".to_string()
                                } else {
                                    format!("k{i}")
                                }
                            })
                            .collect();
                        let binders: Vec<String> = names
                            .iter()
                            .zip(&shown)
                            .map(|(k, d)| format!("{k}: {d}"))
                            .collect();
                        let at: Vec<Name> = names.iter().map(|n| Name::raw(n.as_str())).collect();
                        let bound =
                            crate::ccl::subst::family_at_names(&mut Closed::default(), bound, &at);
                        family_bounds.push(format!(
                            "forall ({}) {}({}) <: {}",
                            binders.join(", "),
                            p.param.spelling,
                            names.join(", "),
                            self.ty(&bound)
                        ));
                    }
                    format!("{}: {kind}", p.param.spelling)
                }
                None => match p.bound() {
                    Some(bound) => format!(
                        "{} <: {}{}",
                        p.param.spelling,
                        self.component(bound),
                        self.with_ctx(|ctx| ctx.except_text(&p.param.clause_except))
                    ),
                    None => p.param.spelling.to_string(),
                },
            })
            .collect();
        // A function body's capabilities join the trait requirements after the codomain.
        let (body, capabilities) = match &poly.body {
            Type::Fun { capabilities, .. } => (
                poly.body
                    .clone()
                    .with_capabilities(crate::ccl::capabilities::Capabilities::none()),
                capabilities.clone(),
            ),
            body => (body.clone(), crate::ccl::capabilities::Capabilities::none()),
        };
        // The clauses after the body belong to its outermost arrow, so a function codomain is
        // parenthesized where they follow.
        let closed = !family_bounds.is_empty()
            || !poly.requires.is_empty()
            || !poly.subtypes.is_empty()
            || !poly.memberships.is_empty()
            || !poly.function_kinds.is_empty()
            || !poly.capability_scheme.is_empty()
            || poly
                .params
                .iter()
                .any(|p| !p.lower.is_empty() || !p.upper.is_empty())
            || !self
                .with_ctx(|ctx| ctx.clauses(Vec::new(), &capabilities))
                .is_empty();
        let mut crossing = None;
        let body = match &body {
            Type::Fun {
                binder,
                fun_kind,
                domain,
                codomain,
                ..
            } => {
                let clauses = if reads_arguments {
                    FollowingClauses::ReadArguments
                } else {
                    FollowingClauses::for_suffix(&capabilities, closed)
                };
                let (text, scope) =
                    self.fun(binder, fun_kind, domain, codomain, &capabilities, clauses);
                crossing = Some(scope);
                text
            }
            body => self.ty(body),
        };
        let mut requires = family_bounds;
        let arguments: Vec<_> = crossing.iter().flat_map(Crossing::names).cloned().collect();
        for premise in &mut poly.capability_scheme.premises {
            if let crate::ccl::capabilities::CapabilityPremise::Catchable { input, .. } = premise {
                *input = self.clause_keys_in(input, crossing.as_ref());
            }
        }
        let mut capabilities = self.clause_keys_in(&capabilities, crossing.as_ref());
        let mut orderings: Vec<_> = capabilities
            .stated_set()
            .into_iter()
            .flat_map(|set| &set.requires)
            .filter(|r| r.ordering().is_some())
            .cloned()
            .collect();
        let ordering_count = orderings.len();
        let ctx = self.ctx;
        requires.extend(poly.requires_text_in(
            &arguments,
            &mut orderings,
            |r, member| {
                let order = r.ordering().expect("a scoped ordering requirement");
                match ctx {
                    Some(ctx) => ordering_requirement_with_member(
                        ctx,
                        &order.positions,
                        &order.capabilities,
                        Some(member),
                    ),
                    None => ordering_requirement_with_member(
                        &RenderCtx::detached(),
                        &order.positions,
                        &order.capabilities,
                        Some(member),
                    ),
                }
            },
            |t, requirement, members| {
                let saved = self.premise_members.len();
                self.premise_members.extend_from_slice(members);
                let text = if requirement && let Some(crossing) = &crossing {
                    self.binders.push(crossing.clone());
                    let text = self.component(t);
                    self.binders.pop();
                    text
                } else {
                    self.component(t)
                };
                self.premise_members.truncate(saved);
                text
            },
        ));
        if orderings.len() != ordering_count
            && let Some(set) = capabilities.stated_set()
        {
            let mut set = set.clone();
            set.requires
                .retain(|r| r.ordering().is_none() || orderings.contains(r));
            capabilities = capabilities.with_stated_set(set);
        }
        let written = format!(
            "forall ({}) {body}{}",
            params.join(", "),
            self.with_ctx(|ctx| ctx.clauses(requires, &capabilities))
        );
        self.type_parameters.truncate(outer_parameters);
        self.call_members.truncate(outer_call_members);
        self.requirement_names = outer_requirements;
        written
    }

    /// `ty` as one of a list of types: a function type with clauses in parentheses, since a
    /// clause runs on through each next item that begins with a capitalized name
    /// (`docs/chl-spec.md`, "Writing requirements and effects").
    fn component(&mut self, ty: &Type) -> String {
        let text = self.ty(ty);
        let grouped = match ty {
            Type::Fun { capabilities, .. } => {
                self.native.active()
                    || !self
                        .with_ctx(|ctx| ctx.clauses(Vec::new(), capabilities))
                        .is_empty()
            }
            _ => false,
        };
        if grouped { format!("({text})") } else { text }
    }

    fn label(&self, label: &crate::ccl::Label) -> String {
        if label
            .module()
            .is_some_and(|module| self.home.as_deref() == Some(module.segments()))
        {
            label.name().to_owned()
        } else {
            label.to_string()
        }
    }

    fn projection(&self, key: &ProjKey) -> String {
        match key {
            ProjKey::Field(label) => self.label(label),
            ProjKey::Index(i) => i.to_string(),
        }
    }

    fn ty(&mut self, ty: &Type) -> String {
        match ty {
            Type::Base(BaseType::Unit) => "{}".to_string(),
            Type::Base(b) => b.keyword().to_string(),
            Type::UIntRange(n) => format!("{{UInt where _ < {n}}}"),
            // A key type a declaration names prints as the program reaches it, `server::Reqs`.
            Type::DataSource(name) => name
                .spelling()
                .map_or_else(|| format!("Source({name})"), str::to_string),
            Type::Txn(realm) if realm.is_default_realm() => "Txn".to_string(),
            Type::Txn(realm) => format!("Txn({})", self.ty(realm)),
            Type::Hole => "_".to_string(),
            Type::SharedHole(_) | Type::BarrierHole(_) | Type::Infer(_) | Type::Undetermined(_) => {
                self.variable(ty)
            }
            Type::Param(p) => {
                if self.native.active() {
                    self.native.parameter(p)
                } else {
                    p.spelling.to_string()
                }
            }
            Type::FamilyApp(app)
                if app.param.generalized
                    && !self.native.active()
                    && !self.type_parameters.contains(&app.param.id) =>
            {
                NOT_PRINTABLE.to_string()
            }
            Type::FamilyApp(app) => {
                if !self.native.active()
                    && (self.premise_members.contains(app)
                        || self
                            .call_members
                            .iter()
                            .any(|r| r.matches(app, self.binders.len())))
                {
                    return app.param.spelling.to_string();
                }
                let args: Vec<String> = app.args.iter().map(|a| self.family_arg(&a.term)).collect();
                let name = if self.native.active() {
                    self.native.parameter(&app.param)
                } else {
                    app.param.spelling.to_string()
                };
                format!("{name}({})", args.join(", "))
            }
            Type::Family { binders, body } => self.family(binders, body),
            // CHL has no `let` in a type: the type it stands for is written, each read of its
            // binder as the program's name for it or as its definition ([`Printer::lets`]).
            Type::Let(l) if self.native.active() => {
                let name = self.binder(&l.name, "v");
                let held = self.lets.clone();
                let value = self.expr(&l.definition, Prec::Lowest, &let_env(&held));
                self.spelled.push((l.name.clone(), name.clone()));
                let body = self.ty(&l.body);
                self.spelled.pop();
                format!("let {name} = {value} in {body}")
            }
            Type::Let(l) => {
                self.lets
                    .push((l.name.clone(), Rc::clone(&l.definition), self.binders.len()));
                let text = self.ty(&l.body);
                self.lets.pop();
                text
            }
            Type::Tuple(ts) => match ts.as_slice() {
                [] => "{}".to_string(),
                [only] => format!("{{{},}}", self.component(only)),
                _ => {
                    let parts: Vec<String> = ts.iter().map(|t| self.component(t)).collect();
                    format!("{{{}}}", parts.join(", "))
                }
            },
            Type::OpenTuple(ts) => {
                let parts: Vec<String> = ts.iter().map(|t| self.component(t)).collect();
                format!("{{{}, ..}}", parts.join(", "))
            }
            Type::Record(fields) => {
                let parts: Vec<String> = fields
                    .iter()
                    .map(|(n, t)| format!("{}: {}", self.label(n), self.ty(t)))
                    .collect();
                format!("{{{}}}", parts.join(", "))
            }
            Type::Variant(tags, openness) => {
                let mut arms = Vec::with_capacity(tags.len());
                for (key, ty) in tags {
                    let FieldKey::Name(label) = key else {
                        return NOT_PRINTABLE.to_string();
                    };
                    let payload = match ty {
                        Type::Base(BaseType::Unit) => None,
                        _ => Some(self.ty(ty)),
                    };
                    arms.push((self.label(label), payload));
                }
                let closed = VariantArms(arms).to_string();
                match openness.permits_extra_tags() {
                    true => format!("{} | ‹more arms›}}", &closed[..closed.len() - 1]),
                    false => closed,
                }
            }
            Type::Refinement(base, refinements) => {
                let held = self.lets.clone();
                let env = let_env(&held);
                let mut preds: Vec<String> = refinements
                    .iter()
                    .map(|r| self.expr(&r.predicate, Prec::And, &env))
                    .collect();
                preds.sort();
                match base.as_ref() {
                    // An index range is the bound on its `UInt`, so a range refined further
                    // is one refinement of `UInt`.
                    Type::UIntRange(n) => {
                        preds.insert(0, format!("_ < {n}"));
                        format!("{{UInt where {}}}", preds.join(" and "))
                    }
                    // Each refinement of the set is its own `where`: a set of two lowers
                    // from two nested refinements, and `p and q` would be one refinement,
                    // which the checker does not equate with the two.
                    _ => preds
                        .iter()
                        .fold(self.ty(base), |inner, p| format!("{{{inner} where {p}}}")),
                }
            }
            Type::Fun {
                binder,
                fun_kind,
                domain,
                codomain,
                capabilities,
            } => {
                let clauses = if self.native.active() {
                    self.native_capability_suffix(capabilities)
                } else {
                    self.with_ctx(|ctx| ctx.clauses(Vec::new(), capabilities))
                };
                let (fun, crossing) = self.fun(
                    binder,
                    fun_kind,
                    domain,
                    codomain,
                    capabilities,
                    FollowingClauses::for_suffix(capabilities, !clauses.is_empty()),
                );
                let clauses = if capabilities
                    .stated_set()
                    .is_some_and(|set| set.any_key(|name| name.pi_bound_index().is_some()))
                {
                    let capabilities = self.clause_keys(capabilities, &crossing);
                    if self.native.active() {
                        self.native_capability_suffix(&capabilities)
                    } else {
                        self.with_ctx(|ctx| ctx.clauses(Vec::new(), &capabilities))
                    }
                } else {
                    clauses
                };
                format!("{fun}{clauses}")
            }
            Type::History {
                function,
                history_kind,
            } => match function.as_ref() {
                // A value that reads its position has no spelling: `Mut` and `Feed` name
                // one value type for every position.
                Type::Fun {
                    binder: FunBinder::Whole(key),
                    codomain,
                    ..
                } if crate::ccl::subst::codomain_depends_on(key, codomain) => {
                    NOT_PRINTABLE.to_string()
                }
                Type::Fun { codomain, .. } => match history_kind {
                    HistoryKind::Overwrite => format!("Mut({})", self.ty(codomain)),
                    _ => format!("Feed({})", self.ty(codomain)),
                },
                _ => NOT_PRINTABLE.to_string(),
            },
            Type::Poly(poly) => self.poly(poly),
            Type::Nominal(decl, args) => {
                let name = if self.home.as_deref() == Some(decl.module.as_slice()) {
                    decl.name.to_string()
                } else {
                    decl.spelled()
                };
                let (written, anonymous) =
                    args.split_at(args.len().min(decl.written_params().len()));
                let written: Vec<String> = written.iter().map(|t| self.component(t)).collect();
                let mut text = written.join(", ");
                if self.home.is_some() && !anonymous.is_empty() {
                    let anonymous: Vec<String> =
                        anonymous.iter().map(|t| self.component(t)).collect();
                    text = format!("{text}; {}", anonymous.join(", "));
                }
                if text.is_empty() {
                    return name;
                }
                format!("{name}({text})")
            }
            // No program writes one; this names both sides.
            Type::Split { input, output } => {
                format!("in {} out {}", self.ty(input), self.ty(output))
            }
            // A sum's witness, read inside the sum's values: the sum is a collection
            // around the written part, and the witness is its key type.
            Type::WitnessRef(id) if self.native.active() => self.native.witness(*id),
            Type::WitnessRef(_) => OUTER_KEYS.to_string(),
            Type::CollectionProjection(p) => {
                if p.part == crate::ccl::ty::CollectionPart::Keys {
                    return format!("Keys({})", self.family_arg(&p.term));
                }
                let held = self.lets.clone();
                let collection = self.expr(&p.term, Prec::Lowest, &let_env(&held));
                match p.witness_position() {
                    Some(position) if self.native.active() => {
                        format!("witness({collection}, {position})")
                    }
                    _ => format!("‹the keys of {collection}›"),
                }
            }
            Type::DepTuple(components) => self.dep_tuple(components),
            Type::ChanDom(..) | Type::BoundedHole(_) => NOT_PRINTABLE.to_string(),
        }
    }

    /// An argument of a family application. A binder the compiler minted that the printed
    /// text does not introduce is written at a spelling an unnamed binder would take, the
    /// same one at each of its occurrences.
    fn family_arg(&mut self, term: &Expr) -> String {
        if let TypedExprNode::Var(n) = &term.node
            && !n.is_elem()
            && n.pi_bound_index().is_none()
            && spelling(n).is_none()
            && !self.spelled.iter().any(|(m, _)| m == n)
            && !self.lets.iter().any(|(m, _, _)| m == n)
        {
            if let Some((_, s)) = self.free_spelled.iter().find(|(m, _)| m == n) {
                return s.clone();
            }
            let s = self.binder(n, "k");
            self.free_spelled.push((n.clone(), s.clone()));
            return s;
        }
        let held = self.lets.clone();
        self.expr(term, Prec::Lowest, &let_env(&held))
    }

    /// A family, `\k: K -> T`, or its body alone where the body reads no binder: a type
    /// where a family is wanted is the family constant at it.
    fn family(&mut self, binders: &[(Option<Name>, Type)], body: &Type) -> String {
        let dependent = crate::ccl::subst::references_binder_within(body, binders.len() as u32);
        let (shown, text) = self.family_parts(binders, body);
        if dependent {
            format!("\\{} -> {text}", shown.join(", "))
        } else {
            text
        }
    }

    fn family_parts(
        &mut self,
        binders: &[(Option<Name>, Type)],
        body: &Type,
    ) -> (Vec<String>, String) {
        self.with_family_binders(binders, |printer| printer.ty(body))
    }

    fn with_family_binders<R>(
        &mut self,
        binders: &[(Option<Name>, Type)],
        render: impl FnOnce(&mut Self) -> R,
    ) -> (Vec<String>, R) {
        let mut shown = Vec::with_capacity(binders.len());
        for (name, domain) in binders {
            let spelled = match name {
                Some(n) => self.binder(n, "k"),
                None => "_".to_string(),
            };
            shown.push(format!("{spelled}: {}", self.ty(domain)));
            self.binders.push(Crossing::Whole(Some(spelled.clone())));
            if let Some(n) = name {
                self.spelled.push((n.clone(), spelled));
            }
        }
        let text = render(self);
        for (name, _) in binders {
            self.binders.pop();
            if name.is_some() {
                self.spelled.pop();
            }
        }
        (shown, text)
    }

    /// A function: a collection over its domain when its kind is data, a `=>` otherwise.
    /// `clauses_follow` says whether clauses are written after it, which then parenthesize a
    /// function codomain.
    fn fun(
        &mut self,
        binder: &FunBinder,
        fun_kind: &FunKind,
        domain: &Type,
        codomain: &Type,
        capabilities: &crate::ccl::capabilities::Capabilities,
        clauses_follow: FollowingClauses,
    ) -> (String, Crossing) {
        let witnesses = fun_kind.witnesses();
        if !witnesses.is_empty() {
            if self.native.active() {
                let names = witnesses
                    .iter()
                    .map(|w| {
                        let name = self.native.witness(*w.id());
                        format!("{name}: {}", self.native_type_kind(&w.type_kind()))
                    })
                    .collect::<Vec<_>>();
                let (body, crossing) = self.fun(
                    binder,
                    &FunKind::Data(None),
                    domain,
                    codomain,
                    capabilities,
                    clauses_follow,
                );
                return (format!("Σ({}) {body}", names.join(", ")), crossing);
            }
            return (
                self.sum(binder.whole(), witnesses, domain, codomain),
                Crossing::Whole(None),
            );
        }
        let data_hole = matches!(domain, Type::Hole)
            && matches!(fun_kind, FunKind::Var(kind) if kind.is_hole());
        let (is_data, arrow) = if data_hole {
            (true, "|=>".to_string())
        } else if self.native.active()
            && let FunKind::Var(v) = fun_kind
        {
            (false, format!("-[{}]->", self.native.kind(v)))
        } else {
            let is_data = if self.native.active() {
                matches!(fun_kind, FunKind::Data(_))
            } else {
                self.with_ctx(|ctx| ctx.is_data(fun_kind))
            };
            (
                is_data,
                if is_data {
                    "|=>".to_string()
                } else {
                    "=>".to_string()
                },
            )
        };
        // A function of a parameter list writes the list, naming each parameter the codomain
        // reads: `(a: A, B) => C(a)`.
        if let Some(names) = binder.parameters()
            && (product_width(domain) == Some(names.len())
                || (names.is_empty() && matches!(domain, Type::Base(BaseType::Unit))))
        {
            let components = if names.is_empty() {
                Vec::new()
            } else {
                product_components(domain, names.len())
            };
            let keep_names = clauses_follow == FollowingClauses::ReadArguments
                || self.native.active()
                || capabilities.stated_set().is_none()
                || crate::ccl::subst::references_enclosing_function(codomain);
            let reads = if keep_names {
                Default::default()
            } else {
                let mut reads = crate::ccl::free_names::names_in_type_with_capabilities(codomain);
                let mut names = crate::ccl::free_names::HeldNames::default();
                if let Some(set) = capabilities.stated_set() {
                    for clause in set.item_refs() {
                        reads.extend(names.in_capability(clause));
                    }
                }
                reads
            };
            let written: Vec<Option<String>> = names
                .iter()
                .enumerate()
                .map(|(index, name)| {
                    let name = name.as_ref()?;
                    (keep_names || reads.contains(name) || read_by_later(&components, index))
                        .then(|| self.binder(name, "x"))
                })
                .collect();
            let parts = self.written_parts(&components, &written, |n, ty| format!("{n}: {ty}"));
            let dom = format!("({})", parts.join(", "));
            let spelled = self.spelled.len();
            for (name, written) in names.iter().zip(&written) {
                if let (Some(n), Some(s)) = (name, written) {
                    self.spelled.push((n.clone(), s.clone()));
                }
            }
            let crossing = Crossing::Components(written);
            self.binders.push(crossing.clone());
            let cod = self.ty(codomain);
            self.binders.pop();
            self.spelled.truncate(spelled);
            let cod = if clauses_follow != FollowingClauses::None
                && matches!(codomain, Type::Fun { .. })
            {
                format!("({cod})")
            } else {
                cod
            };
            return (format!("{dom} {arrow} {cod}"), crossing);
        }
        // A codomain or clause that reads the argument needs its name. A clause can
        // already refer to the argument by index even if the binder has no spelling.
        let dependent = clauses_follow == FollowingClauses::ReadArguments
            || binder
                .whole()
                .is_some_and(|n| crate::ccl::subst::codomain_depends_on(n, codomain));
        // The domain is written only where the form shows it: `Array` and `Source` name
        // theirs by a length and a source.
        let shown_domain = !(is_data
            && !dependent
            && (matches!(domain, Type::UIntRange(_))
                || matches!(domain, Type::DataSource(source) if source.spelling().is_none())));
        let dom = if shown_domain {
            self.ty(domain)
        } else {
            String::new()
        };
        let preferred = if is_data { "k" } else { "x" };
        let name = binder.whole();
        let spelling = name
            .map(|n| self.binder(n, preferred))
            .or_else(|| dependent.then(|| self.fresh(preferred)));
        let crossing = Crossing::Whole(spelling.clone());
        self.binders.push(crossing.clone());
        if let (Some(name), Some(spelling)) = (name, &spelling) {
            self.spelled.push((name.clone(), spelling.clone()));
        }
        let cod = self.ty(codomain);
        // Clauses after an arrow whose codomain is an arrow would read as the codomain's
        // (`docs/chl-spec.md`, "Writing requirements and effects").
        let cod =
            if clauses_follow != FollowingClauses::None && matches!(codomain, Type::Fun { .. }) {
                format!("({cod})")
            } else {
                cod
            };
        if name.is_some() {
            self.spelled.pop();
        }
        self.binders.pop();
        let text = match (dependent, domain) {
            (false, Type::UIntRange(n)) if is_data => format!("Array({n}, {cod})"),
            (false, Type::DataSource(source)) if is_data && source.spelling().is_none() => {
                format!("Source({source}, {cod})")
            }
            // `_ |=> V` lowers to a funkind hole, which admits a sum; a plain collection over
            // a hole domain is written `FullMap(_, V)`, which lowers back to it.
            (false, Type::Hole) if matches!(fun_kind, FunKind::Data(None)) => {
                format!("FullMap(_, {cod})")
            }
            (true, _) => {
                let name = spelling.expect("an argument read in the signature has a name");
                format!("({name}: {dom}) {arrow} {cod}")
            }
            // An arrow is right-associative, so a function domain is parenthesized.
            (false, Type::Fun { .. }) => format!("({dom}) {arrow} {cod}"),
            (false, _) => format!("{dom} {arrow} {cod}"),
        };
        (text, crossing)
    }

    /// A sum: the collection type its witness's kind names, or the `Box` of the
    /// alternatives it enumerates.
    fn sum(
        &mut self,
        name: Option<&Name>,
        witnesses: &[crate::ccl::ty::Witness],
        domain: &Type,
        codomain: &Type,
    ) -> String {
        let [w] = witnesses else {
            return NOT_PRINTABLE.to_string();
        };
        if !matches!(domain, Type::WitnessRef(id) if id == w.id()) {
            return NOT_PRINTABLE.to_string();
        }
        // An alternative is a collection over its own candidate, which a value reading
        // the witness reads.
        if let TypeKind::Enumerated(candidates) = w.type_kind() {
            let alternatives: Vec<String> = candidates
                .iter()
                .map(|candidate| {
                    let values =
                        self.with_ctx(|ctx| ctx.instantiate_witness(codomain, w.id(), candidate));
                    let array = matches!(candidate, Type::UIntRange(_))
                        && name.is_none_or(|key| {
                            !crate::ccl::subst::codomain_depends_on(key, &values)
                        });
                    let alternative = Type::Fun {
                        binder: name.cloned().into(),
                        fun_kind: FunKind::Data(None),
                        domain: Box::new(candidate.clone()),
                        codomain: Box::new(values),
                        capabilities: crate::ccl::capabilities::Capabilities::none(),
                    };
                    let written = self.ty(&alternative);
                    if candidates.len() > 1 && !array {
                        format!("({written})")
                    } else {
                        written
                    }
                })
                .collect();
            return format!("Box({})", alternatives.join(" | "));
        }
        // The collection type names no key, so a value reading it reads a key outside
        // the written value type.
        self.binders
            .push(Crossing::Whole(Some(OUTER_ARGUMENT.to_string())));
        let cod = self.ty(codomain);
        self.binders.pop();
        match w.type_kind() {
            TypeKind::UIntRanges => format!("List({cod})"),
            TypeKind::SubtypesOf(key) => {
                let key = self.ty(&key);
                match codomain {
                    Type::Base(BaseType::Unit) => format!("Set({key})"),
                    _ => format!("Map({key}, {cod})"),
                }
            }
            TypeKind::Type => format!("Collection({cod})"),
            TypeKind::Family { .. } => unreachable!(
                "a family's kind is a family parameter's, and no witness ranges over it"
            ),
            TypeKind::Enumerated(_) => {
                unreachable!("an enumerated sum is written as a `Box` above")
            }
        }
    }

    /// A dependent tuple, each component a later one reads written with its name,
    /// `{(i: A), (j: B(i)), C}` (`docs/chl-spec.md`, "Named components").
    fn dep_tuple(&mut self, components: &[(Option<Name>, Type)]) -> String {
        let names: Vec<Option<String>> = components
            .iter()
            .enumerate()
            .map(|(k, (name, _))| {
                read_by_later(components, k).then(|| match name {
                    Some(n) => self.binder(n, "c"),
                    None => self.fresh("c"),
                })
            })
            .collect();
        self.written_components(components, &names)
    }

    /// The components of a tuple, each written `(name: T)` where `names` gives it one and `T`
    /// otherwise; a later component's reference to an earlier one reads its name.
    fn written_components(
        &mut self,
        components: &[(Option<Name>, Type)],
        names: &[Option<String>],
    ) -> String {
        match self
            .written_parts(components, names, |n, ty| format!("({n}: {ty})"))
            .as_slice()
        {
            [one] => format!("{{{one},}}"),
            parts => format!("{{{}}}", parts.join(", ")),
        }
    }

    /// Each of `components` written as `named` writes a component `names` gives a name, and
    /// as its type otherwise; a later component's reference to an earlier one reads its name.
    fn written_parts(
        &mut self,
        components: &[(Option<Name>, Type)],
        names: &[Option<String>],
        named: impl Fn(&str, &str) -> String,
    ) -> Vec<String> {
        let mut parts = Vec::with_capacity(components.len());
        let spelled = self.spelled.len();
        for ((name, component), written) in components.iter().zip(names) {
            let ty = self.component(component);
            parts.push(match written {
                Some(written) => named(written, &ty),
                None => ty,
            });
            // A later component reads this one by index in a type and by name in a term.
            let described = written.clone().unwrap_or_else(|| NOT_PRINTABLE.to_string());
            if let Some(name) = name {
                self.spelled.push((name.clone(), described.clone()));
            }
            self.binders.push(Crossing::Whole(Some(described)));
        }
        self.binders.truncate(self.binders.len() - components.len());
        self.spelled.truncate(spelled);
        parts
    }

    /// A refinement predicate, at least as tight as `min`.
    fn expr<'a>(&mut self, e: &'a Expr, min: Prec, env: &Env<'a>) -> String {
        at_least(self.expr_inner(e, env), min)
    }

    fn expr_inner<'a>(&mut self, e: &'a Expr, env: &Env<'a>) -> (Prec, String) {
        match &e.node {
            TypedExprNode::Lit(lit) => (Prec::Atom, lit_text(lit)),
            // `_` is the predicate's own element. CHL has no spelling for an enclosing
            // refinement's, `__elem^𝑛`, which `spelling` declines and the fallback marks.
            TypedExprNode::Var(name) if name.is_elem() => (Prec::Atom, "_".to_string()),
            TypedExprNode::Var(name) => {
                // A type `let`'s binder the program named is written by that name. One the
                // compiler minted has no name a reader knows, so its definition, a term the
                // program wrote once, is written where its `let` stands, under the binders
                // around it, which its indices count.
                if let Some(at) = self.lets.iter().rposition(|(n, _, _)| n == name) {
                    if let Some(spelled) = spelling(name) {
                        return (Prec::Atom, spelled);
                    }
                    let held = self.lets[..at].to_vec();
                    let (_, definition, around) = self.lets[at].clone();
                    let inner = self.binders.split_off(around);
                    let text = self.expr_inner(&definition, &let_env(&held));
                    self.binders.extend(inner);
                    return text;
                }
                if let Some((_, bound, depth)) = env.iter().rev().find(|(n, _, _)| *n == name) {
                    let outer: Env<'a> = env[..*depth].to_vec();
                    return self.expr_inner(bound, &outer);
                }
                if let Some((_, s)) = self.spelled.iter().rev().find(|(n, _)| n == name) {
                    return (Prec::Atom, s.clone());
                }
                // A reference to a function outside the written type is to the key of
                // the collection the written type is the values of.
                if let Some(index) = name.pi_bound_index() {
                    let text = match (self.binders.len() as u32).checked_sub(index + 1) {
                        Some(i) => self.binders[i as usize]
                            .reference(name.pi_bound_component())
                            .unwrap_or_else(|| NOT_PRINTABLE.to_string()),
                        None => OUTER_ARGUMENT.to_string(),
                    };
                    return (Prec::Atom, text);
                }
                let text = match (spelling(name), name) {
                    (Some(s), _) => s,
                    // The binder the solver gives an application's expected function, which
                    // the written type is the result of: the variable the application passes,
                    // where it passes one.
                    (
                        None,
                        Name::Synthetic {
                            kind: SyntheticKind::SolverArg(passed),
                            ..
                        },
                    ) => passed
                        .as_deref()
                        .and_then(spelling)
                        .unwrap_or_else(|| OUTER_ARGUMENT.to_string()),
                    (None, _) => NOT_PRINTABLE.to_string(),
                };
                (Prec::Atom, text)
            }
            TypedExprNode::BinOp {
                left, op, right, ..
            } => {
                let l = self.expr_inner(left, env);
                let r = self.expr_inner(right, env);
                infix(op, l, r)
            }
            TypedExprNode::UnaryOp(UnaryOpKind::Neg, operand, _) => (
                Prec::Unary,
                format!("-{}", self.expr(operand, Prec::Unary, env)),
            ),
            TypedExprNode::UnaryOp(
                op @ (UnaryOpKind::Not | UnaryOpKind::NotRefined),
                operand,
                _,
            ) => (
                Prec::Not,
                format!("{} {}", unary_text(*op), self.expr(operand, Prec::Not, env)),
            ),
            TypedExprNode::List(elts) => {
                let parts: Vec<String> = elts
                    .iter()
                    .map(|x| self.expr(x, Prec::Lowest, env))
                    .collect();
                (Prec::Atom, format!("[{}]", parts.join(", ")))
            }
            TypedExprNode::Tuple(elts) => {
                let parts: Vec<String> = elts
                    .iter()
                    .map(|x| self.expr(x, Prec::Lowest, env))
                    .collect();
                (Prec::Atom, format!("({})", parts.join(", ")))
            }
            TypedExprNode::Record(fields) => {
                let parts: Vec<String> = fields
                    .iter()
                    .map(|entry| {
                        let k = self.label(&entry.label);
                        format!("{k}={}", self.expr(&entry.value, Prec::Lowest, env))
                    })
                    .collect();
                (Prec::Atom, format!("({})", parts.join(", ")))
            }
            TypedExprNode::Compose(stages) => match stages.as_slice() {
                [source, stage] => match &stage.node {
                    TypedExprNode::Lambda { params, body } if let [param] = params.as_slice() => {
                        (Prec::Atom, self.comprehension(source, param, body, env))
                    }
                    _ => (Prec::Atom, NOT_PRINTABLE.to_string()),
                },
                _ => (Prec::Atom, NOT_PRINTABLE.to_string()),
            },
            TypedExprNode::Lambda { .. } if crate::ccl::ccl_utils::loop_parts(e).is_some() => {
                let parts = crate::ccl::ccl_utils::loop_parts(e).expect("matched above");
                (
                    Prec::Atom,
                    self.comprehension(parts.source, parts.element, parts.body, env),
                )
            }
            // `unbox` is the second projection of a sum: the collection it holds, which the
            // program wrote as the sum itself.
            TypedExprNode::Apply { function, argument }
                if matches!(function.node, TypedExprNode::Builtin(Builtin::Unbox)) =>
            {
                self.expr_inner(argument, env)
            }
            TypedExprNode::Apply { function, argument } => self.apply(function, argument, env),
            // A ternary, as lowering builds one: a guard with its arm, then `True` with the
            // other.
            TypedExprNode::Case {
                scrutinee: None,
                branches,
                refuted,
            } if let [then, otherwise] = branches.as_slice()
                && then.pattern.is_none()
                && otherwise.pattern.is_none()
                && matches!(otherwise.guard.node, TypedExprNode::Lit(Lit::Bool(true))) =>
            {
                let arm = self.expr(&then.body, Prec::Or, env);
                let guard = self.expr(&then.guard, Prec::Or, env);
                let other = self.expr(&otherwise.body, Prec::Lowest, env);
                (Prec::Lowest, format!("{arm} if {guard} else {other}"))
            }
            _ => (Prec::Atom, NOT_PRINTABLE.to_string()),
        }
    }

    /// `argument ▷ function`: a field read, a lambda's body at the argument, a
    /// membership test, a proven lookup `c[k]!`, a call, or a point-free function read at
    /// its argument ([`point`](Self::point)). A lookup and a call differ only in the
    /// function's kind, so a function whose type does not say which is not printable.
    ///
    /// Only a field read of a name is what lowering builds from the text written here;
    /// each other form is the CHL a reader would write for the term, which lowers to a
    /// different term, so the type it sits in is not an annotation.
    fn apply<'a>(
        &mut self,
        function: &'a Expr,
        argument: &'a Expr,
        env: &Env<'a>,
    ) -> (Prec, String) {
        match &function.node {
            TypedExprNode::Proj(key) => {
                // A field of a literal product is that field.
                if let Some(field) = project(resolve(argument, env), key) {
                    let (field, depth) = field;
                    let outer: Env<'a> = env[..depth].to_vec();
                    return self.expr_inner(field, &outer);
                }
                let target = self.expr(argument, Prec::Postfix, env);
                (Prec::Postfix, format!("{target}.{}", self.projection(key)))
            }
            // Each parameter reads its component of a built tuple, and one parameter the
            // argument whole.
            TypedExprNode::Lambda { params, body } => {
                let parts: Vec<&'a Expr> = match (params.as_slice(), &argument.node) {
                    ([_], _) => vec![argument],
                    (params, TypedExprNode::Tuple(parts)) if parts.len() == params.len() => {
                        parts.iter().collect()
                    }
                    _ => return (Prec::Atom, NOT_PRINTABLE.to_string()),
                };
                let mut inner = env.clone();
                for (param, part) in params.iter().zip(parts) {
                    inner.push((&param.name, part, env.len()));
                }
                self.expr_inner(body, &inner)
            }
            // A method call inference has not resolved yet, as a predicate lowers one:
            // `𝑥.m(𝑎…)`, its argument the receiver or the tuple of the receiver and the rest.
            TypedExprNode::Method { name, args, .. } => {
                let (receiver, rest) = match (&argument.node, *args) {
                    (_, 0) => (argument, &[][..]),
                    (TypedExprNode::Tuple(parts), _) if parts.len() == args + 1 => {
                        (&parts[0], &parts[1..])
                    }
                    _ => return (Prec::Atom, NOT_PRINTABLE.to_string()),
                };
                let target = self.expr(receiver, Prec::Postfix, env);
                let rest: Vec<String> = rest
                    .iter()
                    .map(|a| self.expr(a, Prec::Lowest, env))
                    .collect();
                (
                    Prec::Postfix,
                    format!("{target}.{name}({})", rest.join(", ")),
                )
            }
            TypedExprNode::Apply {
                function: contains,
                argument: collection,
            } if matches!(
                contains.node,
                TypedExprNode::Builtin(Builtin::CollectionContains)
            ) =>
            {
                let member = self.expr(argument, Prec::Cmp.next(), env);
                let collection = self.expr(collection, Prec::Cmp.next(), env);
                (Prec::Cmp, format!("{member} in {collection}"))
            }
            _ => {
                let argument = self.val(argument, env);
                match self.point(function, argument, env) {
                    Some(value) => value.written(),
                    None => (Prec::Atom, NOT_PRINTABLE.to_string()),
                }
            }
        }
    }

    /// `e` as a [`Val`]: a tuple literal keeps its components apart.
    fn val<'a>(&mut self, e: &'a Expr, env: &Env<'a>) -> Val {
        match &e.node {
            TypedExprNode::Tuple(elts) => {
                Val::Tuple(elts.iter().map(|x| self.val(x, env)).collect())
            }
            _ => {
                let (prec, text) = self.expr_inner(e, env);
                Val::Written(prec, text)
            }
        }
    }

    /// The point-free function `f` read at `argument`: the CHL expression its result is.
    /// `None` for a function with no reading.
    ///
    /// `λ` elimination writes a predicate point-free (`__elem ▷ ((id, 1 ▷ const) ▷ zip ≫
    /// eq)`), and this reads it back to the expression it came from (`_ == 1`). A function
    /// that is neither a combinator nor an operator is a collection, read as a proven
    /// lookup, or a function, read as a call; `box` and a trait's function are calls by
    /// name.
    fn point<'a>(&mut self, f: &'a Expr, argument: Val, env: &Env<'a>) -> Option<Val> {
        let pair = |argument: Val| match argument {
            Val::Tuple(parts) => <[Val; 2]>::try_from(parts).ok(),
            Val::Written(..) => None,
        };
        let written = |(prec, text): (Prec, String)| Some(Val::Written(prec, text));
        match &f.node {
            // `unbox` is the second projection of a sum: the collection it holds.
            TypedExprNode::Builtin(Builtin::Id | Builtin::Unbox) => Some(argument),
            TypedExprNode::Builtin(Builtin::BinOp(op)) => {
                let [l, r] = pair(argument)?;
                written(infix(op, l.written(), r.written()))
            }
            // The same integer as an `Int` and a `UInt`.
            TypedExprNode::Builtin(Builtin::IntEqUint) => {
                let [l, r] = pair(argument)?;
                let (l, r) = (l.written(), r.written());
                let (l, r) = (at_least(l, Prec::Cmp.next()), at_least(r, Prec::Cmp.next()));
                written((Prec::Cmp, format!("{l} == {r}")))
            }
            TypedExprNode::Builtin(Builtin::Neg) => written((
                Prec::Unary,
                format!("-{}", at_least(argument.written(), Prec::Unary)),
            )),
            TypedExprNode::Builtin(Builtin::NotFn) => written((
                Prec::Not,
                format!("not {}", at_least(argument.written(), Prec::Not)),
            )),
            // A constructor's observers, as a predicate writes them: `Option`'s by its methods
            // `is_none` and `value`. Another type's constructors have no surface spelling.
            TypedExprNode::Builtin(Builtin::CtorIs(c)) if c.decl.is_option() => {
                let target = at_least(argument.written(), Prec::Postfix);
                let is_none = format!("{target}.is_none()");
                written(if c.ctor == crate::ccl::V_NONE.name() {
                    (Prec::Postfix, is_none)
                } else {
                    (Prec::Not, format!("not {is_none}"))
                })
            }
            TypedExprNode::Builtin(Builtin::CtorPayload(c)) if c.decl.is_option() => {
                let target = at_least(argument.written(), Prec::Postfix);
                written((Prec::Postfix, format!("{target}.value()")))
            }
            TypedExprNode::Builtin(Builtin::CtorIs(_) | Builtin::CtorPayload(_)) => {
                written((Prec::Atom, NOT_PRINTABLE.to_string()))
            }
            TypedExprNode::Proj(key) => match (argument, key) {
                (Val::Tuple(mut parts), ProjKey::Index(i)) if *i < parts.len() => {
                    Some(parts.swap_remove(*i))
                }
                (argument, _) => {
                    let target = at_least(argument.written(), Prec::Postfix);
                    written((Prec::Postfix, format!("{target}.{}", self.projection(key))))
                }
            },
            TypedExprNode::Compose(stages) => stages
                .iter()
                .try_fold(argument, |at, stage| self.point(stage, at, env)),
            TypedExprNode::Apply {
                function: combinator,
                argument: operand,
            } => match &combinator.node {
                TypedExprNode::Builtin(Builtin::Const) => written(self.expr_inner(operand, env)),
                TypedExprNode::Builtin(Builtin::Zip) => {
                    let TypedExprNode::Tuple(fs) = &operand.node else {
                        return None;
                    };
                    fs.iter()
                        .map(|fi| self.point(fi, argument.clone(), env))
                        .collect::<Option<Vec<Val>>>()
                        .map(Val::Tuple)
                }
                TypedExprNode::Builtin(Builtin::CollectionContains) => {
                    let member = at_least(argument.written(), Prec::Cmp.next());
                    let collection = self.expr(operand, Prec::Cmp.next(), env);
                    written((Prec::Cmp, format!("{member} in {collection}")))
                }
                _ => self.call(f, argument, env),
            },
            TypedExprNode::Builtin(builtin @ (Builtin::Box | Builtin::IntToUint)) => {
                let (_, arg) = argument.written();
                written((Prec::Postfix, format!("{}({arg})", builtin.name())))
            }
            // A primitive reads as a call of the `@Builtin def` that runs it, its argument the
            // one parameter or the tuple of the parameters.
            TypedExprNode::Builtin(Builtin::Primitive(p)) => {
                let args = match argument {
                    Val::Tuple(parts) => parts
                        .into_iter()
                        .map(|v| v.written().1)
                        .collect::<Vec<_>>()
                        .join(", "),
                    one @ Val::Written(..) => one.written().1,
                };
                written((Prec::Postfix, format!("{}({args})", p.spelling())))
            }
            TypedExprNode::Builtin(_) => None,
            TypedExprNode::TraitFn {
                trait_,
                function,
                obligation,
                operands,
                ..
            } => {
                use crate::ccl::expr::CallObligation;
                // A named proof can select a nominal instance. Its result
                // need not be the argument, even for Iterable::elements.
                let proof = match obligation {
                    CallObligation::Premise(i) if self.native.active() => {
                        Some(format!("r{}", i + 1))
                    }
                    CallObligation::Premise(i) => self.requirement_names.get(*i).cloned().flatten(),
                    _ => None,
                };
                if proof.is_none()
                    && trait_.reads_collections()
                    && matches!(operands.as_slice(), [ty] if ty.is_collection())
                {
                    return Some(argument);
                }
                let target = proof.unwrap_or_else(|| trait_.to_string());
                let (_, arg) = argument.written();
                written((Prec::Postfix, format!("{target}::{function}({arg})")))
            }
            _ => self.call(f, argument, env),
        }
    }

    /// `f` applied to `argument`: a proven lookup `f[a]!` for a collection, a call `f(a)`
    /// for a function, and `None` for a function whose type names no kind.
    fn call<'a>(&mut self, f: &'a Expr, argument: Val, env: &Env<'a>) -> Option<Val> {
        let Type::Fun { fun_kind, .. } = f.ty.former() else {
            return None;
        };
        let target = self.expr(f, Prec::Postfix, env);
        let (_, arg) = argument.written();
        let text = if self.with_ctx(|ctx| ctx.is_data(fun_kind)) {
            format!("{target}[{arg}]!")
        } else {
            format!("{target}({arg})")
        };
        Some(Val::Written(Prec::Postfix, text))
    }

    /// `c ≫ λ x → b` as the comprehension `[b for x in c]`, or, over a list literal,
    /// the list of `b` at each element.
    fn comprehension<'a>(
        &mut self,
        source: &'a Expr,
        param: &'a crate::ccl::TypedBinding,
        body: &'a Expr,
        env: &Env<'a>,
    ) -> String {
        if let (TypedExprNode::List(elts), depth) = resolve(source, env) {
            let parts: Vec<String> = elts
                .iter()
                .map(|elt| {
                    let mut inner: Env<'a> = env.clone();
                    inner.push((&param.name, elt, depth));
                    self.expr(body, Prec::Lowest, &inner)
                })
                .collect();
            return format!("[{}]", parts.join(", "));
        }
        let source = self.expr(source, Prec::Lowest, env);
        let mut inner = env.clone();
        // The comprehension binds the parameter itself, so it reads as its spelling.
        inner.retain(|(n, _, _)| *n != &param.name);
        let x = self.binder(&param.name, "x");
        self.spelled.push((param.name.clone(), x.clone()));
        let body = self.expr(body, Prec::Lowest, &inner);
        self.spelled.pop();
        format!("[{body} for {x} in {source}]")
    }
}

/// A value a point-free function is read at ([`Printer::point`]): an expression, or a
/// tuple whose components a projection or an operator reads apart.
#[derive(Clone)]
enum Val {
    Written(Prec, String),
    Tuple(Vec<Val>),
}

impl Val {
    fn written(self) -> (Prec, String) {
        match self {
            Val::Written(prec, text) => (prec, text),
            Val::Tuple(parts) => {
                let parts: Vec<String> = parts.into_iter().map(|v| v.written().1).collect();
                (Prec::Atom, format!("({})", parts.join(", ")))
            }
        }
    }
}

/// `text`, parenthesized when it binds looser than `min`.
fn at_least((prec, text): (Prec, String), min: Prec) -> String {
    if prec < min {
        format!("({text})")
    } else {
        text
    }
}

/// `l op r` in CHL. `nand`, `nor` and `xnor` have no CHL operator, so each is written as
/// the negation of the operator it complements.
fn infix(op: &BinOpKind, l: (Prec, String), r: (Prec, String)) -> (Prec, String) {
    use crate::ccl::LogicKind as L;
    let complemented = match op.unrefined() {
        BinOpKind::BoolLogic(L::Nand) => Some(L::And),
        BinOpKind::BoolLogic(L::Nor) => Some(L::Or),
        BinOpKind::BoolLogic(L::Xnor) => Some(L::Xor),
        _ => None,
    };
    if let Some(kind) = complemented {
        let (_, inner) = infix(&BinOpKind::BoolLogic(kind), l, r);
        return (Prec::Not, format!("not ({inner})"));
    }
    let (own, lmin, rmin) = binop_prec(op);
    let (l, r) = (at_least(l, lmin), at_least(r, rmin));
    (own, format!("{l} {} {r}", op.chl_sym()))
}

impl Prec {
    fn next(self) -> Prec {
        match self {
            Prec::Lowest => Prec::Or,
            Prec::Or => Prec::And,
            Prec::And => Prec::Not,
            Prec::Not => Prec::Cmp,
            Prec::Cmp => Prec::Xor,
            Prec::Xor => Prec::Add,
            Prec::Add => Prec::Mul,
            Prec::Mul => Prec::Pow,
            Prec::Pow => Prec::Unary,
            Prec::Unary => Prec::Postfix,
            Prec::Postfix | Prec::Atom => Prec::Atom,
        }
    }
}

/// An operator's own level and the levels its left and right operands are written at:
/// left-grouping, except `**`, which groups right and binds a negated base tighter
/// (`docs/chl-spec.md`, "2.3 Expression precedence"). Only for an operator CHL writes:
/// [`infix`] writes the others as negations.
fn binop_prec(op: &BinOpKind) -> (Prec, Prec, Prec) {
    use crate::ccl::{ArithmeticKind as A, LogicKind as L};
    let leftward = |own: Prec| (own, own, own.next());
    match op.unrefined() {
        BinOpKind::BoolLogic(L::Or) => leftward(Prec::Or),
        BinOpKind::BoolLogic(L::And) => leftward(Prec::And),
        BinOpKind::BoolLogic(L::Xor) => leftward(Prec::Xor),
        BinOpKind::BoolLogic(L::Nand | L::Nor | L::Xnor) => {
            unreachable!("`infix` writes {op:?} as the negation of the operator it complements")
        }
        BinOpKind::Compare(_) => (Prec::Cmp, Prec::Cmp.next(), Prec::Cmp.next()),
        BinOpKind::Arithmetic(A::Add | A::Sub) | BinOpKind::Concat => leftward(Prec::Add),
        BinOpKind::Arithmetic(A::Mul | A::FloorDiv) => leftward(Prec::Mul),
        BinOpKind::Arithmetic(A::Pow) => (Prec::Pow, Prec::Postfix, Prec::Pow),
        refined => unreachable!("`unrefined` answers no `{refined:?}`"),
    }
}

/// A boolean negation's CHL spelling.
fn unary_text(op: UnaryOpKind) -> &'static str {
    match op {
        UnaryOpKind::NotRefined => "^not",
        _ => "not",
    }
}

/// `e` with the variables an environment binds followed to what they stand for, and the
/// depth of the environment that is written in.
fn resolve<'a>(mut e: &'a Expr, env: &Env<'a>) -> (&'a TypedExprNode, usize) {
    let mut depth = env.len();
    while let TypedExprNode::Var(name) = &e.node {
        match env[..depth].iter().rev().find(|(n, _, _)| *n == name) {
            Some((_, bound, d)) => {
                e = bound;
                depth = *d;
            }
            None => break,
        }
    }
    (&e.node, depth)
}

/// The `key` field of a literal tuple or record, with the depth it is written at.
fn project<'a>(
    (node, depth): (&'a TypedExprNode, usize),
    key: &ProjKey,
) -> Option<(&'a Expr, usize)> {
    match (node, key) {
        (TypedExprNode::Tuple(elts), ProjKey::Index(i)) => elts.get(*i).map(|x| (x, depth)),
        (TypedExprNode::Record(fields), ProjKey::Field(n)) => fields
            .iter()
            .find(|entry| entry.label == *n)
            .map(|entry| (&entry.value, depth)),
        _ => None,
    }
}

/// A name as a reader sees it, or `None` for one the compiler minted with no spelling a
/// reader knows. An imported module's member is qualified by its module, as
/// [`Name`]'s `Display` writes it.
fn spelling(name: &Name) -> Option<String> {
    let base = name.base();
    (!base.starts_with("__")).then(|| match name.home() {
        // A member of a name the prelude binds is written through that name, as a module
        // outside the std root writes it: `Option::some`, not `std::Option::some`.
        Some(crate::ccl::names::Home::Import(shared))
            if shared.arguments.is_empty()
                && let (head, rest) = base.split_once("::").unwrap_or((base, ""))
                && let Some(bare) =
                    crate::ccl::load::prelude_name(shared.module.segments(), head) =>
        {
            if rest.is_empty() {
                bare.to_string()
            } else {
                format!("{bare}::{rest}")
            }
        }
        Some(home) => format!("{home}::{base}"),
        None => base.to_string(),
    })
}

/// Collect into `out` the spelling of every name `ty` holds: its parameters, its
/// functions' binders, and the variables of its predicates.
fn type_spellings(ty: &Type, out: &mut HashSet<String>) {
    match ty {
        Type::Param(p) => {
            out.insert(p.spelling.to_string());
        }
        Type::Fun {
            binder: FunBinder::Whole(n),
            ..
        } => out.extend(spelling(n)),
        Type::Refinement(_, refinements) => {
            for r in refinements.iter() {
                expr_spellings(&r.predicate, out);
            }
        }
        Type::Poly(poly) => {
            out.extend(poly.params.iter().map(|p| p.param.spelling.to_string()));
        }
        _ => {}
    }
    ty.walk_children(|t| type_spellings(t, out));
}

/// [`type_spellings`] for a predicate term.
fn expr_spellings(e: &Expr, out: &mut HashSet<String>) {
    match &e.node {
        TypedExprNode::Var(n) => {
            out.extend(spelling(n));
        }
        TypedExprNode::Lambda { params, .. } => {
            out.extend(params.iter().flat_map(|p| spelling(&p.name)));
        }
        _ => {}
    }
    e.walk_children(|c| expr_spellings(c, out));
}

fn lit_text(lit: &Lit) -> String {
    match lit {
        Lit::Int(n) => n.to_string(),
        Lit::String(s) => format!("{s:?}"),
        Lit::Bool(true) => "True".to_string(),
        Lit::Bool(false) => "False".to_string(),
        Lit::Unit => "{}".to_string(),
    }
}

/// A variant type's arms, written by [`crate::util::fmt_variant_arms`].
struct VariantArms(Vec<(String, Option<String>)>);

impl fmt::Display for VariantArms {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        crate::util::fmt_variant_arms(f, self.0.iter().cloned(), false)
    }
}

/// The `width` components of the product `domain`, each with the name a dependent tuple gives it.
fn product_components(domain: &Type, width: usize) -> Vec<(Option<Name>, Type)> {
    match domain.lets_distributed().peel_refinements() {
        Type::Tuple(ts) => ts.iter().map(|t| (None, t.clone())).collect(),
        Type::DepTuple(cs) => cs.clone(),
        other => unreachable!("a product of {width} components, got {other}"),
    }
}

#[cfg(test)]
mod tests {

    use super::{Closed, NOT_PRINTABLE, OUTER_ARGUMENT, chl_type};
    use crate::ccl::Duplicate;
    use crate::ccl::lower::test_helpers::lower_type;
    use crate::ccl::{
        BaseType, BinOpKind, Builtin, ChanLevel, CompareKind, FunKind, Lit, LogicKind, Name,
        Refinement, Type, TypedExpr,
    };

    #[test]
    fn only_the_current_modules_labels_lose_their_qualifier() {
        use crate::ccl::Label;
        use crate::chl_parser::ModulePath;
        let here = ModulePath::new(["shop".into()]);
        let other = ModulePath::new(["catalog".into()]);
        let record = Type::Record(vec![
            (
                Label::in_module(here.clone(), "price"),
                Type::Base(BaseType::Int),
            ),
            (Label::in_module(other, "price"), Type::Base(BaseType::Int)),
        ]);
        assert_eq!(
            super::chl_type_in(&record, here.segments()),
            "{price: Int, catalog::price: Int}"
        );
    }

    /// A type an annotation writes prints as an annotation, and that annotation lowers
    /// to the same type.
    #[rstest::rstest]
    #[case("Int", "Int")]
    #[case("UInt", "UInt")]
    #[case("{}", "{}")]
    #[case("{Int, String}", "{Int, String}")]
    #[case("{Int,}", "{Int,}")]
    #[case("{a: Int, b: Bool}", "{a: Int, b: Bool}")]
    #[case("{`a{Int} | `b}", "{`a{Int} | `b}")]
    #[case("Option(Int)", "Option(Int)")]
    #[case("{Option(Int) where _.is_none()}", "{Option(Int) where _.is_none()}")]
    #[case(
        "{Option(Int) where not _.is_none()}",
        "{Option(Int) where not _.is_none()}"
    )]
    #[case(
        "{Option(Int) where _.value() == 3}",
        "{Option(Int) where _.value() == 3}"
    )]
    #[case("{Int where _ > 0}", "{Int where _ > 0}")]
    #[case("{Int where _ > 0 and _ < 10}", "{Int where _ > 0 and _ < 10}")]
    // Two refinements of one base are one set, written nested in a fixed order.
    #[case("{{Int where _ > 0} where _ < 10}", "{{Int where _ < 10} where _ > 0}")]
    #[case(
        "{ {x: Int, y: Int} where _.y != 0}",
        "{{x: Int, y: Int} where _.y != 0}"
    )]
    #[case("Int => Bool", "Int => Bool")]
    #[case("{Int, Int} => Int", "{Int, Int} => Int")]
    #[case("(Int => Int) => Int", "(Int => Int) => Int")]
    #[case("Int => Int => Int", "Int => Int => Int")]
    #[case("List(Int)", "List(Int)")]
    #[case("List({Int where _ > 0})", "List({Int where _ > 0})")]
    #[case("Array(3, Int)", "Array(3, Int)")]
    #[case("Map(String, Int)", "Map(String, Int)")]
    #[case("Set(Int)", "Set(Int)")]
    #[case("Collection(Int)", "Collection(Int)")]
    #[case("FullMap(Int, String)", "Int |=> String")]
    #[case("Int |=> String", "Int |=> String")]
    #[case("_ |=> Int", "_ |=> Int")]
    #[case("(k: _) |=> _", "_ |=> _")]
    // A plain collection over a hole domain is not `_ |=> Int`, which admits a sum.
    #[case("FullMap(_, Int)", "FullMap(_, Int)")]
    #[case("(Int |=> Int) |=> Int", "(Int |=> Int) |=> Int")]
    #[case("Int => Int |=> Int", "Int => Int |=> Int")]
    #[case("Int |=> Int => Int", "Int |=> Int => Int")]
    #[case("forall (D, T) (D |=> T) => T", "forall (D, T) (D |=> T) => T")]
    #[case("forall (T) {T, T} => T", "forall (T) {T, T} => T")]
    #[case(
        "forall (T, U <: {at: Int}) {T, U} => T",
        "forall (T, U <: {at: Int}) {T, U} => T"
    )]
    #[case(
        "forall (T) {T, T} => T requires r: Addable(T, T), r::Output <: T",
        "forall (T) {T, T} => T requires r: Addable(T, T), r::Output <: T"
    )]
    // A parameter list is not a tuple, so each prints as written.
    #[case("forall (T) (T, T) => T", "forall (T) (T, T) => T")]
    #[case("() => Int", "() => Int")]
    #[case(
        "((Int => Int causes AffectWorld), Int) => Int",
        "((Int => Int causes AffectWorld), Int) => Int"
    )]
    #[case(
        "(a: Int, b: {Int where _ >= a}) => Int",
        "(a: Int, {Int where _ >= a}) => Int"
    )]
    fn a_written_type_prints_as_an_annotation_that_lowers_back(
        #[case] annotation: &str,
        #[case] printed: &str,
    ) {
        let ty = lower_type(annotation);
        let chl = chl_type(&ty);
        assert_eq!(chl, printed);
        let again = lower_type(&chl);
        assert_eq!(
            again.without_pi_names().to_string(),
            ty.without_pi_names().to_string(),
            "{printed} lowers to the type it was printed from",
        );
        let parameters = |t: &Type| {
            let t = match t {
                Type::Poly(p) => &p.body,
                t => t,
            };
            match t.lets_distributed().peel_refinements() {
                Type::Fun { binder, .. } => binder.parameter_count(),
                _ => None,
            }
        };
        assert_eq!(
            parameters(&again),
            parameters(&ty),
            "{printed} keeps its parameter list"
        );
    }

    /// A form CHL has no spelling for is marked, never written in the checker's notation.
    #[test]
    fn a_type_chl_cannot_write_is_marked() {
        assert_eq!(
            chl_type(&Type::ChanDom(Name::raw("d"), ChanLevel(0))),
            NOT_PRINTABLE
        );
    }

    #[test]
    fn an_open_capability_clause_differs_from_an_empty_clause() {
        let exact = lower_type("Int => Int");
        let open = lower_type("Int => Int causes _");
        assert_ne!(exact, open);
    }

    #[test]
    fn a_collection_names_its_written_source_domain() {
        let source = Type::DataSource(crate::ccl::SourceName::spelled("internal", "route::Reqs"));
        let ty = Type::full_map_of(&mut Closed::default(), source, Type::Base(BaseType::String));
        assert_eq!(chl_type(&ty), "route::Reqs |=> String");
    }

    fn int() -> Type {
        Type::Base(BaseType::Int)
    }

    fn elem() -> TypedExpr {
        TypedExpr::var(Name::elem()).with_ty(int())
    }

    fn refined(predicate: TypedExpr) -> Type {
        Type::refined_one(
            int(),
            Refinement::born(crate::ccl::ty::HeldTerm::new(predicate)),
        )
    }

    fn int_lit(n: i64) -> TypedExpr {
        TypedExpr::lit(Lit::int(n)).with_ty(int())
    }

    /// A predicate `λ` elimination wrote point-free reads as the expression it came from.
    #[test]
    fn a_point_free_predicate_reads_at_its_argument() {
        let builtin = |b: Builtin| TypedExpr::builtin(b);
        let one = TypedExpr::apply(int_lit(1), builtin(Builtin::Const));
        let pair = TypedExpr::apply(
            TypedExpr::tuple(vec![builtin(Builtin::Id), one]),
            builtin(Builtin::Zip),
        );
        let eq = builtin(Builtin::BinOp(BinOpKind::Compare(CompareKind::Equals)));
        let function = TypedExpr::compose(vec![pair, eq]);
        let ty = refined(TypedExpr::apply(elem(), function));
        assert_eq!(chl_type(&ty), "{Int where _ == 1}");
    }

    /// `nand`, `nor` and `xnor` have no CHL operator and read as negations.
    #[test]
    fn a_complemented_operator_reads_as_a_negation() {
        let base = Type::Base(BaseType::Bool);
        let b = TypedExpr::var(Name::elem()).with_ty(base.clone());
        let truth = TypedExpr::lit(Lit::Bool(true)).with_ty(base.clone());
        let predicate = TypedExpr::binop(b, BinOpKind::BoolLogic(LogicKind::Nand), truth);
        let ty = Type::refined_one(
            base,
            Refinement::born(crate::ccl::ty::HeldTerm::new(predicate)),
        );
        assert_eq!(chl_type(&ty), "{Bool where not (_ and True)}");
    }

    /// A reference to the binder of a function around the written type is that
    /// collection's key.
    #[test]
    fn a_key_outside_the_written_type_is_the_outer_key() {
        let k = Name::fresh("__map_k");
        let at_k = TypedExpr::binop(
            elem(),
            BinOpKind::Compare(CompareKind::Equals),
            TypedExpr::var(k.clone()).with_ty(int()),
        );
        let Type::Fun { codomain, .. } = Type::pi(k, int(), refined(at_k)) else {
            unreachable!("`Type::pi` builds a function")
        };
        assert_eq!(
            chl_type(&codomain),
            format!("{{Int where _ == {OUTER_ARGUMENT}}}")
        );
    }

    /// A dependent tuple names each component a later one reads, as a program writes it
    /// (`docs/chl-spec.md`, "Named components").
    #[test]
    fn a_dependent_tuple_names_the_components_it_reads() {
        let i = Name::fresh("i");
        let at_i = TypedExpr::binop(
            elem(),
            BinOpKind::Compare(CompareKind::Equals),
            TypedExpr::var(i.clone()).with_ty(int()),
        );
        let ty = Type::dep_tuple(vec![(Some(i), int()), (None, refined(at_i))]);
        assert!(matches!(ty, Type::DepTuple(_)), "the premise: {ty}");
        assert_eq!(chl_type(&ty), "{(i: Int), {Int where _ == i}}");
    }

    /// A function of several parameters whose result reads them names them in its domain,
    /// and a projection of the parameter tuple is the parameter it is.
    #[test]
    fn a_function_of_several_parameters_names_the_ones_its_result_reads() {
        let (lo, x) = (Name::fresh("lo"), Name::fresh("x"));
        let at_least_lo = TypedExpr::binop(
            elem(),
            BinOpKind::Compare(CompareKind::GreaterOrEq),
            TypedExpr::var(lo.clone()).with_ty(int()),
        );
        let independent = Type::fun_of_params(
            vec![
                (lo.clone(), int()),
                (x.clone(), refined(at_least_lo.duplicate())),
            ],
            int(),
            FunKind::Compute,
        );
        assert_eq!(
            chl_type(&independent),
            "(lo: Int, {Int where _ >= lo}) => Int"
        );
        let ty = Type::fun_of_params(
            vec![(lo, int()), (x, refined(at_least_lo.duplicate()))],
            refined(at_least_lo),
            FunKind::Compute,
        );
        assert_eq!(
            chl_type(&ty),
            "(lo: Int, x: {Int where _ >= lo}) => {Int where _ >= lo}"
        );
    }

    /// A form only a diagnostic writes reads as CHL.
    #[test]
    fn an_index_range_reads_as_its_bound() {
        assert_eq!(chl_type(&Type::UIntRange(3)), "{UInt where _ < 3}");
    }
}
