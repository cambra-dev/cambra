//! Nominal types: the declaration a [`Type::Nominal`] names.
//!
//! A `type` declaration (`docs/chl-spec.md`, "6.8 Nominal types and methods")
//! lowers to one [`NominalDecl`]. Inference relates two applications of it by the variance
//! of each parameter, and relates it to no other type. A nominal type keeps its name to
//! operator conversion, and a pass that reads a value's shape reads it as the
//! [`representation`](NominalDecl::representation): the closed variant whose tags are the
//! constructor names and whose payloads are the constructors' parameter types. See
//! `src/ccl/design/nominal-types.md`.

use crate::ccl::infer::solver::Closed;
use crate::ccl::infer::solver::Solver;
use crate::ccl::infer::solver::Vars;
use std::cell::OnceCell;
use std::collections::HashMap;
use std::fmt;
use std::rc::Rc;

use chl_parser::ast::Span;
use smol_str::SmolStr;

use crate::ccl::Duplicate;
use crate::ccl::ccl_utils::{free_names, strip_refinements_in};
use crate::ccl::constant::{ConstParam, ConstTerm, NoValue};
use crate::ccl::{
    BaseType, CtorRef, FieldKey, FunKind, Label, Name, Refinement, RefinementSet, Type, TypeKind,
    TypeParam, TypeParamId,
};

/// The name `std` gives `Option`, the type the checked lookup `c[k]` answers.
pub const OPTION: &str = "Option";

/// The path of the module that declares [`OPTION`] (`stdlib/src/std.cambra`). The compiler
/// recognizes `Option` by this path and its name (`docs/chl-spec.md`, "9.16 The std root").
pub const OPTION_MODULE: [&str; 1] = ["std"];

/// The path of the module that declares [`DEFAULT_REALM`] and the `Realm` trait
/// (`stdlib/src/std/txn.cambra`).
pub const REALM_MODULE: [&str; 2] = ["std", "txn"];

/// The name of the compiler-supplied type of a reference to a cell ([`NominalDecl::reference`]).
pub const REF: &str = "Ref";

/// The name `std::txn` gives the realm that a cell, a `with begin():` block and a `Transaction`
/// requirement are in when they name none (`docs/chl-spec.md`, "Named realms"). The compiler
/// recognizes it by [`REALM_MODULE`] and this name, as it recognizes [`OPTION`].
pub const DEFAULT_REALM: &str = "Default";

/// The names of the two types bounding the variables that stand for clauses: every effect is
/// below `Effect`, and every requirement below `Context` (`docs/chl-spec.md`, "6.9 Capabilities").
pub const EFFECT: &str = "Effect";
pub const CONTEXT: &str = "Context";

thread_local! {
    static EFFECT_DECL: Rc<NominalDecl> = clause_bound_declaration(&mut Closed::default(), EFFECT);
    static CONTEXT_DECL: Rc<NominalDecl> = clause_bound_declaration(&mut Closed::default(), CONTEXT);
}

/// `type name` in `std` with no constructor: no value has an effect or a requirement type.
fn clause_bound_declaration(vars: &mut dyn Vars, name: &str) -> Rc<NominalDecl> {
    let decl = NominalDecl::declared_in(
        vec![SmolStr::new_static(chl_parser::module_path::STD_ROOT)],
        name.into(),
        Vec::new(),
        Span::new(chl_parser::FileId::ROOT, 0, 0),
        false,
    );
    decl.define_in(vars, Vec::new())
        .expect("a declaration with no constructor names no parameter");
    decl
}

/// A declaration with the identity of `std::txn`'s default realm, for a test that builds IR
/// without lowering `std::txn`. Declarations are equal by identity, so it equals the one
/// `std::txn` declares.
#[cfg(any(test, feature = "test-helpers"))]
pub fn default_realm_for_tests() -> Rc<NominalDecl> {
    let decl = NominalDecl::declared_in(
        REALM_MODULE
            .iter()
            .copied()
            .map(SmolStr::new_static)
            .collect(),
        DEFAULT_REALM.into(),
        Vec::new(),
        Span::new(chl_parser::FileId::ROOT, 0, 0),
        false,
    );
    decl.define_in(&mut Closed::default(), Vec::new())
        .expect("a declaration with no constructor names no parameter");
    decl
}

/// The compiler-provided `Effect`, which a variable standing for a `causes` clause is bounded
/// by (`docs/chl-spec.md`, "Kinds and bounds").
pub fn effect() -> Rc<NominalDecl> {
    EFFECT_DECL.with(Rc::clone)
}

/// The compiler-provided `Context`, which a variable standing for a `requires` clause is
/// bounded by.
pub fn context() -> Rc<NominalDecl> {
    CONTEXT_DECL.with(Rc::clone)
}

/// `order` with each field named as run time names it.
fn runtime_order(order: &WrittenOrder) -> crate::interpreter::ValueOrder {
    match order {
        WrittenOrder::Whole | WrittenOrder::Unordered => crate::interpreter::ValueOrder::Natural,
        WrittenOrder::Fields(fields) => crate::interpreter::ValueOrder::Fields(
            fields
                .iter()
                .map(|(key, order)| {
                    let name = match key {
                        FieldKey::Index(i) => crate::interpreter::tuple_field(*i),
                        FieldKey::Name(label) => label.runtime_key(),
                    };
                    (name, runtime_order(order))
                })
                .collect(),
        ),
    }
}

/// `value ▷ ctor_is(N::c)`: whether `value`, an `N(args)`, was built by `ctor`
/// ([`crate::ccl::Builtin::CtorIs`]).
pub fn ctor_is(
    value: crate::ccl::TypedExpr,
    ctor: &CtorRef,
    args: &[Type],
) -> crate::ccl::TypedExpr {
    observe(
        crate::ccl::Builtin::CtorIs(ctor.clone()),
        value,
        args,
        Type::Base(BaseType::Bool),
    )
}

/// `𝑐` where `term` is `𝑐 ▷ Indexable::values`.
pub(crate) fn indexable_values_argument(term: &crate::ccl::Expr) -> Option<&crate::ccl::Expr> {
    use crate::ccl::TypedExprNode;
    use crate::ccl::infer::solver::traits::StdTrait;
    match &term.node {
        TypedExprNode::Apply { argument, function }
            if matches!(&function.node, TypedExprNode::TraitFn { trait_, function, .. }
                if trait_.is_std(StdTrait::Indexable) && function.as_str() == "values") =>
        {
            Some(argument)
        }
        _ => None,
    }
}

/// The checked answer is present exactly when the key inhabits the actual domain.
/// Keep this as a proof term, not an eagerly evaluated test of inference bounds.
pub fn lookup_checked_refinement(
    key: crate::ccl::TypedExpr,
    collection: crate::ccl::TypedExpr,
    domain: Type,
    source: Type,
    option: &Rc<NominalDecl>,
    payload: &Type,
) -> Refinement {
    use crate::ccl::{BinOpKind, CompareKind, TypedExpr, TypedExprNode, UnaryOpKind};
    let bool_ty = Type::Base(BaseType::Bool);
    let member = TypedExpr::new(TypedExprNode::Member {
        key: Box::new(key),
        collection: Some(Rc::new(collection)),
        domain,
        source: Some(source),
    })
    .with_ty(bool_ty.clone());
    let elem = TypedExpr::var(Name::elem()).with_ty(Type::option_of(option, payload.clone()));
    let ctor = CtorRef {
        decl: option.clone(),
        ctor: crate::ccl::ty::V_NONE.name().into(),
    };
    let is_none = ctor_is(elem, &ctor, std::slice::from_ref(payload));
    let present = TypedExpr::unary(UnaryOpKind::Not, is_none).with_ty(bool_ty.clone());
    Refinement::born(Rc::new(
        TypedExpr::binop(member, BinOpKind::Compare(CompareKind::Equals), present).with_ty(bool_ty),
    ))
}

/// Recognize the exact compiler-generated membership equivalence.
pub fn membership_judgment(r: &Refinement) -> Option<&crate::ccl::TypedExpr> {
    use crate::ccl::{BinOpKind, CompareKind, TypedExprNode};
    let TypedExprNode::BinOp {
        left, op, right, ..
    } = &r.predicate.node
    else {
        return None;
    };
    if op.unrefined() != BinOpKind::Compare(CompareKind::Equals) {
        return None;
    }
    [
        (left.as_ref(), right.as_ref()),
        (right.as_ref(), left.as_ref()),
    ]
    .into_iter()
    .find_map(|(member, present)| {
        (matches!(member.node, TypedExprNode::Member { .. }) && excludes_none(present))
            .then_some(member)
    })
}

/// The refinement demanded by extracting an Option's payload.
pub fn excludes_none(e: &crate::ccl::TypedExpr) -> bool {
    use crate::ccl::{TypedExprNode, UnaryOpKind};
    let TypedExprNode::UnaryOp(op, inner, _) = &e.node else {
        return false;
    };
    if op.unrefined() != UnaryOpKind::Not {
        return false;
    }
    tests_elem_is_none(inner)
}

/// The refinement that the answer was built by Option::none.
pub(crate) fn tests_elem_is_none(e: &crate::ccl::TypedExpr) -> bool {
    use crate::ccl::{Builtin, TypedExprNode};
    let TypedExprNode::Apply { function, argument } = &e.node else {
        return false;
    };
    matches!(&argument.node, TypedExprNode::Var(n) if *n == Name::elem())
        && matches!(&function.node, TypedExprNode::Builtin(Builtin::CtorIs(c))
            if c.decl.is_option() && c.ctor == crate::ccl::ty::V_NONE.name())
}

/// `value ▷ ctor_payload(N::c)`: the payload of `value`, an `N(args)` built by `ctor`
/// ([`crate::ccl::Builtin::CtorPayload`]).
pub fn ctor_payload(
    vars: &mut dyn Vars,
    value: crate::ccl::TypedExpr,
    ctor: &CtorRef,
    args: &[Type],
) -> crate::ccl::TypedExpr {
    let payload = ctor.payload_at(vars, args);
    observe(
        crate::ccl::Builtin::CtorPayload(ctor.clone()),
        value,
        args,
        payload,
    )
}

fn observe(
    observer: crate::ccl::Builtin,
    value: crate::ccl::TypedExpr,
    args: &[Type],
    result: Type,
) -> crate::ccl::TypedExpr {
    use crate::ccl::TypedExpr;
    let decl = match &observer {
        crate::ccl::Builtin::CtorIs(c) | crate::ccl::Builtin::CtorPayload(c) => Rc::clone(&c.decl),
        _ => unreachable!("`observe` builds `ctor_is` and `ctor_payload` only"),
    };
    let function = TypedExpr::builtin(observer).with_ty(Type::fun(
        Type::Nominal(decl, args.to_vec()),
        result.clone(),
    ));
    TypedExpr::apply(value, function).with_ty(result)
}

/// The refinements of the `N(args)` that `ctor` builds from `argument`:
/// `__elem ▷ ctor_is(N::c)`, and `(__elem ▷ ctor_payload(N::c)) ≡ argument` for a constructor
/// that takes an argument (`docs/chl-spec.md`, "Constructors state what they build").
///
/// The argument is stated only where a type may state it ([`type_may_state`]), as [`arm_facts`]
/// states the scrutinee: any other argument would copy a program into the type. Where inlining
/// moves an argument a type may not state into a list element, it drops the statement from the
/// types that named the argument's binder (`inline::forget_in_types`), so they agree with the
/// type the check after inlining derives from the payload it finds. Of an argument the
/// refinement encoding cannot read, such as `box([1])`, it drops what it cannot read, as it drops
/// any assumption outside its fragment.
///
/// [`type_may_state`]: crate::ccl::infer::solver::smt::type_may_state
pub fn ctor_refinements(
    solver: &mut Solver,
    ctor: &CtorRef,
    args: &[Type],
    argument: crate::ccl::TypedExpr,
) -> RefinementSet {
    use crate::ccl::{BinOpKind, CompareKind, TypedExpr};
    let elem = || {
        TypedExpr::var(Name::elem()).with_ty(Type::Nominal(Rc::clone(&ctor.decl), args.to_vec()))
    };
    let born = |predicate: TypedExpr| Refinement::born(Rc::new(predicate));
    let mut refinements = vec![born(ctor_is(elem(), ctor, args))];
    let takes_argument = ctor
        .decl
        .ctor(&ctor.ctor)
        .is_some_and(|c| !c.params.is_empty());
    if takes_argument && crate::ccl::infer::solver::smt::type_may_state(&argument) {
        refinements.push(born(
            TypedExpr::binop(
                ctor_payload(solver, elem(), ctor, args),
                BinOpKind::Compare(CompareKind::SameValue),
                argument,
            )
            .with_ty(Type::Base(BaseType::Bool)),
        ));
    }
    refinements.into_iter().collect()
}

/// Whether a value of `decl` states its constructor and payload in its type: whether
/// `emit_nominal_ctor` refines what it builds ([`ctor_refinements`]), and whether a `match` over
/// it derives its result's refinement from its arms (`src/ccl/design/nominal-types.md`,
/// "A constructed value states its constructor and payload").
///
/// `std`'s `Option` alone does. The encoding, the arm facts and the coverage proof are general;
/// a refinement on every nominal value is not yet, since trait selection and the passes after
/// inlining do not read a refined nominal type.
pub fn states_constructors(decl: &NominalDecl) -> bool {
    decl.is_option()
}

/// What an arm of a `match` over `scrutinee`, a value of `decl` at `args`, knows of the
/// value it matched: that `ctor` built it, `scrutinee ▷ ctor_is(N::c)`, and that its payload is
/// what the arm binds, `(scrutinee ▷ ctor_payload(N::c)) ≡ 𝑣` for `payload`'s binder `𝑣`
/// (`src/ccl/design/type-inference.md`, "Arm facts").
///
/// `None` when a type may not state `scrutinee` ([`type_may_state`]): a fact restates the
/// scrutinee, and only what a type may state can be restated without copying a program into a
/// type. The grammar is closed under substituting an expression in it for a name, so a scrutinee
/// that a `let`'s discharge or an inlined call rewrites to such an expression keeps its facts.
///
/// [`type_may_state`]: crate::ccl::infer::solver::smt::type_may_state
pub fn arm_facts(
    vars: &mut dyn Vars,
    scrutinee: &crate::ccl::TypedExpr,
    decl: &Rc<NominalDecl>,
    args: &[Type],
    ctor: &str,
    payload: Option<&crate::ccl::TypedBinding>,
) -> Option<Vec<crate::ccl::TypedExpr>> {
    use crate::ccl::{BinOpKind, CompareKind, TypedExpr};
    if !crate::ccl::infer::solver::smt::type_may_state(scrutinee) {
        return None;
    }
    let ctor = CtorRef {
        decl: Rc::clone(decl),
        ctor: ctor.into(),
    };
    let read = || scrutinee.clone_preserving_ids();
    let mut facts = vec![ctor_is(read(), &ctor, args)];
    let takes_argument = decl.ctor(&ctor.ctor).is_some_and(|c| !c.params.is_empty());
    if let Some(binding) = payload.filter(|_| takes_argument) {
        let bound = TypedExpr::var(binding.name.clone()).with_ty(binding.ty.clone());
        facts.push(
            TypedExpr::binop(
                ctor_payload(vars, read(), &ctor, args),
                BinOpKind::Compare(CompareKind::SameValue),
                bound,
            )
            .with_ty(Type::Base(BaseType::Bool)),
        );
    }
    Some(facts)
}

/// What the default arm of a `match` over `scrutinee`, a value of `decl` at `args`, knows of
/// the value it matched: that no constructor in `named` built it, `not (scrutinee ▷
/// ctor_is(N::c))` for each `c` in `named`, the constructors the arms before it name
/// (`src/ccl/design/type-inference.md`, "Arm facts").
///
/// `None` when a type may not state `scrutinee`, as for [`arm_facts`]. A `match` arm has no guard, so an
/// arm before the default one rejects only the values its constructor did not build.
pub fn default_arm_facts(
    vars: &mut dyn Vars,
    scrutinee: &crate::ccl::TypedExpr,
    decl: &Rc<NominalDecl>,
    args: &[Type],
    named: &[SmolStr],
) -> Option<Vec<crate::ccl::TypedExpr>> {
    use crate::ccl::{TypedExpr, UnaryOpKind};
    named
        .iter()
        .map(|ctor| {
            let is = arm_facts(vars, scrutinee, decl, args, ctor, None)?.swap_remove(0);
            Some(TypedExpr::unary(UnaryOpKind::Not, is).with_ty(Type::Base(BaseType::Bool)))
        })
        .collect()
}

/// The facts of each of `branches`, the arms of a typed `match` over `scrutinee`: [`arm_facts`]
/// for an arm that names a constructor, and [`default_arm_facts`] for a default arm. Empty for
/// every arm when `scrutinee`'s type is no application of the declaration the patterns name.
///
/// For a pass walking a tree inference typed, so the facts' nodes are machinery of the
/// scrutinee they read.
pub fn typed_case_facts(
    vars: &mut dyn Vars,
    scrutinee: &crate::ccl::TypedExpr,
    branches: &[crate::ccl::Branch],
) -> Vec<Vec<crate::ccl::TypedExpr>> {
    let none = || {
        std::iter::repeat_with(Vec::new)
            .take(branches.len())
            .collect()
    };
    let Some(decl) = branches
        .iter()
        .find_map(|b| match &b.pattern.as_ref()?.head {
            crate::ccl::PatternHead::Constructor { decl, .. } => Some(decl),
            crate::ccl::PatternHead::Tag(_) => None,
        })
    else {
        return none();
    };
    let Type::Nominal(scrutinee_decl, args) = scrutinee.ty.peel_refinements() else {
        return none();
    };
    if scrutinee_decl != decl {
        return none();
    }
    let _g = crate::ccl::provenance::enter(
        scrutinee.node_id(),
        "arm_facts",
        crate::ccl::provenance::Nature::Machinery,
    );
    let mut named = Vec::new();
    branches
        .iter()
        .map(|b| {
            let facts = match &b.pattern {
                Some(pattern) => {
                    let crate::ccl::PatternHead::Constructor { ctor, .. } = &pattern.head else {
                        unreachable!("a `Case` names constructors of one nominal type or tags only")
                    };
                    named.push(ctor.clone());
                    arm_facts(vars, scrutinee, decl, args, ctor, Some(&pattern.binding))
                }
                None => default_arm_facts(vars, scrutinee, decl, args, &named),
            };
            facts.unwrap_or_default()
        })
        .collect()
}

impl CtorRef {
    /// The payload the constructor takes, at the declaration's arguments `args`, without its
    /// refinements: the type a predicate's `ctor_payload` read is typed at. What the
    /// refinements state, the refinement encoding reads off the declaration.
    pub fn payload_at(&self, vars: &mut dyn Vars, args: &[Type]) -> Type {
        let ctor = self.decl.ctor(&self.ctor).unwrap_or_else(|| {
            panic!(
                "`{}` declares no constructor `{}`",
                self.decl.name, self.ctor
            )
        });
        let payload = self.decl.instantiate(vars, &ctor.destructured(), args);
        strip_refinements_in(vars, &payload)
    }
}

/// A declared nominal type, identified by the path of the module that declares it, its name,
/// and the arguments of its implicit parameters (`docs/chl-spec.md`, "Nominal type
/// identity"). Equality and hashing are by those, so the same source declares the same types
/// in every compilation. A declaration has no order, since its arguments are types; a map
/// keyed by one is a [`DeclMap`].
///
/// Two declarations a compilation holds never share a path: lowering refuses a second
/// declaration of a name. Two compilations can, and a declaration from one compares equal to
/// the same-named one from the other whatever their constructors, so whatever compares a
/// version's types with the next version's, as a reload does, compares the declarations'
/// bodies itself.
///
/// Lowering creates the declaration from its head before it lowers any type that names
/// it, and defines its constructors once every declaration of the module has a head
/// ([`NominalDecl::define`]). A [`Type::Nominal`] holds it by `Rc`, so the declarations
/// a program reaches form a graph through their constructors' parameter types. Lowering
/// refuses a cycle in that graph before defining any declaration on it, so no `Rc` cycle
/// forms.
pub struct NominalDecl {
    /// The path of the module that declares it: empty for the program's root module.
    pub module: Vec<SmolStr>,
    /// The name the declaration binds.
    pub name: SmolStr,
    /// The type parameters, declared ([`TypeParam::declared`]), or [`TypeParam::declared_family`]
    /// for a family parameter. A constructor's parameter types name them;
    /// [`NominalDecl::instantiate`] replaces them with an application's arguments, a family
    /// parameter's argument a [`Type::Family`].
    declared_params: Vec<Rc<TypeParam>>,
    /// The complete parameter list, including anonymous parameters introduced by
    /// omitted arguments in constructor types. Settled in dependency order before
    /// defining the constructors. Until then the declared prefix is available.
    params: Rc<OnceCell<Vec<Rc<TypeParam>>>>,
    /// The declaration's name, for diagnostics naming it.
    pub span: Span,
    /// Whether the declaration is the single-constructor form `type N = R`, the one form
    /// that declares `N::extract` (`docs/chl-spec.md`, "The single-constructor form").
    pub declares_extract: bool,
    /// Shared with every instance of the declaration ([`NominalDecl::substituted`]).
    body: Rc<OnceCell<NominalBody>>,
    /// One per declared type parameter: the index types of a family parameter, `K` in `V: K => Type`,
    /// one per term it is applied to, and none for any other (`src/ccl/design/
    /// nominal-types.md`, "Family parameters"). They name the parameters that are not
    /// families. Set once the module's aliases are declared, before any constructor lowers,
    /// since a constructor's type may apply another declaration of the module. Shared with
    /// every instance. Anonymous parameters introduced by constructor types are
    /// ordinary parameters with no family indices.
    family_domains: Rc<OnceCell<Vec<Vec<Type>>>>,
    /// The type parameters of the declaring module that the type reaches, through its
    /// constructors and its associated functions, set once that module has lowered. With
    /// the module's path and the type's name, their arguments identify the type
    /// (`docs/chl-spec.md`, "Nominal type identity"). Shared with every instance.
    implicit: Rc<OnceCell<Vec<Rc<TypeParam>>>>,
    /// The argument each of [`Self::implicit`] takes in this instance, or `None` for the
    /// declaration as its own module names it, where each is the parameter itself.
    implicit_args: Option<Vec<Type>>,
    /// The `const` parameters of the declaring module that the type reaches, through its
    /// constructors' refinements and its associated functions, set once that module has
    /// lowered. They identify the type alongside [`Self::implicit`]. Shared with every
    /// instance.
    implicit_consts: Rc<OnceCell<Vec<ConstParam>>>,
    /// The argument each of [`Self::implicit_consts`] takes in this instance, as
    /// [`Self::implicit_args`] holds the type parameters'.
    const_args: Option<Vec<ConstTerm>>,
    /// What every application of the type requires of its arguments, its `requires` clause, set
    /// once the constructors lower. Shared with every instance.
    requirements: Rc<OnceCell<DeclRequirements>>,
    /// Whether the prelude binds this declaration under a name that some module of the program
    /// declares itself, so that a diagnostic writes this one by its path, `std::Option`
    /// ([`Self::spelled`]).
    pub prelude_shadowed: bool,
    /// Whether the declaration is `pub abstract type`: another module neither builds nor matches
    /// its values, and reaches neither `new` nor `extract` (`docs/chl-spec.md`, "9.5
    /// Visibility").
    pub is_abstract: bool,
    /// Whether the compiler supplies the declaration as `Ref` ([`NominalDecl::reference`]).
    is_reference: bool,
}

/// A declaration's `requires` clause (`docs/chl-spec.md`, "Declaring a nominal type"): its type
/// parameters with the kinds the clause gives them, a family parameter's bound on its values
/// included, then the member parameters its named requirements' associated types are, and the
/// requirements over them, as a `Poly` holds them ([`crate::ccl::ty::PolyType`]).
#[derive(Debug, Default)]
pub struct DeclRequirements {
    pub params: Vec<crate::ccl::ty::PolyParam>,
    pub requires: Vec<Rc<crate::ccl::ty::TraitRequirement>>,
}

impl DeclRequirements {
    /// Whether the clause states nothing: no requirement and no bound on a family's values.
    pub fn is_empty(&self) -> bool {
        self.requires.is_empty() && self.params.iter().all(|p| p.kind.family_bound().is_none())
    }
}

/// What a [`NominalDecl`] declares after its head.
#[derive(Debug)]
pub struct NominalBody {
    /// In declaration order. A value names its constructor by name, so the order is only
    /// for display.
    pub ctors: Vec<NominalCtor>,
    /// One per type parameter, read off the constructors' parameter types.
    pub variances: Vec<Variance>,
    /// Each constructor's payload order as run time compares it ([`runtime_order`]), by
    /// constructor name. The constructor's tag carries it ([`NominalDecl::tag`]).
    runtime_orders: HashMap<SmolStr, std::sync::Arc<crate::interpreter::ValueOrder>>,
}

/// Each constructor's payload order as run time compares it ([`runtime_order`]), by name.
fn runtime_orders(
    ctors: &[NominalCtor],
) -> HashMap<SmolStr, std::sync::Arc<crate::interpreter::ValueOrder>> {
    ctors
        .iter()
        .map(|c| {
            let order = runtime_order(&c.payload_order());
            (c.name.clone(), std::sync::Arc::new(order))
        })
        .collect()
}
/// One constructor of a [`NominalDecl`].
#[derive(Debug)]
pub struct NominalCtor {
    pub name: SmolStr,
    pub span: Span,
    /// The declared parameters: the name each is documented by, and its type.
    pub params: Vec<(Option<SmolStr>, Type)>,
    /// Each parameter's order, as the declaration writes its type, positionally.
    pub orders: Vec<WrittenOrder>,
}

/// How a value of a type a declaration writes is ordered (`docs/chl-spec.md`, "Equality and
/// order"): each product by its fields in the order the declaration writes them.
///
/// A record type has no order of its own, so the order of a record in a constructor's
/// parameter types is the declaration's, kept here rather than read off [`Type::Record`],
/// whose fields no pass keeps in any order.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum WrittenOrder {
    /// By the type's own order: a base type, a type parameter or a nominal type. A type
    /// with no order, such as a function, is one too, and no `Orderable` instance accepts
    /// it, nor a record a type argument names in place of a type parameter.
    Whole,
    /// A product, by its fields in this order, each by its own order.
    Fields(Vec<(FieldKey, WrittenOrder)>),
    /// A record the declaration does not write, reached through an alias: it has no order.
    Unordered,
}

impl WrittenOrder {
    /// The order of `ty` where no declaration writes it: a tuple by position, and a record
    /// none.
    pub fn of_type(ty: &Type) -> WrittenOrder {
        match ty.peel_refinements() {
            Type::Tuple(elems) => WrittenOrder::Fields(
                elems
                    .iter()
                    .enumerate()
                    .map(|(i, t)| (FieldKey::Index(i), WrittenOrder::of_type(t)))
                    .collect(),
            ),
            Type::Record(_) => WrittenOrder::Unordered,
            _ => WrittenOrder::Whole,
        }
    }

    /// Whether every product this order reaches has an order.
    pub fn is_ordered(&self) -> bool {
        match self {
            WrittenOrder::Whole => true,
            WrittenOrder::Fields(fields) => fields.iter().all(|(_, o)| o.is_ordered()),
            WrittenOrder::Unordered => false,
        }
    }
}

impl NominalCtor {
    /// A constructor whose parameter types no declaration writes, ordered as
    /// [`WrittenOrder::of_type`] reads them.
    pub fn unwritten(name: SmolStr, span: Span, params: Vec<(Option<SmolStr>, Type)>) -> Self {
        let orders = params
            .iter()
            .map(|(_, t)| WrittenOrder::of_type(t))
            .collect();
        NominalCtor {
            name,
            span,
            params,
            orders,
        }
    }

    /// The order of [`payload`](Self::payload): its one parameter's, or its parameters' by
    /// position.
    pub fn payload_order(&self) -> WrittenOrder {
        match self.orders.as_slice() {
            [] => WrittenOrder::Whole,
            [one] => one.clone(),
            several => WrittenOrder::Fields(
                several
                    .iter()
                    .enumerate()
                    .map(|(i, o)| (FieldKey::Index(i), o.clone()))
                    .collect(),
            ),
        }
    }

    /// The type of the one argument the constructor takes: `Unit` for none, the
    /// parameter's type for one, and their tuple for several. `Shape::rect(w: Int, h: Int)`
    /// takes `{Int, Int}`.
    pub fn payload(&self) -> Type {
        match self.params.as_slice() {
            [] => Type::Base(BaseType::Unit),
            [(_, ty)] => ty.clone(),
            params => Type::Tuple(params.iter().map(|(_, ty)| ty.clone()).collect()),
        }
    }

    /// The payload a pattern destructures: [`Self::payload`] without the refinements whose
    /// predicates read a name other than the refined value. Such a predicate reads a `const`
    /// parameter of the declaring module, which only the constructor's own function, bound
    /// where the name is in scope, can read. Each construction discharged it there.
    pub fn destructured(&self) -> Type {
        fn drop_named(ty: &mut Type) {
            if let Type::Refinement(base, refinements) = ty {
                let kept: Vec<Refinement> = refinements
                    .iter()
                    .filter(|r| free_names(&r.predicate).iter().all(Name::is_elem))
                    .cloned()
                    .collect();
                if kept.len() != refinements.len() {
                    let mut base = std::mem::replace(&mut **base, Type::Hole);
                    drop_named(&mut base);
                    *ty = if kept.is_empty() {
                        base
                    } else {
                        let mut set = RefinementSet::new();
                        set.extend(kept);
                        Type::refined(base, set)
                    };
                    return;
                }
            }
            ty.walk_children_mut(drop_named);
        }
        let mut ty = self.payload();
        drop_named(&mut ty);
        ty
    }
}

/// How an application of a [`NominalDecl`] varies with one of its type arguments
/// (`docs/chl-spec.md`, "Declaring a nominal type").
///
/// A parameter is invariant in two ways, which relate differently at a join. One that
/// occurs at an **equality** position, a data function's domain, a history or a listed
/// candidate, is `Invariant`: both sides of a relation are one type there, so a join of
/// two applications whose arguments differ has no type, as one of two collections over
/// different domains has none. One that occurs at both polarities and at no equality
/// position is `Bipolar`: its argument has an input side, read by its negative
/// occurrences, and an output side, read by its positive ones ([`Type::Split`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Variance {
    Covariant,
    Contravariant,
    Bipolar,
    Invariant,
}

impl Variance {
    /// The variance of a position reached through `inner` from a position of variance
    /// `self`.
    pub fn compose(self, inner: Variance) -> Variance {
        match (self, inner) {
            (Variance::Invariant, _) | (_, Variance::Invariant) => Variance::Invariant,
            (Variance::Bipolar, _) | (_, Variance::Bipolar) => Variance::Bipolar,
            (a, b) if a == b => Variance::Covariant,
            _ => Variance::Contravariant,
        }
    }

    /// The polarity a solver walk reads an argument of this variance at, inside a position
    /// of polarity `pol`: flipped for a contravariant argument, as a function's domain is,
    /// and kept for a covariant or an invariant one, as a history's children keep it. A
    /// bipolar argument is read at both, its output side at `pol` and its input side
    /// flipped ([`sides`]); this answers the output's.
    pub fn polarity(self, pol: bool) -> bool {
        match self {
            Variance::Contravariant => !pol,
            Variance::Covariant | Variance::Bipolar | Variance::Invariant => pol,
        }
    }

    /// The variance of a parameter that occurs at both `self` and `other`.
    fn join(self, other: Variance) -> Variance {
        match (self, other) {
            (a, b) if a == b => a,
            (Variance::Invariant, _) | (_, Variance::Invariant) => Variance::Invariant,
            _ => Variance::Bipolar,
        }
    }
}

/// The input and output sides of an argument: a [`Type::Split`]'s two, and any other
/// type as both.
pub fn sides(arg: &Type) -> (&Type, &Type) {
    match arg {
        Type::Split { input, output } => (input, output),
        other => (other, other),
    }
}

/// The argument of a bipolar parameter whose sides are `input` and `output`: one type where
/// they agree, a [`Type::Split`] otherwise.
pub fn split(input: Type, output: Type) -> Type {
    if input == output {
        output
    } else {
        Type::Split {
            input: Box::new(input),
            output: Box::new(output),
        }
    }
}

impl NominalDecl {
    /// The declaration of `name`, with no constructors yet.
    pub fn declared(
        name: SmolStr,
        params: Vec<Rc<TypeParam>>,
        span: Span,
        declares_extract: bool,
    ) -> Rc<NominalDecl> {
        Self::declared_in(Vec::new(), name, params, span, declares_extract)
    }

    /// The declaration of `name` in the module at `module`, with no constructors yet.
    pub fn declared_in(
        module: Vec<SmolStr>,
        name: SmolStr,
        params: Vec<Rc<TypeParam>>,
        span: Span,
        declares_extract: bool,
    ) -> Rc<NominalDecl> {
        Rc::new(NominalDecl {
            module,
            name,
            declared_params: params,
            params: Rc::new(OnceCell::new()),
            span,
            declares_extract,
            body: Rc::new(OnceCell::new()),
            family_domains: Rc::new(OnceCell::new()),
            implicit: Rc::new(OnceCell::new()),
            implicit_args: None,
            implicit_consts: Rc::new(OnceCell::new()),
            const_args: None,
            requirements: Rc::new(OnceCell::new()),
            prelude_shadowed: false,
            is_abstract: false,
            is_reference: false,
        })
    }

    /// The compiler-supplied `Ref(V, R)`, the type of a reference to a cell holding a `V` in the
    /// realm `R` (`docs/chl-spec.md`, "References to root cells"). An anonymous third parameter
    /// is its address type: a variant with one tag per allocation site the reference may name.
    /// Its one constructor, `address`, holds the address, and only the compiler builds it.
    ///
    /// No module declares it, so no constructor's parameter type reads its content and realm,
    /// and its variances are stated, as a builtin's are (`docs/chl-spec.md`, "Collection
    /// operations"): invariant in `V` and `R`, and covariant in the address, so that a join of
    /// two references unions their sites.
    pub fn reference() -> Rc<NominalDecl> {
        let content = TypeParam::declared("V");
        let realm = TypeParam::declared("R");
        let address = TypeParam::anonymous("A");
        let span = Span::new(chl_parser::FileId::ROOT, 0, 0);
        let params = vec![content, realm, Rc::clone(&address)];
        let ctor =
            NominalCtor::unwritten("address".into(), span, vec![(None, Type::Param(address))]);
        Rc::new(NominalDecl {
            module: Vec::new(),
            name: REF.into(),
            declared_params: params.clone(),
            params: Rc::new(OnceCell::from(params)),
            span,
            declares_extract: false,
            body: Rc::new(OnceCell::from(NominalBody {
                runtime_orders: runtime_orders(std::slice::from_ref(&ctor)),
                ctors: vec![ctor],
                variances: vec![
                    Variance::Invariant,
                    Variance::Invariant,
                    Variance::Covariant,
                ],
            })),
            family_domains: Rc::new(OnceCell::from(vec![Vec::new(); 3])),
            implicit: Rc::new(OnceCell::from(Vec::new())),
            implicit_args: None,
            implicit_consts: Rc::new(OnceCell::from(Vec::new())),
            const_args: None,
            requirements: Rc::new(OnceCell::from(DeclRequirements::default())),
            prelude_shadowed: false,
            is_abstract: true,
            is_reference: true,
        })
    }

    /// Parameters written by the declaration, before elaborating its constructors.
    pub fn declared_params(&self) -> &[Rc<TypeParam>] {
        &self.declared_params
    }

    /// The written parameters: the declared parameters before the first anonymous one, which
    /// every application writes. They are all declared, so this is ready before the
    /// declaration's parameters settle.
    pub fn written_params(&self) -> &[Rc<TypeParam>] {
        let count = self
            .declared_params
            .iter()
            .take_while(|p| !p.anonymous)
            .count();
        &self.declared_params[..count]
    }

    /// All parameters of the declaration, including the anonymous ones its constructors'
    /// omitted arguments introduce ([`Self::set_anonymous_params`]).
    ///
    /// # Panics
    ///
    /// Before the parameters settle, which is no later than the declaration's definition
    /// ([`Self::define_in`]). A reader that runs earlier reads [`Self::declared_params`].
    pub fn params(&self) -> &[Rc<TypeParam>] {
        self.params.get().unwrap_or_else(|| {
            panic!(
                "the parameters of `{}` are read before they settle; an early reader takes \
                 its declared parameters",
                self.name
            )
        })
    }

    pub(crate) fn set_anonymous_params(&self, anonymous: Vec<Rc<TypeParam>>) {
        assert!(anonymous.iter().all(|p| p.anonymous && p.arity == 0));
        let mut params = self.declared_params.clone();
        params.extend(anonymous);
        assert!(
            self.params.set(params).is_ok(),
            "type parameters settled twice"
        );
    }

    /// Record the declaring module's type parameters the type reaches ([`Self::implicit`]).
    ///
    /// # Panics
    ///
    /// When recorded twice.
    pub fn set_implicit(&self, params: Vec<Rc<TypeParam>>) {
        let set = self.implicit.set(params);
        assert!(
            set.is_ok(),
            "`{}`'s implicit parameters set twice",
            self.name
        );
    }

    /// The declaring module's type parameters the type reaches: empty until that module has
    /// lowered.
    pub fn implicit(&self) -> &[Rc<TypeParam>] {
        self.implicit.get().map_or(&[], Vec::as_slice)
    }

    /// The argument each implicit parameter takes: the parameter itself in the declaration
    /// as its module names it.
    pub fn implicit_args(&self) -> Vec<Type> {
        match &self.implicit_args {
            Some(args) => args.clone(),
            None => self
                .implicit()
                .iter()
                .map(|p| Type::Param(Rc::clone(p)))
                .collect(),
        }
    }

    /// The instance whose implicit arguments are this one's after `substitute`, or `None`
    /// when `substitute` leaves them unchanged. A run or an import reaches the type through
    /// it, so two imports or runs given different arguments reach two types.
    pub fn substituted(&self, substitute: &mut dyn FnMut(&mut Type)) -> Option<Rc<NominalDecl>> {
        let before = self.implicit_args();
        let mut after = before.clone();
        after.iter_mut().for_each(&mut *substitute);
        (after != before).then(|| {
            Rc::new(NominalDecl {
                implicit_args: Some(after),
                ..self.instance()
            })
        })
    }

    /// Copy the declaration with its constructor parameter types transported. The transport
    /// preserves type parameters and variance, as renaming a source-domain atom does. A
    /// declaration whose constructors are not defined yet has no types to transport.
    pub fn map_declared_types(&self, map: &mut dyn FnMut(&mut Type) -> bool) -> Option<Rc<Self>> {
        let body = self.body.get()?;
        let mut changed = false;
        let ctors = body
            .ctors
            .iter()
            .map(|ctor| NominalCtor {
                name: ctor.name.clone(),
                span: ctor.span,
                orders: ctor.orders.clone(),
                params: ctor
                    .params
                    .iter()
                    .map(|(name, ty)| {
                        let mut ty = ty.clone();
                        changed |= map(&mut ty);
                        (name.clone(), ty)
                    })
                    .collect(),
            })
            .collect();
        changed.then(|| {
            Rc::new(Self {
                body: Rc::new(OnceCell::from(NominalBody {
                    ctors,
                    variances: body.variances.clone(),
                    runtime_orders: body.runtime_orders.clone(),
                })),
                ..self.instance()
            })
        })
    }

    /// Record the declaring module's `const` parameters the type reaches
    /// ([`Self::implicit_consts`]).
    ///
    /// # Panics
    ///
    /// When recorded twice.
    pub fn set_implicit_consts(&self, params: Vec<ConstParam>) {
        let set = self.implicit_consts.set(params);
        assert!(
            set.is_ok(),
            "`{}`'s implicit `const` parameters set twice",
            self.name
        );
    }

    /// The declaring module's `const` parameters the type reaches: empty until that module
    /// has lowered.
    pub fn implicit_consts(&self) -> &[ConstParam] {
        self.implicit_consts.get().map_or(&[], Vec::as_slice)
    }

    /// The term each of [`Self::implicit_consts`] takes: the parameter itself in the
    /// declaration as its module names it.
    pub fn const_args(&self) -> Vec<ConstTerm> {
        match &self.const_args {
            Some(args) => args.clone(),
            None => self
                .implicit_consts()
                .iter()
                .cloned()
                .map(ConstTerm::Param)
                .collect(),
        }
    }

    /// The instance whose `const` arguments are this one's with each parameter `values`
    /// maps replaced by its term, or `None` when that changes none of them.
    ///
    /// # Errors
    ///
    /// An argument the substitution leaves with no value, such as one dividing by zero.
    pub fn substituted_consts(
        &self,
        values: &HashMap<TypeParamId, ConstTerm>,
    ) -> Result<Option<Rc<NominalDecl>>, NoValue> {
        let before = self.const_args();
        let after = before
            .iter()
            .map(|term| term.substituted(values))
            .collect::<Result<Vec<_>, _>>()?;
        Ok((after != before).then(|| {
            Rc::new(NominalDecl {
                const_args: Some(after),
                ..self.instance()
            })
        }))
    }

    /// A copy of `self` sharing its body and its implicit parameters, for an instance to
    /// replace the arguments of.
    fn instance(&self) -> NominalDecl {
        NominalDecl {
            module: self.module.clone(),
            name: self.name.clone(),
            declared_params: self.declared_params.clone(),
            params: Rc::clone(&self.params),
            span: self.span,
            declares_extract: self.declares_extract,
            body: Rc::clone(&self.body),
            family_domains: Rc::clone(&self.family_domains),
            implicit: Rc::clone(&self.implicit),
            implicit_args: self.implicit_args.clone(),
            implicit_consts: Rc::clone(&self.implicit_consts),
            const_args: self.const_args.clone(),
            requirements: Rc::clone(&self.requirements),
            prelude_shadowed: self.prelude_shadowed,
            is_abstract: self.is_abstract,
            is_reference: self.is_reference,
        }
    }

    /// Record the declaration's `requires` clause ([`DeclRequirements`]).
    ///
    /// # Panics
    ///
    /// When recorded twice.
    pub fn set_requirements(&self, requirements: DeclRequirements) {
        let set = self.requirements.set(requirements);
        assert!(
            set.is_ok(),
            "`{}`'s requirements are recorded twice",
            self.name
        );
    }

    /// The declaration's `requires` clause, where it states something.
    pub fn requirements(&self) -> Option<&DeclRequirements> {
        self.requirements.get().filter(|r| !r.is_empty())
    }

    /// `self` applied to its own type parameters: the type of `self` inside a function
    /// the declaration declares, such as `extract`. A family parameter is passed as the family
    /// it applies to its binders, `\k -> V(k)`, each term of which `mint` makes from the
    /// binder and its type.
    pub fn applied_to_params(
        self: &Rc<Self>,
        vars: &mut dyn Vars,
        mint: &mut dyn FnMut(Name, Type) -> crate::ccl::Expr,
    ) -> Type {
        let args = self
            .params()
            .iter()
            .enumerate()
            .map(|(i, p)| {
                if p.arity == 0 {
                    return Type::Param(Rc::clone(p));
                }
                let binders: Vec<(Name, Type)> = self
                    .family_domains(i)
                    .iter()
                    .map(|d| (Name::fresh("__family_k"), d.clone()))
                    .collect();
                let terms = binders
                    .iter()
                    .map(|(n, d)| Rc::new(mint(n.clone(), d.clone())))
                    .collect();
                Type::family(
                    vars,
                    binders,
                    Type::FamilyApp(crate::ccl::ty::FamilyApp::new(Rc::clone(p), terms)),
                )
            })
            .collect();
        Type::Nominal(Rc::clone(self), args)
    }

    /// Whether any parameter is a family parameter. Only a declared parameter is one: an
    /// anonymous parameter takes no index.
    pub fn has_family_params(&self) -> bool {
        self.declared_params.iter().any(|p| p.arity > 0)
    }

    /// Set the index types of each family parameter ([`Self::family_domains`]).
    ///
    /// # Panics
    ///
    /// On a declaration whose domains are set twice, or on `domains` not giving each
    /// parameter one index type per term it is applied to.
    pub fn set_family_domains(&self, domains: Vec<Vec<Type>>) {
        assert!(
            self.declared_params.len() == domains.len()
                && self
                    .declared_params
                    .iter()
                    .zip(&domains)
                    .all(|(p, d)| p.arity == d.len()),
            "`{}` gives each family parameter one index type per term",
            self.name
        );
        assert!(
            self.family_domains.set(domains).is_ok(),
            "`{}`'s family domains set twice",
            self.name
        );
    }

    /// The index types of parameter `i` in an application whose arguments are `args`, which
    /// they read at the parameters that are not families. An argument at a family position is
    /// not read.
    pub fn family_domains_at(&self, i: usize, args: &[Type]) -> Vec<Type> {
        // An index type names declared parameters only.
        fn go(ty: &Type, decl: &NominalDecl, args: &[Type]) -> Type {
            if let Type::Param(p) = ty
                && let Some(j) = decl.declared_params.iter().position(|q| q.id == p.id)
            {
                return args[j].clone();
            }
            let mut out = ty.clone();
            out.walk_children_mut(|c| *c = go(c, decl, args));
            out
        }
        self.family_domains(i)
            .iter()
            .map(|d| go(d, self, args))
            .collect()
    }

    /// The index types of parameter `i`: empty for a parameter that is not a family.
    ///
    /// # Panics
    ///
    /// On a family parameter read before [`Self::set_family_domains`]: lowering sets them
    /// before it lowers any type.
    pub fn family_domains(&self, i: usize) -> &[Type] {
        let Some(param) = self.declared_params.get(i) else {
            // A parameter past the declared ones is anonymous, and no family.
            assert!(
                i < self.params().len(),
                "`{}` has no parameter {i}",
                self.name
            );
            return &[];
        };
        if param.arity == 0 {
            return &[];
        }
        &self.family_domains.get().unwrap_or_else(|| {
            panic!(
                "`{}`'s family parameter `{}` read before its domains were set",
                self.name, param.spelling
            )
        })[i]
    }

    /// Define the constructors, computing each parameter's variance.
    ///
    /// Every declaration the constructors' parameter types name must already be defined:
    /// lowering defines them in dependency order.
    ///
    /// # Errors
    ///
    /// The type parameter that no constructor's parameter type names.
    ///
    /// # Panics
    ///
    /// On a declaration defined twice.
    pub fn define_in(
        &self,
        vars: &mut dyn Vars,
        ctors: Vec<NominalCtor>,
    ) -> Result<(), Rc<TypeParam>> {
        // A definer that introduced no anonymous parameter settles the declared ones.
        self.params.get_or_init(|| self.declared_params.clone());
        let mut seen: HashMap<TypeParamId, Variance> = HashMap::new();
        for ctor in &ctors {
            for (_, ty) in &ctor.params {
                occurrences(vars, ty, Variance::Covariant, &mut |id, v| {
                    seen.entry(id).and_modify(|w| *w = w.join(v)).or_insert(v);
                });
            }
        }
        let variances = self
            .params()
            .iter()
            .map(|p| seen.get(&p.id).copied().ok_or_else(|| p.clone()))
            .collect::<Result<Vec<_>, _>>()?;
        let runtime_orders = runtime_orders(&ctors);
        let defined = self.body.set(NominalBody {
            ctors,
            variances,
            runtime_orders,
        });
        assert!(
            defined.is_ok(),
            "nominal type `{}` defined twice",
            self.name
        );
        Ok(())
    }

    /// [`Self::define_in`] outside every typing run, through
    /// [`Closed`](crate::ccl::infer::solver::Closed).
    pub fn define(&self, ctors: Vec<NominalCtor>) -> Result<(), Rc<TypeParam>> {
        self.define_in(&mut Closed::default(), ctors)
    }

    /// The constructors and variances.
    ///
    /// # Panics
    ///
    /// Before [`define`](Self::define): lowering defines every declaration before anything
    /// reads one.
    pub fn body(&self) -> &NominalBody {
        self.body.get().unwrap_or_else(|| {
            panic!(
                "nominal type `{}` read before its constructors were defined",
                self.name
            )
        })
    }

    /// The variance of each **side** of an application's arguments, positionally: a
    /// bipolar parameter's argument as its input side, contravariant, then its output side,
    /// covariant ([`sides`]), and every other parameter's as itself. The solver's
    /// compaction holds an application's arguments in this layout, so that a join merges
    /// each side at its own polarity.
    pub fn sided_variances(&self) -> Vec<Variance> {
        self.body()
            .variances
            .iter()
            .flat_map(|v| match v {
                Variance::Bipolar => vec![Variance::Contravariant, Variance::Covariant],
                other => vec![*other],
            })
            .collect()
    }

    /// The type's name as a diagnostic writes it: qualified by its module, `shop::Price`,
    /// unless the root declares it, the prelude names it, or the compiler reserves its name.
    /// A declaration the prelude names is qualified too when some module of the program
    /// declares that name itself ([`Self::prelude_shadowed`]), so the two read apart.
    /// An instance's module is written with its implicit arguments, as an import or a
    /// run passes them: `shop(Receipt=stripe::Receipt)::Order`. The root has one run, so its
    /// instances are written bare too.
    pub fn spelled(&self) -> String {
        if self.prelude_shadowed {
            return format!("{}::{}", self.module.join("::"), self.name);
        }
        if self.module.is_empty() || self.is_builtin() {
            return self.name.to_string();
        }
        if let Some(bare) = crate::ccl::load::prelude_name(&self.module, &self.name) {
            return bare.to_string();
        }
        let module = self.module.join("::");
        if self.is_instance() {
            format!("{module}({})::{}", self.implicit_spelling(), self.name)
        } else {
            format!("{module}::{}", self.name)
        }
    }

    /// Whether the declaration is `std`'s `Option` or a bound of the variables standing for
    /// clauses ([`effect`], [`context`]).
    pub fn is_builtin(&self) -> bool {
        self.is_option() || *self == *effect() || *self == *context()
    }

    /// Whether the declaration is `std`'s `Option` ([`OPTION_MODULE`]).
    pub fn is_option(&self) -> bool {
        self.name == OPTION && self.module.iter().map(SmolStr::as_str).eq(OPTION_MODULE)
    }

    /// Whether the declaration is `std::txn`'s default realm ([`DEFAULT_REALM`]).
    pub fn is_default_realm(&self) -> bool {
        self.name == DEFAULT_REALM && self.module.iter().map(SmolStr::as_str).eq(REALM_MODULE)
    }

    /// Whether the declaration is the compiler-supplied `Ref` ([`Self::reference`]).
    pub(crate) fn is_reference(&self) -> bool {
        self.is_reference
    }

    /// The tag a value built by the constructor `ctor` carries once nominal types erase.
    /// Construction, patterns and erasure all build it here, so they agree. A declared
    /// type's tag carries the order its constructor's payload compares in ([`Label::ctor_tag`]);
    /// a compiler-provided type's is the constructor's name in the root's namespace, which the
    /// runtime's checked lookup builds `Option`'s the same way ([`V_SOME`](crate::ccl::ty::V_SOME)).
    ///
    /// # Panics
    ///
    /// Where `ctor` names no constructor of the declaration.
    pub fn tag(&self, ctor: &str) -> Label {
        if self.is_builtin() {
            return Label::new(ctor);
        }
        let order = self
            .body()
            .runtime_orders
            .get(ctor)
            .unwrap_or_else(|| panic!("`{ctor}` is not a constructor of `{}`", self.name));
        Label::ctor_tag(ctor, std::sync::Arc::clone(order))
    }

    /// Whether another module reaches `extract`: the single-constructor form's, exported with
    /// `new` unless the type is `abstract` (`docs/chl-spec.md`, "9.5 Visibility").
    pub fn exports_extract(&self) -> bool {
        self.declares_extract && !self.is_abstract
    }

    /// The constructor named `name`.
    pub fn ctor(&self, name: &str) -> Option<&NominalCtor> {
        self.body().ctors.iter().find(|c| c.name == name)
    }

    /// The position of the constructor named `name` in declaration order.
    pub fn ctor_index(&self, name: &str) -> Option<usize> {
        self.body().ctors.iter().position(|c| c.name == name)
    }

    /// The number of constructors the declaration declares.
    pub fn ctor_count(&self) -> usize {
        self.body().ctors.len()
    }

    /// `ty`, a type the declaration states at a positive position, with each type parameter
    /// replaced by the matching one of `args`: a bipolar parameter by its argument's output
    /// side where it occurs positively and by its input side where it occurs negatively
    /// ([`sides`]).
    pub fn instantiate(&self, vars: &mut dyn Vars, ty: &Type, args: &[Type]) -> Type {
        assert_eq!(
            args.len(),
            self.params().len(),
            "`{}` applied to the wrong number of arguments",
            self.name
        );
        let implicit_args = self.implicit_args();
        let map: HashMap<TypeParamId, (&Type, &Type)> = self
            .params()
            .iter()
            .map(|p| p.id)
            .zip(args.iter().map(sides))
            .chain(
                self.implicit()
                    .iter()
                    .map(|p| p.id)
                    .zip(implicit_args.iter().map(|a| (a, a))),
            )
            .collect();
        // An application of a family parameter discharges its argument's binders to the
        // application's terms by name, so a declaration with one is instantiated opened.
        let mut out = if self.has_family_params() {
            // Opening and closing rewrite the terms the declaration's types hold, which no tree
            // holds, so the copies keep their identities rather than derive from them.
            let ids = crate::ccl::Ids::Kept;
            let mut opened = crate::ccl::generalize::opened_deep(ty, ids);
            replace_params(vars, &mut opened, true, &map, ids);
            crate::ccl::generalize::closed_deep(&opened, ids)
        } else {
            let mut out = ty.clone();
            replace_params(vars, &mut out, true, &map, crate::ccl::Ids::Fresh);
            out
        };
        // A type of the module that reaches the same `const` parameters names them as its
        // own module does, so it takes this instance's arguments too.
        let consts: HashMap<TypeParamId, ConstTerm> = self
            .implicit_consts()
            .iter()
            .map(|p| p.id)
            .zip(self.const_args())
            .collect();
        if self.const_args.is_some() {
            replace_consts(&mut out, &consts);
        }
        out
    }

    /// The representation of `self(args)`: the closed variant tagged by constructor name,
    /// each tag carrying its constructor's [`payload`](NominalCtor::payload). Tags are in
    /// name order, so the representation does not depend on the order of the
    /// declaration's lines.
    ///
    /// A payload carries no refinement of the declaration's. Each construction discharged
    /// them during inference, and the predicates the declaration holds were never typed:
    /// the constructor's function carries its own copy, which inference types
    /// (`lower::nominal`). A refinement in `args` stays: the use that wrote it typed it.
    pub fn representation(&self, vars: &mut dyn Vars, args: &[Type]) -> Type {
        let mut arms: Vec<(FieldKey, Type)> = self
            .body()
            .ctors
            .iter()
            .map(|c| {
                let payload = {
                    let stripped = strip_refinements_in(vars, &c.payload());
                    self.instantiate(vars, &stripped, args)
                };
                (FieldKey::Name(self.tag(&c.name)), payload)
            })
            .collect();
        arms.sort_by(|(a, _), (b, _)| a.cmp(b));
        Type::variant(arms)
    }

    /// The declarations the constructors' parameter types name directly.
    pub fn references(ctors: &[NominalCtor]) -> Vec<Rc<NominalDecl>> {
        let mut out: Vec<Rc<NominalDecl>> = Vec::new();
        for ctor in ctors {
            for (_, ty) in &ctor.params {
                collect_decls(ty, &mut out);
            }
        }
        out
    }
}

impl fmt::Debug for NominalDecl {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for segment in &self.module {
            write!(f, "{segment}::")?;
        }
        write!(f, "{}", self.name)?;
        if self.is_instance() {
            write!(f, "{}", self.implicit_spelling())?;
        }
        Ok(())
    }
}

impl NominalDecl {
    /// What identifies the declaration: its module's path, its name, and its implicit
    /// arguments, the types and then the `const` terms.
    fn identity(&self) -> (&[SmolStr], &SmolStr, Vec<Type>, Vec<ConstTerm>) {
        (
            &self.module,
            &self.name,
            self.implicit_args(),
            self.const_args(),
        )
    }

    /// Whether this is an instance, reached through a run or an import, rather than the
    /// declaration as its own module names it.
    fn is_instance(&self) -> bool {
        self.implicit_args.is_some() || self.const_args.is_some()
    }

    /// The implicit arguments of an instance, as a diagnostic writes them after its
    /// module: `Receipt=stripe::Receipt, max_rate=30`.
    fn implicit_spelling(&self) -> String {
        let types = self
            .implicit()
            .iter()
            .zip(self.implicit_args())
            .map(|(p, a)| format!("{}={a}", p.spelling));
        let consts = self
            .implicit_consts()
            .iter()
            .zip(self.const_args())
            .map(|(p, a)| format!("{}={a}", p.spelling));
        let args: Vec<String> = types.chain(consts).collect();
        args.join(", ")
    }
}

impl PartialEq for NominalDecl {
    fn eq(&self, other: &Self) -> bool {
        self.identity() == other.identity()
    }
}

impl NominalDecl {
    /// The structural order of nominal instances named by terms, with the same equality as
    /// the declaration's identity. It is not a subtyping order.
    pub(crate) fn term_order(&self, other: &Self) -> std::cmp::Ordering {
        self.module
            .cmp(&other.module)
            .then_with(|| self.name.cmp(&other.name))
            .then_with(|| {
                crate::ccl::ty::cmp_type_lists_for_term(
                    &self.implicit_args(),
                    &other.implicit_args(),
                )
            })
            .then_with(|| self.const_args().cmp(&other.const_args()))
    }
}
impl Eq for NominalDecl {}
impl std::hash::Hash for NominalDecl {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.identity().hash(state);
    }
}

/// A map keyed by nominal type, in the order its entries were inserted. A type has no
/// order: two instances compare by their implicit arguments, which are types, and a type
/// has equality but no order. So the map finds a key by equality, and compares two maps
/// as sets of entries. A position of a type holds one type, or two when it has none, so the
/// linear search costs nothing.
#[derive(Debug, Clone)]
pub struct DeclMap<V>(Vec<(Rc<NominalDecl>, V)>);

impl<V> Default for DeclMap<V> {
    fn default() -> Self {
        DeclMap(Vec::new())
    }
}

impl<V> DeclMap<V> {
    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn get(&self, decl: &NominalDecl) -> Option<&V> {
        self.0.iter().find(|(d, _)| **d == *decl).map(|(_, v)| v)
    }

    pub fn get_mut(&mut self, decl: &NominalDecl) -> Option<&mut V> {
        self.0
            .iter_mut()
            .find(|(d, _)| **d == *decl)
            .map(|(_, v)| v)
    }

    /// Insert `value` under `decl`, replacing the value an equal key held in its place.
    pub fn insert(&mut self, decl: Rc<NominalDecl>, value: V) {
        match self.get_mut(&decl) {
            Some(held) => *held = value,
            None => self.0.push((decl, value)),
        }
    }

    pub fn remove(&mut self, decl: &NominalDecl) -> Option<V> {
        let at = self.0.iter().position(|(d, _)| **d == *decl)?;
        Some(self.0.remove(at).1)
    }

    pub fn iter(&self) -> impl Iterator<Item = (&Rc<NominalDecl>, &V)> {
        self.0.iter().map(|(d, v)| (d, v))
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = (&Rc<NominalDecl>, &mut V)> {
        self.0.iter_mut().map(|(d, v)| (&*d, v))
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.0.iter().map(|(_, v)| v)
    }
}

impl<V: PartialEq> PartialEq for DeclMap<V> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().all(|(d, v)| other.get(d) == Some(v))
    }
}

impl<V, const N: usize> From<[(Rc<NominalDecl>, V); N]> for DeclMap<V> {
    fn from(entries: [(Rc<NominalDecl>, V); N]) -> Self {
        entries.into_iter().collect()
    }
}

impl<V> FromIterator<(Rc<NominalDecl>, V)> for DeclMap<V> {
    fn from_iter<I: IntoIterator<Item = (Rc<NominalDecl>, V)>>(entries: I) -> Self {
        let mut map = DeclMap::default();
        for (decl, value) in entries {
            map.insert(decl, value);
        }
        map
    }
}

impl<V> IntoIterator for DeclMap<V> {
    type Item = (Rc<NominalDecl>, V);
    type IntoIter = std::vec::IntoIter<(Rc<NominalDecl>, V)>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<'a, V> IntoIterator for &'a DeclMap<V> {
    type Item = (&'a Rc<NominalDecl>, &'a V);
    type IntoIter = std::iter::Map<
        std::slice::Iter<'a, (Rc<NominalDecl>, V)>,
        fn(&'a (Rc<NominalDecl>, V)) -> (&'a Rc<NominalDecl>, &'a V),
    >;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter().map(|(d, v)| (d, v))
    }
}

/// Report each type parameter occurring in `ty`, with the variance of its position
/// relative to `at`, the variance of `ty`'s own position.
///
/// A compute function's domain is contravariant, a data function's is invariant
/// (`src/ccl/design/type-inference.md`, "Data domains are invariant"), and a codomain is
/// covariant. A data function's witnesses report their kinds through [`kind_occurrences`]. A
/// history is invariant in both children ([`Type::History`]).
fn occurrences(
    vars: &mut dyn Vars,
    ty: &Type,
    at: Variance,
    f: &mut dyn FnMut(TypeParamId, Variance),
) {
    match ty {
        Type::Param(p) => f(p.id, at),
        // An application of a family parameter is an occurrence of it.
        Type::FamilyApp(app) => f(app.param.id, at),
        // A family's domains are index types, ordered by equality; its body stands where the
        // family does.
        Type::Family { binders, body } => {
            for (_, d) in binders {
                occurrences(vars, d, Variance::Invariant, f);
            }
            occurrences(vars, body, at, f);
        }
        Type::Fun {
            fun_kind,
            domain,
            codomain,
            ..
        } => {
            if let FunKind::Data(Some(witnesses)) = fun_kind {
                for w in witnesses.iter() {
                    kind_occurrences(vars, &w.type_kind(), at, f);
                }
            }
            let domain_variance = if fun_kind.resolved_in(vars).is_data() {
                Variance::Invariant
            } else {
                Variance::Contravariant
            };
            occurrences(vars, domain, at.compose(domain_variance), f);
            occurrences(vars, codomain, at, f);
        }
        Type::History { .. } => {
            let (domain, value, _) = ty.history_parts().expect("matched a history");
            occurrences(vars, value, Variance::Invariant, f);
            occurrences(vars, domain, Variance::Invariant, f);
        }
        Type::Nominal(decl, args) => {
            for (arg, v) in args.iter().zip(&decl.body().variances) {
                occurrences(vars, arg, at.compose(*v), f);
            }
        }
        _ => ty.walk_children(|child| occurrences(vars, child, at, f)),
    }
}

/// Report each type parameter occurring in `kind`, a witness's kind at variance `at`.
///
/// A `SubtypesOf` kind is ordered by its bound covariantly (`constrain_type_kinds`). A
/// `LosslessSubtypesOf` or `LosslessSupertypesOf` kind is ordered by a lossless edge between its
/// bounds, which an edge to a supertype of the bound need not be (a record with fewer fields), so
/// the bound is invariant. A listed candidate is matched by equality, so it is invariant too. A
/// union or an intersection reports each operand at `at`.
fn kind_occurrences(
    vars: &mut dyn Vars,
    kind: &TypeKind,
    at: Variance,
    f: &mut dyn FnMut(TypeParamId, Variance),
) {
    match kind {
        TypeKind::SubtypesOf(bound) => occurrences(vars, bound, at, f),
        TypeKind::LosslessSubtypesOf(bound) | TypeKind::LosslessSupertypesOf(bound) => {
            occurrences(vars, bound, Variance::Invariant, f)
        }
        TypeKind::Enumerated(candidates) => {
            for candidate in candidates {
                occurrences(vars, candidate, Variance::Invariant, f);
            }
        }
        TypeKind::Union(arms) | TypeKind::Intersection(arms) => {
            for arm in arms {
                kind_occurrences(vars, arm, at, f);
            }
        }
        TypeKind::UIntRanges | TypeKind::Type => {}
    }
}

/// Replace each type parameter in `map` with its output side where it occurs at a positive
/// position and its input side at a negative one, `pol` being `ty`'s own.
///
/// The polarity follows [`occurrences`]: a compute function's domain flips it, and an
/// argument of a nominal type takes its parameter's variance. An equality position keeps
/// it; a parameter occurring there is not bipolar, so its two sides are one type.
fn replace_params(
    vars: &mut dyn Vars,
    ty: &mut Type,
    pol: bool,
    map: &HashMap<TypeParamId, (&Type, &Type)>,
    ids: crate::ccl::Ids,
) {
    match ty {
        Type::Param(p) => {
            if let Some((input, output)) = map.get(&p.id) {
                *ty = if pol {
                    (*output).clone()
                } else {
                    (*input).clone()
                };
            }
        }
        // The argument a family parameter takes is a family, applied here: its body with its
        // binders discharged to this application's terms (`src/ccl/design/nominal-types.md`,
        // "Family parameters"). The terms read the binders around them by name, as
        // [`NominalDecl::instantiate`] reads the type opened.
        Type::FamilyApp(app) if map.contains_key(&app.param.id) => {
            let (input, output) = map[&app.param.id];
            let family = if pol { output } else { input };
            let Type::Family { binders, body } = family else {
                panic!(
                    "family parameter `{}` takes a family as its argument, got {family}",
                    app.param.spelling
                )
            };
            let names: Vec<Name> = binders
                .iter()
                .map(|(n, _)| n.clone().unwrap_or_else(|| Name::fresh("__family_k")))
                .collect();
            let opened = crate::ccl::subst::open_family_body(
                vars,
                binders,
                body,
                |j| crate::ccl::subst::Mapping::Rename(names[j].clone()),
                ids,
            );
            let terms: Vec<Rc<crate::ccl::TypedExpr>> =
                app.args.iter().map(|a| Rc::clone(&a.term)).collect();
            *ty = crate::ccl::subst::discharge_binders(vars, &names, &opened, &terms);
        }
        Type::Fun {
            fun_kind,
            domain,
            codomain,
            ..
        } if !fun_kind.resolved_in(vars).is_data() => {
            replace_params(vars, domain, !pol, map, ids);
            replace_params(vars, codomain, pol, map, ids);
        }
        Type::Nominal(decl, args) => {
            let variances = decl.body().variances.clone();
            for (arg, v) in args.iter_mut().zip(variances) {
                replace_params(vars, arg, v.polarity(pol), map, ids);
            }
            if let Some(instance) =
                decl.substituted(&mut |arg| replace_params(vars, arg, pol, map, ids))
            {
                *decl = instance;
            }
        }
        Type::Split { input, output } => {
            replace_params(vars, input, !pol, map, ids);
            replace_params(vars, output, pol, map, ids);
        }
        _ => ty.walk_children_mut(|child| replace_params(vars, child, pol, map, ids)),
    }
}

/// `ty` with each nominal type it names, at any depth, the instance whose `const` arguments
/// read `consts`'s terms for the parameters `consts` maps. An argument left with no value
/// keeps its term, as `substitute_decl` keeps it, and is reported where its run is created.
fn replace_consts(ty: &mut Type, consts: &HashMap<TypeParamId, ConstTerm>) {
    if let Type::Nominal(decl, _) = ty
        && let Ok(Some(instance)) = decl.substituted_consts(consts)
    {
        *decl = instance;
    }
    ty.walk_children_mut(|child| replace_consts(child, consts));
}

fn collect_decls(ty: &Type, out: &mut Vec<Rc<NominalDecl>>) {
    if let Type::Nominal(decl, _) = ty
        && !out.contains(decl)
    {
        out.push(decl.clone());
    }
    ty.walk_children(|child| collect_decls(child, out));
}

#[cfg(test)]
mod tests {
    use super::*;
    use chl_parser::FileId;

    fn int() -> Type {
        Type::Base(BaseType::Int)
    }

    #[test]
    fn a_constructor_order_lives_as_long_as_its_tags() {
        let span = Span::new(FileId::ROOT, 0, 0);
        let decl = NominalDecl::declared("N".into(), vec![], span, false);
        decl.define(vec![NominalCtor::unwritten(
            "c".into(),
            span,
            vec![(None, int())],
        )])
        .unwrap();
        let tag = decl.tag("c");
        let transported = decl
            .map_declared_types(&mut |ty| {
                *ty = Type::Base(BaseType::String);
                true
            })
            .unwrap();
        let second = transported.tag("c");
        let order = tag.payload_order().unwrap();
        assert!(std::sync::Arc::ptr_eq(
            order,
            second.payload_order().unwrap()
        ));
        let weak = std::sync::Arc::downgrade(order);
        drop(decl);
        drop(transported);
        assert!(weak.upgrade().is_some());
        drop(tag);
        assert!(weak.upgrade().is_some());
        drop(second);
        assert!(weak.upgrade().is_none());
    }

    /// Two instances whose implicit arguments are equal types are one key of a [`DeclMap`],
    /// though each argument's refinement was built on its own, and so prints differently.
    #[test]
    fn term_order_separates_instances_differing_in_a_record_label() {
        use crate::ccl::expr::{Occurrence, RecordEntry, TypedExprNode};
        use crate::ccl::{BinOpKind, CompareKind, Expr, Lit, Name, Refinement};
        let receipt = TypeParam::declared("Receipt");
        let decl = NominalDecl::declared(
            "Order".into(),
            Vec::new(),
            Span::new(FileId::ROOT, 0, 0),
            false,
        );
        decl.set_implicit(vec![receipt.clone()]);
        let refined = |label: &str| {
            let record = Expr::new(TypedExprNode::Record(vec![RecordEntry::new(
                label,
                Occurrence::mint(),
                Expr::lit(Lit::int(1)),
            )]));
            let predicate = Expr::binop(
                Expr::var(Name::elem()),
                BinOpKind::Compare(CompareKind::Equals),
                record,
            );
            Type::refined_one(int(), Refinement::born(Rc::new(predicate)))
        };
        let instance = |argument: Type| {
            decl.substituted(&mut |arg| {
                if *arg == Type::Param(receipt.clone()) {
                    *arg = argument.clone();
                }
            })
            .expect("the argument replaces the parameter")
        };
        let (a, b) = (instance(refined("a")), instance(refined("b")));
        assert_ne!(a, b);
        assert_eq!(a.term_order(&b), std::cmp::Ordering::Less);
        assert_eq!(b.term_order(&a), std::cmp::Ordering::Greater);
        assert_eq!(
            a.term_order(&instance(refined("a"))),
            std::cmp::Ordering::Equal
        );
    }

    #[test]
    fn a_decl_map_finds_an_equal_instance() {
        use crate::ccl::{BinOpKind, CompareKind, Expr, Lit, Name, Refinement};
        let receipt = TypeParam::declared("Receipt");
        let decl = NominalDecl::declared(
            "Order".into(),
            Vec::new(),
            Span::new(FileId::ROOT, 0, 0),
            false,
        );
        decl.set_implicit(vec![receipt.clone()]);
        let positive = || {
            let predicate = Expr::binop(
                Expr::var(Name::elem()),
                BinOpKind::Compare(CompareKind::Greater),
                Expr::lit(Lit::int(0)),
            );
            Type::refined_one(int(), Refinement::born(Rc::new(predicate)))
        };
        let instance = |argument: Type| {
            decl.substituted(&mut |arg| {
                if *arg == Type::Param(receipt.clone()) {
                    *arg = argument.clone();
                }
            })
            .expect("the argument replaces the parameter")
        };
        let (a, b) = (instance(positive()), instance(positive()));
        assert_eq!(a, b);
        assert_ne!(
            format!("{:?}", a.implicit_args()),
            format!("{:?}", b.implicit_args())
        );
        let mut map = DeclMap::default();
        map.insert(a, 1);
        map.insert(Rc::clone(&b), 2);
        assert_eq!(map.len(), 1);
        assert_eq!(map.get(&b), Some(&2));
    }

    /// The variance `define` reads off one constructor whose single parameter has the type
    /// `shape` builds from the declaration's one type parameter.
    fn variance_of(
        solver: &mut Solver,
        mut shape: impl FnMut(&mut Solver, Type) -> Type,
    ) -> Result<Variance, String> {
        let t = TypeParam::declared("T");
        let decl = NominalDecl::declared(
            "N".into(),
            vec![t.clone()],
            Span::new(FileId::ROOT, 0, 0),
            false,
        );
        let ctor = NominalCtor::unwritten(
            "c".into(),
            Span::new(FileId::ROOT, 0, 0),
            vec![(None, shape(solver, Type::Param(t)))],
        );
        decl.define_in(solver, vec![ctor])
            .map_err(|p| p.spelling.to_string())?;
        Ok(decl.body().variances[0])
    }

    #[test]
    fn a_payload_position_is_covariant() {
        let solver = &mut Solver::new();
        assert_eq!(variance_of(solver, |_, t| t), Ok(Variance::Covariant));
        assert_eq!(
            variance_of(solver, |_, t| Type::Tuple(vec![int(), t])),
            Ok(Variance::Covariant)
        );
        assert_eq!(
            variance_of(solver, |_, t| Type::list_of(t)),
            Ok(Variance::Covariant)
        );
    }

    /// A compute function's domain flips, and flips back inside another domain.
    #[test]
    fn a_compute_domain_flips() {
        let solver = &mut Solver::new();
        assert_eq!(
            variance_of(solver, |_, t| Type::fun(t, int())),
            Ok(Variance::Contravariant)
        );
        assert_eq!(
            variance_of(solver, |_, t| Type::fun(Type::fun(t, int()), int())),
            Ok(Variance::Covariant)
        );
    }

    /// A collection's domain is its data, so a parameter there is invariant, where a
    /// compute function's domain would make it contravariant.
    #[test]
    fn a_data_domain_is_invariant() {
        let solver = &mut Solver::new();
        assert_eq!(
            variance_of(solver, |solver, t| Type::full_map_of(solver, t, int())),
            Ok(Variance::Invariant)
        );
    }

    /// A parameter at both polarities is bipolar, and one at an equality position too is
    /// invariant.
    #[test]
    fn two_polarities_join_to_bipolar() {
        let solver = &mut Solver::new();
        assert_eq!(
            variance_of(solver, |_, t| Type::Tuple(vec![
                t.clone(),
                Type::fun(t, int())
            ])),
            Ok(Variance::Bipolar)
        );
        assert_eq!(
            variance_of(solver, |solver, t| Type::Tuple(vec![
                t.clone(),
                Type::full_map_of(solver, t, int())
            ])),
            Ok(Variance::Invariant)
        );
    }

    /// Instantiating reads a bipolar parameter's output side at a positive occurrence and
    /// its input side at a negative one.
    #[test]
    fn instantiating_reads_each_side_where_it_occurs() {
        let solver = &mut Solver::new();
        let t = TypeParam::declared("T");
        let decl = NominalDecl::declared(
            "Cell".into(),
            vec![t.clone()],
            Span::new(FileId::ROOT, 0, 0),
            false,
        );
        decl.define_in(
            solver,
            vec![NominalCtor::unwritten(
                "c".into(),
                Span::new(FileId::ROOT, 0, 0),
                vec![(None, Type::fun(Type::Param(t.clone()), Type::Param(t)))],
            )],
        )
        .expect("`T` is used");
        let (input, output) = (Type::Base(BaseType::Bool), int());
        let arg = split(input.clone(), output.clone());
        assert_eq!(
            decl.instantiate(solver, &decl.body().ctors[0].payload(), &[arg]),
            Type::fun(input, output)
        );
    }

    /// A parameter inside another nominal type takes that type's parameter variance.
    #[test]
    fn a_nested_nominal_type_composes_its_variance() {
        let solver = &mut Solver::new();
        let mut inner = |variance_shape: fn(Type) -> Type| {
            let u = TypeParam::declared("U");
            let decl = NominalDecl::declared(
                "In".into(),
                vec![u.clone()],
                Span::new(FileId::ROOT, 0, 0),
                false,
            );
            decl.define_in(
                solver,
                vec![NominalCtor::unwritten(
                    "c".into(),
                    Span::new(FileId::ROOT, 0, 0),
                    vec![(None, variance_shape(Type::Param(u)))],
                )],
            )
            .expect("U is used");
            decl
        };
        let contra = inner(|u| Type::fun(u, Type::Base(BaseType::Int)));
        assert_eq!(
            variance_of(solver, |_, t| Type::fun(
                Type::Nominal(contra.clone(), vec![t]),
                int()
            )),
            Ok(Variance::Covariant)
        );
    }

    /// The representation drops the refinements the declaration's parameter types carry,
    /// which are untyped, and keeps those inside an argument, which the use typed.
    #[test]
    fn the_representation_keeps_only_its_arguments_refinements() {
        let solver = &mut Solver::new();
        use crate::ccl::{Expr, Refinement, RefinementSet};
        let refine = |base: Type, by: &str| {
            let bool_ty = Type::Base(BaseType::Bool);
            Type::refined(
                base,
                RefinementSet::one(Refinement::born(Rc::new(Expr::var(by).with_ty(bool_ty)))),
            )
        };
        let span = Span::new(FileId::ROOT, 0, 0);
        let t = TypeParam::declared("T");
        let decl = NominalDecl::declared("N".into(), vec![t.clone()], span, false);
        decl.define_in(
            solver,
            vec![NominalCtor::unwritten(
                "c".into(),
                span,
                vec![(None, refine(int(), "declared")), (None, Type::Param(t))],
            )],
        )
        .expect("`c` names `T`");
        let argument = refine(int(), "written");
        assert_eq!(
            decl.representation(solver, std::slice::from_ref(&argument)),
            Type::variant(vec![(
                FieldKey::Name("c".into()),
                Type::Tuple(vec![int(), argument])
            )])
        );
    }

    #[test]
    fn an_unused_parameter_is_refused() {
        let solver = &mut Solver::new();
        assert_eq!(variance_of(solver, |_, _| int()), Err("T".to_string()));
    }
}
