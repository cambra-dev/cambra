//! Traits: what a polymorphic operator requires of its operands, and what that
//! determines about its result.
//!
//! # Vocabulary
//!
//! - A **trait** ([`Trait`]) is a named requirement a *list* of types may satisfy —
//!   `Addable`, `Orderable`. It is **not a type**: nothing here adds a [`Type`]
//!   variant, a lattice point or a subtyping edge, and the type grammar and
//!   `constrain_go`'s rules are untouched.
//! - An **instance** ([`TraitInstance`]) is one row of a trait's table: the types it
//!   accepts, and the types it associates with them — written
//!   `Addable(Int, Int ⇝ Int)`, accepted types then `⇝` then associated ones.
//! - An **associated type** ([`Assoc`]) is a type a trait *names* — `Output`, the type
//!   an arithmetic operator's result takes. A trait associates any number, **including
//!   none**: only a type that *depends* on the types satisfying the trait belongs here,
//!   so `Equatable` associates nothing and its `Bool` rides the operator's signature
//!   instead (`OperatorResult::Fixed`, in `src/ccl/infer/schemes.rs`).
//! - An **obligation** ([`TraitObligation`]) is what one *use* of a trait records: the
//!   demand that some instance fit the type positions at that use — one **operand
//!   position** per argument the trait takes, and one **associated position** per type
//!   it names. `Addable(𝐴, 𝐵 ⇝ 𝑂)` is the shape to picture, though the arity and the
//!   association count are both the trait's. It is a single claim with two halves, and
//!   neither alone is "the obligation": *the operand positions are types some instance
//!   accepts*, **and** *each associated position is what that instance associates*.
//!   Every position is an ordinary inference variable, unrelated to the others.
//! - A **watch** is an obligation's attachment to an operand variable
//!   ([`TraitObligation::watch`]), which is how a bound landing anywhere in the program
//!   reaches it.
//!
//! Every position being an ordinary inference variable — not a marker standing for an
//! unreduced computation — is what lets information flow *backwards* out of an
//! operator's result, and so what lets a function be typechecked without consulting its
//! call sites.
//!
//! # Resolution is incremental
//!
//! An obligation is a monotone fact resolved as the graph fills in, the shape
//! [`FunKindVar`](crate::ccl::ty::FunKindVar) already uses for kinds; no phase runs
//! "once everything is known". Each operand position carries a **candidate set** of
//! instances that only ever shrinks ([`TraitObligation::narrow`]), and each
//! associated type is deposited on its position once every surviving candidate *agrees*
//! on it ([`TraitObligation::try_deposit`]) — agreement, not a lone survivor.
//!
//! Delivery only ever offers one contribution at a time, so it cannot see two
//! requirements that are individually satisfiable and jointly are not.
//! [`resolve_operand_requirements`] is the pass that reads a value's requirements
//! together: an empty intersection is rejected, and a singleton is deposited as an
//! **upper** bound on the operand — the polarity is what keeps that a restatement of
//! the requirement rather than an invented value.
//!
//! Its unit is a [`Place`] — one value, however many variables stand at it — rather
//! than a variable, because a multi-parameter lambda passes its parameters through a
//! tuple and so splits one value's occurrences across several variables. Currying a
//! program must not change what it means.
//!
//! A refinement narrows exactly as its base does: `{𝑇 | 𝑝}` satisfies a trait when `𝑇`
//! does, because satisfaction is judged on each bound contribution as it arrives and
//! peels refinements at that moment — when the base actually exists.
//!
//! # Where to read more
//!
//! `src/ccl/design/type-inference.md`, "Traits" is the design of record, and carries
//! the arguments this module only acts on: why the constraint lattice cannot state an
//! operator's requirement on its own, why the two deposit polarities are not the same
//! move, why the requirement sweep sits between emission and coalesce and runs to a
//! fixpoint, why refinement transparency is permanent rather than a convenience, what
//! the tables hold and what that does *not* say about resolution, how an obligation
//! selects a declared instance, and how a trait's function is typed and dispatched ("Trait
//! functions"). Which operators state which requirement, and which take a fixed result
//! rather than an associated one, is `schemes.rs`'s business, not this module's.

use crate::ccl::Occurrence;
use crate::ccl::infer::solver::Solver;
pub use crate::ccl::ty::OutputRefinement;
use crate::ccl::ty::TraitRequirement;
use std::borrow::Cow;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;
use std::rc::Rc;
use std::sync::atomic::{AtomicU32, Ordering};

use chl_parser::ast::Span;
use smol_str::SmolStr;

use crate::ccl::nominal::NominalDecl;
use crate::ccl::ty::{TypeParam, TypeParamId};
use crate::ccl::{
    ArithmeticKind, BaseType, BinOpKind, CompareKind, FieldKey, InferVar, InferVarId, Name, Type,
    TypedExpr, TypedExprNode, UnaryOpKind, provenance,
};

use super::constrain::{ConstrainCache, ConstrainError, constrain_subtype};
use super::scheme::InstantiationSite;
use crate::ccl::Duplicate;

/// A trait: a named requirement on types, together with any types it associates
/// with them and the functions it declares.
///
/// Every trait is a declaration ([`TraitDecl`]), which lowering builds, `std`'s included: the
/// compiler's traits are `std`'s ([`StdTrait`]). A program's instances of either are its [`InstanceTable`]'s.
///
/// Equality, ordering and hashing are the declaration's, by the module that declares it and
/// its name, and a method's trait ([`Trait::method`]), which no module declares, is equal
/// to no declared trait of its name. `Ord` so a diagnostic can order the requirements it
/// lists; resolution does not depend on it: a candidate set is a set, and the verdict is an
/// intersection.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Trait(Rc<TraitDecl>);

/// A type a trait associates with the types satisfying it — Rust's *associated
/// type*.
///
/// A trait is a requirement, not a function, so an associated type is something it
/// happens to name rather than something it must produce. A trait may associate any
/// number, **including none**: a bare requirement (`Orderable(γ, γ)` on an aggregate's
/// codomain) associates nothing, and saying so is better than manufacturing an
/// output no one reads.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Assoc {
    /// An associated type a declared trait names, `Elem` in `trait Container(C): Elem`.
    Declared(SmolStr),
    /// The function a method call reaches: the method its receiver's type declares, at the
    /// types the call instantiates it ([`Trait::method`]).
    Method,
}

impl Assoc {
    /// An operator trait's `Output`, the type its operator's result takes ([`OUTPUT_ASSOC`]).
    pub fn output() -> Assoc {
        Assoc::Declared(SmolStr::new_static(OUTPUT_ASSOC))
    }

    /// The name a program writes the associated type by.
    pub fn name(&self) -> &str {
        match self {
            Assoc::Declared(name) => name,
            Assoc::Method => "method",
        }
    }
}

impl fmt::Display for Assoc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// A compiler-defined associated type obtained from its operand's structure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StructuralReading {
    CollectionElements,
    PlaceValue,
}

/// A trait's declaration: its operands, its associated types and its functions
/// (`docs/chl-spec.md`, "Trait requirements" and "Declaring a trait").
///
/// Identified by the path of the module that declares it and its name, as a
/// [`NominalDecl`] is: equality, ordering and hashing are by that pair.
pub struct TraitDecl {
    /// The path of the module that declares it: empty for the program's root module, and
    /// `std` for the compiler's.
    pub module: Vec<SmolStr>,
    pub name: SmolStr,
    /// Where the declaration is written, for diagnostics naming it; empty for the compiler's.
    pub span: Span,
    /// The operand types, declared ([`TypeParam::declared`]); a signature names them.
    pub operands: Vec<Rc<TypeParam>>,
    /// The term parameters, each a variable a requirement of the trait names: `x` in
    /// `Read(x)`. Only the compiler's context traits declare one.
    pub term_params: Vec<SmolStr>,
    /// Where an instance of the trait comes from.
    pub supplied_by: Supplier,
    /// The associated types, each with the parameter a signature names it by.
    pub assocs: Vec<(Assoc, Rc<TypeParam>)>,
    /// The bound of each associated type declared with one, `Elements <: 𝐵`, over
    /// `operands` and `assocs`. Every instance's choice of the type is below it, and a
    /// requirement leaving the type unnamed gets a parameter bounded by it
    /// (`docs/chl-spec.md`, "Declaring a trait"). Holes in it are fresh at each use.
    pub assoc_bounds: Vec<(Assoc, Type)>,
    /// The associated types standing for a clause, `Writes <: Effect`, which each
    /// instance's functions decide rather than an instance defining them
    /// (`docs/chl-spec.md`, "Effects in traits"). A signature names each by its parameter.
    pub effect_assocs: Vec<crate::ccl::capabilities::ClauseParam>,
    /// In declaration order.
    pub functions: Vec<TraitFunction>,
    /// What every instance of the trait requires of its operands, over `operands` and
    /// `assocs`: `Equatable(A, B)` for `trait Ordered(A, B) requires Equatable(A, B)`. An
    /// instance is declared only where these hold ([`Trait::requirements_at`]), and a
    /// requirement of the trait states nothing of them (`docs/chl-spec.md`, "Declaring a
    /// trait").
    pub requires: Vec<Rc<TraitRequirement>>,
    /// The requirements the trait's `requires` clause names, over `operands` and `assocs`:
    /// `s` and `Same(A, B)` for `trait Ranked(A, B) requires s: Same(A, B)`. Each instance's
    /// functions read `s` at the instance's types.
    pub named: Vec<(SmolStr, Rc<TraitRequirement>)>,
    /// Which products satisfy the trait when their components do.
    pub products: ProductReading,
    /// A structural rule beside the instance table: collection elements or a place's value.
    pub structural_reading: Option<StructuralReading>,
    /// Whether the trait is a method's ([`Trait::method`]): what a method call requires of
    /// its receiver, which no program names.
    pub method: bool,
    /// Whether the prelude binds this trait under a name that some module of the program
    /// declares itself, so that a diagnostic writes this one by its path, `std::Addable`
    /// (`NominalDecl::prelude_shadowed` for a type).
    pub prelude_shadowed: bool,
}

/// Which products a trait's comparison rule reads: a product satisfies the trait when its
/// components do (`docs/chl-spec.md`, "Equality and order").
///
/// The comparisons have one, being by value, which is what makes the decomposition a reading
/// of the trait rather than a new relation. Arithmetic has none, and neither has a module's
/// trait.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProductReading {
    /// No product satisfies the trait by its components.
    None,
    /// Any product, componentwise: `Equatable`.
    AnyProduct,
    /// A tuple, lexicographically: `Orderable`. A record's fields carry no order.
    ///
    /// Lexicographic is the default order, not the only one: the product partial order, under
    /// which `(a₁, b₁) <= (a₂, b₂)` exactly when `a₁ <= a₂` and `b₁ <= b₂`, is another, and the
    /// motivating case for installing an instance of a trait in a scope over the program's
    /// own (`docs/chl-spec.md`, "Summoning an instance", **\[Open\]**). Under a partial order
    /// `max` and `min` have no element answer for two incomparable elements, so that instance
    /// also tests whether they belong to `Orderable`.
    Tuples,
}

/// Where a requirement of a trait is answered (`docs/chl-spec.md`, "Discharging requirements
/// and effects").
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Supplier {
    /// A compiler predicate over types and clauses: `OrderableIfRequiredBy`.
    Conditional,
    /// Instance search, over the declared instances and the requirements in scope.
    Instances,
    /// A `with begin():` block, to its body: `Transaction`.
    Transaction,
    /// The run of the module: `ObserveWorld` and `ReadCell(x)`.
    Run,
    /// The scope binding the requirement's term argument, to every call inside it:
    /// `Read(x)`.
    Scope,
}

impl TraitDecl {
    fn key(&self) -> (bool, &[SmolStr], &str) {
        (self.method, &self.module, &self.name)
    }
}

impl PartialEq for TraitDecl {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}
impl Eq for TraitDecl {}
impl PartialOrd for TraitDecl {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for TraitDecl {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.key().cmp(&other.key())
    }
}
impl std::hash::Hash for TraitDecl {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}
impl fmt::Debug for TraitDecl {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "trait {}", self.name)
    }
}

/// The path of the module that declares the compiler's traits (`stdlib/src/std.cambra`).
const STD_MODULE: &str = "std";

/// The context traits whose requirements lexical scopes and the run supply.
struct ContextTraits {
    transaction: Trait,
    observe_world: Trait,
    read_cell: Trait,
    read: Trait,
}

thread_local! {
    static PLACE_VALUE: Trait = Trait::compiler(TraitDecl {
        module: vec![SmolStr::new_static(STD_MODULE)],
        name: "__PlaceValue".into(),
        span: Span::new(chl_parser::FileId::ROOT, 0, 0),
        operands: vec![TypeParam::declared("P")],
        term_params: Vec::new(),
        supplied_by: Supplier::Instances,
        effect_assocs: Vec::new(),
        assocs: vec![(Assoc::output(), TypeParam::declared("V"))],
        assoc_bounds: Vec::new(),
        functions: Vec::new(),
        requires: Vec::new(),
        named: Vec::new(),
        products: ProductReading::None,
        structural_reading: Some(StructuralReading::PlaceValue),
        method: false,
        prelude_shadowed: false,
    });
    static CONTEXT_TRAITS: ContextTraits = ContextTraits {
        transaction: context_trait("Transaction", &["R"], &[], Supplier::Transaction),
        observe_world: context_trait("ObserveWorld", &[], &[], Supplier::Run),
        read_cell: context_trait("ReadCell", &[], &["x"], Supplier::Run),
        read: context_trait("Read", &[], &["x"], Supplier::Scope),
    };
}

/// `Iterable`'s function, the collection a loop walks.
pub const ITERABLE_ELEMENTS: &str = "elements";

/// `Iterable`'s associated type, the type of what [`ITERABLE_ELEMENTS`] returns.
pub const ITERABLE_ELEMENTS_ASSOC: &str = "Elements";

/// An operator trait's associated type, the type its operator's result takes.
pub const OUTPUT_ASSOC: &str = "Output";

/// A trait the compiler names: one `std` declares (`stdlib/src/std.cambra`), which an
/// operator, a loop or an aggregate requires. The compiler recognizes each by its path and
/// name ([`Trait::is_std`]), and reaches a program's through its [`InstanceTable`]
/// ([`InstanceTable::std_trait`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum StdTrait {
    /// `+`.
    Addable,
    /// `^+`, which computes what `+` computes on the numeric bases. `std` keeps it private,
    /// so no program names it.
    AddableRefined,
    /// `-`.
    Subtractable,
    /// `*`.
    Multipliable,
    /// `//`.
    Divisible,
    /// `**`.
    Exponentiable,
    /// `==` and `!=`.
    Equatable,
    /// `<`, `<=`, `>`, `>=`, and `max`'s and `min`'s.
    Orderable,
    /// Unary `-`.
    Negatable,
    /// `for x in c` and a comprehension's `for` clause: `elements` is the collection the
    /// loop walks, its `Elements`.
    Iterable,
    /// The common type of all arms of a merge.
    Join,
}

impl StdTrait {
    pub const ALL: [StdTrait; 11] = [
        StdTrait::Addable,
        StdTrait::AddableRefined,
        StdTrait::Subtractable,
        StdTrait::Multipliable,
        StdTrait::Divisible,
        StdTrait::Exponentiable,
        StdTrait::Equatable,
        StdTrait::Orderable,
        StdTrait::Negatable,
        StdTrait::Iterable,
        StdTrait::Join,
    ];

    /// The name `std` declares the trait by.
    pub fn name(self) -> &'static str {
        match self {
            StdTrait::Addable => "Addable",
            StdTrait::AddableRefined => "AddableRefined",
            StdTrait::Subtractable => "Subtractable",
            StdTrait::Multipliable => "Multipliable",
            StdTrait::Divisible => "Divisible",
            StdTrait::Exponentiable => "Exponentiable",
            StdTrait::Equatable => "Equatable",
            StdTrait::Orderable => "Orderable",
            StdTrait::Negatable => "Negatable",
            StdTrait::Iterable => "Iterable",
            StdTrait::Join => "Join",
        }
    }

    /// The trait `std` declares under `name`, if the compiler names it.
    pub fn named(name: &str) -> Option<StdTrait> {
        StdTrait::ALL.into_iter().find(|t| t.name() == name)
    }

    /// What the compiler answers a `@Builtin` trait with beyond its instances: the products
    /// that satisfy it when their components do, and whether a structural collection does
    /// as itself. `None` for a trait the compiler answers by its instances alone, which is
    /// not `@Builtin`.
    pub fn builtin_reading(self) -> Option<(ProductReading, bool)> {
        match self {
            // Comparisons are by value, so a product compares by its components: any product
            // for equality, and a tuple, lexicographically, for order.
            StdTrait::Equatable => Some((ProductReading::AnyProduct, false)),
            StdTrait::Orderable => Some((ProductReading::Tuples, false)),
            // A collection iterates itself, so its `Elements` is the collection.
            StdTrait::Iterable => Some((ProductReading::None, true)),
            StdTrait::Join => Some((ProductReading::None, false)),
            _ => None,
        }
    }

    /// The primitive a `@Builtin` instance of this trait runs for its function `function`
    /// at the base types `bases`, or `None` where the compiler has none.
    pub fn primitive(self, function: &str, bases: &[BaseType]) -> Option<InstanceBody> {
        use BaseType::{Int, String, UInt};
        let numeric = |kind| match bases {
            [Int, Int] | [UInt, UInt] => Some(InstanceBody::Binary(BinOpKind::Arithmetic(kind))),
            _ => None,
        };
        match (self, function) {
            (StdTrait::Addable, "add") => match bases {
                [String, String] => Some(InstanceBody::Binary(BinOpKind::Concat)),
                _ => numeric(ArithmeticKind::Add),
            },
            (StdTrait::Subtractable, "sub") => numeric(ArithmeticKind::Sub),
            (StdTrait::Multipliable, "mul") => numeric(ArithmeticKind::Mul),
            (StdTrait::Divisible, "div") => numeric(ArithmeticKind::FloorDiv),
            (StdTrait::Exponentiable, "pow") => numeric(ArithmeticKind::Pow),
            (StdTrait::Negatable, "neg") => match bases {
                [Int] => Some(InstanceBody::Unary(UnaryOpKind::Neg)),
                _ => None,
            },
            _ => None,
        }
    }
}

/// A trait a call's context supplies through a function type's requirements
/// (`docs/chl-spec.md`, "Discharging requirements and effects").
fn context_trait(
    name: &str,
    type_params: &[&str],
    term_params: &[&str],
    supplied_by: Supplier,
) -> Trait {
    debug_assert!(
        supplied_by != Supplier::Instances,
        "a context trait is supplied by its context"
    );
    Trait::compiler(TraitDecl {
        module: vec![SmolStr::new_static(STD_MODULE)],
        name: name.into(),
        span: Span::new(chl_parser::FileId::ROOT, 0, 0),
        operands: type_params
            .iter()
            .map(|param| TypeParam::declared(*param))
            .collect(),
        term_params: term_params.iter().map(SmolStr::new).collect(),
        supplied_by,
        assocs: Vec::new(),
        assoc_bounds: Vec::new(),
        effect_assocs: Vec::new(),
        functions: Vec::new(),
        requires: Vec::new(),
        named: Vec::new(),
        products: ProductReading::None,
        structural_reading: None,
        method: false,
        prelude_shadowed: false,
    })
}

impl TraitRequirement {
    /// Each alternative is a separate input to the join. The tuple in the
    /// trait's argument list represents the variable number of alternatives.
    pub(in crate::ccl::infer) fn join_alternatives(&self) -> Option<&[Type]> {
        if !self.trait_.is_std(StdTrait::Join) {
            return None;
        }
        let [Type::Tuple(alternatives)] = self.args.as_slice() else {
            unreachable!("a join has one tuple operand");
        };
        Some(alternatives)
    }
}

impl Trait {
    /// A trait a module declares.
    pub fn declared(decl: TraitDecl) -> Trait {
        Trait(Rc::new(decl))
    }

    fn compiler(decl: TraitDecl) -> Trait {
        Trait(Rc::new(decl))
    }

    /// Conditional ordering, answered by its position and effect operands rather than instances.
    pub fn orderable_if_required_by() -> Trait {
        context_trait("OrderableIfRequiredBy", &[], &[], Supplier::Conditional)
    }

    /// Whether this is the trait `std` declares as `trait_` (`stdlib/src/std.cambra`), by
    /// its identity: its module's path and its name.
    pub fn is_std(&self, trait_: StdTrait) -> bool {
        self.is_compiler() && self.name == trait_.name()
    }

    /// The trait a call of the method `name` requires of its receiver
    /// (`src/ccl/design/nominal-types.md`, "Method calls"): `name(Self ⇝ method)`, whose
    /// operand is the receiver's type and whose associated type is the function the call
    /// reaches. Its rows are the types declaring a method `name` that the call can reach,
    /// which only the call knows, so an obligation of it carries them
    /// ([`TraitObligation::new_method`]) and the program's table holds none.
    pub fn method(name: &str) -> Trait {
        Trait(Rc::new(TraitDecl {
            module: Vec::new(),
            name: name.into(),
            span: Span::new(chl_parser::FileId::ROOT, 0, 0),
            operands: vec![TypeParam::declared("Self")],
            term_params: Vec::new(),
            supplied_by: Supplier::Instances,
            assocs: vec![(Assoc::Method, TypeParam::declared("method"))],
            assoc_bounds: Vec::new(),
            effect_assocs: Vec::new(),
            functions: Vec::new(),
            requires: Vec::new(),
            named: Vec::new(),
            products: ProductReading::None,
            structural_reading: None,
            method: true,
            prelude_shadowed: false,
        }))
    }

    /// Whether this is a method's trait ([`Trait::method`]).
    pub fn is_method(&self) -> bool {
        self.0.method
    }

    pub(crate) fn place_value() -> Trait {
        PLACE_VALUE.with(Clone::clone)
    }

    fn reads_places(&self) -> bool {
        self.0.structural_reading == Some(StructuralReading::PlaceValue)
    }

    /// Whether a structural collection satisfies this trait as itself.
    pub fn reads_collections(&self) -> bool {
        self.0.structural_reading == Some(StructuralReading::CollectionElements)
    }

    /// Whether the structural rule admits these operands and associated types.
    /// A collection supplies its own `Elements`; a place supplies its read type as `Output`.
    pub fn structural_rule_admits(&self, args: &[Type], assoc: &[(Assoc, Type)]) -> bool {
        if self.reads_places() {
            let [operand] = args else {
                return false;
            };
            return operand.is_place()
                && assoc.iter().all(|(name, ty)| {
                    *name == Assoc::output()
                        && unify_all(
                            std::slice::from_ref(operand.read_value_type()),
                            std::slice::from_ref(ty),
                        )
                });
        }
        if !self.reads_collections() {
            return false;
        }
        let [operand] = args else {
            return false;
        };
        if !matches!(
            operand.peel_refinements(),
            Type::Param(_) | Type::Fun { .. }
        ) {
            return false;
        }
        assoc
            .iter()
            .filter(|(name, _)| *name == Assoc::Declared(ITERABLE_ELEMENTS_ASSOC.into()))
            .all(|(_, elements)| {
                unify_all(
                    std::slice::from_ref(operand),
                    std::slice::from_ref(elements),
                )
            })
    }

    /// The snapshot of a transaction, which a `with begin():` block supplies to its body.
    pub fn transaction() -> Trait {
        CONTEXT_TRAITS.with(|c| c.transaction.clone())
    }
    /// An input from outside the program, which the run supplies: opening a source, or a
    /// reading.
    pub fn observe_world() -> Trait {
        CONTEXT_TRAITS.with(|c| c.observe_world.clone())
    }
    /// The history of a root cell, which a read of it reads and the run
    /// supplies.
    pub fn read_cell() -> Trait {
        CONTEXT_TRAITS.with(|c| c.read_cell.clone())
    }
    /// A position in the history of an induction variable, which a read of it stands at. The
    /// scope binding the variable supplies one to every call inside it.
    pub fn read() -> Trait {
        CONTEXT_TRAITS.with(|c| c.read.clone())
    }

    /// The context trait a clause names by `name`: `Transaction`, `ObserveWorld`, `ReadCell` or
    /// `Read`.
    pub fn context_named(name: &str) -> Option<Trait> {
        [
            Trait::transaction(),
            Trait::observe_world(),
            Trait::read_cell(),
            Trait::read(),
        ]
        .into_iter()
        .find(|t| t.name == name)
    }

    /// Whether `std` declares this trait, as it declares the compiler's
    /// ([`StdTrait`]).
    pub fn is_compiler(&self) -> bool {
        self.module.len() == 1 && self.module[0] == STD_MODULE
    }

    /// The functions this trait declares, in declaration order.
    pub fn functions(&self) -> &[TraitFunction] {
        &self.0.functions
    }

    /// What this trait requires of every instance, at an instance's `operands` and the
    /// associated types it fixes, `assoc`: `Equatable(T, T)` at `Ordered(T, T)`.
    pub fn requirements_at(
        &self,
        operands: &[Type],
        assoc: &[(Assoc, Type)],
    ) -> Vec<TraitRequirement> {
        debug_assert!(
            self.assocs
                .iter()
                .all(|(name, _)| assoc.iter().any(|(n, _)| n == name)),
            "an instance of `{self}` fixes each associated type its trait declares"
        );
        let at = self.params_at(operands, assoc);
        self.requires
            .iter()
            .map(|r| r.map_types(|t| replace_params(t, &at)))
            .collect()
    }

    /// Each of this trait's own parameters mapped to its type at `operands` and at the
    /// associated types `assoc` names; a parameter `assoc` leaves out is not mapped.
    pub fn params_at(
        &self,
        operands: &[Type],
        assoc: &[(Assoc, Type)],
    ) -> HashMap<TypeParamId, Type> {
        assert_eq!(
            operands.len(),
            self.operands.len(),
            "`{self}` is over {} operand(s); its parameters are mapped at as many types",
            self.operands.len()
        );
        debug_assert!(
            assoc
                .iter()
                .all(|(name, _)| self.assocs.iter().any(|(n, _)| n == name)),
            "`{self}` declares each associated type its parameters are mapped at"
        );
        let mut at: HashMap<TypeParamId, Type> = self
            .operands
            .iter()
            .zip(operands)
            .map(|(p, t)| (p.id, t.clone()))
            .collect();
        for (name, p) in &self.assocs {
            if let Some((_, t)) = assoc.iter().find(|(n, _)| n == name) {
                at.insert(p.id, t.clone());
            }
        }
        at
    }

    /// The function this trait declares by `name`.
    pub fn function(&self, name: &str) -> Option<&TraitFunction> {
        self.functions().iter().find(|f| f.name == name)
    }

    /// How many types this trait is over.
    pub fn arity(&self) -> usize {
        self.operands.len()
    }

    /// The types this trait associates, by name. Empty for a pure requirement.
    pub fn assocs(&self) -> Vec<Assoc> {
        self.assocs.iter().map(|(a, _)| a.clone()).collect()
    }

    /// The associated type this trait names `name`.
    pub fn assoc_named(&self, name: &str) -> Option<Assoc> {
        self.assocs().into_iter().find(|a| a.name() == name)
    }

    /// The bound the associated type `name` is declared with, if it has one, over the
    /// trait's own operand and associated parameters ([`TraitDecl::assoc_bounds`]).
    pub fn assoc_bound(&self, name: &Assoc) -> Option<&Type> {
        self.assoc_bounds
            .iter()
            .find(|(a, _)| a == name)
            .map(|(_, b)| b)
    }

    /// Whether no associated type of this trait has a bound.
    pub fn assoc_bounds_empty(&self) -> bool {
        self.assoc_bounds.is_empty()
    }

    /// Associated types whose values the trait's declared bounds constrain or read.
    pub(crate) fn assocs_in_bounds(&self) -> impl Iterator<Item = &Assoc> {
        self.assocs.iter().filter_map(|(name, param)| {
            self.assoc_bounds
                .iter()
                .any(|(bounded, bound)| {
                    bounded == name
                        || bound.holds_type(&|ty| {
                            ty.applied_parameter()
                                .is_some_and(|(p, _)| p.id == param.id)
                        })
                })
                .then_some(name)
        })
    }

    /// The parameters the trait's operands are named by in its own types.
    pub fn operand_params(&self) -> &[Rc<TypeParam>] {
        &self.operands
    }

    /// The parameter the associated type `name` is named by in the trait's own types.
    pub fn assoc_param(&self, name: &Assoc) -> Option<&Rc<TypeParam>> {
        self.assocs.iter().find(|(a, _)| a == name).map(|(_, p)| p)
    }

    /// Whether some product satisfies this trait when its components do
    /// ([`TraitDecl::products`]).
    pub fn is_structural(&self) -> bool {
        self.products != ProductReading::None
    }

    /// Whether this trait's comparison rule reads `product`: any product for `Equatable`, and
    /// only a tuple for `Orderable` ([`ProductReading`]).
    pub fn admits_product(&self, product: &Type) -> bool {
        match self.products {
            ProductReading::None => false,
            ProductReading::AnyProduct => true,
            ProductReading::Tuples => matches!(product.former(), Type::Tuple(_)),
        }
    }

    /// A variant compares by its tag and its payload. It has no order.
    pub fn admits_variant(&self) -> bool {
        self.is_std(StdTrait::Equatable)
    }

    /// The trait's name, for diagnostics.
    pub fn name(&self) -> &str {
        &self.0.name
    }
}

impl std::ops::Deref for Trait {
    type Target = TraitDecl;
    fn deref(&self) -> &TraitDecl {
        &self.0
    }
}

impl fmt::Debug for Trait {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

impl fmt::Display for Trait {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.prelude_shadowed {
            write!(f, "{}::", self.module.join("::"))?;
        }
        f.write_str(self.name())
    }
}

/// What an instance accepts at one operand position: the **head** of the types it matches,
/// with refinements peeled.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum InstanceHead {
    /// One base type.
    Base(BaseType),
    /// A nominal type, at any arguments: what an instance's pattern states below it is read
    /// at argument positions ([`TraitObligation::expand`]).
    Nominal(Rc<NominalDecl>),
    /// A type variable standing as the whole operand, which accepts any type there.
    Any,
}

impl InstanceHead {
    /// The head of an instance's pattern at an operand: a base type, a nominal type, or a
    /// type variable.
    pub fn of_pattern(pattern: &Type) -> InstanceHead {
        match pattern {
            Type::Base(b) => InstanceHead::Base(b.clone()),
            Type::Nominal(decl, _) => InstanceHead::Nominal(Rc::clone(decl)),
            Type::Param(_) => InstanceHead::Any,
            other => unreachable!(
                "an instance's operand is a base type, a nominal type or a type variable, got \
                 {other}"
            ),
        }
    }

    /// The base this head is, if it is one.
    pub fn base(&self) -> Option<&BaseType> {
        match self {
            InstanceHead::Base(b) => Some(b),
            InstanceHead::Nominal(_) | InstanceHead::Any => None,
        }
    }

    /// Whether this head admits a contribution of head `other`.
    pub fn admits(&self, other: &InstanceHead) -> bool {
        matches!(self, InstanceHead::Any) || self == other
    }

    /// The head as a type, for a diagnostic listing what a position accepts: a nominal type
    /// is applied to `_`s, and a variable is `_`.
    pub fn as_type(&self) -> Type {
        match self {
            InstanceHead::Base(b) => Type::Base(b.clone()),
            InstanceHead::Nominal(decl) => Type::Nominal(
                Rc::clone(decl),
                decl.params().iter().map(|_| Type::Hole).collect(),
            ),
            InstanceHead::Any => Type::Hole,
        }
    }
}

impl fmt::Display for InstanceHead {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.as_type())
    }
}

/// One instance of a trait: the types it accepts, what it associates with them, what it
/// requires of them, and the function it supplies for each of its trait's functions
/// (`docs/chl-spec.md`, "Declaring an instance").
///
/// The compiler's and a module's are the same data, and lowering builds both. An instance's
/// functions are primitives where it is `@Builtin`, one of `std`'s over base types, and the
/// bindings of its `def`s otherwise ([`TraitInstance::binds_functions`]).
#[derive(Debug)]
pub struct TraitInstance {
    /// The head's type variables, `T` in `Bag(T)`, declared ([`TypeParam::declared`]).
    pub params: Vec<Rc<TypeParam>>,
    /// The operand types the head names, over `params`: each a **pattern**, built from base
    /// types and nominal types applied to patterns or to the variables.
    pub operands: Vec<Type>,
    /// Each operand's head, positionally ([`InstanceHead::of_pattern`]).
    pub heads: Vec<InstanceHead>,
    /// The associated types the instance fixes, over `params`.
    pub assoc: Vec<(Assoc, Type)>,
    /// What the instance requires of its type variables, over `params`: it answers only
    /// where these hold.
    pub requires: Vec<Rc<TraitRequirement>>,
    /// The bounds the instance's `requires` clause states on the associated types of the
    /// requirements it names, each a parameter among `params` with its bound over `params`,
    /// `m::Output <: Int`: it answers only where each type is below its bound.
    pub bounds: Vec<(Rc<TypeParam>, Type)>,
    /// How it implements each of its trait's functions, by the function's name.
    pub functions: Vec<(SmolStr, Implementation)>,
    /// Each of the trait's associated effect types at this instance, by the trait's
    /// parameter for it: what this instance's functions cause beyond what their signatures
    /// list, which inference collects on one variable per entry
    /// (`docs/chl-spec.md`, "Effects in traits").
    pub effect_assocs: Vec<(TypeParamId, crate::ccl::capabilities::ClauseParam)>,
    /// Where a module declares it, `std`'s included; `None` for a row inference builds, as a
    /// method call's ([`TraitObligation::new_method`]).
    pub declared: Option<DeclaredAt>,
}

/// Where a module declares an instance, for diagnostics.
#[derive(Debug)]
pub struct DeclaredAt {
    /// The path of the module that declares it: empty for the program's root module.
    pub module: Vec<SmolStr>,
    /// The instance's head as its `instance` writes it, `Area(Circle)`.
    pub head: String,
    /// The instance's head.
    pub span: Span,
}

impl TraitInstance {
    /// Whether a matching head needs no type arguments or further judgments.
    fn is_unconditional(&self) -> bool {
        self.params.is_empty() && self.requires.is_empty() && self.bounds.is_empty()
    }

    /// The accepted heads, positionally.
    pub fn heads(&self) -> &[InstanceHead] {
        &self.heads
    }

    /// The type this instance associates with `name`, if any, over its type variables.
    pub fn assoc_ty(&self, name: &Assoc) -> Option<Type> {
        self.assoc
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, t)| t.clone())
    }

    /// Whether `def`s implement this instance's functions, which a call of one becomes a use
    /// of, rather than primitives the compiler runs (`@Builtin`). An instance of a trait that
    /// declares no function has neither.
    pub fn binds_functions(&self) -> bool {
        self.functions
            .iter()
            .any(|(_, f)| matches!(f, Implementation::Binding(_)))
    }

    /// Whether every operand of the head is a base type, so the instance states everything at
    /// its operands.
    fn is_over_bases(&self) -> bool {
        self.heads
            .iter()
            .all(|h| matches!(h, InstanceHead::Base(_)))
    }

    /// Whether the types this instance states depend on its head's type variables, so that
    /// what it associates is known only at the types an obligation's operands have.
    fn has_type_variables(&self) -> bool {
        !self.params.is_empty()
    }

    fn repeats_parameter(&self) -> bool {
        fn repeated(ty: &Type, seen: &mut Vec<TypeParamId>) -> bool {
            match ty {
                Type::Param(param) if seen.contains(&param.id) => true,
                Type::Param(param) => {
                    seen.push(param.id);
                    false
                }
                Type::Nominal(_, args) => args.iter().any(|arg| repeated(arg, seen)),
                _ => false,
            }
        }
        let mut seen = Vec::new();
        self.has_type_variables() && self.operands.iter().any(|ty| repeated(ty, &mut seen))
    }

    /// The first operand whose head parameter has already been bound to a different type.
    /// Delivery checks base and nominal heads separately. A path outside the matching
    /// nominal constructor supplies no binding for a parameter below it.
    fn conflicting_parameter(&self, solver: &mut Solver, operands: &[Type]) -> Option<usize> {
        fn consistent(
            solver: &mut Solver,
            pattern: &Type,
            ty: &Type,
            seen: &mut HashMap<TypeParamId, Type>,
        ) -> bool {
            match (pattern, ty.peel_refinements()) {
                (Type::Param(_), ty) => match_pattern(solver, pattern, ty, seen),
                (Type::Nominal(decl, patterns), Type::Nominal(actual, args)) if decl == actual => {
                    patterns
                        .iter()
                        .zip(args)
                        .all(|(p, a)| consistent(solver, p, a, seen))
                }
                _ => true,
            }
        }
        let mut seen = HashMap::new();
        self.operands
            .iter()
            .zip(operands)
            .position(|(p, a)| !consistent(solver, p, a, &mut seen))
    }

    /// Whether this instance accepts `ty` at operand position `pos`, judged on `ty`'s head
    /// as [`offered`] reads it.
    pub fn accepts(&self, pos: u8, ty: &Type) -> bool {
        match self.heads.get(pos as usize) {
            Some(InstanceHead::Any) => true,
            Some(head) => offered_head(ty).as_ref() == Some(head),
            None => false,
        }
    }

    /// Whether this instance accepts any type at operand position `pos`.
    pub fn accepts_anything_at(&self, pos: u8) -> bool {
        matches!(self.heads.get(pos as usize), Some(InstanceHead::Any))
    }

    /// Whether this instance accepts `operands`, the types at every operand position: each
    /// matches the head's pattern there, with each type variable standing for one type
    /// throughout.
    pub fn matches(&self, solver: &mut Solver, operands: &[Type]) -> bool {
        self.bind(solver, operands).is_some()
    }

    /// What each of the head's type variables stands for where the head matches `operands`,
    /// or `None` where it does not ([`matches`](Self::matches)).
    pub fn bind(
        &self,
        solver: &mut Solver,
        operands: &[Type],
    ) -> Option<HashMap<TypeParamId, Type>> {
        let mut bound = HashMap::new();
        (self.operands.len() == operands.len()
            && self
                .operands
                .iter()
                .zip(operands)
                .all(|(pattern, ty)| match_pattern(solver, pattern, ty, &mut bound)))
        .then_some(bound)
    }

    /// What this instance's head states at `path`: an operand position, then the argument
    /// indices into the nominal types along the way.
    fn pattern_at(&self, path: &[u8]) -> PatternAt {
        let Some((first, rest)) = path.split_first() else {
            return PatternAt::Absent;
        };
        let Some(mut at) = self.operands.get(*first as usize) else {
            return PatternAt::Absent;
        };
        for i in rest {
            match at {
                Type::Nominal(_, args) => match args.get(*i as usize) {
                    Some(arg) => at = arg,
                    None => return PatternAt::Absent,
                },
                Type::Param(_) => return PatternAt::Any,
                _ => return PatternAt::Absent,
            }
        }
        match at {
            Type::Param(_) => PatternAt::Any,
            Type::Base(b) => PatternAt::Head(InstanceHead::Base(b.clone())),
            Type::Nominal(decl, _) => PatternAt::Head(InstanceHead::Nominal(Rc::clone(decl))),
            _ => PatternAt::Absent,
        }
    }

    /// Whether this instance's head admits `head` at `path`: it states that head there, or
    /// a type variable at or above it.
    fn admits_at(&self, path: &[u8], head: &InstanceHead) -> bool {
        match self.pattern_at(path) {
            PatternAt::Head(h) => h == *head,
            PatternAt::Any => true,
            PatternAt::Absent => false,
        }
    }

    /// The type this instance accepts at operand position `pos`, for a diagnostic: the
    /// head's pattern with each variable `_`.
    pub fn accepted_type(&self, pos: u8) -> Option<Type> {
        self.operands.get(pos as usize).map(|t| {
            let holes: HashMap<TypeParamId, Type> =
                self.params.iter().map(|p| (p.id, Type::Hole)).collect();
            replace_params(t, &holes)
        })
    }

    /// Whether this instance supplies the primitive operation in a result refinement.
    pub(super) fn primitive_refinement(
        &self,
        trait_: &Trait,
        template: crate::ccl::RefinementTemplate,
    ) -> bool {
        let [function] = trait_.functions() else {
            return trait_.is_std(StdTrait::AddableRefined);
        };
        match (self.implementation(&function.name), template) {
            (
                Some(Implementation::Primitive(InstanceBody::Binary(a))),
                crate::ccl::RefinementTemplate::BinOp(b),
            ) => *a == b.unrefined(),
            (
                Some(Implementation::Primitive(InstanceBody::Unary(a))),
                crate::ccl::RefinementTemplate::UnaryOp(b),
            ) => *a == b.unrefined(),
            _ => false,
        }
    }

    /// How this instance implements its trait's function `name`.
    pub fn implementation(&self, name: &str) -> Option<&Implementation> {
        self.functions
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, implementation)| implementation)
    }
}

/// How an instance implements one of its trait's functions.
#[derive(Debug, Clone)]
pub enum Implementation {
    /// The function an instance's `def` binds, where its `instance` stands.
    Binding(Name),
    /// A compiler instance's primitive operation.
    Primitive(InstanceBody),
}

/// The primitive operation a compiler instance's function runs: `Addable`'s `add` is `Add`
/// at `Int` and `Concat` at `String`.
#[derive(Debug, Clone, Copy)]
pub enum InstanceBody {
    /// Over the function's two parameters.
    Binary(BinOpKind),
    /// Over its one parameter.
    Unary(UnaryOpKind),
}

impl InstanceBody {
    /// The function as a term of `ty`, the type its call resolved to: `𝐴 ⇒ 𝑂` for one
    /// parameter, `(𝐴, 𝐵) ⇒ 𝑂` for two, the primitive reading its parameters by name.
    pub fn build(&self, solver: &mut Solver, ty: &Type) -> TypedExpr {
        let Type::Fun {
            domain, codomain, ..
        } = ty.peel_refinements()
        else {
            panic!("a trait function resolves to a function type, got {ty}");
        };
        let domain = (**domain).clone();
        let codomain = (**codomain).clone();
        let read = |name: &Name, ty: &Type| TypedExpr::var(name.clone()).with_ty(ty.clone());
        match (
            self,
            crate::ccl::ccl_utils::strip_refinements_in(solver, &domain),
        ) {
            (InstanceBody::Binary(op), Type::Tuple(parts)) => {
                let [left, right]: [Type; 2] = parts
                    .try_into()
                    .unwrap_or_else(|_| panic!("`{op:?}` is over two operands"));
                let names = [Name::fresh("__op"), Name::fresh("__op")];
                let body = TypedExpr::new(TypedExprNode::BinOp {
                    left: Box::new(read(&names[0], &left)),
                    op: *op,
                    right: Box::new(read(&names[1], &right)),
                    obligation: crate::ccl::expr::CallObligation::default(),
                })
                .with_ty(codomain);
                let params = names
                    .into_iter()
                    .zip([left, right])
                    .map(|(name, part)| {
                        let mut param =
                            crate::ccl::TypedBinding::new_unannotated(name, Occurrence::mint());
                        param.ty = part;
                        param
                    })
                    .collect();
                TypedExpr::lambda_of(params, body).with_ty(ty.clone())
            }
            (InstanceBody::Unary(op), _) => {
                let param = Name::fresh("__op");
                let body = TypedExpr::new(TypedExprNode::UnaryOp(
                    *op,
                    Box::new(read(&param, &domain)),
                    crate::ccl::expr::CallObligation::default(),
                ))
                .with_ty(codomain);
                TypedExpr::lambda(param, Occurrence::mint(), domain, body).with_ty(ty.clone())
            }
            (InstanceBody::Binary(op), other) => {
                panic!("`{op:?}` is over a pair of operands, got {other}")
            }
        }
    }
}

/// What an instance's head states at one place inside an operand.
enum PatternAt {
    /// A base or a nominal type, which a contribution's head must be.
    Head(InstanceHead),
    /// A type variable, at or above the place, which admits anything.
    Any,
    /// Nothing: the head has no such place.
    Absent,
}

/// Whether `ty` matches `pattern`, binding each of the pattern's type variables in `bound`
/// to the type it stands for, refinements peeled.
fn match_pattern(
    solver: &mut Solver,
    pattern: &Type,
    ty: &Type,
    bound: &mut HashMap<TypeParamId, Type>,
) -> bool {
    let ty = ty.peel_refinements();
    match pattern {
        Type::Param(p) => {
            let stated = crate::ccl::ccl_utils::strip_refinements_in(solver, ty);
            match bound.get(&p.id) {
                Some(b) => *b == stated,
                None => {
                    bound.insert(p.id, stated);
                    true
                }
            }
        }
        Type::Base(b) => offered_base(ty) == Some(b),
        Type::Nominal(decl, pargs) => match ty {
            Type::Nominal(other, args) if other == decl && args.len() == pargs.len() => pargs
                .iter()
                .zip(args)
                .all(|(p, a)| match_pattern(solver, p, a, bound)),
            _ => false,
        },
        _ => false,
    }
}

/// Whether two lists of types unify, reading every type parameter in either as a variable:
/// whether some types are an instance of both. Two instance heads overlap exactly when they
/// unify, and a requirement can be satisfied by an instance exactly when they do.
pub fn unify_all(a: &[Type], b: &[Type]) -> bool {
    unifier(a, b).is_some()
}

/// The most general substitution under which `a` and `b` are equal ([`unify_all`]), applied by
/// [`apply_unifier`]: what an instance's head variables stand for at a requirement's operands.
pub fn unifier(a: &[Type], b: &[Type]) -> Option<HashMap<TypeParamId, Type>> {
    fn walk<'t>(ty: &'t Type, subst: &'t HashMap<TypeParamId, Type>) -> &'t Type {
        let mut ty = ty.peel_refinements();
        while let Type::Param(p) = ty {
            match subst.get(&p.id) {
                Some(next) => ty = next.peel_refinements(),
                None => break,
            }
        }
        ty
    }
    fn occurs(id: TypeParamId, ty: &Type, subst: &HashMap<TypeParamId, Type>) -> bool {
        let ty = walk(ty, subst);
        if let Type::Param(p) = ty {
            return p.id == id;
        }
        ty.any_child(|c| occurs(id, c, subst))
    }
    fn unify(a: &Type, b: &Type, subst: &mut HashMap<TypeParamId, Type>) -> bool {
        let (a, b) = (walk(a, subst).clone(), walk(b, subst).clone());
        match (&a, &b) {
            (Type::Param(p), Type::Param(q)) if p.id == q.id => true,
            (Type::Param(p), other) | (other, Type::Param(p)) => {
                if occurs(p.id, other, subst) {
                    return false;
                }
                subst.insert(p.id, other.clone());
                true
            }
            (Type::Nominal(d, xs), Type::Nominal(e, ys)) => {
                d == e && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| unify(x, y, subst))
            }
            _ => a == b,
        }
    }
    let mut subst = HashMap::new();
    (a.len() == b.len() && a.iter().zip(b).all(|(x, y)| unify(x, y, &mut subst))).then_some(subst)
}

/// `ty` with each type parameter `subst` binds replaced by what it stands for, through any
/// chain of others ([`unifier`]). The occurs check there keeps every chain finite.
pub fn apply_unifier(ty: &Type, subst: &HashMap<TypeParamId, Type>) -> Type {
    if let Type::Param(p) = ty
        && let Some(to) = subst.get(&p.id)
    {
        return apply_unifier(to, subst);
    }
    let mut out = ty.clone();
    out.walk_children_mut(|c| *c = apply_unifier(c, subst));
    out
}

/// Whether values of `ty` satisfy the comparison trait `trait_`, `Equatable` or `Orderable`,
/// where `requires` holds (`docs/chl-spec.md`, "Equality and order"): a base type by the
/// compiler's instances, a product by its components, a nominal type by an instance of
/// `instances` and that instance's conditions, and a type variable by a requirement.
///
/// A product compares by its components where the trait's comparison rule reads it
/// ([`Trait::admits_product`]), so a record is `Equatable` by its fields and never
/// `Orderable`: a record has no order of its own. The order a nominal type's declaration
/// writes for a record it writes is checked where the type's instance is declared, against
/// that declaration.
pub fn compares_by_value(
    solver: &mut Solver,
    trait_: &Trait,
    ty: &Type,
    requires: &[Rc<TraitRequirement>],
    instances: &InstanceTable,
) -> bool {
    compares_by_value_given(solver, trait_, ty, instances, &mut |tr, p| {
        requires
            .iter()
            .any(|r| r.trait_ == *tr && r.args == [p.clone(), p.clone()])
    })
}

/// Read a comparison by value, delegating its requirements on type parameters
/// to the enclosing declaration.
pub(crate) fn compares_by_value_given(
    solver: &mut Solver,
    trait_: &Trait,
    ty: &Type,
    instances: &InstanceTable,
    parameter: &mut impl FnMut(&Trait, &Type) -> bool,
) -> bool {
    compares_by_value_using(solver, trait_, ty, instances, parameter, &|_| true)
}

/// The types for which a comparison must hold. A witness can stand for
/// any candidate of its kind. Dense ranges compare as UInt, and a keyed
/// collection uses the order of its key bound.
pub(in crate::ccl::infer) fn comparison_key_types<'a>(
    ty: &'a Type,
    witnesses: &crate::ccl::ty::WitnessContext,
) -> Option<Cow<'a, [Type]>> {
    use crate::ccl::ty::TypeKind;
    match super::constrain::witness_range(ty.peel_refinements(), witnesses) {
        Some(TypeKind::UIntRanges) => Some(Cow::Owned(vec![Type::Base(BaseType::UInt)])),
        Some(TypeKind::Enumerated(types)) if !types.is_empty() => Some(Cow::Owned(types)),
        Some(TypeKind::SubtypesOf(key)) => Some(Cow::Owned(vec![*key])),
        Some(_) => None,
        None => Some(Cow::Borrowed(std::slice::from_ref(ty))),
    }
}

/// Read orderable key candidates whose types are independent of live inference state.
pub(in crate::ccl::infer) fn exact_comparison_key_types(
    solver: &Solver,
    ty: &Type,
    witnesses: &crate::ccl::ty::WitnessContext,
) -> Option<Vec<Type>> {
    let read = |ty: &Type| {
        let types = comparison_key_types(ty, witnesses)?;
        types
            .iter()
            .all(super::generalize::closed_witness)
            .then(|| types.into_owned())
    };
    match ty {
        Type::Infer(variable) => super::compact::exact_bound(solver, variable, read),
        ty => read(ty),
    }
}

/// A comparison that follows from known instance heads and their proven
/// conditions. A row's associated-type bounds need their own judgment.
pub(crate) fn entails_value_comparison(
    solver: &mut Solver,
    trait_: &Trait,
    ty: &Type,
    requires: &[Rc<TraitRequirement>],
    instances: &InstanceTable,
) -> bool {
    compares_by_value_using(
        solver,
        trait_,
        ty,
        instances,
        &mut |tr, p| {
            requires
                .iter()
                .any(|r| r.trait_ == *tr && r.args == [p.clone(), p.clone()])
        },
        &|row| row.bounds.is_empty(),
    )
}

/// [`compares_by_value_given`], reading only the instances `allowed` admits.
fn compares_by_value_using(
    solver: &mut Solver,
    trait_: &Trait,
    ty: &Type,
    instances: &InstanceTable,
    parameter: &mut impl FnMut(&Trait, &Type) -> bool,
    allowed: &impl Fn(&TraitInstance) -> bool,
) -> bool {
    let ty = crate::ccl::ccl_utils::strip_refinements_in(solver, ty);
    let pair = [ty.clone(), ty.clone()];
    let mut each =
        |t: &Type| compares_by_value_using(solver, trait_, t, instances, parameter, allowed);
    match &ty {
        Type::Tuple(_) | Type::Record(_) if !trait_.admits_product(&ty) => false,
        Type::Tuple(elems) => elems.iter().all(each),
        Type::Record(fields) => fields.iter().all(|(_, t)| each(t)),
        Type::Variant(arms, _) => trait_.admits_variant() && arms.iter().all(|(_, t)| each(t)),
        Type::Param(_) => parameter(trait_, &ty),
        _ => instances.instances(trait_).iter().any(|i| {
            allowed(i)
                && i.bind(solver, &pair).is_some_and(|bound| {
                    i.requires.iter().all(|r| {
                        let r = r.map_types(|t| replace_params(t, &bound));
                        r.args.first().is_some_and(|t| {
                            r.args.iter().all(|a| a == t)
                                && compares_by_value_using(
                                    solver, &r.trait_, t, instances, parameter, allowed,
                                )
                        })
                    })
                })
        }),
    }
}

/// The trait an operator requires of its operands and the function of it the operator calls
/// (`docs/chl-spec.md`, "Trait requirements"): `a + b` is `summon(Addable(_, _))::add(a, b)`.
#[derive(Debug, Clone)]
pub struct OperatorCall {
    pub trait_: Trait,
}

impl OperatorCall {
    fn new(trait_: Trait) -> OperatorCall {
        OperatorCall { trait_ }
    }

    /// The function called, the one its trait declares, or `None` for a comparison, which
    /// compares by value whichever instance answers, and for `^+`, whose trait declares none.
    pub fn function(&self) -> Option<&SmolStr> {
        let functions = self.trait_.functions();
        debug_assert!(
            functions.len() <= 1,
            "an operator calls the one function its trait declares"
        );
        functions.first().map(|f| &f.name)
    }

    /// The trait a binary operator requires, or `None` for one with a fixed signature, a
    /// boolean connective or `++`.
    ///
    /// A `^` sibling makes its operator's call, except `^+`, whose trait is
    /// `AddableRefined`.
    pub fn trait_of_binop(op: BinOpKind) -> Option<StdTrait> {
        if op == BinOpKind::Arithmetic(ArithmeticKind::AddRefined) {
            return Some(StdTrait::AddableRefined);
        }
        Some(match op.unrefined() {
            BinOpKind::Arithmetic(kind) => match kind {
                ArithmeticKind::Add => StdTrait::Addable,
                ArithmeticKind::Sub => StdTrait::Subtractable,
                ArithmeticKind::Mul => StdTrait::Multipliable,
                ArithmeticKind::FloorDiv => StdTrait::Divisible,
                ArithmeticKind::Pow => StdTrait::Exponentiable,
                refined => unreachable!("`unrefined` answers no `{refined:?}`"),
            },
            BinOpKind::Compare(CompareKind::Equals | CompareKind::NotEquals) => StdTrait::Equatable,
            BinOpKind::Compare(_) => StdTrait::Orderable,
            BinOpKind::BoolLogic(_) | BinOpKind::Concat => return None,
        })
    }

    /// The call a binary operator makes in a program whose table is `table`, or `None` for
    /// one with a fixed signature, a boolean connective or `++`.
    pub fn of_binop(op: BinOpKind, table: &InstanceTable) -> Option<OperatorCall> {
        Self::trait_of_binop(op).map(|t| OperatorCall::new(table.std_trait(t)))
    }

    /// The call a unary operator makes in a program whose table is `table`, or `None` for
    /// `not`, whose signature is fixed.
    pub fn of_unary(op: UnaryOpKind, table: &InstanceTable) -> Option<OperatorCall> {
        match op {
            UnaryOpKind::Neg => Some(OperatorCall::new(table.std_trait(StdTrait::Negatable))),
            UnaryOpKind::Not | UnaryOpKind::NotRefined => None,
        }
    }
}

/// A function a trait declares: what a call of it is typed by, before any instance is
/// chosen (`src/ccl/design/type-inference.md`, "Trait functions").
#[derive(Debug, Clone)]
pub struct TraitFunction {
    pub name: SmolStr,
    /// The function's type.
    pub signature: Signature,
}

/// A trait function's type, before any instance is chosen: a function type over the trait's
/// operands and associated types and the function's own type parameters, which each call
/// opens afresh.
#[derive(Debug, Clone)]
pub struct Signature {
    /// The function's own type parameters, `R` in `def fold(R, self: C, …)`.
    pub params: Vec<Rc<TypeParam>>,
    /// Each value parameter's type, `self`'s first.
    pub inputs: Vec<Type>,
    pub output: Type,
    /// What the function requires, checked at each call's types.
    pub requires: Vec<Rc<TraitRequirement>>,
    /// What a call requires of its context and causes, as the signature's clauses state
    /// them: written, and exact (`docs/chl-spec.md`, "Effects in traits").
    pub capabilities: crate::ccl::capabilities::Capabilities,
}

/// `std::txn`'s `Realm` trait and its default realm (`stdlib/src/std/txn.cambra`).
#[derive(Debug, Clone)]
struct StdRealms {
    trait_: Trait,
    default: Type,
}

/// A program's instances, which its modules declare, `std`'s among them, and the traits `std`
/// declares that the compiler names ([`StdTrait`]).
///
/// Inference reads it wherever an obligation is minted.
#[derive(Debug, Clone, Default)]
pub struct InstanceTable {
    instances: Vec<(Trait, Rc<TraitInstance>)>,
    /// The traits `std` declares that the compiler names, once `std` has lowered.
    std_traits: HashMap<StdTrait, Trait>,
    /// `std::txn`'s `Realm` trait and its default realm, once `std::txn` has lowered.
    realms: Option<StdRealms>,
    /// The path of the module each run copies, by its run path: where a definition a run
    /// holds is declared, which a diagnostic compares with an instance's module
    /// ([`DeclaredAt::module`]).
    run_modules: HashMap<crate::ccl::RunPath, Vec<SmolStr>>,
    /// The binding of a declared instance's function that each copy of it renames, by the
    /// copy's binder. Every run or import of a module binds its own copy of the module's
    /// instances' functions (`src/ccl/design/type-inference.md`, "Every binder is bound in one
    /// place").
    copies: HashMap<Name, Name>,
}

/// The type of a function over `inputs`, as a `def` over them lowers: a function of the one
/// input, or of the parameter list of any other number, its domain the tuple of several or the
/// unit for none ([`Type::fun_of_params`]).
pub fn function_over(inputs: &[Type], output: Type) -> Type {
    let (binder, domain) = match inputs {
        [one] => (crate::ccl::FunBinder::None, one.clone()),
        [] => (
            crate::ccl::FunBinder::Parameters(Vec::new()),
            Type::Base(BaseType::Unit),
        ),
        several => (
            crate::ccl::FunBinder::Parameters(vec![None; several.len()]),
            Type::tuple(several.to_vec()),
        ),
    };
    let Type::Fun {
        fun_kind,
        domain,
        codomain,
        capabilities,
        ..
    } = crate::ccl::infer::solver::fun(domain, output)
    else {
        unreachable!("`fun` builds a function")
    };
    Type::Fun {
        binder,
        fun_kind,
        domain,
        codomain,
        capabilities,
    }
}

impl InstanceTable {
    /// Whether the table holds `std`'s traits: whether `std` has lowered into it.
    #[cfg(test)]
    pub(crate) fn has_std(&self) -> bool {
        !self.std_traits.is_empty()
    }

    /// Record `trait_`, which `std` declares, as the trait the compiler names `named`.
    pub fn declare_std(&mut self, named: StdTrait, trait_: Trait) {
        debug_assert!(
            trait_.is_std(named),
            "`{trait_}` is not `std`'s `{}`",
            named.name()
        );
        self.std_traits.insert(named, trait_);
    }

    /// The trait `std` declares as `named`. Every program holds each: the prelude imports
    /// `std` into every module outside the std root.
    pub fn std_trait(&self, named: StdTrait) -> Trait {
        self.std_traits.get(&named).cloned().unwrap_or_else(|| {
            panic!(
                "`std` declares `{}`, and every program lowers `std` before it names one",
                named.name()
            )
        })
    }

    /// Record `std::txn`'s declarations: the trait `realm` every realm has an instance of, and
    /// the realm `default` that a cell, a block and a `Transaction` requirement naming none
    /// are in.
    pub fn declare_realms(&mut self, realm: Trait, default: Type) {
        debug_assert!(
            default.is_default_realm(),
            "`{default}` is not `std::txn`'s default realm"
        );
        self.realms = Some(StdRealms {
            trait_: realm,
            default,
        });
    }

    /// `std::txn`'s `Realm` trait, if `std::txn` has lowered.
    pub(crate) fn realm_trait(&self) -> Option<Trait> {
        self.realms.as_ref().map(|realms| realms.trait_.clone())
    }

    /// `std::txn`'s default realm, if `std::txn` has lowered. The prelude imports `std::txn`,
    /// so it lowers before every module outside the std root.
    pub fn default_realm(&self) -> Option<&Type> {
        self.realms.as_ref().map(|realms| &realms.default)
    }

    /// Add an instance of `trait_`.
    pub fn add(&mut self, trait_: Trait, instance: Rc<TraitInstance>) {
        self.instances.push((trait_, instance));
    }

    /// Whether `def`s implement some instance of `trait_` ([`TraitInstance::binds_functions`]).
    pub fn binds_functions_of(&self, trait_: &Trait) -> bool {
        self.instances
            .iter()
            .any(|(t, i)| t == trait_ && i.binds_functions())
    }

    /// Record that the run at `run` copies the module at `module`.
    pub fn note_run(&mut self, run: crate::ccl::RunPath, module: Vec<SmolStr>) {
        self.run_modules.insert(run, module);
    }

    /// The path of the module the run at `run` copies.
    pub fn run_module(&self, run: &crate::ccl::RunPath) -> &[SmolStr] {
        self.run_modules
            .get(run)
            .unwrap_or_else(|| panic!("linking notes the module of every run, `{run}` included"))
    }

    /// The binding each function of a declared instance is lowered to.
    pub fn declared_bindings(&self) -> impl Iterator<Item = &Name> {
        self.instances.iter().flat_map(|(_, i)| {
            i.functions.iter().filter_map(|(_, f)| match f {
                Implementation::Binding(b) => Some(b),
                Implementation::Primitive(_) => None,
            })
        })
    }

    /// Every binder of a declared instance's function: each declared binding and each copy of
    /// one.
    pub fn function_binders(&self) -> impl Iterator<Item = &Name> {
        self.declared_bindings().chain(self.copies.keys())
    }

    /// Record that `copy` binds a module copy's function of the declared binding `declared`.
    pub fn note_copy(&mut self, copy: Name, declared: Name) {
        debug_assert!(
            self.declared_bindings().any(|b| *b == declared),
            "a copy renames the binding of a declared instance's function, and `{declared}` is none"
        );
        let previous = self.copies.insert(copy, declared);
        debug_assert!(previous.is_none(), "each copy's binder is minted once");
    }

    /// The declared binding `binder` binds a function of: itself for a declared binding, the
    /// binding it copies for a copy, and `None` for any other binder.
    pub fn declared_binding<'a>(&'a self, binder: &'a Name) -> Option<&'a Name> {
        self.copies
            .get(binder)
            .or_else(|| self.declared_bindings().find(|b| *b == binder))
    }

    /// The trait, the declared instance and the name of the trait function whose `def` is
    /// lowered to `binding`, or to the binding `binding` copies.
    pub fn declared_function(
        &self,
        binding: &Name,
    ) -> Option<(&Trait, &Rc<TraitInstance>, &SmolStr)> {
        let binding = self.copies.get(binding).unwrap_or(binding);
        self.instances.iter().find_map(|(t, i)| {
            i.functions
                .iter()
                .find(|(_, b)| matches!(b, Implementation::Binding(b) if b == binding))
                .map(|(f, _)| (t, i, f))
        })
    }

    /// The types a specialization of the declared instance function `binding` at the
    /// function type `resolved` instantiates its type parameters at, each with its parameter's
    /// spelling: the head's variables, then the trait function's own. `None` where `resolved`
    /// does not have the signature's shape.
    pub fn specialization_arguments(
        &self,
        solver: &mut Solver,
        binding: &Name,
        resolved: &Type,
    ) -> Option<Vec<(SmolStr, Type)>> {
        let (trait_, instance, function) = self.declared_function(binding)?;
        let signature = &trait_.function(function)?.signature;
        let at_instance = trait_.params_at(&instance.operands, &instance.assoc);
        let pattern = replace_params(
            &function_over(&signature.inputs, signature.output.clone()),
            &at_instance,
        );
        let mut bound = HashMap::new();
        if !crate::ccl::infer::solver::containment::bind_parameters(
            solver, &pattern, resolved, &mut bound,
        ) {
            return None;
        }
        instance
            .params
            .iter()
            .chain(&signature.params)
            .map(|p| bound.get(&p.id).map(|t| (p.spelling.clone(), t.clone())))
            .collect()
    }

    /// Every instance of `trait_`: the compiler's, then the program's in declaration order.
    /// Whether `param` is an instance's parameter for one of its associated effect types.
    pub fn is_instance_effect(&self, param: TypeParamId) -> bool {
        self.instances.iter().any(|(_, instance)| {
            instance
                .effect_assocs
                .iter()
                .any(|(_, own)| own.param.id == param)
        })
    }

    pub fn instances(&self, trait_: &Trait) -> Vec<Rc<TraitInstance>> {
        self.instances
            .iter()
            .filter(|(t, _)| t == trait_)
            .map(|(_, i)| Rc::clone(i))
            .collect()
    }

    /// A closed operand list is admitted by this concrete instance without
    /// any further judgments. Instance heads cannot overlap.
    pub(super) fn unconditional_at(
        &self,
        solver: &mut Solver,
        trait_: &Trait,
        args: &[Type],
    ) -> Option<&TraitInstance> {
        self.instances.iter().find_map(|(declared, row)| {
            (declared == trait_ && row.is_unconditional() && row.matches(solver, args))
                .then_some(row.as_ref())
        })
    }
}

/// What answers a [`TraitObligation`] ([`TraitObligation::answer`]).
#[derive(Clone, Debug)]
pub enum Answer {
    /// Nothing that has reached the obligation decides between its candidates yet.
    Open,
    /// One instance: a module's, or a compiler row.
    Instance(Rc<TraitInstance>),
    /// The comparison rule, componentwise over a tuple, a record or a variant
    /// ([`ComparisonRule`]).
    Comparison,
    /// The collection rule: the operand is its own `Elements`.
    Collection,
    /// The place rule: a place's read type is its `Output`.
    Place,
    /// An assumption of a `requires` clause in scope, which each use of the definition
    /// stating it answers in turn.
    Assumption,
}

/// Stable identity of a [`TraitObligation`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TraitObligationId(pub(crate) u32);

static OBLIGATION_COUNTER: AtomicU32 = AtomicU32::new(0);

/// What one use of a trait records: the demand that some instance fit the type
/// positions at that use. It carries both halves of the claim — that the operand
/// positions are types some instance accepts, and that each associated position is
/// what that same instance associates. Arity and
/// association count are the trait's — `Addable(𝐴, 𝐵 ⇝ 𝑂)` is one shape,
/// `Negatable(𝐴 ⇝ 𝑂)` and `Equatable(𝐴, 𝐵)` are the others.
/// See this module's *Vocabulary*.
///
/// Held by [`Rc`] and *watched* by each operand variable ([`TraitObligation::watch`]),
/// so a bound arriving anywhere in the program reaches it without any pass having to
/// go looking for obligations.
///
/// A **base** contribution needs no operand type held: narrowing is push-based, so it
/// arrives at the watch and is consumed there. A **product** does, because answering one
/// means saying what the positions beside it hold, so the type at each position is
/// recorded ([`operands`](TraitObligation::operands)).
pub struct TraitObligation {
    /// Stable, globally-unique identity. Freshening clones an obligation once per
    /// instantiation and keys the copy on this.
    pub uid: TraitObligationId,
    /// The obligation that first established this requirement. Native schemes
    /// carry its identity without retaining the original solver state.
    obligation_source: Cell<TraitObligationId>,
    /// The trait being required.
    pub trait_: Trait,
    /// The program's instances, which a reset copy and a condition this obligation mints
    /// read their candidates from.
    table: Rc<InstanceTable>,
    /// The instances still consistent with everything seen so far.
    /// Monotonically shrinking; empty is unrepresentable (it is the error).
    candidates: RefCell<Vec<Rc<TraitInstance>>>,
    /// The **assumptions** still consistent with everything seen so far: the
    /// requirements of the `requires` clauses in scope where the obligation was
    /// minted, read as further rows beside [`candidates`](Self::candidates)
    /// (`src/ccl/design/type-parameters.md`, "Obligations under assumptions").
    /// Shrinks as `candidates` does; the obligation fails only when both are empty.
    assumptions: RefCell<Vec<Rc<TraitRequirement>>>,
    /// Every assumption in scope at minting, of any trait and before any narrowing: what an
    /// obligation this one mints, for a product's component or a condition of the instance
    /// it selects, is answered by ([`try_select`](Self::try_select)). Those about this
    /// obligation's own trait are what a reset starts its rows from
    /// ([`reset_for_specialization`](Self::reset_for_specialization)).
    context: RefCell<Rc<Vec<Rc<TraitRequirement>>>>,
    /// Whether a contribution has narrowed the candidates, so that the one left, if one
    /// is, was chosen by an operand's type rather than by being the only instance.
    narrowed: Cell<bool>,
    /// Whether the instance left has stated its types and conditions
    /// ([`try_select`](Self::try_select)).
    selected: Cell<bool>,
    /// Whether a contribution has failed it, raising the error the walk reports for it
    /// ([`deliver`]).
    failed: Cell<bool>,
    /// The **argument positions** opened past the trait's operands, each the argument of a
    /// nominal type standing at another position: the parent position, the argument's index
    /// and the type's declaration. Position `arity + i` is the `i`th
    /// ([`expand`](Self::expand)).
    arg_slots: RefCell<Vec<(u8, u8, Rc<NominalDecl>)>>,
    /// The type standing at each operand position, indexed by position.
    ///
    /// Recorded by [`watch`](Self::watch), which is the one place a position is bound to a
    /// variable — at emission and again per instantiation, so a freshened copy records the
    /// instantiation's own variables as the walk reaches them. Narrowing needs none of this:
    /// a base contribution arrives at the watch and is consumed there. A **product** does,
    /// because the comparison rule bounds every operand by the product's shape
    /// ([`apply_comparison_rule`](Self::apply_comparison_rule)).
    operands: RefCell<Vec<Option<Type>>>,
    /// The candidate beside the rows that compares products and variants by their
    /// components ([`ComparisonRule`]). Diagnostics read its shape; the requirement
    /// sweep skips obligations answered by its conditions.
    comparison_rule: RefCell<ComparisonRule>,
    /// The structural associated-type rule beside the nominal instance rows.
    structural_rule: Cell<StructuralRule>,
    /// The type positions this obligation associates, one per name the trait
    /// declares. Empty for a trait that is a pure requirement — the mechanism then
    /// still narrows and still rejects, it simply determines nothing.
    assoc: Vec<AssocPosition>,
    /// The refinement the operator that minted this obligation states of one associated
    /// type, built from its operands when that type is deposited: `^-`'s
    /// ([`refine_output`](Self::refine_output)).
    ///
    /// A `RefCell`, as [`AssocPosition::ty`] is: freshening rewrites the operands to the
    /// instantiation's own variables after the clone exists.
    output_refinement: RefCell<Option<OutputRefinement>>,
    /// The ID of the operator node that spawned this obligation, to
    /// be used as provenance for any resulting refinement body.
    operator_node_id: provenance::NodeId,
    /// Where the requirement was stated: the operator that needs it, or the
    /// requirement of a `requires` clause it was instantiated from at a use. A failure
    /// to satisfy it labels this position as its demand.
    required_at: crate::ccl::infer_var::Origin,
    /// A method call's rows, for an obligation of a method's trait ([`Trait::method`]):
    /// what selecting each instantiates.
    method: Option<Rc<MethodInstance>>,
    /// The variables standing for the trait's associated effect types where a definition leaves
    /// this obligation to its uses, by the trait's parameter for each: the members of the
    /// requirement its scheme states, `r::Writes`. Each use's copy of the obligation links its
    /// copies to what it selects (`docs/chl-spec.md`, "Effects in traits").
    effects: RefCell<Vec<(TypeParamId, Rc<crate::ccl::capabilities::CapabilityVar>)>>,
    /// For each variable a watch was carried down to, at an operand position, the substitution
    /// taking a type in that variable's frame to the frame of the operand's own variable: the
    /// edges' substitutions composed on the way down ([`link_watches`]). A family application
    /// offered there reads terms, which the obligation reads where the operand stands. A
    /// variable missing here stands in the operand's frame.
    frames: RefCell<HashMap<(u8, InferVarId), crate::ccl::subst::Subst>>,
    /// What applications of a bounded family it has been offered, where a quantified
    /// assumption answers them ([`narrow_family`](Self::narrow_family)).
    held: RefCell<BTreeMap<u8, Held>>,
    /// The first type with a head that narrowed each position, an operand's
    /// ([`narrow`](Self::narrow)) or an argument slot's ([`narrow_arg`](Self::narrow_arg)). A type
    /// of another head arriving there and leaving no candidate has no join with it.
    arrived: RefCell<BTreeMap<u8, Type>>,
}

/// An obligation's answer from a quantified assumption about a bounded family, held until
/// its operand is settled ([`TraitObligation::narrow_family`]).
///
/// Applications at one set of terms are one value, which the assumption answers there.
/// Applications at two different terms are two values, whose join is the bound on the family's
/// values, which the assumption does not describe. Which the operand holds is known only once
/// every application has arrived, so the answer is deposited then ([`settle_held_answers`]).
#[derive(Clone, Default)]
enum Held {
    /// No application of a bounded family that an assumption answers has arrived.
    #[default]
    Nothing,
    /// Applications at one set of terms, answered after every contribution has arrived.
    AtOneKey { app: crate::ccl::ty::FamilyApp },
    /// The answer at `app`'s terms, deposited.
    Settled { app: crate::ccl::ty::FamilyApp },
    /// Applications at two different terms arrived, so the operand is the bound on the
    /// family's values, which was offered in their place.
    AtTheBound,
}

/// What a method call `𝑥.m(𝑎…)` reaches once its receiver's type is known
/// (`src/ccl/design/nominal-types.md`, "Method calls"): for each type declaring `m`, the
/// method's type as the call reaches it.
pub struct MethodCall {
    /// Where the selected method's type is instantiated, as the `Var` rule instantiates a
    /// use's: the level and telescope of the call, or of the definition enclosing the
    /// generalized one the call was passed out of ([`TraitObligation::pass_method_call`]).
    /// The telescope is the one a type parameter the instantiation opens stands in.
    pub at: RefCell<(crate::ccl::Level, crate::ccl::infer_var::Telescope)>,
    /// One per type declaring the method, each the obligation's candidate of that head.
    pub rows: Vec<MethodRow>,
    /// The calls whose receivers selected a method and whose function uses await emission.
    pub selected: Rc<RefCell<Vec<Rc<TraitObligation>>>>,
}

pub(in crate::ccl::infer) struct MethodUse {
    pub level: crate::ccl::Level,
    pub telescope: crate::ccl::infer_var::Telescope,
    pub site: InstantiationSite,
    pub assumptions: Vec<Rc<TraitRequirement>>,
}

/// A method obligation's use of the shared call. The call supplies the candidate
/// rows; each copied obligation instantiates its selected method at its own site.
struct MethodInstance {
    call: Rc<MethodCall>,
    site: InstantiationSite,
}

impl MethodInstance {
    fn copied_under(&self, site: &InstantiationSite) -> Self {
        Self {
            call: Rc::clone(&self.call),
            site: self.site.copied_under(site),
        }
    }
}

/// One type's method a [`MethodCall`] may reach.
pub struct MethodRow {
    /// The type declaring it.
    pub decl: Rc<NominalDecl>,
    /// The method the call reaches; otherwise the error selecting the type raises, which
    /// names why the call cannot reach it.
    pub target: Result<MethodTarget, Box<crate::ccl::infer::InferError>>,
}

/// The method a [`MethodRow`] reaches.
pub enum MethodTarget {
    /// The scheme of a method bound where the call stands.
    Scheme(super::scheme::PolyScheme),
    /// A function of a block under emission that is not emitted yet, which emission emits
    /// only once the row is selected, since emitting it may reach the function the call
    /// stands in.
    Member(Name),
}

/// The state of a comparison by components, beside the nominal and base instance rows.
/// A base rules it out; a product or variant selects it.
#[derive(Clone, Debug)]
enum ComparisonRule {
    /// The trait has no componentwise comparison.
    Absent,
    /// No contribution has decided between the rows and the rule.
    Open,
    /// A base arrived, so only the rows can answer.
    RuledOut,
    /// An assumption answers the obligation at this shape. The component conditions
    /// wait until no assumption answers it.
    Pending(Type),
    /// Component conditions were minted. The type records the product shape or the
    /// set of variant tags delivered so far.
    Applied(Type),
}

/// The state of a structural associated-type rule beside the nominal instance table.
/// Collections supply their elements; places supply the type of an ordinary read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StructuralRule {
    /// The trait has no structural reading.
    Absent,
    /// No contribution has arrived to decide between the rows and the rule.
    Open,
    /// A base or a nominal type arrived, so only the rows can answer.
    RuledOut,
    /// A structural operand arrived and supplied its associated value type.
    Applied,
}

impl StructuralRule {
    fn for_trait(trait_: &Trait) -> Self {
        if trait_.reads_collections() || trait_.reads_places() {
            StructuralRule::Open
        } else {
            StructuralRule::Absent
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum AssocState {
    Open,
    /// All candidates return a subtype of the common base. Their value guarantees differ.
    Bounded,
    Deposited,
}

/// The variable for one associated type and what the obligation has contributed to it.
struct AssocPosition {
    name: Assoc,
    /// The requirement carries a type for this position when its caller uses that type.
    requested: bool,
    /// The use binds this proof's member type, so the selected answer fixes the slot.
    exact: Cell<bool>,
    /// A `RefCell` because freshening rewrites it to the instantiation's own variable
    /// after the clone exists — the obligation graph is cyclic (obligation → position
    /// → variable → watches → obligation), so the clone has to be reachable before
    /// its positions can be built.
    ty: RefCell<Type>,
    declared_bound: RefCell<Option<DeclaredAssocBound>>,
    /// Set before constraining, so a re-entrant narrow cannot deposit twice.
    state: Cell<AssocState>,
}

impl AssocPosition {
    fn constrain_answer(
        &self,
        solver: &mut Solver,
        answer: &Type,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let target = self.ty.borrow().clone();
        constrain_subtype(solver, answer, &target, cache)?;
        if self.exact.get() {
            constrain_subtype(solver, &target, answer, cache)?;
        }
        Ok(())
    }
}

/// The instantiated declaration at an obligation. The kinds record what
/// annotation elaboration established before any constraints reached it.
pub(in crate::ccl::infer) struct DeclaredAssocBound {
    pub(super) ty: Type,
    pub(super) kinds: Vec<(Rc<crate::ccl::ty::FunKindVar>, crate::ccl::ty::KindPin)>,
    pub(super) capabilities: crate::ccl::capabilities::CapabilityScheme,
}

impl DeclaredAssocBound {
    pub(in crate::ccl::infer) fn capture(solver: &Solver, bound: &Type) -> Option<Self> {
        use super::held::{Held, HoldsSolverState, visit_handles};

        let mut kinds = BTreeMap::new();
        let mut capabilities = BTreeMap::new();
        let mut variables = BTreeSet::new();
        let mut supported = true;
        bound.walk_held(&mut visit_handles(1, |held| {
            let kind = match held {
                Held::Infer(v) => {
                    variables.insert(v.uid);
                    Rc::clone(v.fun_kind())
                }
                Held::FunKind(k) => k,
                Held::Capability(c) => {
                    capabilities.insert(c.uid, c);
                    return;
                }
                _ => {
                    supported = false;
                    return;
                }
            };
            kinds.entry(kind.uid).or_insert_with(|| {
                let pin = kind.resolved_in(solver);
                (kind, pin)
            });
        }));
        let premises = Self::capability_premises(solver, capabilities.values());
        // An enclosing clause parameter remains an independent input.
        for premise in &premises {
            premise.walk_held(&mut visit_handles(1, |held| {
                supported &= match held {
                    Held::Infer(v) => variables.contains(&v.uid),
                    Held::FunKind(k) => kinds.contains_key(&k.uid),
                    Held::Capability(c) => capabilities.contains_key(&c.uid),
                    _ => false,
                };
            }));
        }
        supported.then(|| Self {
            ty: bound.clone(),
            kinds: kinds.into_values().collect(),
            capabilities: crate::ccl::capabilities::CapabilityScheme {
                parameters: capabilities.into_values().collect(),
                premises,
                orderings: Vec::new(),
            },
        })
    }

    fn capability_premises<'a>(
        solver: &Solver,
        parameters: impl IntoIterator<Item = &'a Rc<crate::ccl::capabilities::CapabilityVar>>,
    ) -> Vec<crate::ccl::capabilities::CapabilityPremise> {
        let mut premises: Vec<_> = parameters
            .into_iter()
            .flat_map(|c| c.generating_premises(solver))
            .collect();
        premises.sort_by(crate::ccl::capabilities::CapabilityPremise::cmp_for_scheme);
        premises.dedup();
        premises
    }
}

impl TraitObligation {
    /// Record an instance of `trait_` whose associated names stand at the given type
    /// positions, with every instance `table` holds of it still a candidate.
    pub fn new(
        table: &Rc<InstanceTable>,
        trait_: Trait,
        assoc: Vec<(Assoc, Type)>,
        operator_node_id: provenance::NodeId,
        required_at: crate::ccl::infer_var::Origin,
    ) -> Rc<TraitObligation> {
        let candidates = table.instances(&trait_);
        Self::with_candidates(
            table,
            trait_,
            candidates,
            assoc,
            None,
            operator_node_id,
            required_at,
        )
    }

    /// Record the method call `call` of the method `name`, whose function stands at
    /// `function`: an obligation of [`Trait::method`] with a candidate for each of the call's
    /// rows, which `table`'s conditions answer the selected method's requirements by.
    pub fn new_method(
        solver: &mut Solver,
        table: &Rc<InstanceTable>,
        name: &str,
        call: MethodCall,
        function: Type,
        site: InstantiationSite,
        required_at: crate::ccl::infer_var::Origin,
    ) -> Rc<TraitObligation> {
        let operator_node_id = site.node;
        // A row's head is its type at any arguments, so the receiver's type picks it, and
        // selection reads no more of it: the method's own type states what `self` takes.
        // A family parameter's head applies it to terms naming its binders, which mint here.
        let _f = provenance::enter(
            operator_node_id,
            "infer.method_receiver",
            provenance::Nature::Machinery,
        );
        let candidates =
            call.rows
                .iter()
                .map(|row| {
                    let operands = vec![row.decl.applied_to_params(solver, &mut |n, ty| {
                        crate::ccl::Expr::var(n).with_ty(ty)
                    })];
                    Rc::new(TraitInstance {
                        params: row.decl.params().to_vec(),
                        heads: operands.iter().map(InstanceHead::of_pattern).collect(),
                        operands,
                        assoc: Vec::new(),
                        effect_assocs: Vec::new(),
                        requires: Vec::new(),
                        bounds: Vec::new(),
                        functions: Vec::new(),
                        declared: None,
                    })
                })
                .collect();
        Self::with_candidates(
            table,
            Trait::method(name),
            candidates,
            vec![(Assoc::Method, function)],
            Some(Rc::new(MethodInstance {
                call: Rc::new(call),
                site,
            })),
            operator_node_id,
            required_at,
        )
    }

    /// An obligation of `trait_` with `candidates` its rows, whose associated names stand at
    /// `assoc`, and `method` the rows' methods if `trait_` is a method's.
    fn with_candidates(
        table: &Rc<InstanceTable>,
        trait_: Trait,
        candidates: Vec<Rc<TraitInstance>>,
        assoc: Vec<(Assoc, Type)>,
        method: Option<Rc<MethodInstance>>,
        operator_node_id: provenance::NodeId,
        required_at: crate::ccl::infer_var::Origin,
    ) -> Rc<TraitObligation> {
        let uid = TraitObligationId(OBLIGATION_COUNTER.fetch_add(1, Ordering::Relaxed));
        Rc::new(TraitObligation {
            uid,
            obligation_source: Cell::new(uid),
            candidates: RefCell::new(candidates),
            table: Rc::clone(table),
            assumptions: RefCell::new(Vec::new()),
            context: RefCell::new(Rc::new(Vec::new())),
            narrowed: Cell::new(false),
            selected: Cell::new(false),
            failed: Cell::new(false),
            arg_slots: RefCell::new(Vec::new()),
            operands: RefCell::new(Vec::new()),
            comparison_rule: RefCell::new(if trait_.is_structural() {
                ComparisonRule::Open
            } else {
                ComparisonRule::Absent
            }),
            structural_rule: Cell::new(StructuralRule::for_trait(&trait_)),
            assoc: assoc
                .into_iter()
                .map(|(name, ty)| AssocPosition {
                    name,
                    requested: true,
                    exact: Cell::new(false),
                    ty: RefCell::new(ty),
                    declared_bound: RefCell::new(None),
                    state: Cell::new(AssocState::Open),
                })
                .collect(),
            output_refinement: RefCell::new(None),
            operator_node_id,
            required_at,
            method,
            frames: RefCell::new(HashMap::new()),
            held: RefCell::new(BTreeMap::new()),
            arrived: RefCell::new(BTreeMap::new()),
            trait_,
            effects: RefCell::default(),
        })
    }

    /// A per-instantiation copy of `original`, for freshening.
    ///
    /// The candidate set is copied **as narrowed**, not reset to the full table: it
    /// records what the *definition* already determined (`λ 𝑥 → 𝑥 + 1` has ruled out
    /// every row whose second operand is not `Int`), which every instantiation
    /// inherits. Narrowing past that point is what differs per use, and that is
    /// exactly what the copy makes independent.
    ///
    /// The associated positions are deliberately left pointing at the original's; the
    /// caller rewrites them once the copy is reachable (see
    /// [`set_assoc_types`](Self::set_assoc_types)). Their deposited flags copy too — a
    /// deposit already made rides the freshened bound onto the copy, so redoing it
    /// would record the same fact twice.
    pub(super) fn new_from(
        solver: &mut Solver,
        original: &Rc<TraitObligation>,
        use_site: Option<&InstantiationSite>,
    ) -> Rc<TraitObligation> {
        // A provenance recording for the cloning of the refinement's operands into the copy.
        let _f = provenance::copy_frame("infer.freshen_obligation");
        let copy = Rc::new(TraitObligation {
            uid: TraitObligationId(OBLIGATION_COUNTER.fetch_add(1, Ordering::Relaxed)),
            obligation_source: Cell::new(original.obligation_source.get()),
            trait_: original.trait_.clone(),
            table: Rc::clone(&original.table),
            candidates: RefCell::new(original.candidates()),
            assumptions: RefCell::new(original.assumptions.borrow().clone()),
            context: RefCell::new(Rc::clone(&original.context.borrow())),
            narrowed: Cell::new(original.narrowed.get()),
            selected: Cell::new(original.selected.get()),
            failed: Cell::new(original.failed.get()),
            arg_slots: RefCell::new(original.arg_slots.borrow().clone()),
            operands: RefCell::new(Vec::new()),
            comparison_rule: RefCell::new(original.comparison_rule.borrow().clone()),
            structural_rule: Cell::new(original.structural_rule.get()),
            assoc: original
                .assoc
                .iter()
                .map(|p| AssocPosition {
                    name: p.name.clone(),
                    requested: p.requested,
                    exact: Cell::new(p.exact.get()),
                    ty: RefCell::new(p.ty.borrow().clone()),
                    declared_bound: RefCell::new(None),
                    state: Cell::new(p.state.get()),
                })
                .collect(),
            output_refinement: RefCell::new(original.output_refinement.borrow().clone()),
            operator_node_id: original.operator_node_id,
            required_at: original.required_at,
            method: original.method.as_ref().map(|method| {
                use_site.map_or_else(
                    || Rc::clone(method),
                    |site| Rc::new(method.copied_under(site)),
                )
            }),
            // Freshening sets the copy's own ([`Self::set_effects`]).
            effects: RefCell::default(),
            frames: RefCell::new(HashMap::new()),
            held: RefCell::new(original.held.borrow().clone()),
            arrived: RefCell::new(original.arrived.borrow().clone()),
        });
        if copy
            .held
            .borrow()
            .values()
            .any(|h| matches!(h, Held::AtOneKey { .. }))
        {
            hold(solver, &copy);
        }
        copy
    }

    /// Whether the operand sweep reads this position as a table requirement.
    fn is_operand_requirement(&self, pos: u8) -> bool {
        self.answered_by_comparison().is_none()
            && !self.structural_rule_can_answer()
            && !self.trait_.is_method()
            && self.assumptions.borrow().is_empty()
            && !self.is_arg_slot(pos)
            && !self.has_variable_at(pos)
    }

    /// Whether an assumption answers operand `pos` at an application of a bounded family, held
    /// or settled ([`Held`]): the candidates are not the answer there.
    #[cfg(debug_assertions)]
    fn holds_answer_at(&self, pos: u8) -> bool {
        matches!(
            self.held.borrow().get(&pos),
            Some(Held::AtOneKey { .. } | Held::Settled { .. })
        )
    }

    /// Replaying a premise keeps its source while giving it independent solver state.
    pub(in crate::ccl::infer) fn inherit_diagnostic_source(&self, source: TraitObligationId) {
        debug_assert_eq!(self.obligation_source.get(), self.uid);
        self.obligation_source.set(source);
    }

    /// The original judgment where it is still present and accepted the same rows.
    /// A copy narrowed at its use can report a distinct failure at that use.
    fn requirement_source(
        &self,
        position: u8,
        sources: &HashMap<TraitObligationId, Rc<Self>>,
    ) -> TraitObligationId {
        let origin = self.obligation_source.get();
        let Some(original) = sources.get(&origin) else {
            return self.uid;
        };
        let current = self.candidates.borrow();
        let earlier = original.candidates.borrow();
        if current.len() == earlier.len()
            && current
                .iter()
                .zip(earlier.iter())
                .all(|(a, b)| Rc::ptr_eq(a, b))
            && original.is_operand_requirement(position)
        {
            return origin;
        }
        self.uid
    }

    /// The variables standing for the trait's associated effect types where a definition leaves
    /// this obligation to its uses ([`Self::effects`](TraitObligation)).
    pub fn effects(&self) -> Vec<(TypeParamId, Rc<crate::ccl::capabilities::CapabilityVar>)> {
        self.effects.borrow().clone()
    }

    /// Record `var` as standing for the associated effect type `assoc` of what this obligation
    /// selects, at the definition that leaves it to its uses.
    pub fn add_effect(&self, assoc: TypeParamId, var: Rc<crate::ccl::capabilities::CapabilityVar>) {
        self.effects.borrow_mut().push((assoc, var));
    }

    /// Set a freshened copy's variables, the copies of the original's.
    pub fn set_effects(
        &self,
        effects: Vec<(TypeParamId, Rc<crate::ccl::capabilities::CapabilityVar>)>,
    ) {
        *self.effects.borrow_mut() = effects;
    }

    /// Take the variables a use's copy links to what it selects, leaving none.
    pub fn take_effects(&self) -> Vec<(TypeParamId, Rc<crate::ccl::capabilities::CapabilityVar>)> {
        std::mem::take(&mut *self.effects.borrow_mut())
    }

    /// State the refinement the minting operator gives the associated type `refinement.assoc`,
    /// before any deposit.
    pub fn refine_output(&self, refinement: OutputRefinement) {
        *self.output_refinement.borrow_mut() = Some(refinement);
    }

    /// Requiring this member again supplies the same lower bound on its
    /// position. A refining obligation can deposit a different type from
    /// the one the instance declares, so its answer stays in the graph.
    pub(super) fn deposited_member(&self, name: &Assoc) -> Option<Type> {
        let position = self.assoc.iter().find(|p| &p.name == name)?;
        if position.state.get() != AssocState::Deposited
            || self
                .output_refinement
                .borrow()
                .as_ref()
                .is_some_and(|r| r.assoc == *name)
        {
            return None;
        }
        self.agreed_assoc(name)
    }

    /// The common base this refining obligation has recorded on its output.
    pub(super) fn refinement_base(&self, name: &Assoc) -> Option<(AssocState, Type)> {
        let r = self.output_refinement.borrow();
        if r.as_ref()?.assoc != *name {
            return None;
        }
        let state = self.assoc.iter().find(|p| &p.name == name)?.state.get();
        if state == AssocState::Open {
            return None;
        }
        let base = self.agreed_assoc(name)?;
        matches!(base, Type::Base(_)).then_some((state, base))
    }

    /// The operands the output refinement is built from, if there is one. Freshening reads
    /// these, freshens their type slots, and writes them back with
    /// [`set_refinement_operands`](Self::set_refinement_operands).
    pub(super) fn refinement_operands(&self) -> Option<Vec<TypedExpr>> {
        self.output_refinement.borrow().as_ref().map(|r| {
            r.operands
                .iter()
                .map(|term| term.term().duplicate())
                .collect()
        })
    }

    /// Rewrite the output refinement's operands. Freshening's second phase.
    pub(super) fn set_refinement_operands(&self, operands: Vec<TypedExpr>) {
        if let Some(r) = self.output_refinement.borrow_mut().as_mut() {
            r.operands = operands
                .into_iter()
                .map(crate::ccl::ty::HeldTerm::new)
                .collect();
        }
    }

    /// Watch `ty` at operand position `pos`, so every lower bound landing there
    /// narrows this obligation.
    ///
    /// `ty` must be an inference variable: an operator's rule mints one per operand
    /// precisely so the operand's *own* type flows in as a bound rather than being
    /// read at emission, when it is not yet known.
    pub fn watch(self: &Rc<Self>, solver: &mut Solver, ty: &Type, pos: u8) {
        let Type::Infer(v) = ty else {
            debug_assert!(
                false,
                "a trait obligation watches an inference variable, not {ty:?} — an \
                 operator's rule mints a fresh variable per operand",
            );
            return;
        };
        let watches = v.watches_mut(solver);
        if !watches.iter().any(|(o, p)| o.uid == self.uid && *p == pos) {
            watches.push((Rc::clone(self), pos));
        }
        {
            let mut operands = self.operands.borrow_mut();
            if operands.len() <= pos as usize {
                operands.resize(pos as usize + 1, None);
            }
            operands[pos as usize] = Some(ty.clone());
        }
        #[cfg(debug_assertions)]
        register_watch(solver, self, pos, ty);
    }

    /// Copy a variable's watch while retaining which variable is the obligation's operand.
    /// Watches propagated below that operand carry a frame but do not replace the operand.
    pub(super) fn copy_watch(
        self: &Rc<Self>,
        solver: &mut Solver,
        original: &TraitObligation,
        pos: u8,
        from: InferVarId,
        to: &Rc<InferVar>,
        renames: Option<&crate::ccl::scope::Renames>,
    ) {
        self.copy_frame_as(original, pos, from, to.uid, |frame| {
            if let Some(renames) = renames {
                let _f = provenance::copy_frame("infer.instance_binders");
                frame.rename_names(renames, crate::ccl::Ids::Fresh)
            } else {
                frame
            }
        });
        let is_operand = matches!(
            original.operands.borrow().get(pos as usize),
            Some(Some(Type::Infer(var))) if var.uid == from
        );
        if is_operand {
            self.watch(solver, &Type::Infer(Rc::clone(to)), pos);
        } else {
            let watches = to.watches_mut(solver);
            if !watches.iter().any(|(o, p)| o.uid == self.uid && *p == pos) {
                watches.push((Rc::clone(self), pos));
            }
        }
    }

    /// Where this requirement was stated: the operator that needs it, or the
    /// `requires` clause it was instantiated from.
    pub fn required_at(&self) -> crate::ccl::infer_var::Origin {
        self.required_at
    }

    /// The declared instance a contribution has selected ([`try_select`](Self::try_select)),
    /// if one has.
    pub fn selected_instance(&self) -> Option<Rc<TraitInstance>> {
        if !self.selected.get() {
            return None;
        }
        self.candidates.borrow().first().cloned()
    }

    /// Selection has bounded the operands by an unconditional instance's
    /// concrete head. Its associated effects are the instance's sets at every
    /// use that satisfies those bounds.
    pub(crate) fn effect_is_fixed(&self) -> bool {
        !self.failed.get()
            && !self.trait_.effect_assocs.is_empty()
            && self.trait_.requires.is_empty()
            && self.assoc.is_empty()
            && self.selected_instance().is_some_and(|selected| {
                selected.is_unconditional() && selected.operands.iter().all(Type::names_no_variable)
            })
    }

    /// Whether a method call's obligation waits for its receiver's type: nothing has
    /// selected a method, and no type reaching the receiver has raised the call's error
    /// (`src/ccl/design/nominal-types.md`, "Method calls").
    pub fn is_waiting(&self) -> bool {
        self.selected_instance().is_none() && !self.failed.get()
    }

    /// The assumptions still consistent with everything seen so far: the requirements in
    /// scope that could answer this obligation.
    pub fn assumptions(&self) -> Vec<Rc<TraitRequirement>> {
        self.assumptions.borrow().clone()
    }

    /// A repeated parameter in a stated requirement asks for one operand type
    /// at both positions. Two rigid parameters in an assumption supply it only
    /// if their stated bounds identify them.
    pub(in crate::ccl::infer) fn match_shared_operands(&self, solver: &Solver, operands: &[Type]) {
        let mut assumptions = self.assumptions.borrow_mut();
        if assumptions.is_empty() {
            return;
        }
        let mut shared = Vec::new();
        for (i, operand) in operands.iter().enumerate() {
            if matches!(operand, Type::Infer(_) | Type::Param(_))
                && let Some(j) = operands[..i].iter().position(|earlier| earlier == operand)
            {
                shared.push((j, i));
            }
        }
        if shared.is_empty() {
            return;
        }
        assumptions.retain(|row| {
            !row.binders.is_empty()
                || shared
                    .iter()
                    .all(|&(i, j)| match (&row.args[i], &row.args[j]) {
                        (Type::Param(a), Type::Param(b)) => {
                            a == b
                                || (solver.stated_param_supertypes(a).contains(&b.id)
                                    && solver.stated_param_supertypes(b).contains(&a.id))
                        }
                        _ => true,
                    })
        });
    }

    /// A function head cannot satisfy this operand. Use the whole table, not
    /// the rows narrowed at this use: an exported requirement is checked anew.
    /// Only the trait's own module can supply a whole-operand type variable.
    pub(super) fn excludes_function_operand(&self, position: usize) -> bool {
        self.trait_.supplied_by == Supplier::Instances
            && !self.trait_.is_method()
            && !self.trait_.reads_collections()
            && !self.trait_.is_std(StdTrait::Join)
            && !self
                .context
                .borrow()
                .iter()
                .any(|r| r.trait_ == self.trait_)
            && self.table.instances.iter().all(|(trait_, instance)| {
                trait_ != &self.trait_ || !matches!(instance.heads[position], InstanceHead::Any)
            })
    }

    /// The candidates still live, for diagnostics and tests.
    pub fn candidates(&self) -> Vec<Rc<TraitInstance>> {
        self.candidates.borrow().clone()
    }

    /// Add the assumptions in scope where this obligation was minted, as rows beside
    /// its trait's instances. Only those about this obligation's trait are kept.
    pub fn assume(&self, in_scope: &[Rc<TraitRequirement>]) {
        let rows: Vec<Rc<TraitRequirement>> = in_scope
            .iter()
            .filter(|a| a.trait_ == self.trait_)
            .cloned()
            .collect();
        *self.assumptions.borrow_mut() = rows;
        *self.context.borrow_mut() = Rc::new(in_scope.to_vec());
    }

    /// Rewrite every type its assumptions state through `f`: a specialization clone
    /// re-mints the type parameters of the definitions nested in it, and its copy of
    /// an obligation must name the clone's parameters, not the original's.
    /// The held positions and frame payloads read by freshening a call obligation.
    pub(super) fn walk_copy_held(&self, v: &mut dyn super::held::HeldVisitor) {
        use super::held::{Held as Handle, HoldsSolverState};
        for row in self
            .assumptions
            .borrow()
            .iter()
            .chain(self.context.borrow().iter())
        {
            row.walk_held(v);
        }
        for ty in self.operands.borrow().iter().flatten() {
            ty.walk_held(v);
        }
        for assoc in &self.assoc {
            assoc.ty.borrow().walk_held(v);
        }
        if let Some(refinement) = self.output_refinement.borrow().as_ref() {
            refinement.walk_held(v);
        }
        for (_, effect) in self.effects() {
            v.held(Handle::Capability(effect));
        }
        for frame in self.frames.borrow().values() {
            frame.walk_held_payloads(v);
        }
        for held in self.held.borrow().values() {
            match held {
                Held::AtOneKey { app } | Held::Settled { app } => {
                    Type::FamilyApp(app.clone()).walk_held(v)
                }
                Held::Nothing | Held::AtTheBound => {}
            }
        }
    }

    /// Rewrite the family application each held answer is at through `f`: a copy's held answers
    /// stand at its own spelling of the terms.
    pub(crate) fn map_held_apps(
        &self,
        mut f: impl FnMut(&crate::ccl::ty::FamilyApp) -> crate::ccl::ty::FamilyApp,
    ) {
        for held in self.held.borrow_mut().values_mut() {
            match held {
                Held::AtOneKey { app } | Held::Settled { app } => *app = f(app),
                Held::Nothing | Held::AtTheBound => {}
            }
        }
    }

    pub(crate) fn map_assumptions(&self, mut f: impl FnMut(&Type) -> Type) {
        self.map_assumption_rows(|r| r.map_types(&mut f));
    }

    /// Rewrite each assumption and each row of the context through `f`.
    pub(crate) fn map_assumption_rows(
        &self,
        mut f: impl FnMut(&TraitRequirement) -> TraitRequirement,
    ) {
        let mut map = |rows: &[Rc<TraitRequirement>]| -> Vec<Rc<TraitRequirement>> {
            rows.iter().map(|r| Rc::new(f(r))).collect()
        };
        let assumptions = map(&self.assumptions.borrow());
        let context = map(&self.context.borrow());
        *self.assumptions.borrow_mut() = assumptions;
        *self.context.borrow_mut() = Rc::new(context);
    }

    /// Replace each variable an assumption of a reset copy states with what `resolve`
    /// settles it to, once the pin has tied it to the use's types.
    ///
    /// The variables are a specialized binding's own parameters, which a kept row
    /// ([`reset_for_specialization`](Self::reset_for_specialization)) names beside a
    /// nested definition's. An assumption is matched by equality, so it states a base
    /// rather than a variable standing for one.
    pub(crate) fn settle_assumptions(&self, mut resolve: impl FnMut(&Type) -> Option<Type>) {
        self.map_assumption_rows(|row| {
            row.read_inferred_types(|v| resolve(&Type::Infer(Rc::clone(v))))
        });
    }

    /// Add `more` to the assumptions this obligation is answered by, keeping those
    /// about its trait that it does not hold yet.
    pub(crate) fn assume_more(&self, more: &[Rc<TraitRequirement>]) {
        let mut context = (**self.context.borrow()).clone();
        let mut assumptions = self.assumptions.borrow_mut();
        for a in more {
            if !context.contains(a) {
                context.push(Rc::clone(a));
                if a.trait_ == self.trait_ {
                    assumptions.push(Rc::clone(a));
                }
            }
        }
        *self.context.borrow_mut() = Rc::new(context);
    }

    /// Reset a specialization's copy whose rows assume the specialized binding's own type
    /// parameters, `own`, alone.
    ///
    /// The copy stands where the parameters are concrete types, so an assumption
    /// about them alone no longer describes it: the copy goes back to its
    /// trait's instances and the assumptions it still needs, and nothing it had
    /// deposited stands. An assumption that also names another parameter, one of a
    /// definition nested in the clone, is the only row answering that parameter, so it
    /// is kept, its own parameters becoming the clone's variables and then the use's
    /// types ([`settle_assumptions`](Self::settle_assumptions)). A copy whose rows are
    /// all kept is not reset: they answer it as they answer the definition's obligation.
    /// Returns whether it was reset; a reset copy is [redelivered](Self::redeliver) once
    /// the clone is pinned (`src/ccl/design/type-parameters.md`, "Specialization").
    pub(super) fn reset_for_specialization(&self, own: &[TypeParamId]) -> bool {
        let names_own = |a: &Rc<TraitRequirement>| a.mentions_any(own);
        let only_own = |a: &&Rc<TraitRequirement>| names_own(a) && !a.mentions_other_than(own);
        if !self.assumptions.borrow().iter().any(|a| only_own(&a)) {
            return false;
        }
        *self.candidates.borrow_mut() = self.table.instances(&self.trait_);
        self.narrowed.set(false);
        self.selected.set(false);
        *self.comparison_rule.borrow_mut() = if self.trait_.is_structural() {
            ComparisonRule::Open
        } else {
            ComparisonRule::Absent
        };
        self.structural_rule
            .set(StructuralRule::for_trait(&self.trait_));
        let kept: Vec<Rc<TraitRequirement>> = self
            .context
            .borrow()
            .iter()
            .filter(|a| !(a.trait_ == self.trait_ && only_own(a)))
            .cloned()
            .collect();
        *self.assumptions.borrow_mut() = kept
            .iter()
            .filter(|a| a.trait_ == self.trait_)
            .cloned()
            .collect();
        *self.context.borrow_mut() = Rc::new(kept);
        for position in &self.assoc {
            position.state.set(AssocState::Open);
        }
        self.held.borrow_mut().clear();
        self.arrived.borrow_mut().clear();
        true
    }

    /// Offer this obligation everything its operand variables already carry, read
    /// transitively through variable bounds.
    ///
    /// For a specialization's [reset](Self::reset_for_specialization) copy: the
    /// copy's bounds were written directly, so they were never delivered, and the
    /// pin that ties the copy to its use's types reaches the operands only through
    /// those bounds.
    pub(crate) fn redeliver(
        self: &Rc<Self>,
        solver: &mut Solver,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let operands = self.operands.borrow().clone();
        for (pos, operand) in operands.iter().enumerate() {
            let Some(Type::Infer(var)) = operand else {
                continue;
            };
            // Each edge's substitution is composed on the way down, so a family application
            // is read in the operand's frame, its terms renamed as the edges rename them.
            let mut stack = vec![(Rc::clone(var), crate::ccl::subst::Subst::id())];
            let mut seen = std::collections::HashSet::new();
            let mut contributions = Vec::new();
            while let Some((v, frame)) = stack.pop() {
                if !seen.insert(v.uid) {
                    continue;
                }
                let lowers = Rc::clone(v.bounds(solver).lower());
                // A mirror's values reached `v` along the edge's near end.
                for bound in lowers.iter() {
                    match &bound.ty {
                        Type::Infer(below) => {
                            let rendered = bound.render_subst(solver);
                            let into = crate::ccl::subst::Subst::then(solver, &rendered, &frame);
                            stack.push((Rc::clone(below), into));
                        }
                        app @ Type::FamilyApp(_) => {
                            let rendered = bound.render_subst(solver);
                            let into = crate::ccl::subst::Subst::then(solver, &rendered, &frame);
                            let at = into
                                .copying(crate::ccl::Ids::Kept)
                                .apply_type_in(solver, app);
                            contributions.push((at, bound.origin));
                        }
                        other => contributions.push((other.clone(), bound.origin)),
                    }
                }
            }
            for (contribution, origin) in contributions {
                deliver(solver, self, pos as u8, &contribution, origin, cache)?;
            }
        }
        Ok(())
    }

    /// Whether a candidate left takes any type at operand `pos`, a type variable standing
    /// as the whole operand: the position is then no requirement on its own place.
    pub(crate) fn has_variable_at(&self, pos: u8) -> bool {
        self.candidates
            .borrow()
            .iter()
            .any(|i| i.accepts_anything_at(pos))
    }

    /// Narrow by a contribution at operand `pos` that names no head, where a candidate takes
    /// any type there: the candidates that do stay, and so do the assumptions stating that type
    /// there. Such a contribution is a product, a function, a variant, a type parameter, or a
    /// family parameter applied to terms; `offer` decides which contributions reach this.
    fn narrow_to_variables(
        self: &Rc<Self>,
        solver: &mut Solver,
        pos: u8,
        contribution: &Type,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let stated = crate::ccl::ccl_utils::strip_refinements_in(solver, contribution);
        self.assumptions
            .borrow_mut()
            .retain(|a| a.args.get(pos as usize) == Some(&stated));
        self.candidates
            .borrow_mut()
            .retain(|i| i.accepts_anything_at(pos));
        self.narrowed.set(true);
        self.try_deposit(solver, cache)
    }

    /// Whether `pos` is an argument position rather than one of the trait's operands.
    fn is_arg_slot(&self, pos: u8) -> bool {
        pos as usize >= self.trait_.arity()
    }

    /// The path an argument position stands at: its operand, then the argument index into
    /// each nominal type along the way. An operand position's path is itself.
    fn path(&self, pos: u8) -> Vec<u8> {
        let arity = self.trait_.arity() as u8;
        let slots = self.arg_slots.borrow();
        let mut path = Vec::new();
        let mut at = pos;
        while at >= arity {
            let (parent, index, _) = &slots[(at - arity) as usize];
            path.push(*index);
            at = *parent;
        }
        path.push(at);
        path.reverse();
        path
    }

    /// The argument position for the `index`th argument of the nominal type `decl` standing
    /// at `parent`, opening it if it is not open yet.
    fn arg_slot(&self, parent: u8, index: u8, decl: &Rc<NominalDecl>) -> u8 {
        let arity = self.trait_.arity();
        let mut slots = self.arg_slots.borrow_mut();
        let at = match slots
            .iter()
            .position(|(p, i, _)| *p == parent && *i == index)
        {
            Some(at) => at,
            None => {
                slots.push((parent, index, Rc::clone(decl)));
                slots.len() - 1
            }
        };
        u8::try_from(arity + at).expect("an obligation opens fewer than 256 positions")
    }

    /// The operand type a contribution `ty` at argument position `pos` stands in, for a
    /// diagnostic: the nominal types along `pos`'s path, `_` everywhere but the path.
    fn operand_around(&self, pos: u8, ty: &Type) -> (u8, Type) {
        let arity = self.trait_.arity() as u8;
        let slots = self.arg_slots.borrow();
        let mut inner = ty.clone();
        let mut at = pos;
        while at >= arity {
            let (parent, index, decl) = &slots[(at - arity) as usize];
            let args = (0..decl.params().len())
                .map(|i| {
                    if i == *index as usize {
                        inner.clone()
                    } else {
                        Type::Hole
                    }
                })
                .collect();
            inner = Type::Nominal(Rc::clone(decl), args);
            at = *parent;
        }
        (at, inner)
    }

    /// Narrow by `contribution` arriving at argument position `pos`: the instances whose
    /// heads admit it at that path stay, and so do the assumptions stating it there
    /// (`src/ccl/design/type-inference.md`, "An instance's arguments").
    ///
    /// A head narrows to the instances stating that head there or a type variable above it.
    /// Anything else, a product, a function, a variant or a type parameter, is admitted by a
    /// type variable alone, since a pattern names no other type.
    fn narrow_arg(
        self: &Rc<Self>,
        solver: &mut Solver,
        pos: u8,
        contribution: &Type,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        if matches!(offered(contribution), Offered::Unknown) {
            return Ok(());
        }
        if let Offered::Family(app) = offered(contribution)
            && self
                .assumptions
                .borrow()
                .iter()
                .any(|a| a.at_application(solver, &self.path(pos), app).is_some())
        {
            return self.narrow_family(solver, pos, app, cache);
        }
        let path = self.path(pos);
        let head = offered_head(contribution);
        let (operand, around) = self.operand_around(pos, contribution);
        let accepted = self.accepted_types_at(operand);
        let stated = crate::ccl::ccl_utils::strip_refinements_in(solver, contribution);
        self.assumptions.borrow_mut().retain(|a| {
            // A parameter admitting the entire nominal operand has already
            // matched its arguments through the stated lower bound.
            matches!(a.args.get(path[0] as usize), Some(Type::Param(_)))
                || a.args
                    .get(path[0] as usize)
                    .and_then(|arg| type_at(arg, &path[1..]))
                    .is_some_and(|t| {
                        *t == stated
                            || (head.is_some() && offered_head(t).as_ref() == head.as_ref())
                    })
        });
        self.candidates.borrow_mut().retain(|i| match &head {
            Some(h) => i.admits_at(&path, h),
            None => matches!(i.pattern_at(&path), PatternAt::Any),
        });
        self.narrowed.set(true);
        if self.exhausted() {
            if let Some(first) = head
                .as_ref()
                .and_then(|h| self.arrived_of_another_head(pos, h))
            {
                return Err(ConstrainError::NoJoin {
                    types: vec![self.operand_around(pos, &first).1, around],
                });
            }
            return Err(ConstrainError::NoTraitInstance {
                trait_: self.trait_.clone(),
                position: operand,
                found: around,
                accepted,
                operator: self.operator_node_id,
            });
        }
        if head.is_some() {
            self.arrive(pos, stated);
        }
        if let Type::Nominal(decl, args) = contribution.lets_distributed().peel_refinements() {
            self.expand(solver, pos, decl, args, cache)?;
        }
        self.try_deposit(solver, cache)
    }

    /// Open an argument position for each argument of the nominal type `decl(args…)`
    /// standing at `pos`, and offer each what its argument carries, when a candidate left
    /// tells instances apart by what stands there.
    ///
    /// An argument that is a variable is watched there, as an operand is, so the type that
    /// reaches it later narrows the candidates too; one already determined is offered now.
    fn expand(
        self: &Rc<Self>,
        solver: &mut Solver,
        pos: u8,
        decl: &Rc<NominalDecl>,
        args: &[Type],
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let path = self.path(pos);
        let distinguishes = (0..args.len()).any(|i| {
            let mut below = path.clone();
            below.push(i as u8);
            self.candidates
                .borrow()
                .iter()
                .any(|c| matches!(c.pattern_at(&below), PatternAt::Head(_)))
        }) || !self.assumptions.borrow().is_empty();
        if !distinguishes {
            return Ok(());
        }
        for (index, arg) in args.iter().enumerate() {
            let slot = self.arg_slot(pos, index as u8, decl);
            match arg.lets_distributed().peel_refinements() {
                Type::Infer(var) => {
                    let watched = Type::Infer(Rc::clone(var));
                    self.watch(solver, &watched, slot);
                    // What the variable already carries arrived before the watch. A mirror's
                    // values arrived along the edge's near end.
                    let lower: Vec<(Type, crate::ccl::subst::Subst)> =
                        Rc::clone(var.bounds(solver).lower())
                            .iter()
                            .map(|b| (b.ty.clone(), b.render_subst(solver)))
                            .collect();
                    for (bound, into) in lower {
                        match &bound {
                            Type::Infer(below) => link_watches(solver, below, var, &into, cache)?,
                            other => deliver(solver, self, slot, other, None, cache)?,
                        }
                    }
                }
                other => deliver(solver, self, slot, other, None, cache)?,
            }
        }
        Ok(())
    }

    /// An operand can also satisfy a requirement at a declared supertype. Keep
    /// those rows beside the exact ones until the other operands have arrived.
    /// For example, seeing the 0 in 0 + y cannot decide between Addable(Int, Int)
    /// and Addable(T, A) under Int <: T.
    fn match_assumptions(
        self: &Rc<Self>,
        solver: &mut Solver,
        pos: u8,
        operand: &Type,
        exact: impl Fn(&Type) -> bool,
    ) -> bool {
        let mut assumptions = self.assumptions.borrow_mut();
        let mut above = None;
        let mut accepts = |row: &Rc<TraitRequirement>| match row.args.get(pos as usize) {
            Some(arg) if exact(arg) => true,
            Some(Type::Param(p)) => above
                .get_or_insert_with(|| solver.stated_supertypes_in(operand, |_| true))
                .contains(&p.id),
            _ => false,
        };
        if !assumptions.iter().any(&mut accepts) {
            return false;
        }
        assumptions.retain(accepts);
        if assumptions.iter().any(|r| !exact(&r.args[pos as usize]))
            && (assumptions.len() > 1 || !self.candidates.borrow().is_empty())
        {
            hold(solver, self);
        }
        true
    }

    /// Narrow by a type parameter arriving at `pos`, inside the definition that
    /// declares it.
    ///
    /// An assumption naming the parameter there answers it. Otherwise an assumption may
    /// consume the operand at a supertype stated by the definition's clause. The instances
    /// and comparison rule drop out in both cases. If no assumption answers, the parameter
    /// offers its bound (`src/ccl/design/type-parameters.md`, "Obligations under assumptions").
    fn narrow_param(
        self: &Rc<Self>,
        solver: &mut Solver,
        pos: u8,
        param: &Rc<TypeParam>,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let stated = Type::Param(Rc::clone(param));
        if self.match_assumptions(solver, pos, &stated, |arg| arg == &stated) {
            self.candidates.borrow_mut().clear();
            self.rule_out_comparison_rule();
            return self.try_deposit(solver, cache);
        }
        match &param.bound {
            // The operand is this parameter, so a requirement missing further up its bound
            // chain is missing of it.
            Some(bound) => deliver(solver, self, pos, bound, None, cache).map_err(|e| match e {
                ConstrainError::MissingRequirement {
                    trait_, position, ..
                } => ConstrainError::MissingRequirement {
                    trait_,
                    position,
                    param: Rc::clone(param),
                },
                other => other,
            }),
            None => Err(ConstrainError::MissingRequirement {
                trait_: self.trait_.clone(),
                position: pos,
                param: Rc::clone(param),
            }),
        }
    }

    /// Narrow by a family application `app` at `pos`, inside the definition declaring its
    /// family.
    ///
    /// An assumption whose operand there is the family applied to its binders, as
    /// `forall (k: K) Iterable(V(k))` states, answers it at the application's terms: the row is
    /// replaced by the requirement read there, whose associated types are the member families
    /// applied to those terms ([`TraitRequirement::at_application`]). The rows and the
    /// product and collection rules then drop out, as for a type parameter an assumption names
    /// ([`narrow_param`](Self::narrow_param)). With no such assumption, the application
    /// offers the bound on the family's values at its terms, and a family with none supports
    /// nothing.
    ///
    /// A family with a bound on its values holds the answer instead ([`Held`]): applications at
    /// two different terms join at the bound, so the operand is the bound, which is offered in
    /// their place, and the answer at the first terms is deposited only once no second has
    /// arrived ([`settle_held_answers`]).
    fn narrow_family(
        self: &Rc<Self>,
        solver: &mut Solver,
        pos: u8,
        app: &crate::ccl::ty::FamilyApp,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        if let Some(result) = app.known_lookup(solver) {
            return deliver(solver, self, pos, &result, None, cache);
        }
        let bound = crate::ccl::subst::family_bound_at(solver, app);
        if bound.is_some() {
            let held = self.held.borrow().get(&pos).cloned().unwrap_or_default();
            match held {
                Held::Nothing => {}
                Held::AtOneKey { app: first, .. } if first == *app => return Ok(()),
                Held::Settled { app: first } if first == *app => return Ok(()),
                Held::AtOneKey { .. } => {
                    self.held.borrow_mut().insert(pos, Held::AtTheBound);
                    return self.offer_family_bound(solver, pos, app, cache);
                }
                Held::AtTheBound => return self.offer_family_bound(solver, pos, app, cache),
                Held::Settled { app: first } => panic!(
                    "an obligation answered at {} was offered {} after its answer was \
                     settled: every application of a family reaches an obligation inside the \
                     definition declaring it, which settles its answers when it closes",
                    Type::FamilyApp(first),
                    Type::FamilyApp(app.clone()),
                ),
            }
        }
        let answering: Vec<Rc<TraitRequirement>> = self
            .assumptions
            .borrow()
            .iter()
            .filter_map(|a| a.at_application(solver, &self.path(pos), app).map(Rc::new))
            .collect();
        if !answering.is_empty() {
            if bound.is_some() {
                self.held
                    .borrow_mut()
                    .insert(pos, Held::AtOneKey { app: app.clone() });
                hold(solver, self);
                return Ok(());
            }
            self.candidates.borrow_mut().clear();
            self.rule_out_comparison_rule();
            *self.assumptions.borrow_mut() = answering;
            return self.try_deposit(solver, cache);
        }
        // The rows already read a quantified assumption at the terms of an application that
        // arrived first. One arriving at the same terms is answered there.
        let quantified_answers = self.context.borrow().iter().any(|a| {
            a.trait_ == self.trait_
                && !a.binders.is_empty()
                && a.at_application(solver, &self.path(pos), app).is_some()
        });
        if quantified_answers
            && self.candidates.borrow().is_empty()
            && !self.assumptions.borrow().is_empty()
        {
            let first = self
                .assumptions
                .borrow()
                .iter()
                .filter_map(|answered| {
                    let path = self.path(pos);
                    type_at(answered.args.get(path[0] as usize)?, &path[1..])
                })
                .map(|t| t.peel_refinements().clone())
                .find(|t| !matches!(t, Type::FamilyApp(first) if *first == *app));
            let Some(first) = first else {
                return Ok(());
            };
            // An application at other terms holds another value, and the operand the join of the
            // two, which two applications of a family with no bound on its values do not have:
            // the program is wrong. A bounded family's are held above.
            return Err(ConstrainError::NoJoin {
                types: vec![first, Type::FamilyApp(app.clone())],
            });
        }
        self.offer_family_bound(solver, pos, app, cache)
    }

    /// Offer the bound on the values of `app`'s family at its terms, in its place at `pos`; a
    /// family with none supports nothing.
    fn offer_family_bound(
        self: &Rc<Self>,
        solver: &mut Solver,
        pos: u8,
        app: &crate::ccl::ty::FamilyApp,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let missing = || ConstrainError::MissingRequirement {
            trait_: self.trait_.clone(),
            position: pos,
            param: Rc::clone(&app.param),
        };
        match crate::ccl::subst::family_bound_at(solver, app) {
            // The operand is this application, so a requirement missing of its bound is
            // missing of the family.
            Some(bound) => deliver(solver, self, pos, &bound, None, cache).map_err(|e| match e {
                ConstrainError::MissingRequirement { .. } => missing(),
                other => other,
            }),
            None => Err(missing()),
        }
    }

    /// Settle applications of bounded families before comparing the proofs
    /// left for the complete set of operands.
    fn settle_held(
        self: &Rc<Self>,
        solver: &mut Solver,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let held = self.held.borrow().clone();
        for (pos, held) in held {
            let Held::AtOneKey { app } = held else {
                continue;
            };
            self.held
                .borrow_mut()
                .insert(pos, Held::Settled { app: app.clone() });
            let answering: Vec<_> = self
                .assumptions
                .borrow()
                .iter()
                .filter_map(|a| a.at_application(solver, &self.path(pos), &app).map(Rc::new))
                .collect();
            if answering.is_empty() {
                self.offer_family_bound(solver, pos, &app, cache)?;
            } else {
                self.candidates.borrow_mut().clear();
                self.rule_out_comparison_rule();
                *self.assumptions.borrow_mut() = answering;
            }
        }
        self.settle_competing_assumptions(solver)?;
        self.try_deposit(solver, cache)
    }

    /// Prefer an exact proof of the whole requirement. If every proof needs
    /// widening, a requested member must still have a single meaning.
    fn settle_competing_assumptions(&self, solver: &mut Solver) -> Result<(), ConstrainError> {
        let mut assumptions = self.assumptions.borrow_mut();
        let instances = !self.candidates.borrow().is_empty();
        if assumptions.is_empty() || (!instances && assumptions.len() == 1) {
            return Ok(());
        }
        let operands = self.operands();
        let actual = operands
            .iter()
            .take(self.trait_.arity())
            .map(|operand| {
                crate::ccl::infer::resolve_var_type(solver, operand.as_ref()?)
                    .ok()
                    .filter(|t| !t.former().is_unresolved())
            })
            .collect::<Option<Vec<_>>>();
        if let Some(actual) = actual {
            let exact = |r: &Rc<TraitRequirement>| {
                r.args
                    .iter()
                    .zip(&actual)
                    .all(|(arg, ty)| !matches!(arg, Type::Param(_)) || arg == ty.former())
            };
            if instances || assumptions.iter().any(exact) {
                assumptions.retain(exact);
            }
        }
        let competing = !assumptions.is_empty() && (instances || assumptions.len() > 1);
        drop(assumptions);
        if competing
            && let Some(position) = self
                .assoc
                .iter()
                .find(|p| p.requested && self.agreed_assoc(&p.name).is_none())
        {
            return Err(ConstrainError::AmbiguousAssociation {
                trait_: self.trait_.clone(),
                member: position.name.clone(),
            });
        }
        Ok(())
    }

    /// Whether every held family's declaration is among `params`.
    fn held_families_are(&self, params: &[TypeParamId]) -> bool {
        self.held.borrow().values().all(|h| match h {
            Held::AtOneKey { app } => params.contains(&app.param.id),
            _ => true,
        })
    }

    /// Read `to` at operand `pos` in the frame `original` reads `from` in ([`frames`](Self::frames)):
    /// `to` stands for `from` with the same binders in scope, as an extrusion proxy or a
    /// specialization's copy does, and `original` is this obligation or the one it copies.
    pub(super) fn copy_frame(
        &self,
        original: &TraitObligation,
        pos: u8,
        from: InferVarId,
        to: InferVarId,
    ) {
        self.copy_frame_as(original, pos, from, to, |frame| frame);
    }

    fn copy_frame_as(
        &self,
        original: &TraitObligation,
        pos: u8,
        from: InferVarId,
        to: InferVarId,
        map: impl FnOnce(crate::ccl::subst::Subst) -> crate::ccl::subst::Subst,
    ) {
        let frame = original.frames.borrow().get(&(pos, from)).cloned();
        if let Some(frame) = frame {
            self.frames.borrow_mut().insert((pos, to), map(frame));
        }
    }

    /// The substitution taking a type in `var`'s frame to the frame of the variable standing at
    /// operand `pos` ([`frames`](Self::frames)).
    fn frame_of(&self, pos: u8, var: &InferVar) -> crate::ccl::subst::Subst {
        self.frames
            .borrow()
            .get(&(pos, var.uid))
            .cloned()
            .unwrap_or_else(crate::ccl::subst::Subst::id)
    }

    /// Rule out the comparison and associated-type rules unless absent or applied.
    fn rule_out_comparison_rule(&self) {
        let mut rule = self.comparison_rule.borrow_mut();
        if matches!(*rule, ComparisonRule::Open | ComparisonRule::Pending(_)) {
            *rule = ComparisonRule::RuledOut;
        }
        if self.structural_rule.get() == StructuralRule::Open {
            self.structural_rule.set(StructuralRule::RuledOut);
        }
    }

    /// Whether no row, assumption or structural rule could still answer.
    fn exhausted(&self) -> bool {
        self.candidates.borrow().is_empty()
            && self.assumptions.borrow().is_empty()
            && !matches!(
                *self.comparison_rule.borrow(),
                ComparisonRule::Open | ComparisonRule::Pending(_) | ComparisonRule::Applied(_)
            )
            && !matches!(
                self.structural_rule.get(),
                StructuralRule::Open | StructuralRule::Applied
            )
    }

    /// What position `pos` still accepts, from the instances and the assumptions
    /// alike, for a diagnostic.
    fn accepted_types_at(&self, pos: u8) -> Vec<Type> {
        let mut out: Vec<Type> = Vec::new();
        for i in self.candidates.borrow().iter() {
            if let Some(t) = i.accepted_type(pos)
                && !out.contains(&t)
            {
                out.push(t);
            }
        }
        for a in self.assumptions.borrow().iter() {
            if let Some(arg) = a.args.get(pos as usize)
                && !out.contains(arg)
            {
                out.push(arg.clone());
            }
        }
        out
    }

    /// The type standing at each associated position, in declaration order.
    /// Freshening reads these, rewrites them, and writes them back with
    /// [`set_assoc_types`](Self::set_assoc_types).
    pub(super) fn assoc_types(&self) -> Vec<Type> {
        self.associations().map(|(_, ty)| ty).collect()
    }

    pub(in crate::ccl::infer) fn associations(&self) -> impl Iterator<Item = (&Assoc, Type)> + '_ {
        self.assoc.iter().map(|p| (&p.name, p.ty.borrow().clone()))
    }

    pub(in crate::ccl::infer) fn bind_exact_member(&self, name: &Assoc) {
        for position in &self.assoc {
            if &position.name == name {
                position.exact.set(true);
            }
        }
    }

    pub(in crate::ccl::infer) fn binds_exact_member(&self, name: &Assoc) -> bool {
        self.assoc.iter().any(|p| &p.name == name && p.exact.get())
    }

    /// Types supplied to the caller. An exact assumption or an unconditional
    /// instance can already fix the associated type. An exact assumption
    /// also supplies the type the proof records. Keep the inference slot for
    /// an answer that still depends on an operand or a value refinement.
    pub(in crate::ccl::infer) fn settle_requested_associations(
        &self,
        solver: &mut Solver,
        operands: &[&Type],
    ) -> Vec<Type> {
        if self.assoc.is_empty() {
            return Vec::new();
        }
        let instance = self.unconditional_instance(solver, operands);
        let exact_assumption = matches!(self.answer(), Answer::Assumption)
            && self.assumptions.borrow().iter().all(|row| {
                row.binders.is_empty()
                    && row.args.len() == operands.len()
                    && row
                        .args
                        .iter()
                        .zip(operands)
                        .all(|(a, b)| crate::ccl::ty::cmp_type_for_term(a, b).is_eq())
            });
        let refinement = self.output_refinement.borrow();
        self.assoc
            .iter()
            .filter(|position| position.requested)
            .map(|position| {
                if position.state.get() == AssocState::Deposited
                    && refinement.as_ref().is_none_or(|r| r.assoc != position.name)
                {
                    if exact_assumption && let Some(ty) = self.agreed_assoc(&position.name) {
                        *position.ty.borrow_mut() = ty.clone();
                        return ty;
                    }
                    if let Some(ty) = instance
                        .as_ref()
                        .and_then(|row| row.assoc_ty(&position.name))
                        && super::generalize::closed_witness(&ty)
                        && !ty.holds_type(&Type::is_unresolved)
                    {
                        return ty;
                    }
                }
                position.ty.borrow().clone()
            })
            .collect()
    }

    pub(in crate::ccl::infer) fn remember_declared_bound(
        &self,
        solver: &Solver,
        member: &Assoc,
        template: &Type,
        bound: &Type,
    ) {
        use crate::ccl::ty::FunKind;

        let Some(position) = self.assoc.iter().find(|p| p.requested && &p.name == member) else {
            return;
        };
        if !template.holds_type(&|t| {
            t.is_unresolved() || matches!(t.fun_kind(), Some(FunKind::Var(k)) if k.is_hole())
        }) || template.holds_type(&|t| {
            matches!(
                t,
                Type::Param(_) | Type::FamilyApp(_) | Type::Poly(_) | Type::Refinement(..)
            )
        }) || !crate::ccl::free_names::names_in_type_with_capabilities(template).is_empty()
        {
            return;
        }
        *position.declared_bound.borrow_mut() = DeclaredAssocBound::capture(solver, bound)
            .filter(|bound| !bound.kinds.is_empty() || !bound.capabilities.is_empty());
    }

    pub(super) fn declared_bounds(
        &self,
    ) -> impl Iterator<Item = (&Assoc, std::cell::Ref<'_, DeclaredAssocBound>)> {
        self.assoc.iter().filter_map(|p| {
            std::cell::Ref::filter_map(p.declared_bound.borrow(), Option::as_ref)
                .ok()
                .map(|bound| (&p.name, bound))
        })
    }

    /// Check the declaration's bounds on associated types the requirement need not name.
    pub(in crate::ccl::infer) fn set_requested_associations(
        obligation: &mut Rc<Self>,
        count: usize,
    ) {
        let obligation = Rc::get_mut(obligation)
            .expect("declare the associated positions before watching operands");
        for position in &mut obligation.assoc[count..] {
            position.requested = false;
        }
    }

    /// A requirement that has not been answered by a row or an in-scope assumption.
    /// An already refused obligation has its own diagnostic.
    pub(super) fn unanswered_requirement(&self) -> Option<TraitRequirement> {
        if !self.failed.get() && matches!(self.answer(), Answer::Open) {
            self.stated_requirement()
        } else {
            None
        }
    }

    /// The requirement this obligation states, as its operand and associated
    /// positions: `None` before every operand is watched, and for an obligation a
    /// product answered, whose conditions state it instead
    /// ([`narrow_product`](Self::narrow_product)).
    pub(super) fn stated_requirement(&self) -> Option<TraitRequirement> {
        // A method call is no requirement: its definition resolves it, or is refused
        // (`src/ccl/design/nominal-types.md`, "Method calls").
        if self.answered_by_comparison().is_some()
            || self.answered_structurally()
            || self.trait_.is_method()
        {
            return None;
        }
        self.relation()
    }

    /// The trait relation over the operand and associated types, independently of
    /// which candidates answered it.
    pub(super) fn relation(&self) -> Option<TraitRequirement> {
        if self.trait_.is_method() {
            return None;
        }
        let arity = self.trait_.arity();
        let operands = self.operands();
        if operands.len() < arity {
            return None;
        }
        let args = operands
            .into_iter()
            .take(arity)
            .collect::<Option<Vec<Type>>>()?;
        let assoc = self
            .assoc
            .iter()
            .filter(|p| p.requested)
            .map(|p| (p.name.clone(), p.ty.borrow().clone()))
            .collect();
        Some(TraitRequirement {
            trait_: self.trait_.clone(),
            args,
            terms: Vec::new(),
            effect_assoc: Vec::new(),
            assoc,
            binders: Vec::new(),
            output_refinement: self.output_refinement.borrow().clone(),
            at: Some(self.required_at()),
            obligation_source: Some(self.obligation_source.get()),
        })
    }

    /// Export a call through the quantified assumption that answered it at its indices.
    /// Its operand comparisons are already in the graph. The proof is needed at the
    /// assumption's operands, whose associated types supplied the answer.
    pub(super) fn scheme_relation(&self) -> Option<TraitRequirement> {
        let mut relation = self.relation()?;
        if !self.failed.get()
            && matches!(self.answer(), Answer::Assumption)
            && let [assumption] = self.assumptions.borrow().as_slice()
            && assumption.binders.is_empty()
            && assumption.terms.is_empty()
            && !self
                .context
                .borrow()
                .iter()
                .any(|row| Rc::ptr_eq(row, assumption))
        {
            relation.args.clone_from(&assumption.args);
        }
        Some(relation)
    }

    /// The scope that will select and instantiate the method, including a call passed out
    /// of its definition by [`Self::pass_method_call`].
    pub(super) fn method_level(&self) -> Option<crate::ccl::Level> {
        self.method.as_ref().map(|method| method.call.at.borrow().0)
    }

    /// The type standing at each operand and argument position, `None` where none is yet.
    pub(crate) fn operands(&self) -> Vec<Option<Type>> {
        self.operands.borrow().clone()
    }

    /// The variables watched at the operand positions, which belong to this
    /// obligation's own instantiation.
    pub(super) fn watched_operands(&self) -> Vec<Type> {
        self.operands.borrow().iter().flatten().cloned().collect()
    }

    /// Rewrite the associated positions. Freshening's second phase; see
    /// [`AssocPosition::ty`].
    pub(super) fn set_assoc_types(&self, tys: Vec<Type>) {
        debug_assert_eq!(
            tys.len(),
            self.assoc.len(),
            "an obligation's associated positions are fixed at construction",
        );
        for (position, ty) in self.assoc.iter().zip(tys) {
            *position.ty.borrow_mut() = ty;
        }
    }

    /// Reject a shape no instance can accept at position `pos`.
    ///
    /// Distinct from [`narrow`](Self::narrow) failing: nothing is *ruled out* here,
    /// because there was never a candidate to rule out. The contribution is simply
    /// outside the vocabulary the trait is defined over — or beside the product the trait
    /// has already been answered at, which is the one thing the position then accepts.
    fn reject(self: &Rc<Self>, pos: u8, found: &Type) -> Result<(), ConstrainError> {
        let accepted = match self.answered_by_comparison() {
            Some(product) => vec![product],
            None => self.accepted_types_at(pos),
        };
        Err(ConstrainError::NoTraitInstance {
            trait_: self.trait_.clone(),
            position: pos,
            found: found.clone(),
            accepted,
            operator: self.operator_node_id,
        })
    }

    /// The trait's operand positions *other* than `pos`, with what each still accepts.
    ///
    /// Every row of a trait has a type at every position the trait declares
    /// ([`Trait::arity`]), the invariant [`accepted_at`](Self::accepted_at) rests on.
    fn siblings_of(&self, pos: u8) -> Vec<(u8, Vec<InstanceHead>)> {
        let arity = self.trait_.arity();
        (0..arity as u8)
            .filter(|i| *i != pos)
            .map(|i| (i, self.accepted_at(i)))
            .collect()
    }

    /// Restrict position `pos` to instances accepting `head`, then deposit the
    /// output if that settles it.
    ///
    /// Monotone and idempotent: narrowing by a base already consistent with every
    /// candidate is a no-op, which is what makes double delivery (the same fact
    /// reaching a variable and its extrusion proxy) harmless.
    fn narrow(
        self: &Rc<Self>,
        solver: &mut Solver,
        pos: u8,
        operand: &Type,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let head = &offered_head(operand).expect("a base or nominal operand");
        // A base contradicts an applied componentwise comparison. Before a shape
        // arrives, a base rules the comparison rule out.
        {
            let mut rule = self.comparison_rule.borrow_mut();
            match &*rule {
                ComparisonRule::Applied(_) => {
                    drop(rule);
                    return self.reject(pos, &head.as_type());
                }
                ComparisonRule::Open | ComparisonRule::Pending(_) => {
                    *rule = ComparisonRule::RuledOut
                }
                ComparisonRule::Absent | ComparisonRule::RuledOut => {}
            }
        }
        // Likewise a collection the rule answered is contradicted by a base or a nominal
        // type, which before any collection rules the rule out.
        match self.structural_rule.get() {
            StructuralRule::Applied => return self.reject(pos, &head.as_type()),
            StructuralRule::Open => self.structural_rule.set(StructuralRule::RuledOut),
            StructuralRule::Absent | StructuralRule::RuledOut => {}
        }
        // A method call's receiver is one type, so a second nominal type reaching it states
        // the receiver to be two at once, as a join where the call stands does, whichever of
        // them declares the method (`src/ccl/design/nominal-types.md`, "Method calls").
        if self.trait_.is_method()
            && self.narrowed.get()
            && let InstanceHead::Nominal(arriving) = head
            && let [only] = self.candidates.borrow().as_slice()
            && let [InstanceHead::Nominal(chosen)] = only.heads()
            && chosen != arriving
        {
            return Err(ConstrainError::MethodCall(Box::new(
                crate::ccl::infer::InferError::AmbiguousReceiver {
                    method: self.trait_.name().to_string(),
                    types: (chosen.name.to_string(), arriving.name.to_string()),
                },
            )));
        }
        // Read before the mutable borrow: "what this position could have accepted" is
        // only meaningful before the contribution rules rows out.
        #[cfg(debug_assertions)]
        let accepted = self.accepted_at(pos);
        let accepted_types = self.accepted_types_at(pos);
        if !self.match_assumptions(solver, pos, operand, |arg| {
            offered_head(arg).as_ref() == Some(head)
        }) {
            self.assumptions.borrow_mut().clear();
        }
        {
            let mut candidates = self.candidates.borrow_mut();
            #[cfg(debug_assertions)]
            let before = candidates.len();
            // A candidate with no such position is one this trait's arity does not
            // reach; it cannot accept the contribution, so it drops out too.
            candidates.retain(|i| i.heads().get(pos as usize).is_some_and(|h| h.admits(head)));
            // Re-delivery of a fact already recorded is the common case and changes
            // nothing; only an actual shrink can move the verdict this obligation
            // contributes, so only a shrink is worth policing.
            #[cfg(debug_assertions)]
            if candidates.len() < before {
                assert_post_emission_narrowing_selects(solver, self, pos, head, &accepted);
            }
            drop(candidates);
            self.narrowed.set(true);
            if self.exhausted() {
                if let Some(first) = self.arrived_of_another_head(pos, head) {
                    return Err(ConstrainError::NoJoin {
                        types: vec![first, head.as_type()],
                    });
                }
                return Err(ConstrainError::NoTraitInstance {
                    trait_: self.trait_.clone(),
                    position: pos,
                    found: head.as_type(),
                    accepted: accepted_types,
                    operator: self.operator_node_id,
                });
            }
        }
        self.arrive(pos, head.as_type());
        self.try_deposit(solver, cache)
    }

    /// Record `ty`, which has a head, as having narrowed position `pos`, unless a type did
    /// before it ([`Self::arrived`](TraitObligation)).
    fn arrive(&self, pos: u8, ty: Type) {
        debug_assert!(
            offered_head(&ty).is_some(),
            "a position records only a type that narrows it by its head, not {ty}"
        );
        self.arrived.borrow_mut().entry(pos).or_insert(ty);
    }

    /// The type that first narrowed position `pos`, where its head is not `head`. That type and
    /// one of head `head` have no join, so a failure to narrow by the second is the join's
    /// failure rather than an instance's, whether or not an instance takes the second alone
    /// (`src/ccl/design/type-inference.md`, "Resolution is incremental").
    fn arrived_of_another_head(&self, pos: u8, head: &InstanceHead) -> Option<Type> {
        self.arrived
            .borrow()
            .get(&pos)
            .filter(|first| offered_head(first).as_ref() != Some(head))
            .cloned()
    }

    /// Answer a **product** contribution at `pos`: by an assumption stating that product
    /// there, or by the trait's comparison rule.
    ///
    /// The rule relates two products of the same shape when each field's components are
    /// related in turn: for `Equatable`, `{𝑎₁ … 𝑎ₙ}` and `{𝑏₁ … 𝑏ₙ}` when each pair `𝑎ᵢ`,
    /// `𝑏ᵢ` is `Equatable`. A product is no row's operand, so the rows drop out. The first
    /// product to arrive applies the rule ([`apply_comparison_rule`]), unless an assumption
    /// stating that product still answers the obligation; the rule then waits, and applies
    /// once none does. A product arriving after it has to have the same shape. A base
    /// already delivered has ruled the rule out, and a trait with no product reading has
    /// none.
    ///
    /// [`apply_comparison_rule`]: Self::apply_comparison_rule
    fn narrow_product(
        self: &Rc<Self>,
        solver: &mut Solver,
        pos: u8,
        product: &Type,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        if self
            .answered_by_comparison()
            .is_some_and(|t| matches!(t, Type::Variant(..)))
        {
            return self.reject(pos, product);
        }
        let peeled = peel_components(product);
        let stated = peeled.canonical();
        let mut assumed = self.match_assumptions(solver, pos, product, |arg| arg == &stated);
        if !assumed && let Some(arg) = self.sole_assumption_it_can_become(pos, &stated) {
            // A product of a generic use's variables arrives before its components do, so
            // it states no assumption by equality yet. Where one assumption alone states a
            // product it can become, the variables are that product's components.
            for (component, stated_component) in product_components(&stated)
                .iter()
                .zip(product_components(&arg))
            {
                if matches!(component, Type::Infer(_)) {
                    constrain_subtype(solver, component, &stated_component, cache)?;
                    constrain_subtype(solver, &stated_component, component, cache)?;
                }
            }
            self.assumptions
                .borrow_mut()
                .retain(|a| a.args.get(pos as usize) == Some(&arg));
            assumed = true;
        }
        // Nothing that could answer a product: reported against what the rows accept.
        if !assumed
            && (matches!(
                *self.comparison_rule.borrow(),
                ComparisonRule::Absent | ComparisonRule::RuledOut
            ) || !self.trait_.admits_product(&peeled))
        {
            return self.reject(pos, product);
        }
        if !assumed {
            self.assumptions.borrow_mut().clear();
        }
        self.candidates.borrow_mut().clear();
        let current = self.comparison_rule.borrow().clone();
        let (next, apply) = match current {
            ComparisonRule::Absent | ComparisonRule::RuledOut => (current, None),
            ComparisonRule::Applied(settled) => {
                if product_shape(&settled) != product_shape(&peeled) {
                    return self.reject(pos, product);
                }
                (ComparisonRule::Applied(settled), None)
            }
            ComparisonRule::Pending(settled) => {
                if product_shape(&settled) != product_shape(&peeled) {
                    (ComparisonRule::RuledOut, None)
                } else if assumed {
                    (ComparisonRule::Pending(settled), None)
                } else {
                    (ComparisonRule::Applied(settled.clone()), Some(settled))
                }
            }
            ComparisonRule::Open => {
                if assumed {
                    (ComparisonRule::Pending(peeled), None)
                } else {
                    (ComparisonRule::Applied(peeled.clone()), Some(peeled))
                }
            }
        };
        *self.comparison_rule.borrow_mut() = next;
        if self.exhausted() {
            return self.reject(pos, product);
        }
        if let Some(at) = apply {
            self.apply_comparison_rule(solver, &at, cache)?;
        }
        self.try_deposit(solver, cache)
    }

    /// A variant's component rule extends as a new tag reaches a watched operand.
    /// Each tag has one shared payload type for the comparison. Open variant bounds
    /// constrain that tag without excluding tags that arrive on later edges.
    fn narrow_variant(
        self: &Rc<Self>,
        solver: &mut Solver,
        pos: u8,
        variant: &Type,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let Type::Variant(arms, _) = variant else {
            unreachable!("a variant contribution has arms");
        };
        let current = self.comparison_rule.borrow().clone();
        let (mut known, applied) = match current {
            ComparisonRule::Open => (Vec::new(), false),
            ComparisonRule::Pending(Type::Variant(known, _)) => (known, false),
            ComparisonRule::Applied(Type::Variant(known, _)) => (known, true),
            _ => return self.reject(pos, variant),
        };
        self.candidates.borrow_mut().clear();
        let stated = variant.canonical();
        self.assumptions
            .borrow_mut()
            .retain(|a| a.args.get(pos as usize) == Some(&stated));
        let new: Vec<_> = arms
            .iter()
            .filter(|(tag, _)| !known.iter().any(|(k, _)| k == tag))
            .cloned()
            .collect();
        known.extend(new.iter().cloned());
        known.sort_by(|a, b| a.0.cmp(&b.0));

        if !applied && !self.assumptions.borrow().is_empty() {
            *self.comparison_rule.borrow_mut() = ComparisonRule::Pending(Type::variant(known));
            return self.try_deposit(solver, cache);
        }

        *self.comparison_rule.borrow_mut() = ComparisonRule::Applied(Type::variant(known.clone()));
        let added = if applied { new } else { known };
        let operands = self.watched_operands();
        if !applied {
            for operand in &operands {
                constrain_subtype(solver, operand, &Type::open_variant(Vec::new()), cache)?;
            }
        }
        let Some(outer) = operands
            .iter()
            .min_by_key(|ty| super::type_level(solver, ty))
        else {
            unreachable!("a variant comparison has a watched operand");
        };
        let _f = provenance::enter(
            self.operator_node_id,
            "infer.apply_variant_rule",
            provenance::Nature::Machinery,
        );
        for (tag, _) in added {
            let payload = Self::component_var(solver, Some(outer));
            self.require_components(solver, &[payload.clone(), payload.clone()]);
            let bound = Type::open_variant(vec![(tag, payload)]);
            for operand in &operands {
                constrain_subtype(solver, operand, &bound, cache)?;
            }
        }
        self.try_deposit(solver, cache)
    }

    /// The one assumption stating, at `pos`, a product of `stated`'s shape whose every
    /// component is `stated`'s, or one a variable component of `stated` can become.
    /// `None` when no assumption or more than one does.
    fn sole_assumption_it_can_become(&self, pos: u8, stated: &Type) -> Option<Type> {
        let fields = product_shape(stated);
        let components = product_components(stated);
        let assumptions = self.assumptions.borrow();
        let mut fitting = assumptions.iter().filter_map(|a| {
            let arg = a.args.get(pos as usize)?.canonical();
            let fits = matches!(arg, Type::Tuple(_) | Type::Record(_))
                && product_shape(&arg) == fields
                && components
                    .iter()
                    .zip(product_components(&arg))
                    .all(|(c, a)| matches!(c, Type::Infer(_)) || *c == a);
            fits.then_some(arg)
        });
        let first = fitting.next()?;
        fitting.next().is_none().then_some(first)
    }

    /// Mint the comparison rule's conditions for `product`'s shape: one obligation of this
    /// trait per field, over a variable per operand position that holds that operand's
    /// component at the field.
    ///
    /// Each operand is then bounded **above** by a product of the shape with those
    /// variables as its components. The bound states the shape every operand must have and
    /// carries each operand's components, whenever they arrive, into its own position of
    /// each field's condition. That is how the components pair: by field, one position per
    /// operand, so `𝑎ᵢ` and `𝑏ᵢ` stand at different positions of one condition and need
    /// not be one type. An upper bound states what may flow in and adds no lower bound
    /// ([`resolve_operand_requirements`]), so it decides nothing an operand does not
    /// supply. A component that is itself a product re-enters [`narrow_product`] on its
    /// condition.
    ///
    /// A variable sits at its operand's level and, where the operand is a variable, in its
    /// scope: a component flowing in from the operand must not be carried below the level it
    /// was introduced at, nor outside the binders it reads (`src/ccl/design/type-inference.md`,
    /// "The invariant").
    ///
    /// [`narrow_product`]: Self::narrow_product
    fn apply_comparison_rule(
        self: &Rc<Self>,
        solver: &mut Solver,
        product: &Type,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let operands = self.operands.borrow().clone();
        let _f = provenance::enter(
            self.operator_node_id,
            "infer.apply_comparison_rule",
            provenance::Nature::Machinery,
        );
        // `slots[f][p]`: the component operand `p` holds at the product's `f`th field, in
        // its own order ([`product_fields`]).
        let slots: Vec<Vec<Type>> = product_fields(product)
            .iter()
            .map(|_| {
                operands
                    .iter()
                    .map(|operand| Self::component_var(solver, operand.as_ref()))
                    .collect()
            })
            .collect();
        for at_field in &slots {
            self.require_components(solver, at_field);
        }
        for (pos, operand) in operands.iter().enumerate() {
            let Some(operand) = operand else {
                continue;
            };
            let shape = with_components(product, slots.iter().map(|at| at[pos].clone()));
            constrain_subtype(solver, operand, &shape, cache)?;
        }
        Ok(())
    }

    fn component_var(solver: &mut Solver, operand: Option<&Type>) -> Type {
        let level = operand.map_or(0, |ty| super::type_level(solver, ty));
        match operand {
            Some(Type::Infer(v)) => Type::Infer(InferVar::fresh_in(solver, level, &v.telescope)),
            _ => crate::ccl::infer::solver::fresh_var(solver, level),
        }
    }

    /// A component condition inherits the enclosing comparison's requirements.
    fn require_components(&self, solver: &mut Solver, operands: &[Type]) {
        let condition = TraitObligation::new(
            &self.table,
            self.trait_.clone(),
            Vec::new(),
            self.operator_node_id,
            self.required_at,
        );
        condition.assume(&self.context.borrow());
        for (pos, operand) in operands.iter().enumerate() {
            condition.watch(solver, operand, pos as u8);
        }
    }

    /// Answer the obligation by the collection rule: `contribution`, arriving at `pos`, is a
    /// structural collection, so the operand is its own `Elements`.
    ///
    /// The first collection relates the operand's variable to `Elements`, and every later
    /// contribution reaches `Elements` along that edge. Copying each contribution instead
    /// would lose the edge substitutions it was recorded under: a group-by's group is
    /// recorded with its key binder discharged by the edge, and the bare bound names the
    /// binder free.
    fn narrow_structural(
        self: &Rc<Self>,
        solver: &mut Solver,
        pos: u8,
        contribution: &Type,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        match self.structural_rule.get() {
            StructuralRule::Absent | StructuralRule::RuledOut => {
                return self.reject(pos, contribution);
            }
            StructuralRule::Applied => return Ok(()),
            StructuralRule::Open => {}
        }
        self.structural_rule.set(StructuralRule::Applied);
        self.candidates.borrow_mut().clear();
        self.rule_out_comparison_rule();
        let operand = self.operands.borrow()[pos as usize]
            .clone()
            .expect("a contribution arrives at a position `watch` has bound");
        let (operand, associated) = if self.trait_.reads_places() {
            (contribution.read_value_type().clone(), Assoc::output())
        } else {
            (operand, Assoc::Declared(ITERABLE_ELEMENTS_ASSOC.into()))
        };
        let elements = self
            .assoc
            .iter()
            .find(|p| p.name == associated)
            .expect("a structural reading has its associated value type");
        let _f = provenance::enter(
            self.operator_node_id,
            "infer.apply_structural_rule",
            provenance::Nature::Machinery,
        );
        elements.constrain_answer(solver, &operand, cache)
    }

    /// What answers this obligation, as far as the contributions that have reached it decide
    /// (`src/ccl/design/type-inference.md`, "A call reads its obligation's answer").
    ///
    /// An instance answers once it is selected, or once contributions have narrowed the
    /// candidates to one row and no assumption naming a variable or a type parameter still
    /// answers the obligation. [`try_select`](Self::try_select) leaves a compiler row over
    /// bases unselected, because the deposit settles everything it states. The only candidate
    /// of a trait nothing has narrowed has not been chosen by any operand.
    pub fn answer(&self) -> Answer {
        if self.answered_structurally() {
            return if self.trait_.reads_places() {
                Answer::Place
            } else {
                Answer::Collection
            };
        }
        if matches!(*self.comparison_rule.borrow(), ComparisonRule::Applied(_)) {
            return Answer::Comparison;
        }
        let candidates = self.candidates.borrow();
        let assumptions = self.assumptions.borrow();
        // An assumption at types naming no variable and no parameter is answered by the row
        // its types match, which narrowing leaves among the candidates.
        let assumed = assumptions
            .iter()
            .any(|a| !a.args.iter().all(Type::names_no_variable));
        match candidates.as_slice() {
            [only] if self.selected.get() || (self.narrowed.get() && !assumed) => {
                Answer::Instance(Rc::clone(only))
            }
            [] if !assumptions.is_empty() => Answer::Assumption,
            _ => Answer::Open,
        }
    }

    /// The operands match an unconditional instance of a trait that checks
    /// admissibility. Its proof carries no implementation or associated result.
    /// The instance declaration already checked the trait's own requirements.
    pub(crate) fn discharged_admissibility(&self, solver: &mut Solver, operands: &[&Type]) -> bool {
        self.trait_.0.functions.is_empty()
            && self.trait_.0.assocs.is_empty()
            && self.trait_.0.effect_assocs.is_empty()
            && self.unconditional_instance(solver, operands).is_some()
    }

    fn unconditional_instance(
        &self,
        solver: &mut Solver,
        operands: &[&Type],
    ) -> Option<Rc<TraitInstance>> {
        if self.failed.get() {
            return None;
        }
        let Answer::Instance(row) = self.answer() else {
            return None;
        };
        let mut bound = HashMap::new();
        (row.is_unconditional()
            && row.operands.len() == operands.len()
            && row
                .operands
                .iter()
                .zip(operands)
                .all(|(pattern, ty)| match_pattern(solver, pattern, ty, &mut bound)))
        .then_some(row)
    }

    /// All occurrences of a head parameter denote one type, including its uses in
    /// associated types. Check these equalities once all operands are determined.
    fn check_instance_parameters(
        self: &Rc<Self>,
        solver: &mut Solver,
        cache: &mut ConstrainCache,
        resolve: &impl Fn(&mut Solver, &Type) -> Option<Type>,
    ) -> Result<(), ConstrainError> {
        if !self.assumptions.borrow().is_empty() || self.answered_structurally() {
            return Ok(());
        }
        let operands = self.operands.borrow();
        let Some(slots) = operands.get(..self.trait_.arity()) else {
            return Ok(());
        };
        let Some(resolved) = slots
            .iter()
            .map(|slot| resolve(solver, slot.as_ref()?).filter(Type::names_no_variable))
            .collect::<Option<Vec<_>>>()
        else {
            return Ok(());
        };
        drop(operands);
        self.check_repeated_parameters(solver, cache, &resolved)?;
        if self.trait_.assoc_bounds_empty() {
            return Ok(());
        }
        let Answer::Instance(row) = self.answer() else {
            return Ok(());
        };
        let Some(bindings) = row.bind(solver, &resolved) else {
            return Ok(());
        };
        // The trait declaration has already constrained these slots. A type
        // read by another member's bound must be the instance's choice,
        // even when no caller requests it as a result.
        for position in &self.assoc {
            if self
                .trait_
                .assocs_in_bounds()
                .any(|name| name == &position.name)
                && let Some(ty) = row.assoc_ty(&position.name)
            {
                let actual = replace_params(&ty, &bindings);
                let slot = position.ty.borrow().clone();
                constrain_subtype(solver, &slot, &actual, cache)?;
            }
        }
        Ok(())
    }

    fn check_repeated_parameters(
        self: &Rc<Self>,
        solver: &mut Solver,
        cache: &mut ConstrainCache,
        resolved: &[Type],
    ) -> Result<(), ConstrainError> {
        let mut conflict = None;
        let candidates = self.candidates.borrow();
        let mut kept = Vec::with_capacity(candidates.len());
        for row in candidates.iter() {
            if row.repeats_parameter()
                && let Some(position) = row.conflicting_parameter(solver, resolved)
                && !self.compares_at_common_supertype(solver, row, resolved)
            {
                conflict = Some(position);
            } else {
                kept.push(Rc::clone(row));
            }
        }
        let Some(position) = conflict else {
            return Ok(());
        };
        drop(candidates);
        let refusal = kept
            .is_empty()
            .then(|| self.reject(position as u8, &resolved[position]));
        *self.candidates.borrow_mut() = kept;
        self.narrowed.set(true);
        if self.exhausted() {
            self.failed.set(true);
            cache.note_failure_with(None, Some(self.required_at()));
            return refusal.expect("an exhausted obligation has lost its last row");
        }
        self.try_deposit(solver, cache)
    }

    /// Whether `row` answers this comparison at its operands' common supertype, as the
    /// post-inference check does (`check::require_trait_now`). Two operands of a nominal
    /// comparison can bind a repeated parameter to different subtypes in covariant argument
    /// positions (`src/ccl/design/type-inference.md`, "A product is answered off the table").
    fn compares_at_common_supertype(
        &self,
        solver: &mut Solver,
        row: &TraitInstance,
        resolved: &[Type],
    ) -> bool {
        if !self.trait_.is_structural() {
            return false;
        }
        let [one, other] = resolved else {
            return false;
        };
        let Ok(common) = crate::ccl::infer::join_resolved_types([one, other]) else {
            return false;
        };
        row.conflicting_parameter(solver, &[common.clone(), common])
            .is_none()
    }

    /// Whether a structural rule answers this obligation.
    pub(super) fn answered_structurally(&self) -> bool {
        self.structural_rule.get() == StructuralRule::Applied
    }

    /// A collection upper bound entails the structural trait at its operand.
    /// Applying the rule already recorded the subtype edge to its associated type.
    pub(super) fn collection_bound_answers(&self, solver: &Solver) -> bool {
        if !self.trait_.reads_collections() || !self.answered_structurally() {
            return false;
        }
        let operands = self.operands.borrow();
        let [Some(operand)] = operands.as_slice() else {
            return false;
        };
        operand.has_collection_upper_bound(solver)
    }

    /// Whether a structural rule answers this obligation or remains a candidate.
    /// The requirement sweep's intersection of bases cannot state structural operands.
    pub(super) fn structural_rule_can_answer(&self) -> bool {
        matches!(
            self.structural_rule.get(),
            StructuralRule::Open | StructuralRule::Applied
        )
    }

    /// The shape selected for comparison, if a product or variant has arrived.
    pub(super) fn answered_by_comparison(&self) -> Option<Type> {
        match &*self.comparison_rule.borrow() {
            ComparisonRule::Applied(product) | ComparisonRule::Pending(product) => {
                Some(product.clone())
            }
            _ => None,
        }
    }

    /// Whether all remaining answers state the primitive operation, once they agree.
    fn primitive_refinement(&self, template: crate::ccl::RefinementTemplate) -> Option<bool> {
        let [_] = self.trait_.functions() else {
            return Some(self.trait_.is_std(StdTrait::AddableRefined));
        };
        let candidates = self.candidates.borrow();
        let mut answers = candidates
            .iter()
            .map(|row| row.primitive_refinement(&self.trait_, template))
            .chain((!self.assumptions.borrow().is_empty()).then_some(false));
        let first = answers.next()?;
        answers.all(|answer| answer == first).then_some(first)
    }

    /// Deposit the output type on `𝑂` if every surviving candidate agrees on it.
    ///
    /// An ordinary `constrain_subtype`, run **inline**: narrowing *reads nothing* off
    /// the bound graph — it consumes exactly the contribution being recorded — so
    /// there is no stale-read hazard and no reason to defer the write to a later
    /// phase. The [`Cell`] is set before constraining, so a re-entrant narrow reached
    /// through this very edge cannot deposit twice.
    pub fn try_deposit(
        self: &Rc<Self>,
        solver: &mut Solver,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        self.try_select(solver, cache)?;
        for position in &self.assoc {
            if position.state.get() == AssocState::Deposited {
                continue;
            }
            let Some(settled) = self.agreed_assoc(&position.name) else {
                continue;
            };
            let _f = provenance::enter(
                self.operator_node_id,
                "infer.try_deposit",
                provenance::Nature::Machinery,
            );
            let ty = match &*self.output_refinement.borrow() {
                Some(r)
                    if r.assoc == position.name
                        && crate::ccl::RefinementTemplate::supports_result(&settled) =>
                {
                    match self.primitive_refinement(r.template) {
                        Some(true) => r.refine(solver, settled),
                        Some(false) => settled,
                        None => {
                            if position.state.replace(AssocState::Bounded) == AssocState::Open {
                                let target = position.ty.borrow().clone();
                                constrain_subtype(solver, &target, &settled, cache)?;
                            }
                            continue;
                        }
                    }
                }
                _ => settled,
            };
            position.state.set(AssocState::Deposited);
            position.constrain_answer(solver, &ty, cache)?;
        }
        Ok(())
    }

    /// Once a contribution has left one declared instance answering this obligation, state
    /// what that instance says at the operands' types
    /// (`src/ccl/design/type-inference.md`, "Selecting a declared instance").
    ///
    /// The instance's type variables become fresh variables, and each operand is bounded
    /// **above** by the type the head names there, `Bag(𝛼)` for `Bag(T)`. That is what the
    /// instance accepts, and the bound carries the operand's arguments into `𝛼`, so the
    /// associated types the instance fixes over its variables are deposited at those
    /// arguments, and each requirement the instance states becomes an obligation of its
    /// own at them.
    ///
    /// Only after a contribution narrowed the candidates: a trait whose one instance is the
    /// only candidate before anything is known about the operands has not chosen it, and a
    /// definition that uses the trait on a parameter states the requirement rather than
    /// the instance.
    fn try_select(
        self: &Rc<Self>,
        solver: &mut Solver,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        use crate::ccl::infer_var::Telescope;

        if self.selected.get() || !self.narrowed.get() || !self.assumptions.borrow().is_empty() {
            return Ok(());
        }
        let declared = {
            let candidates = self.candidates.borrow();
            let [only] = candidates.as_slice() else {
                return Ok(());
            };
            // An instance over bases states everything at its operands, and the deposit settles
            // what it associates; one over type variables or nominal types is selected.
            if self.method.is_none() && only.is_over_bases() && !only.has_type_variables() {
                return Ok(());
            }
            Rc::clone(only)
        };
        self.selected.set(true);
        let _f = provenance::enter(
            self.operator_node_id,
            "infer.select_instance",
            provenance::Nature::Machinery,
        );
        if let Some(method) = &self.method {
            return self.select_method(&method.call, &declared);
        }
        let operands = self.operands.borrow().clone();
        let (level, telescope) = operands.iter().flatten().fold(
            (0, None::<Telescope>),
            |(level, telescope), operand| {
                let level = level.max(super::type_level(solver, operand));
                let Type::Infer(operand) = operand else {
                    unreachable!("an obligation's operand position is a watched variable");
                };
                let scope = telescope.map_or_else(
                    || operand.telescope.clone(),
                    |scope| scope.entered_from(&operand.telescope),
                );
                (level, Some(scope))
            },
        );
        let telescope = telescope.unwrap_or_default();
        // An instance parameter may receive a dependent part of an operand, such as the
        // key type of a group-by result. Its scope follows the watched operand positions.
        let fresh: HashMap<TypeParamId, Type> = declared
            .params
            .iter()
            .map(|p| {
                (
                    p.id,
                    Type::Infer(InferVar::fresh_in(solver, level, &telescope)),
                )
            })
            .collect();
        let open = |ty: &Type| replace_params(ty, &fresh);
        for (operand, stated) in operands.iter().zip(&declared.operands) {
            if let Some(operand) = operand {
                constrain_subtype(solver, operand, &open(stated), cache)?;
            }
        }
        for position in &self.assoc {
            if position.state.get() == AssocState::Deposited {
                continue;
            }
            let Some((_, stated)) = declared.assoc.iter().find(|(n, _)| *n == position.name) else {
                continue;
            };
            position.state.set(AssocState::Deposited);
            position.constrain_answer(solver, &open(stated), cache)?;
        }
        for requirement in &declared.requires {
            self.require_condition(
                solver,
                &requirement.map_types(&open),
                level,
                &telescope,
                cache,
            )?;
        }
        for (param, bound) in &declared.bounds {
            constrain_subtype(
                solver,
                &open(&Type::Param(Rc::clone(param))),
                &open(bound),
                cache,
            )?;
        }
        Ok(())
    }

    /// Queue the selected row for emission to check at the original call site
    /// (`src/ccl/design/nominal-types.md`, "Method calls").
    fn select_method(
        self: &Rc<Self>,
        call: &MethodCall,
        selected: &TraitInstance,
    ) -> Result<(), ConstrainError> {
        self.selected_row(selected)
            .as_ref()
            .map_err(|error| ConstrainError::MethodCall(error.clone()))?;
        call.selected.borrow_mut().push(Rc::clone(self));
        Ok(())
    }

    /// The target of the method call's row that `selected` is.
    fn selected_row(
        &self,
        selected: &TraitInstance,
    ) -> &Result<MethodTarget, Box<crate::ccl::infer::InferError>> {
        let [InstanceHead::Nominal(decl)] = selected.heads() else {
            unreachable!("a method's row is headed by the type declaring it")
        };
        &self
            .method
            .as_ref()
            .expect("only a method call's obligation selects a method")
            .call
            .rows
            .iter()
            .find(|row| row.decl == *decl)
            .expect("each candidate of a method call is one of its rows")
            .target
    }

    /// The method selected at this call, including a pending member of a definition group.
    pub(in crate::ccl::infer) fn selected_target(&self) -> &MethodTarget {
        let selected = self
            .selected_instance()
            .expect("a queued method has a selected row");
        self.selected_row(&selected)
            .as_ref()
            .expect("selecting an erroneous row fails at the receiver")
    }

    pub(in crate::ccl::infer) fn method_use(&self) -> MethodUse {
        let method = self
            .method
            .as_ref()
            .expect("only a method has a method use");
        let (level, telescope) = method.call.at.borrow().clone();
        MethodUse {
            level,
            telescope,
            site: method.site.clone(),
            assumptions: self.context.borrow().as_ref().clone(),
        }
    }

    pub(in crate::ccl::infer) fn deposit_method(
        &self,
        solver: &mut Solver,
        ty: Type,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let [position] = self.assoc.as_slice() else {
            unreachable!("a method's trait associates the function its call reaches")
        };
        position.state.set(AssocState::Deposited);
        let function = position.ty.borrow().clone();
        constrain_subtype(solver, &ty, &function, cache)?;
        *position.ty.borrow_mut() = ty;
        Ok(())
    }

    /// The pending call's function variable. Once a method is selected, its live instance.
    pub fn method_function(&self) -> Type {
        let [position] = self.assoc.as_slice() else {
            unreachable!("a method's trait associates the function its call reaches")
        };
        position.ty.borrow().clone()
    }

    /// Pass a method call still waiting out of the generalized definition it stands in, to
    /// the one enclosing it, at `level` and `telescope`, with `function` the type its
    /// selected method's flows into, below the call's own
    /// (`src/ccl/design/nominal-types.md`, "Method calls").
    pub fn pass_method_call(
        &self,
        level: crate::ccl::Level,
        telescope: crate::ccl::infer_var::Telescope,
        function: Type,
    ) {
        let method = self
            .method
            .as_ref()
            .expect("only a method call is passed out of its definition");
        *method.call.at.borrow_mut() = (level, telescope);
        let [position] = self.assoc.as_slice() else {
            unreachable!("a method's trait associates the function its call reaches")
        };
        *position.ty.borrow_mut() = function;
    }

    /// Mint the obligation `requirement` states, at variables of `level`, answered by the
    /// instances and by the assumptions in scope where this obligation was minted: a
    /// condition of the instance or method this obligation selects
    /// (`src/ccl/design/type-inference.md`, "Selecting a declared instance").
    fn require_condition(
        &self,
        solver: &mut Solver,
        requirement: &TraitRequirement,
        level: crate::ccl::Level,
        telescope: &crate::ccl::infer_var::Telescope,
        cache: &mut ConstrainCache,
    ) -> Result<Rc<TraitObligation>, ConstrainError> {
        let mut fresh = || Type::Infer(InferVar::fresh_in(solver, level, telescope));
        let positions: Vec<Type> = requirement.args.iter().map(|_| fresh()).collect();
        let assoc: Vec<(Assoc, Type)> = requirement
            .assoc
            .iter()
            .map(|(name, _)| (name.clone(), fresh()))
            .collect();
        let condition = TraitObligation::new(
            &self.table,
            requirement.trait_.clone(),
            assoc.clone(),
            self.operator_node_id,
            self.required_at,
        );
        condition.assume(&self.context.borrow());
        for (pos, position) in positions.iter().enumerate() {
            condition.watch(solver, position, pos as u8);
        }
        condition.try_deposit(solver, cache)?;
        for (arg, position) in requirement.args.iter().zip(&positions) {
            constrain_subtype(solver, arg, position, cache)?;
        }
        for ((_, settled), (_, named)) in assoc.iter().zip(&requirement.assoc) {
            constrain_subtype(solver, settled, named, cache)?;
        }
        Ok(condition)
    }

    /// The types the surviving instances still accept at operand position `pos`.
    ///
    /// The operand-side reading of [`agreed_assoc`](Self::agreed_assoc), and
    /// deliberately a *set* rather than an `Option`: an associated position is
    /// deposited only once the candidates agree, because depositing a guess would
    /// constrain a live program. Nothing here is deposited — the caller is choosing
    /// a type for an operand no bound will ever reach, so what it needs is the
    /// choices, not a verdict that there is exactly one.
    ///
    /// Order follows the instance table, so a caller that picks positionally picks
    /// reproducibly.
    ///
    /// Never empty for a position the trait's arity reaches: a candidate set is
    /// non-empty by invariant (emptying it is the error), and every instance of a
    /// trait carries a type at every position that trait declares.
    pub fn accepted_at(&self, pos: u8) -> Vec<InstanceHead> {
        self.candidates
            .borrow()
            .iter()
            .filter_map(|i| i.heads().get(pos as usize).cloned())
            .collect()
    }

    /// Whether a pin may select this position without contradicting the obligation.
    pub(crate) fn accepts_pin(&self, solver: &mut Solver, pos: u8, ty: &Type) -> bool {
        match ty.peel_refinements() {
            Type::Base(b) => self.accepted_bases_at(pos).contains(b),
            product @ (Type::Tuple(_) | Type::Record(_)) => {
                let rule = self.comparison_rule.borrow();
                let shape_accepted = match &*rule {
                    ComparisonRule::Open => self.trait_.admits_product(product),
                    ComparisonRule::Pending(Type::Variant(..))
                    | ComparisonRule::Applied(Type::Variant(..)) => false,
                    ComparisonRule::Pending(p) | ComparisonRule::Applied(p) => {
                        product_shape(p) == product_shape(product)
                    }
                    ComparisonRule::Absent | ComparisonRule::RuledOut => false,
                };
                shape_accepted
                    && compares_by_value(
                        solver,
                        &self.trait_,
                        product,
                        &self.context.borrow(),
                        &self.table,
                    )
            }
            // A variant delivered beside the ones the rule has seen adds its tags
            // ([`Self::narrow_variant`]), so any variant fits a rule reading variants.
            variant @ Type::Variant(..) => {
                let rule = self.comparison_rule.borrow();
                let accepted = match &*rule {
                    ComparisonRule::Open => self.trait_.admits_variant(),
                    ComparisonRule::Pending(p) | ComparisonRule::Applied(p) => {
                        matches!(p, Type::Variant(..))
                    }
                    ComparisonRule::Absent | ComparisonRule::RuledOut => false,
                };
                accepted
                    && compares_by_value(
                        solver,
                        &self.trait_,
                        variant,
                        &self.context.borrow(),
                        &self.table,
                    )
            }
            _ => false,
        }
    }

    /// The bases among [`accepted_at`](Self::accepted_at): the types a pin can choose
    /// for a variable at `pos`. A nominal head names no one type, so it is no choice.
    pub fn accepted_bases_at(&self, pos: u8) -> Vec<BaseType> {
        self.accepted_at(pos)
            .iter()
            .filter_map(|h| h.base().cloned())
            .collect()
    }

    /// The type every surviving instance associates with `name`, or `None` if
    /// they disagree — the condition a deposit waits on.
    ///
    /// Instances and assumptions are read alike: an assumption associates the type
    /// its `requires` clause names, and one that names none leaves the position
    /// open.
    fn agreed_assoc(&self, name: &Assoc) -> Option<Type> {
        // An unanswered structural rule can supply a type that no nominal row states: what it
        // associates is the operand itself.
        if self.structural_rule.get() == StructuralRule::Open
            || self
                .held
                .borrow()
                .values()
                .any(|h| matches!(h, Held::AtOneKey { .. }))
        {
            return None;
        }
        let mut settled: Option<Type> = None;
        let mut agree = |ty: Type| match &settled {
            None => {
                settled = Some(ty);
                true
            }
            Some(s) => *s == ty,
        };
        for instance in self.candidates.borrow().iter() {
            // What an instance with type variables associates is stated where it is
            // selected, at its operands' types.
            if instance.has_type_variables() {
                return None;
            }
            let ty = instance.assoc_ty(name)?;
            if !agree(ty) {
                return None;
            }
        }
        for assumption in self.assumptions.borrow().iter() {
            if !assumption.binders.is_empty() {
                return None;
            }
            let ty = assumption.assoc_ty(name)?;
            if !agree(ty.clone()) {
                return None;
            }
        }
        settled
    }
}

// Identity-based, mirroring `InferVar`/`FunKindVar`: borrow-free, so it never
// inspects the (mutable, potentially borrowed) candidate set.
impl PartialEq for TraitObligation {
    fn eq(&self, other: &Self) -> bool {
        self.uid == other.uid
    }
}
impl Eq for TraitObligation {}
impl std::hash::Hash for TraitObligation {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.uid.hash(state);
    }
}
impl fmt::Debug for TraitObligation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}#{}", self.trait_, self.uid.0)
    }
}

/// Record a watch in the run's audit trail ([`Solver`]'s `watch_log`), `(obligation,
/// position, operand type)`, which [`verify_narrowing_is_complete`] checks.
///
/// Debug-only, and wider than [`TraitObligation::operands`], which holds the current
/// type at each position because answering a product needs it. This keeps the whole
/// history — every contribution at every position, in arrival order — which is what a
/// delivery question is asked of, and which no production path may read.
#[cfg(debug_assertions)]
fn register_watch(solver: &mut Solver, obligation: &Rc<TraitObligation>, pos: u8, ty: &Type) {
    solver
        .watch_log
        .push((Rc::clone(obligation), pos, ty.clone()));
}

/// Record that `obligation` holds an answer for [`settle_held_answers`] to deposit.
fn hold(solver: &mut Solver, obligation: &Rc<TraitObligation>) {
    solver.held_answers.push(Rc::clone(obligation));
}

/// Forget every held answer of the run, whose emission failed.
pub fn clear_held_answers(solver: &mut Solver) {
    solver.held_answers.clear();
}

/// Forget the answers held at families `params` declares, whose definition was left
/// incomplete.
pub(crate) fn discard_held_answers(solver: &mut Solver, params: &[TypeParamId]) {
    solver.held_answers.retain(|o| !o.held_families_are(params));
}

/// Settle competing assumptions and answers held at one set of terms of a family
/// `params` names, or of any family where `params` is `None` ([`Held`]).
///
/// Every application of a family parameter reaches an obligation inside the definition
/// declaring it, so the definition settles its families' answers when it closes, before the
/// method calls it deferred are closed. What a specialization's copy holds after its pin is
/// settled once it has been redelivered.
pub fn settle_held_answers(
    solver: &mut Solver,
    params: Option<&[TypeParamId]>,
    cache: &mut ConstrainCache,
) -> Result<(), ConstrainError> {
    let (settling, kept): (Vec<_>, Vec<_>) = std::mem::take(&mut solver.held_answers)
        .into_iter()
        .partition(|o| params.is_none_or(|ps| o.held_families_are(ps)));
    solver.held_answers = kept;
    let mut seen = std::collections::HashSet::new();
    for obligation in settling {
        if seen.insert(obligation.uid) {
            obligation.settle_held(solver, cache)?;
        }
    }
    Ok(())
}

/// Check that eager narrowing saw everything the finished graph knows — the
/// invariant the whole mechanism rests on: **every concrete type reaching an operand
/// variable reaches its obligation**.
///
/// A variable's lower bounds are written in exactly four places, and delivery is wired into
/// every one: `constrain_go`'s two variable arms (`notify_lower` for a concrete
/// contribution, `link_watches` for a var-var edge or a refined variable's,
/// `link_barrier_watches` for a barrier variable), `extrude`'s proxy seeding
/// (`copy_watches`), and `freshen_above`'s clone (`freshen_watches`). A barrier variable
/// flowing into a watched variable carries the watches itself, so its lower bounds are
/// delivery sites too: `constrain_go`'s barrier lower-bound arm (`notify_barrier_lower`)
/// and the copies `extrude` and `freshen_above` make of it, which copy its watches.
/// `a_concrete_operand_reaches_its_obligation` has a case per mechanism, confirmed by
/// deleting the mechanism and watching only its case fail; no case reaches a barrier
/// variable's copies with a watch on it.
///
/// That the list is closed is an argument about today's code, not a property the
/// compiler enforces, and a missed delivery is quiet: an obligation that never
/// narrows leaves its output unresolved, which reads as an ordinary under-determined
/// program and can surface phases later, on an interior node, as a wall complaining
/// about a variable with no obvious connection to an operator.
///
/// After emission, the positive reading checks eager delivery. After
/// [`deliver_resolutions`], the full reading also checks operands settled by their demands.
/// A resolved instance head must have narrowed its obligation, at whichever stage decides it.
///
/// A position whose answer an assumption holds is not checked ([`Held`]). An application
/// of a bounded family that an assumption answers leaves the candidates as they are, and
/// the held answer is what the obligation settles on, so a base the operand resolves to is
/// nothing narrowing owes the candidates. A use's copy of the obligation holds the answer
/// the definition's did, while its operand reads the variable the use stands the family
/// at, which resolves to the use's base.
///
/// `resolve` is passed in because resolution lives above this module; it must be a
/// *read* of the graph (`compact` → `simplify` → `coalesce`), never something that
/// records a bound, or the check would perturb what it is checking.
#[cfg(debug_assertions)]
pub fn verify_narrowing_is_complete(
    solver: &mut Solver,
    first_watch: usize,
    resolve: impl Fn(&mut Solver, &Type) -> Option<Type>,
) {
    let log = solver.watch_log[first_watch..].to_vec();
    for (obligation, pos, operand) in &log {
        if obligation.holds_answer_at(*pos) {
            continue;
        }
        let Some(resolved) = resolve(solver, operand) else {
            // A position the program left conflicting: coalesce reports it, and
            // there is no single base narrowing could have been offered.
            continue;
        };
        let Some(head) = offered_head(&resolved) else {
            // Not a base leaf. A product owes `narrow_product`, which answers it by
            // the comparison rule — it bounds every operand by the shape and mints a
            // condition per field — rather than shrinking the candidate set this walk
            // reads. So there is no narrowing here to check against.
            continue;
        };
        let candidates = obligation.candidates();
        let path = obligation.path(*pos);
        debug_assert!(
            candidates.iter().all(|i| i.admits_at(&path, &head)),
            "trait narrowing missed a bound: operand {pos} of {obligation:?} \
             resolves to {head:?}, but its candidate set still holds {candidates:?} \
             — a decided operand did not reach its watches (see `verify_narrowing_is_complete`)",
        );
    }
}

/// Close the narrowing window: record in the run's `emission_mark` the obligation-counter
/// high-water mark at the moment the requirement sweep finished.
///
/// [`resolve_operand_requirements`] reads candidate sets as final. They are, *for
/// the obligations that matter*: a generalized definition's subtree is never
/// coalesced in place, so its variables take no new bounds afterwards, and the
/// narrowing that does continue during coalesce acts on the per-instantiation
/// clones `freshen_watches` mints — obligations that did not exist when the sweep
/// ran, and the one pass that does narrow an emission-era obligation afterwards only
/// ever *selects* from a set the sweep read. The mark is what makes that checkable
/// rather than merely argued: see [`assert_post_emission_narrowing_selects`].
///
/// The mark is a high-water mark of a process-global counter, so it is the run's own: one
/// held over from an earlier run would sit below every obligation this run mints, and
/// [`assert_post_emission_narrowing_selects`] would pass without checking.
#[cfg(debug_assertions)]
pub fn seal_emission(solver: &mut Solver) {
    debug_assert!(
        solver.emission_mark.is_none(),
        "sealing a window this run already sealed, at mark {:?}",
        solver.emission_mark,
    );
    solver.emission_mark = Some(OBLIGATION_COUNTER.load(Ordering::Relaxed));
}

/// After emission, a narrowing may only **select**: an obligation minted during
/// emission may still be narrowed, but only by delivering a base its position already
/// accepted.
///
/// This is the timing assumption [`resolve_operand_requirements`] rests on, and it
/// fails silently. The sweep's verdict is joint non-emptiness of the accepted sets it
/// reads at end of emission, so a later write that **restricts** a position past what
/// the sweep saw leaves that verdict stale. A write that picks a base from inside the
/// swept set records a choice the sweep already licensed, and re-running the sweep
/// reaches the same verdict.
///
/// The pins narrow after emission, and they are of the second kind
/// (`src/ccl/design/type-inference.md`, "Pin sites"). Each types a variable nothing
/// determined: from the type of its position when its obligations accept that
/// (`accepted_position_type` in `src/ccl/infer/solve.rs`), else from the obligations' own
/// choices. Both are selections from sets this sweep read.
///
/// An obligation minted since the mark is unconstrained: a freshened clone is a
/// per-instantiation copy the sweep never read, and one that goes unsatisfiable fails
/// by delivery.
///
/// **The sibling positions are not re-read.** Delivering to one position tightens what
/// this obligation's other positions accept (`Addable` narrowed to `Int` at position 0
/// accepts only `Int` at 1), and nothing compares that against the requirements a
/// variable standing there carries. What bounds the exposure is what a pin can deliver
/// — see `src/ccl/design/type-inference.md`, "Requirements are read together, once".
#[cfg(debug_assertions)]
fn assert_post_emission_narrowing_selects(
    solver: &Solver,
    obligation: &Rc<TraitObligation>,
    pos: u8,
    head: &InstanceHead,
    accepted: &[InstanceHead],
) {
    let Some(mark) = solver.emission_mark else {
        return;
    };
    debug_assert!(
        obligation.uid.0 >= mark || accepted.contains(head),
        "{obligation:?} was minted during emission, and narrowing it at position \
         {pos} to `{head}` restricts a set `resolve_operand_requirements` already \
         read as final ({accepted:?} did not accept it), so the sweep's verdict is \
         now stale. Either the check has to move later, or this write belongs in \
         emission.",
    );
}

/// One requirement a single operand carries: which trait asked, at which of its
/// positions, and what that position can still accept.
///
/// Several on one variable is the ordinary case — `𝑥 + 1 > 2` requires `Addable` and
/// `Orderable` of `𝑥` — and they compose exactly when some type satisfies them all.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OperandRequirement {
    /// The trait that placed the requirement.
    pub trait_: Trait,
    /// Which of its operand positions this variable stands at.
    pub position: u8,
    /// The heads still accepted there.
    pub accepted: Vec<InstanceHead>,
    /// The trait's *other* operand positions and what each still accepts.
    ///
    /// A requirement on its own reads as an unexplained demand — "only `Int` here" is
    /// a consequence, not a premise. What narrowed the position is the type that
    /// reached the operand beside it, so carrying the siblings lets a diagnostic say
    /// where the demand came from without any provenance being recorded: they are read
    /// off the same candidate set. Empty for a unary trait, which has no beside.
    pub siblings: Vec<(u8, Vec<InstanceHead>)>,
}

/// Find an operand no type can satisfy: two or more requirements on one variable
/// whose accepted sets have nothing in common.
///
/// **The one check narrowing cannot make.** Narrowing is push-based, so an obligation
/// learns only what is *delivered*, and in `λ 𝑎 → (𝑎 + 1, 𝑎 + "s")` each of the two
/// obligations was narrowed through its **other** operand — one to `{Int}`, the other
/// to `{String}`. Neither set is empty, so neither failed; nothing compared them, and
/// the definition type-checked despite being ill-typed for every possible argument.
/// Delivery cannot close this, because the hole *is* the case where no type arrives.
///
/// So the requirements are read together — the move coalesce makes on a variable's
/// bounds, applied to its obligations. `vars` is every variable minted during the run,
/// which is the only enumeration that reaches a definition: a generalized definition's
/// subtree is deliberately never coalesced in place, so walking the tree would see
/// only use-site clones, and a clone that goes unsatisfiable already fails by delivery.
///
/// Returns each offending place's variables alongside its requirements, once per place
/// and in the order the sweep reached them; the caller supplies blame, because node
/// identity belongs to the tree and not to the solver. A place that fails deposits
/// nothing, and the sweep goes on to the others.
pub fn resolve_operand_requirements(
    solver: &mut Solver,
    first_var: usize,
    cache: &mut ConstrainCache,
) -> Vec<OperandFailure> {
    // Narrowing an obligation can determine another operand, so repeat the sweep while
    // it attempts new (variable, base) pairs. Base deposits may mint suspended views of
    // earlier variables (checked by OperandDeposits::ensure); instance selection can
    // introduce new requirements. A view covered by an earlier attempt takes no new
    // deposit. With B bases and V distinct eligible variables throughout the run, at
    // most B * V + 1 passes occur. A bound on V requires termination of ordinary
    // substitution-bearing constraint closure and instance selection.
    let mut deposits = OperandDeposits::default();
    // Each failing place's variables, so a place reached again, from another root or on a
    // later pass, reports once.
    let mut failed: std::collections::HashSet<Vec<InferVarId>> = std::collections::HashSet::new();
    let mut failures = Vec::new();
    let mut reported = HashMap::new();
    loop {
        let before = deposits.attempt_count();
        // Re-read the variables every pass: narrowing can introduce new operand requirements.
        // Every variable minted by the emission being a root is what makes the sweep complete, without traversing a
        // function's domain from another place.
        let vars = solver.infer_vars()[first_var..].to_vec();
        resolve_pass(
            solver,
            &vars,
            cache,
            &mut deposits,
            &mut failed,
            &mut failures,
            &mut reported,
        );
        if deposits.attempt_count() == before {
            return group_operand_failures(failures, reported);
        }
    }
}

/// A carried conflict reports nothing when it contains every requirement of an earlier
/// conflict. Process smaller sets first so a carrier cannot hide its cause by the order the
/// solver minted its variables in.
fn group_operand_failures(
    mut failures: Vec<OperandFailure>,
    reported: HashMap<Vec<(TraitObligationId, u8)>, usize>,
) -> Vec<OperandFailure> {
    let mut positions: Vec<_> = reported.into_iter().collect();
    positions.sort_by_key(|(requirements, at)| (requirements.len(), *at));
    let mut causes: Vec<(Vec<(TraitObligationId, u8)>, usize)> = Vec::new();
    let mut carried = std::collections::HashSet::new();
    for (requirements, at) in positions {
        let cause = causes
            .iter()
            .find(|(seen, _)| seen.iter().all(|r| requirements.binary_search(r).is_ok()));
        if let Some((_, cause)) = cause {
            let OperandFailure::Unsatisfiable { vars, .. } = &mut failures[at] else {
                unreachable!("only unsatisfiable requirements are indexed")
            };
            let vars = std::mem::take(vars);
            let OperandFailure::Unsatisfiable { vars: original, .. } = &mut failures[*cause] else {
                unreachable!("only unsatisfiable requirements are indexed")
            };
            for var in vars {
                if !original.contains(&var) {
                    original.push(var);
                }
            }
            carried.insert(at);
        } else {
            causes.push((requirements, at));
        }
    }
    failures
        .into_iter()
        .enumerate()
        .filter_map(|(at, failure)| (!carried.contains(&at)).then_some(failure))
        .collect()
}

/// Offer each of `vars` that is watched and that no contribution reached the type it resolves
/// to, and answer the first obligation that refuses it with the node that placed it.
///
/// **The check delivery cannot make.** Narrowing acts on what flows into an operand, so an
/// operand bounded only from above is never offered anything and its obligations stay
/// undecided, while coalesce resolves the variable to its upper bound. A loop's positions are
/// such an operand: inference sees them only as the domain of the collection the loop
/// iterates, so the key type reaches the position variable as an upper bound
/// (`docs/chl-spec.md`, "Ordered loops"). A variable that resolves to a determined type is
/// offered it here as a contribution, and the obligation judges it as it would one that
/// arrived; one that stays a variable is offered nothing. A lower bound naming a variable
/// without a value contribution does not prevent this delivery.
///
/// Runs over the program's variables after [`resolve_operand_requirements`], whose deposits are
/// upper bounds too, and before the emission seal, since it narrows a definition's
/// obligations. It runs again over a specialization clone's variables once the pin has tied
/// them to the use's types (`infer::solve::specialize_use`), since coalescing reads the
/// answers of the clone's obligations.
pub fn deliver_resolutions<'v>(
    solver: &mut Solver,
    vars: impl IntoIterator<Item = &'v Rc<InferVar>>,
    cache: &mut ConstrainCache,
    resolve: impl Fn(&mut Solver, &Type) -> Option<Type>,
) -> Result<(), (ConstrainError, provenance::NodeId)> {
    let mut pending = BTreeMap::new();
    for var in vars {
        deliver_resolution(solver, var, cache, &resolve)?;
        for (obligation, _) in var.watches(solver) {
            if obligation.candidates.borrow().iter().any(|row| {
                row.repeats_parameter()
                    || row.has_type_variables() && !obligation.trait_.assoc_bounds_empty()
            }) {
                pending
                    .entry(obligation.uid)
                    .or_insert_with(|| Rc::clone(obligation));
            }
        }
    }
    for obligation in pending.into_values() {
        obligation
            .check_instance_parameters(solver, cache, &resolve)
            .map_err(|e| (e, obligation.operator_node_id))?;
    }
    Ok(())
}

/// Offer `var`'s resolution to every obligation watching it, if no contribution reached it.
fn deliver_resolution(
    solver: &mut Solver,
    var: &Rc<InferVar>,
    cache: &mut ConstrainCache,
    resolve: &impl Fn(&mut Solver, &Type) -> Option<Type>,
) -> Result<(), (ConstrainError, provenance::NodeId)> {
    let watches = var.watches(solver).to_vec();
    if watches.is_empty() || var.receives_a_value(solver) {
        return Ok(());
    }
    let Some(resolved) = resolve(solver, &Type::Infer(Rc::clone(var))) else {
        return Ok(());
    };
    if matches!(offered(&resolved), Offered::Unknown) {
        return Ok(());
    }
    for (obligation, pos) in watches {
        deliver(solver, &obligation, pos, &resolved, None, cache)
            .map_err(|e| (e, obligation.operator_node_id))?;
    }
    Ok(())
}

/// One step into a value: how a sub-place is reached from the place above it.
///
/// Distinguished rather than collapsed onto [`FieldKey`] because a record field and a
/// variant arm of the same name are different positions, and a function's result is
/// neither. Merging any two of them would intersect requirements that constrain
/// different values, which is how a sweep like this produces a *false* rejection.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Step {
    /// A tuple position or a record field.
    Field(FieldKey),
    /// A variant arm's payload.
    Arm(FieldKey),
    /// A function's result. Its *domain* is deliberately not a step — see
    /// [`places_under`].
    Result,
    /// A history's value (the cell or element a `Mut`/`Feed` place carries).
    HistoryValue,
}

/// The descent that reaches one place from the root of a sweep: the path of [`Step`]s
/// taken, empty at the root itself.
///
/// Only ever a **key**, and only within one [`places_under`] call — two roots' paths
/// name unrelated values and are never compared. Nothing reads it back; it exists so
/// that variables reached by different routes land in the same bucket iff they stand
/// for the same value.
type StepPath = Vec<Step>;

/// A **place**: one value, as the set of variables standing at it and every requirement
/// landing on them.
///
/// The unit a requirement actually constrains, and the reason it is not the variable:
/// `λ 𝑎 𝑏 → …` uncurries to a lambda over a tuple and rewrites each occurrence of
/// `𝑎` to a projection of it, so each occurrence has its own variable and none carries
/// both of `𝑎`'s requirements, even though both constrain one value. Curried, `𝑎` is a
/// binder its occurrences share and one variable carries both — so a place holds
/// however many variables the spelling happens to split the value across, and the
/// intersection is taken over the whole set.
#[derive(Default)]
struct Place {
    vars: Vec<Rc<InferVar>>,
    reqs: Vec<(Rc<TraitObligation>, u8)>,
}

/// Strip every refinement, as [`offered`] does: `{𝑇 | 𝑝}` constrains a place
/// exactly as `𝑇` does, so structure underneath a refinement is still structure. A held
/// `let` stands over its body's places, which the grouping reads by structure alone.
fn peel_refinements(ty: &Type) -> &Type {
    let mut cur = ty;
    loop {
        match cur {
            Type::Refinement(inner, _) => cur = inner,
            Type::Let(l) => cur = &l.body,
            _ => return cur,
        }
    }
}

/// Group everything reachable from `root` into the [`Place`] it constrains, keyed by
/// the [`StepPath`] that reaches it.
///
/// Follows **upper** bounds, because `𝑣 <: 𝑈` means `𝑣`'s value reaches `𝑈` and so a
/// requirement on `𝑈` is a requirement on `𝑣`. A variable upper bound stays at the
/// same place; a *structural* one descends — `𝑣 <: (𝑈₀, 𝑈₁)` says `𝑣`'s component 0
/// reaches `𝑈₀`, so `𝑈₀`'s requirements belong to the place one field deeper, never to
/// `𝑣` itself.
///
/// Why this reads the graph once at the end rather than reusing `link_watches`, and
/// why the grouping is what licenses each step, are in
/// `src/ccl/design/type-inference.md`, "The unit is a place, not a variable". The arms
/// below carry the per-former reason; the design doc does not repeat them.
///
/// The match on a bound's type is **exhaustive on purpose**. What the sweep reaches is
/// what "every requirement is read" means, so a new [`Type`] variant that can hold a
/// type has to fail this build and be classified deliberately — a wildcard arm would
/// let the grammar grow while the sweep quietly stopped covering it, and nothing would
/// fail. Peeling refinements at every step is the same concern one level down: matching
/// a bound's type directly would let a refined structural bound fall through to the
/// leaf arm, and the walk would stop at a place it should have descended past.
///
/// `seen` is keyed on the *pair*, so a variable revisited at a different place is
/// revisited — which is correct, and which means a cycle through a **structural** upper
/// bound (`𝑣 <: (𝑢)`, `𝑢 <: (𝑣)`) would lengthen the path forever rather than being
/// absorbed. A variable cycle is fine: the path does not grow, so `seen` closes it.
/// Nothing builds the structural kind today — source-level recursion does not reach
/// inference (a self-call is an unbound variable) and `LetRec` is born after it — so
/// this is a precondition to re-check when recursive definitions arrive, not a live
/// hazard.
fn places_under(solver: &mut Solver, root: &Rc<InferVar>) -> BTreeMap<StepPath, Place> {
    let mut out: BTreeMap<StepPath, Place> = Default::default();
    let mut seen: std::collections::HashSet<(InferVarId, StepPath)> = Default::default();
    let mut frontier = vec![(Rc::clone(root), StepPath::new())];
    while let Some((var, path)) = frontier.pop() {
        if !seen.insert((var.uid, path.clone())) {
            continue;
        }
        let entry = out.entry(path.clone()).or_default();
        entry.vars.push(Rc::clone(&var));
        for (obligation, pos) in var.watches(solver).iter() {
            // An obligation answered by a product is answered off the table, so its
            // `accepted_at` is the untouched row set and intersecting it would deposit a
            // base at a place holding a product ([`TraitObligation::narrow_product`]).
            //
            // An obligation that still holds assumptions is about a type parameter its
            // `requires` clause states, which the sweep's base intersection cannot read.
            //
            // An argument position is no requirement on its own: a type variable in a head
            // admits what no row lists, so its accepted heads are no intersection to take.
            //
            // A method call's rows are nominal types, which name no base to intersect.
            if !obligation.is_operand_requirement(*pos) {
                continue;
            }
            if !entry
                .reqs
                .iter()
                .any(|(o, p)| o.uid == obligation.uid && p == pos)
            {
                entry.reqs.push((Rc::clone(obligation), *pos));
            }
        }
        for bound in var.bounds(solver).upper().iter() {
            // Refinements are peeled at every step, for the same reason `offered` peels
            // them: `{𝑇 | 𝑝}` constrains a place exactly as `𝑇` does, so a refined
            // bound must not hide the structure underneath it.
            match peel_refinements(&bound.ty) {
                Type::Infer(up) => frontier.push((Rc::clone(up), path.clone())),
                Type::Tuple(elems) | Type::OpenTuple(elems) => {
                    for (i, elem) in elems.iter().enumerate() {
                        descend(elem, &path, Step::Field(FieldKey::Index(i)), &mut frontier);
                    }
                }
                // A component that reads an earlier one does so by index, which points at
                // nothing once the component is taken out of the telescope. The sweep takes no
                // type out: `descend` follows only an inference variable found beneath a
                // component's refinements, so the reference is never read.
                Type::DepTuple(components) => {
                    for (i, (_, elem)) in components.iter().enumerate() {
                        descend(elem, &path, Step::Field(FieldKey::Index(i)), &mut frontier);
                    }
                }
                Type::Record(fields) => {
                    for (name, ty) in fields {
                        let key = FieldKey::Name(name.clone());
                        descend(ty, &path, Step::Field(key), &mut frontier);
                    }
                }
                Type::Variant(arms, _) => {
                    for (tag, payload) in arms {
                        descend(payload, &path, Step::Arm(tag.clone()), &mut frontier);
                    }
                }
                // The result only. Two codomains consume one value and group; two
                // domains are two arguments and must not — the argument is in
                // `src/ccl/design/type-inference.md`, "The unit is a place, not a
                // variable".
                //
                // Measured, so the exclusion is not read as a known counterexample:
                // descending into the domain as well changes no test outcome. Two
                // incompatible sources for one monomorphic domain are already an
                // `IncompatibleBounds`, and a polymorphic one freshens per use. It stays
                // out because grouping distinct values is unlicensed, not because a
                // program distinguishes the two traversals.
                Type::Fun {
                    domain: _,
                    codomain,
                    ..
                } => descend(codomain, &path, Step::Result, &mut frontier),
                // The value a mutable variable or channel carries is a component of it in the
                // same sense a field is; the domain beside it is an index, not a value
                // this place holds.
                history @ Type::History { .. } => {
                    let (_, value, _) = history.history_parts().expect("matched a history");
                    descend(value, &path, Step::HistoryValue, &mut frontier)
                }
                // Leaves: nothing inside to constrain. `Base`/`UIntRange` are concrete,
                // and the rest are placeholders or nullary carriers. A witness reference
                // names a binder and holds no type.
                Type::WitnessRef(_)
                | Type::CollectionProjection(_)
                | Type::FamilyApp(_)
                | Type::Base(_)
                | Type::UIntRange(_)
                | Type::Hole
                | Type::BarrierHole(_)
                | Type::SharedHole(_)
                | Type::DataSource(_)
                | Type::Undetermined(_)
                | Type::ChanDom(_, _)
                | Type::Param(_)
                | Type::Txn(_) => {}
                // A nominal value is opaque: no operation reaches a component of it, so
                // its arguments name no place inside it.
                Type::Nominal(..) | Type::Split { .. } => {}
                // A family stands only as a nominal type's argument, so no place is inside it.
                Type::Family { .. } => {}
                Type::Poly(_) => unreachable!("a polymorphic type is never a recorded bound"),
                // `peel_refinements` returns a non-refinement by construction.
                Type::Refinement(_, _) | Type::Let(_) => {
                    unreachable!("refinements and type `let`s are peeled above")
                }
                // `BoundedHole` is a *pre-inference* annotation marker:
                // `normalize_annotation` erases it into a bounded variable before any
                // constraint is emitted, so it is never a recorded bound.
                Type::BoundedHole(_) => unreachable!(
                    "Type::BoundedHole reached the solver; `normalize_annotation` must erase it"
                ),
            }
        }
    }
    out
}

/// A concrete base already on `var` that `required` contradicts, if there is one.
///
/// Both directions are read, and neither is redundant. A **lower** bound is a value
/// that already reaches the variable — an exact annotation, a literal — and it must be
/// *below* `required`, which for two distinct bases it is not. An **upper** bound is
/// another ceiling — a monomorphic operator's operand, a bounded annotation — and two
/// distinct base ceilings have no common value under them. Either way the requirement
/// cannot be satisfied, and one of the two is what the lattice would have reported.
///
/// Bases only. A non-base lower bound reaches the obligation through `deliver`, which
/// narrows by it or rejects it ([`Offered`]); this function does not read a non-base upper
/// bound.
fn conflicting_base(
    solver: &mut Solver,
    var: &Rc<InferVar>,
    required: &BaseType,
) -> Option<BaseType> {
    let bounds = var.bounds(solver);
    bounds
        .lower()
        .iter()
        .chain(bounds.upper().iter())
        .filter_map(|b| offered_base(&b.ty))
        .find(|base| *base != required)
        .cloned()
}

/// Base-deposit attempts in the operand sweep, including conflicting attempts.
#[derive(Default)]
struct OperandDeposits {
    attempted: std::collections::HashSet<(InferVarId, BaseType)>,
}

impl OperandDeposits {
    fn attempt_count(&self) -> usize {
        self.attempted.len()
    }

    /// Ensure the operand takes the base demand at most once, directly or through an upper path.
    /// An upper variable covers a deposit only after its own attempt; visiting its lower first
    /// can add a redundant deposit. A failed attempt reports its conflict and covers that path
    /// as well.
    fn ensure(
        &mut self,
        solver: &mut Solver,
        var: &Rc<InferVar>,
        base: &BaseType,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let pair = (var.uid, base.clone());
        if self.attempted.contains(&pair) || self.entails(solver, var, base) {
            return Ok(());
        }
        self.attempted.insert(pair);
        let before = solver.infer_vars().len();
        let result = constrain_subtype(
            solver,
            &Type::Infer(Rc::clone(var)),
            &Type::Base(base.clone()),
            cache,
        );
        if cfg!(debug_assertions) {
            check_base_deposit_growth(solver, before);
        }
        result
    }

    /// Whether `var` is covered by an attempt on a variable it reaches through upper bounds:
    /// `var <: 𝑢‹σ›` and `𝑢 <: base` give `var <: base‹σ›`, which is `var <: base`,
    /// since a substitution leaves a base as it is. Only an edge with nothing on `var`'s side: under
    /// an elimination there, what lies below the base is the collection's codomain, not `var`.
    /// Every edge in the path must meet this condition.
    ///
    /// Depositing anyway is not just redundant. A suspension `𝑣‹σ›` stands at `𝑣`'s place, so it is
    /// offered `𝑣`'s deposit, and recording it carries the base down the suspension's lower bound
    /// under `σ` composed with that bound's own substitutions. The composition suspends on the
    /// variables its terms' types hold and mints the suspensions, which the next pass finds at the
    /// same places and deposits on in turn: one more pass per level of a chain of comprehensions,
    /// each over every variable.
    fn entails(&self, solver: &Solver, var: &Rc<InferVar>, base: &BaseType) -> bool {
        let mut seen = std::collections::HashSet::new();
        let mut pending = vec![Rc::clone(var)];
        while let Some(current) = pending.pop() {
            if !seen.insert(current.uid) {
                continue;
            }
            for bound in current.bounds(solver).upper().iter() {
                if bound.self_subst.is_id()
                    && let Type::Infer(up) = peel_refinements(&bound.ty)
                {
                    if self.attempted.contains(&(up.uid, base.clone())) {
                        return true;
                    }
                    pending.push(Rc::clone(up));
                }
            }
        }
        false
    }
}

/// A bare-base upper constraint can mint suspensions, but not new operand places.
/// A new suspension has one defining edge in each direction to an older variable,
/// no watches of its own, and no additional upper bounds except bases.
fn check_base_deposit_growth(solver: &Solver, before: usize) {
    for var in &solver.infer_vars()[before..] {
        let bounds = var.bounds(solver);
        let mut nonbase_uppers = bounds
            .upper()
            .iter()
            .filter(|b| !matches!(b.ty, Type::Base(_)));
        let valid = var.watches(solver).is_empty()
            && matches!(bounds.lower().as_slice(), [lower]
                if lower.self_subst.is_id()
                    && matches!(&lower.ty, Type::Infer(source) if source.uid < var.uid)
                    && nonbase_uppers.next().is_some_and(|upper|
                        upper.self_subst.is_id()
                            && upper.ty == lower.ty
                            && upper.ty_subst == lower.ty_subst)
                    && nonbase_uppers.next().is_none());
        assert!(
            valid,
            "a base deposit minted an independent operand variable {:?}",
            var.uid
        );
    }
}

/// Queue `ty` one `step` below `path`, if it is a variable once refinements are peeled.
fn descend(ty: &Type, path: &StepPath, step: Step, frontier: &mut Vec<(Rc<InferVar>, StepPath)>) {
    if let Type::Infer(up) = peel_refinements(ty) {
        let mut deeper = path.clone();
        deeper.push(step);
        frontier.push((Rc::clone(up), deeper));
    }
}

fn resolve_pass(
    solver: &mut Solver,
    vars: &[Rc<InferVar>],
    cache: &mut ConstrainCache,
    deposits: &mut OperandDeposits,
    failed: &mut std::collections::HashSet<Vec<InferVarId>>,
    failures: &mut Vec<OperandFailure>,
    reported: &mut HashMap<Vec<(TraitObligationId, u8)>, usize>,
) {
    let original_obligations = std::cell::OnceCell::new();
    for root in vars {
        for place in places_under(solver, root).into_values() {
            if place.reqs.is_empty() {
                continue;
            }
            let mut key: Vec<InferVarId> = place.vars.iter().map(|v| v.uid).collect();
            key.sort();
            if failed.contains(&key) {
                continue;
            }
            // Blame candidates, narrowest first: the variables standing at the place,
            // then the variable the walk reached them from. An *interior* place is
            // reached only through a bound, and blame deliberately does not follow
            // bounds, so no node's type can ever name a variable standing there —
            // without the root as a candidate the walk finds nothing and lands on the
            // tree root, which is a different statement entirely rather than a wider one.
            let blame = || -> Vec<InferVarId> {
                place
                    .vars
                    .iter()
                    .map(|v| v.uid)
                    .chain(std::iter::once(root.uid))
                    .collect()
            };
            let mut requirements: Vec<OperandRequirement> = place
                .reqs
                .iter()
                .map(|(obligation, pos)| OperandRequirement {
                    trait_: obligation.trait_.clone(),
                    position: *pos,
                    accepted: obligation.accepted_at(*pos),
                    siblings: obligation.siblings_of(*pos),
                })
                .collect();
            // Sorted so a diagnostic lists them the same way for programs that differ
            // only in spelling. `place.reqs` is in traversal order, which currying
            // changes; the verdict does not depend on it, and the message should not
            // either. A nominal type has no order ([`crate::ccl::nominal::DeclMap`]), so
            // the heads sort by how the diagnostic writes them.
            requirements.sort_by_cached_key(|r| {
                let written = |heads: &[InstanceHead]| -> Vec<String> {
                    heads.iter().map(ToString::to_string).collect()
                };
                let siblings: Vec<(u8, Vec<String>)> = r
                    .siblings
                    .iter()
                    .map(|(pos, heads)| (*pos, written(heads)))
                    .collect();
                (r.trait_.clone(), r.position, written(&r.accepted), siblings)
            });
            debug_assert!(
                requirements.iter().all(|r| !r.accepted.is_empty()),
                "a live obligation accepts something at every position its trait \
                 declares, but {requirements:?} has an empty set — either a candidate \
                 set was emptied without raising, or a watch was placed past its \
                 trait's arity",
            );
            // The intersection: heads every requirement at this place accepts.
            // Commutative, so the verdict does not depend on traversal order.
            // Owned rather than borrowed from `requirements`, which the failure arms
            // below move into the diagnostic.
            let common: Vec<InstanceHead> = requirements[0]
                .accepted
                .iter()
                .filter(|base| requirements[1..].iter().all(|r| r.accepted.contains(base)))
                .cloned()
                .collect();
            match common.as_slice() {
                // Nothing satisfies every requirement, so no argument ever could.
                [] => {
                    failed.insert(key);
                    let originals = original_obligations.get_or_init(|| {
                        let solver = &*solver;
                        vars.iter()
                            .flat_map(|var| var.watches(solver))
                            .filter(|(o, _)| o.uid == o.obligation_source.get())
                            .map(|(o, _)| (o.uid, Rc::clone(o)))
                            .collect()
                    });
                    let mut sources: Vec<_> = place
                        .reqs
                        .iter()
                        .map(|(o, pos)| (o.requirement_source(*pos, originals), *pos))
                        .collect();
                    sources.sort();
                    sources.dedup();
                    let vars = blame();
                    if let Some(&index) = reported.get(&sources) {
                        let OperandFailure::Unsatisfiable { vars: seen, .. } = &mut failures[index]
                        else {
                            unreachable!("only unsatisfiable requirements are indexed")
                        };
                        for var in vars {
                            if !seen.contains(&var) {
                                seen.push(var);
                            }
                        }
                    } else {
                        reported.insert(sources, failures.len());
                        failures.push(OperandFailure::Unsatisfiable { vars, requirements });
                    }
                }
                // A nominal type at any arguments determines no one type, so there is nothing
                // to deposit; the instance an obligation selects states its own types
                // ([`TraitObligation::try_select`]).
                [InstanceHead::Nominal(_)] => {}
                // Exactly one base left: the requirements *determine* this value, so say
                // so on the lattice rather than keeping it to ourselves. This is the
                // write-back that makes `λ 𝑥 → 𝑥 + 1` infer `Int ⇒ Int` instead of
                // leaving the parameter open, and it is what lets a requirement collide
                // with an ordinary bound — an annotation, or a monomorphic operator's
                // operand — which comparing requirements against each other cannot do.
                //
                // An **upper** bound, and the polarity is the whole argument for why
                // this is not "recovering information the program should have supplied":
                // it states what may flow in, which is exactly what the requirement
                // says. It adds no lower bound, so a genuinely under-connected value is
                // still under-determined afterwards.
                [InstanceHead::Base(only)] => {
                    // Read the lattice before writing to it, for every variable at the
                    // place. `constrain_subtype` *records* a bound rather than checking it
                    // against the ones already there, so a requirement contradicting an
                    // annotation or a monomorphic operator's operand would otherwise
                    // surface at coalesce as a bare `IncompatibleBounds` — twice, once per
                    // direction, and with no mention of the trait that demanded it. The
                    // facts are all here, so the diagnostic is made here.
                    if let Some(found) = place
                        .vars
                        .iter()
                        .find_map(|var| conflicting_base(solver, var, only))
                    {
                        failed.insert(key);
                        failures.push(OperandFailure::ContradictsBound {
                            vars: blame(),
                            requirements,
                            required: (*only).clone(),
                            found,
                        });
                        continue;
                    }
                    for var in &place.vars {
                        if let Err(error) = deposits.ensure(solver, var, only, cache) {
                            failures.push(OperandFailure::Conflict {
                                vars: blame(),
                                error,
                                origins: cache.take_failure(),
                            });
                            failed.insert(key.clone());
                        }
                    }
                    if failed.contains(&key) {
                        continue;
                    }
                    // The bound alone does not reach the obligations at this place: it
                    // is an *upper* bound and narrowing consumes lower ones. So tell
                    // them directly. This is not new information — the intersection just
                    // proved the place accepts nothing else — but recording it is what
                    // lets the fact travel: pinning `𝑎` to `Int` leaves `Addable(𝑎, 𝑏)`
                    // with one row, which determines `𝑏` next round.
                    for (obligation, pos) in &place.reqs {
                        let operand = Type::Base(only.clone());
                        if let Err(error) = obligation.narrow(solver, *pos, &operand, cache) {
                            debug_assert!(
                                false,
                                "narrowing by a base the intersection just proved \
                                 acceptable emptied {obligation:?} at operand {pos}",
                            );
                            failures.push(OperandFailure::Conflict {
                                vars: blame(),
                                error,
                                origins: cache.take_failure(),
                            });
                        }
                    }
                }
                // Several bases still satisfy everything: the requirements genuinely do
                // not pin the value, and leaving it open is the honest answer.
                _ => {}
            }
        }
    }
}

/// Why [`resolve_operand_requirements`] rejected a value.
pub enum OperandFailure {
    /// No type satisfies every requirement on it — ill-typed for every argument.
    Unsatisfiable {
        /// Blame candidates, narrowest first: the variables standing at the offending
        /// place, then the variable the walk reached them from. The caller takes the
        /// first one the expression tree actually mentions.
        ///
        /// The root is on the list because it is the only candidate an *interior* place
        /// has. Such a place is reached through a bound, and blame is structural —
        /// deliberately not following bounds — so no node's type ever names a variable
        /// standing there, and a list of those alone would always come up empty.
        vars: Vec<InferVarId>,
        /// Every requirement landing on that place.
        requirements: Vec<OperandRequirement>,
    },
    /// The requirements determine one base, and the value already carries a different
    /// one — from an annotation, a literal, or a monomorphic operator's operand.
    ///
    /// Distinct from [`Unsatisfiable`](Self::Unsatisfiable): there the requirements
    /// contradict *each other*, and no bound need exist at all. Here each requirement
    /// is satisfiable and they agree with one another; what they agree on is what the
    /// program has already ruled out. Both are "no argument could work", found by
    /// different comparisons, and only this one has a type to point at.
    ContradictsBound {
        /// Blame candidates, as [`Unsatisfiable::vars`](Self::Unsatisfiable).
        vars: Vec<InferVarId>,
        /// The requirements, which together determined `required`.
        requirements: Vec<OperandRequirement>,
        /// The base they determine.
        required: BaseType,
        /// The base already on the value.
        found: BaseType,
    },
    /// A deposited requirement conflicts with a transitive bound. The direct base
    /// check sees only the bounds on the place; recording the deposit follows their
    /// edges too. Wrong-base checked lookup keys reach this path.
    Conflict {
        /// Variables naming the place whose deposit failed.
        vars: Vec<InferVarId>,
        /// Whatever the lattice objected to.
        error: ConstrainError,
        /// The recorded sources on the failed edge.
        origins: (
            Option<crate::ccl::infer_var::Origin>,
            Option<crate::ccl::infer_var::Origin>,
        ),
    },
}

/// What a bound contribution tells a trait about the position it landed on.
///
/// `offer` is the one place that picks the narrowing for a contribution. `Unknown` narrows
/// nothing. At an operand position where a candidate takes any type ([`InstanceHead::Any`]), a
/// `Product`, `NotABase`, `Param` or `Family` contribution keeps those candidates and the
/// assumptions stating that type (`TraitObligation::narrow_to_variables`). An argument position
/// is narrowed by `TraitObligation::narrow_arg` instead.
pub enum Offered<'a> {
    /// A base leaf, with refinements peeled — the fact narrowing consumes.
    Base(&'a BaseType),
    /// Nothing known here yet: an inference variable, a hole, or a transient place type
    /// whose payload arrives separately (a `Feed`; a `Mut` is dereferenced before the
    /// variable arms, so it never reaches a watch).
    Unknown,
    /// A determined **product** — a tuple or a record.
    ///
    /// At an operand position where no candidate takes any type,
    /// `TraitObligation::narrow_product` answers it by an assumption stating that product or
    /// by the comparison rule of a [structural](Trait::is_structural) trait, and rejects it in
    /// every other case.
    Product(&'a Type),
    /// A determined nominal type. A row keys on its declaration as
    /// [`InstanceHead::Nominal`].
    Nominal(&'a Rc<NominalDecl>),
    /// A determined type that is neither a base leaf, a product nor a nominal type — a
    /// variant or a function.
    ///
    /// At an operand position where no candidate takes any type, the requirement fails here
    /// (`TraitObligation::reject`) rather than going unresolved. The exception is a data
    /// function, which is a structural collection that [`offered`] maps to `NotABase`. For a
    /// trait that [reads collections](Trait::reads_collections), `offer` sends a structural
    /// collection to `TraitObligation::narrow_collection` before reading `offered`, and the
    /// collection rule answers it there.
    NotABase,
    /// A type parameter, inside the definition that declares it. It supports what
    /// its bound supports, and nothing if it has none
    /// (`src/ccl/design/type-parameters.md`, "Obligations under assumptions").
    Param(&'a Rc<TypeParam>),
    /// A family parameter applied to terms, `V(k)`, inside the definition that declares it. It
    /// supports what a requirement under `forall` states of its values, read at its terms, and
    /// otherwise what the bound on its values supports
    /// (`src/ccl/design/type-parameters.md`, "Obligations under assumptions").
    Family(&'a crate::ccl::ty::FamilyApp),
}

/// `product` with every component's refinements peeled, recursively through nested products.
///
/// A refinement does not affect a trait, so what a product contribution says about the
/// positions beside it is its shape and their bases — never `(Int@1, Int@2)`, which would
/// hold the sibling to one pair of literals. [`offered`] peels the base case for the same
/// reason; a product's components are where the same peel belongs.
fn peel_components(product: &Type) -> Type {
    fn peeled(ty: &Type) -> Type {
        let bare = {
            let mut cur = ty;
            while let Type::Refinement(inner, _) = cur {
                cur = inner;
            }
            cur
        };
        match bare {
            Type::Tuple(_) | Type::Record(_) => peel_components(bare),
            other => other.clone(),
        }
    }
    match product {
        Type::Tuple(elems) => Type::Tuple(elems.iter().map(peeled).collect()),
        Type::Record(fields) => Type::Record(
            fields
                .iter()
                .map(|(name, ty)| (name.clone(), peeled(ty)))
                .collect(),
        ),
        other => unreachable!("`peel_components` is reached only for a product, got {other:?}"),
    }
}

/// A product's field keys, which is what makes two products the same shape.
pub(crate) fn product_fields(product: &Type) -> Vec<FieldKey> {
    match product {
        Type::Tuple(elems) => (0..elems.len()).map(FieldKey::Index).collect(),
        Type::Record(fields) => fields
            .iter()
            .map(|(name, _)| FieldKey::Name(name.clone()))
            .collect(),
        other => unreachable!("`product_fields` is reached only for a product, got {other:?}"),
    }
}

/// A product's fields in a canonical order, for deciding whether two products are the same
/// shape.
///
/// `Type::Record` holds a `Vec` that no construction site orders, so two spellings of one
/// record shape reach here with their fields in different orders.
pub(crate) fn product_shape(product: &Type) -> Vec<FieldKey> {
    let mut fields = product_fields(product);
    fields.sort();
    fields
}

/// `product` with its components replaced by `components`, given in its own field order
/// ([`product_fields`]).
fn with_components(product: &Type, components: impl IntoIterator<Item = Type>) -> Type {
    let mut components = components.into_iter();
    let mut next = || {
        components
            .next()
            .expect("one component per field of the product")
    };
    match product {
        Type::Tuple(elems) => Type::Tuple(elems.iter().map(|_| next()).collect()),
        Type::Record(fields) => Type::Record(
            fields
                .iter()
                .map(|(name, _)| (name.clone(), next()))
                .collect(),
        ),
        other => unreachable!("`with_components` is reached only for a product, got {other:?}"),
    }
}

/// A product's component types, in the product's own field order: the order
/// [`product_fields`] lists the fields in.
pub(crate) fn product_components(product: &Type) -> Vec<Type> {
    match product {
        Type::Tuple(elems) => elems.clone(),
        Type::Record(fields) => fields.iter().map(|(_, ty)| ty.clone()).collect(),
        other => unreachable!("`product_components` is reached only for a product, got {other:?}"),
    }
}

/// The payload comparisons a pair of variants requires. A tag present in only one
/// operand needs an equatable payload all the same.
pub(in crate::ccl::infer) fn variant_payload_pairs<'a>(
    a: &'a Type,
    b: &'a Type,
) -> Option<Vec<[&'a Type; 2]>> {
    let (Type::Variant(left, _), Type::Variant(right, _)) =
        (a.peel_refinements(), b.peel_refinements())
    else {
        return None;
    };
    let pairs = left
        .iter()
        .map(|(tag, payload)| {
            let other = right
                .iter()
                .find(|(k, _)| k == tag)
                .map(|(_, t)| t)
                .unwrap_or(payload);
            [payload, other]
        })
        .chain(
            right
                .iter()
                .filter(|(tag, _)| !left.iter().any(|(k, _)| k == tag))
                .map(|(_, payload)| [payload, payload]),
        )
        .collect();
    Some(pairs)
}

/// What `ty` offers a trait.
///
/// Refinements are peeled here and nowhere else, which is the whole of "a refinement
/// does not affect a trait": the fact is read off the base, at the moment the base
/// arrives.
pub fn offered(ty: &Type) -> Offered<'_> {
    let mut cur = ty;
    while let Type::Refinement(inner, _) = cur {
        cur = inner;
    }
    match cur {
        Type::Base(b) => Offered::Base(b),
        // A dense index range is a refined UInt, just as an explicit predicate is.
        Type::UIntRange(_) => Offered::Base(&BaseType::UInt),
        // A product is determined and is not a base, but it has components a
        // structural trait can be asked of ([`Trait::is_structural`]).
        Type::Tuple(_) | Type::Record(_) => Offered::Product(cur),
        // Sums and functions are fully determined and are not bases. A collection compared
        // or added is the same mistake as a variant.
        Type::Variant(_, _) | Type::Fun { .. } => Offered::NotABase,
        // A nominal type satisfies the traits its module's instances name.
        Type::Nominal(decl, _) => Offered::Nominal(decl),
        Type::Param(param) => Offered::Param(param),
        Type::FamilyApp(app) => Offered::Family(app),
        // Everything else is either a variable, a placeholder, or a carrier whose
        // payload reaches the watch by another route.
        _ => Offered::Unknown,
    }
}

/// The base `ty` offers, if any — for callers that only need the narrowing fact.
pub fn offered_base(ty: &Type) -> Option<&BaseType> {
    match offered(ty) {
        Offered::Base(b) => Some(b),
        _ => None,
    }
}

/// The instance head `ty` offers, if it offers one: a base or a nominal type.
pub fn offered_head(ty: &Type) -> Option<InstanceHead> {
    match offered(ty) {
        Offered::Base(b) => Some(InstanceHead::Base(b.clone())),
        Offered::Nominal(decl) => Some(InstanceHead::Nominal(Rc::clone(decl))),
        Offered::Unknown
        | Offered::Product(_)
        | Offered::NotABase
        | Offered::Param(_)
        | Offered::Family(_) => None,
    }
}

/// Propagate `upper`'s obligations down to `lower` when the edge `lower <: upper` is
/// recorded, and deliver what `lower` already knows.
///
/// A concrete type does **not** reliably reach a watched variable through the bound
/// closure alone, and the exception is the common case rather than a corner. When
/// `lower` and `upper` sit at different polymorphism levels — which is exactly what a
/// `let` RHS produces, since it is emitted one level deeper — the edge is recorded by
/// the arm whose closure runs against the *other* side's bounds, so a concrete type
/// already sitting on `lower` is never re-offered to `upper`, and one arriving later
/// closes against uppers that do not include it. The graph is still correct; it is
/// only *transitively* readable, which is a thing coalesce does and constraint
/// emission does not.
///
/// So the watch follows the edge, in the direction information flows: down, to the
/// variables feeding the watched one. This is what a var-var kind edge does
/// (`constrain_fun_kind`, recorded on both sides) — a kind force propagates along stored
/// links for the same reason, and for kinds it is the only mechanism because a force is
/// a flag rather than a bound.
///
/// Recursion is bounded by the watch set only ever growing: a variable that gains
/// nothing new stops the walk, which is what makes this safe on the cyclic bound
/// graph a recurrence produces.
///
/// `into` takes a type in `lower`'s frame to `upper`'s, the edge's substitution: a family
/// application `lower` carries reads terms, which the obligation reads where `upper` stands.
pub(super) fn link_watches(
    solver: &mut Solver,
    lower: &Rc<InferVar>,
    upper: &Rc<InferVar>,
    into: &crate::ccl::subst::Subst,
    cache: &mut ConstrainCache,
) -> Result<(), ConstrainError> {
    let incoming = {
        let watches = upper.watches(solver);
        if watches.is_empty() {
            return Ok(());
        }
        watches.to_vec()
    };
    let added: Vec<(Rc<TraitObligation>, u8)> = {
        let watches = lower.watches_mut(solver);
        incoming
            .into_iter()
            .filter(|(ob, pos)| {
                let fresh = !watches.iter().any(|(o, p)| o.uid == ob.uid && p == pos);
                if fresh {
                    watches.push((Rc::clone(ob), *pos));
                }
                fresh
            })
            .collect()
    };
    if added.is_empty() {
        return Ok(());
    }
    for (obligation, pos) in &added {
        let frame = crate::ccl::subst::Subst::then_in(
            solver,
            into,
            &obligation.frame_of(*pos, upper),
            &lower.telescope,
        );
        if !frame.is_id() {
            obligation
                .frames
                .borrow_mut()
                .insert((*pos, lower.uid), frame);
        }
    }

    // Whatever `lower` already carries is information the obligation has not been
    // offered — it arrived before the edge existed. Each lower bound that is not a variable
    // is delivered as `notify_lower` delivers one arriving later, and `offer` decides what
    // it says to the obligation. A variable below `lower` gains the watch in turn.
    let (contributions, above, below, barriers_below) = {
        let (lowers, uppers) = {
            let bounds = lower.bounds(solver);
            (Rc::clone(bounds.lower()), Rc::clone(bounds.upper()))
        };
        let contributions: Vec<(Type, Option<crate::ccl::infer_var::Origin>)> = lowers
            .iter()
            .filter(|b| !matches!(b.ty, Type::Infer(_)))
            // A family application reads terms, rendered where `lower` stands and read by each
            // obligation in its operand's frame ([`deliver_in_frame`]).
            .map(|b| match &b.ty {
                Type::FamilyApp(_) => (
                    b.render_subst(solver)
                        .copying(crate::ccl::Ids::Kept)
                        .apply_type_in(solver, &b.ty),
                    b.origin,
                ),
                _ => (b.ty.clone(), b.origin),
            })
            .collect();
        // An obligation that reads upper bounds reads `lower`'s as [`notify_upper`] delivers
        // them.
        let above: Vec<(Type, Option<crate::ccl::infer_var::Origin>)> =
            uppers.iter().map(|b| (b.ty.clone(), b.origin)).collect();
        // A mirror's watches were linked along the edge's near end.
        let below: Vec<(Rc<InferVar>, crate::ccl::subst::Subst)> = lowers
            .iter()
            .filter_map(|b| match &b.ty {
                Type::Infer(v) if !v.is_barrier() => Some((Rc::clone(v), b.render_subst(solver))),
                _ => None,
            })
            .collect();
        let barriers_below: Vec<Rc<InferVar>> = lowers
            .iter()
            .filter_map(|b| match &b.ty {
                Type::Infer(barrier) if barrier.is_barrier() => Some(Rc::clone(barrier)),
                _ => None,
            })
            .collect();
        (contributions, above, below, barriers_below)
    };
    for (obligation, pos) in &added {
        for (contribution, origin) in &contributions {
            deliver_in_frame(
                solver,
                obligation,
                *pos,
                lower,
                contribution,
                *origin,
                cache,
            )?;
        }
        for (bound, origin) in &above {
            if reads_upper(solver, obligation, bound) {
                deliver(solver, obligation, *pos, bound, *origin, cache)?;
            }
        }
    }
    // Transitivity: anything flowing into `lower` flows into `upper` too.
    for (v, into) in below {
        link_watches(solver, &v, lower, &into, cache)?;
    }
    for barrier in barriers_below {
        link_barrier_watches(solver, &barrier, lower, cache)?;
    }
    Ok(())
}

/// Propagate `upper`'s obligations to the barrier variable `lower` when the edge
/// `lower <: upper` is recorded, and deliver `lower`'s lower bounds to the obligations
/// it gains.
///
/// A barrier variable's lower bounds are not closed against `upper`: the edge sits in
/// `upper`'s lower bounds, and `upper` resolves through the barrier variable's
/// resolution. That resolution has the base of a lower bound, because dropping
/// refinements leaves the base, so a lower bound's base is what narrows `upper`'s
/// obligations. Lower bounds arriving after the edge are delivered by
/// [`notify_barrier_lower`].
pub(super) fn link_barrier_watches(
    solver: &mut Solver,
    lower: &Rc<InferVar>,
    upper: &Rc<InferVar>,
    cache: &mut ConstrainCache,
) -> Result<(), ConstrainError> {
    let incoming = upper.watches(solver).to_vec();
    let added: Vec<(Rc<TraitObligation>, u8)> = {
        let watches = lower.watches_mut(solver);
        incoming
            .into_iter()
            .filter(|(ob, pos)| {
                let fresh = !watches.iter().any(|(o, p)| o.uid == ob.uid && p == pos);
                if fresh {
                    watches.push((Rc::clone(ob), *pos));
                }
                fresh
            })
            .collect()
    };
    if added.is_empty() {
        return Ok(());
    }
    // Snapshot: a delivery re-enters `constrain_go`, which can add a lower bound here.
    let lowers = lower.bounds(solver).lower().to_vec();
    for (obligation, pos) in &added {
        for bound in &lowers {
            deliver(solver, obligation, *pos, &bound.ty, bound.origin, cache)?;
        }
    }
    Ok(())
}

/// Deliver a lower bound of the barrier variable `barrier` to every obligation watching
/// it: the counterpart of [`notify_lower`] for the barrier variable's lower-bound arm in
/// `constrain_go`.
pub(super) fn notify_barrier_lower(
    solver: &mut Solver,
    barrier: &Rc<InferVar>,
    contribution: &Type,
    cache: &mut ConstrainCache,
) -> Result<(), ConstrainError> {
    // Snapshot: a deposit re-enters `constrain_go`, which can append watches.
    let watches = barrier.watches(solver).to_vec();
    for (obligation, pos) in watches {
        deliver(solver, &obligation, pos, contribution, None, cache)?;
    }
    Ok(())
}

/// Deliver a lower bound to every obligation watching `var`.
///
/// Called from `constrain_go`'s lower-bound arm, with the contribution exactly as it
/// was recorded. The two side substitutions are deliberately **not** applied: a
/// substitution rewrites refinement-predicate interiors and Pi binder names, never
/// the structural skeleton, so the base leaf this reads is invariant under every
/// morphism the solver can compose. Materializing the bound into the holder's frame
/// would cost a walk and change nothing.
pub(super) fn notify_lower(
    solver: &mut Solver,
    var: &Rc<InferVar>,
    contribution: &Type,
    cache: &mut ConstrainCache,
) -> Result<(), ConstrainError> {
    // Snapshot: a deposit re-enters `constrain_go`, which can append watches.
    let watches = {
        let watches = var.watches(solver);
        if watches.is_empty() {
            return Ok(());
        }
        watches.to_vec()
    };
    for (obligation, pos) in watches {
        deliver_in_frame(solver, &obligation, pos, var, contribution, None, cache)?;
    }
    Ok(())
}

/// [`deliver`] `contribution`, a type in `var`'s frame, read in the frame of the operand at
/// `pos`: a family application's terms are renamed by the edges the watch was carried down
/// ([`TraitObligation::frames`]). Every other contribution offers what it offers in any frame.
fn deliver_in_frame(
    solver: &mut Solver,
    obligation: &Rc<TraitObligation>,
    pos: u8,
    var: &InferVar,
    contribution: &Type,
    value: Option<crate::ccl::infer_var::Origin>,
    cache: &mut ConstrainCache,
) -> Result<(), ConstrainError> {
    if let Type::FamilyApp(_) = contribution.former() {
        let frame = obligation.frame_of(pos, var);
        if !frame.is_id() {
            let at = frame
                .copying(crate::ccl::Ids::Kept)
                .apply_type_in(solver, contribution);
            return deliver(solver, obligation, pos, &at, value, cache);
        }
    }
    deliver(solver, obligation, pos, contribution, value, cache)
}

/// Deliver an upper bound to every obligation watching `var` that reads it: one that reads
/// collections, and a method call's.
///
/// The rows key on what reaches a position, so every other obligation reads lower bounds
/// only. The collection rule asks only whether the position holds collections, and a
/// structural collection above `var` settles that as one below it does: only a collection
/// is below a collection. A bounded annotation `xs <: Map(K, V)` is the case with no lower
/// bound at all. A method call asks only which type declares the method, and a nominal type
/// above the receiver settles that the same way: only a nominal type is below it
/// (`src/ccl/design/nominal-types.md`, "Method calls").
pub(super) fn notify_upper(
    solver: &mut Solver,
    var: &Rc<InferVar>,
    bound: &Type,
    cache: &mut ConstrainCache,
) -> Result<(), ConstrainError> {
    let watches: Vec<(Rc<TraitObligation>, u8)> = var
        .watches(solver)
        .iter()
        .filter(|(obligation, _)| reads_upper(solver, obligation, bound))
        .cloned()
        .collect();
    for (obligation, pos) in watches {
        deliver(solver, &obligation, pos, bound, None, cache)?;
    }
    Ok(())
}

/// Whether `obligation` reads the upper bound `bound` of a variable it watches: a structural
/// collection or a place where it reads collections or places, and a nominal type where it is
/// a method call ([`notify_upper`]).
fn reads_upper(solver: &Solver, obligation: &TraitObligation, bound: &Type) -> bool {
    (obligation.trait_.reads_collections() && is_structural_collection(solver, bound))
        || (obligation.trait_.reads_places() && bound.is_place())
        || (obligation.trait_.is_method() && matches!(bound.former(), Type::Nominal(..)))
}

/// Offer `contribution` to `obligation` at position `pos`.
///
/// A type parameter offers its bound: a value of a bounded parameter's type is a
/// value of its bound's type. An unbounded parameter supports no trait.
fn deliver(
    solver: &mut Solver,
    obligation: &Rc<TraitObligation>,
    pos: u8,
    contribution: &Type,
    value: Option<crate::ccl::infer_var::Origin>,
    cache: &mut ConstrainCache,
) -> Result<(), ConstrainError> {
    let delivered = offer(solver, obligation, pos, contribution, cache);
    // The obligation is the demand a contribution failed: an edge a deposit drew
    // further in, failing first, has already recorded its own. A missing join is the
    // operand's own failure, which no requirement demands.
    if let Err(error) = &delivered {
        obligation.failed.set(true);
        let demand =
            (!matches!(error, ConstrainError::NoJoin { .. })).then(|| obligation.required_at());
        cache.note_failure_with(value, demand);
    }
    delivered
}

/// [`deliver`]'s reading of `contribution` at position `pos`.
fn offer(
    solver: &mut Solver,
    obligation: &Rc<TraitObligation>,
    pos: u8,
    contribution: &Type,
    cache: &mut ConstrainCache,
) -> Result<(), ConstrainError> {
    if obligation.is_arg_slot(pos) {
        return obligation.narrow_arg(solver, pos, contribution, cache);
    }
    if !obligation.has_variable_at(pos)
        && ((obligation.trait_.reads_collections()
            && is_structural_collection(solver, contribution))
            || (obligation.trait_.reads_places() && contribution.is_place()))
    {
        return obligation.narrow_structural(solver, pos, contribution, cache);
    }
    match offered(contribution) {
        // A type variable standing as a candidate's whole operand takes what no head names.
        Offered::Product(_) | Offered::NotABase | Offered::Param(_) | Offered::Family(_)
            if obligation.has_variable_at(pos) =>
        {
            obligation.narrow_to_variables(solver, pos, contribution, cache)
        }
        Offered::Base(_) => obligation.narrow(solver, pos, contribution, cache),
        // A nominal type narrows by its declaration, then by its arguments where the
        // instances left tell apart by them.
        Offered::Nominal(_) => obligation
            .narrow(solver, pos, contribution, cache)
            .and_then(
                |()| match contribution.lets_distributed().peel_refinements() {
                    Type::Nominal(decl, args) => obligation.expand(solver, pos, decl, args, cache),
                    _ => Ok(()),
                },
            ),
        Offered::Product(product) => obligation.narrow_product(solver, pos, product, cache),
        Offered::NotABase
            if obligation.trait_.admits_variant()
                && matches!(contribution.peel_refinements(), Type::Variant(..)) =>
        {
            obligation.narrow_variant(solver, pos, contribution.peel_refinements(), cache)
        }
        Offered::NotABase => obligation.reject(pos, contribution),
        Offered::Param(param) => obligation.narrow_param(solver, pos, param, cache),
        Offered::Family(app) => obligation.narrow_family(solver, pos, app, cache),
        Offered::Unknown => Ok(()),
    }
}

/// Whether `ty`, refinements peeled, is a structural collection: a data function, a sum over
/// one. A function whose kind is not settled
/// yet counts, and a compute function does not: a function that is only called is no collection.
pub fn is_structural_collection(solver: &Solver, ty: &Type) -> bool {
    match ty.former() {
        Type::Fun { fun_kind, .. } => {
            fun_kind.resolved_in(solver) != crate::ccl::ty::KindPin::Compute
        }
        _ => false,
    }
}

/// The type `ty` holds at `path`, argument indices into the nominal types along the way.
fn type_at<'t>(ty: &'t Type, path: &[u8]) -> Option<&'t Type> {
    let mut at = ty.peel_refinements();
    for i in path {
        match at {
            Type::Nominal(_, args) => at = args.get(*i as usize)?.peel_refinements(),
            _ => return None,
        }
    }
    Some(at)
}

/// Whether `requirement` holds of its types where `assumptions` do, by the instances
/// `table` holds (`docs/chl-spec.md`, "Declaring a trait"): an assumption states it; a
/// structural trait's product satisfies it componentwise; or an instance's head matches its
/// types and what that instance requires holds there in turn. Its types may name type
/// parameters, which only an assumption or an instance's type variable answers.
///
/// The search ends: a product's components are shallower than the product, and every instance's
/// conditions are no deeper than its head and shallower unless they name an earlier trait
/// (`src/ccl/design/type-inference.md`, "An instance's conditions end").
pub fn entailed(
    solver: &mut Solver,
    requirement: &TraitRequirement,
    assumptions: &[Rc<TraitRequirement>],
    table: &InstanceTable,
) -> bool {
    let args: Vec<Type> = requirement
        .args
        .iter()
        .map(|x| crate::ccl::ccl_utils::strip_refinements_in(solver, x))
        .collect();
    let assoc_agrees = |solver: &mut Solver, stated: &dyn Fn(&Assoc) -> Option<Type>| {
        requirement.assoc.iter().all(|(name, t)| {
            stated(name).is_none_or(|s| {
                crate::ccl::ccl_utils::strip_refinements_in(solver, &s)
                    == crate::ccl::ccl_utils::strip_refinements_in(solver, t)
            })
        })
    };
    if assumptions.iter().any(|a| {
        a.trait_ == requirement.trait_
            && a.args
                .iter()
                .map(|x| crate::ccl::ccl_utils::strip_refinements_in(solver, x))
                .eq(args.iter().cloned())
            && assoc_agrees(solver, &|n| a.assoc_ty(n).cloned())
    }) {
        return true;
    }
    if requirement.trait_.admits_variant()
        && let [a, b] = args.as_slice()
        && let Some(pairs) = variant_payload_pairs(a, b)
    {
        return pairs.into_iter().all(|pair| {
            let at_payload = TraitRequirement {
                trait_: requirement.trait_.clone(),
                args: pair.into_iter().cloned().collect(),
                terms: Vec::new(),
                effect_assoc: Vec::new(),
                assoc: Vec::new(),
                output_refinement: None,
                binders: Vec::new(),
                at: requirement.at,
                obligation_source: None,
            };
            entailed(solver, &at_payload, assumptions, table)
        });
    }
    if let Some(first) = args.first()
        && matches!(first, Type::Tuple(_) | Type::Record(_))
        && requirement.trait_.admits_product(first)
    {
        let shape = product_shape(first);
        if args.iter().any(|a| product_shape(a) != shape) {
            return false;
        }
        let component = |product: &Type, key: &FieldKey| {
            product_fields(product)
                .iter()
                .position(|k| k == key)
                .map(|i| product_components(product)[i].clone())
                .expect("a product of the shape has the field")
        };
        return shape.iter().all(|key| {
            let at_field = TraitRequirement {
                trait_: requirement.trait_.clone(),
                args: args.iter().map(|a| component(a, key)).collect(),
                terms: Vec::new(),
                effect_assoc: Vec::new(),
                assoc: Vec::new(),
                binders: Vec::new(),
                output_refinement: None,
                at: requirement.at,
                obligation_source: None,
            };
            entailed(solver, &at_field, assumptions, table)
        });
    }
    table.instances(&requirement.trait_).iter().any(|i| {
        i.bind(solver, &args).is_some_and(|bound| {
            assoc_agrees(solver, &|n| {
                i.assoc_ty(n).map(|t| replace_params(&t, &bound))
            }) && i.requires.iter().all(|r| {
                let r = r.map_types(|t| replace_params(t, &bound));
                entailed(solver, &r, assumptions, table)
            })
        })
    })
}

/// `ty` with each type parameter in `map` replaced by its type.
pub(crate) fn replace_params(ty: &Type, map: &HashMap<TypeParamId, Type>) -> Type {
    fn go(ty: &mut Type, map: &HashMap<TypeParamId, Type>) {
        if let Type::Param(p) = ty
            && let Some(to) = map.get(&p.id)
        {
            *ty = to.clone();
            return;
        }
        ty.walk_children_mut(|child| go(child, map));
    }
    let mut out = ty.clone();
    go(&mut out, map);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::Refinement;
    use crate::ccl::infer::solver::fresh_var;

    /// The operand expressions an obligation substitutes into an instance's
    /// refinement template.
    fn operands() -> Vec<TypedExpr> {
        vec![
            TypedExpr::lit(crate::ccl::Lit::int(1)),
            TypedExpr::lit(crate::ccl::Lit::int(2)),
        ]
    }

    #[test]
    fn instance_selection_keeps_the_scope_of_dependent_operands() {
        use crate::ccl::infer_var::Telescope;

        let solver = &mut Solver::new();
        let table = Rc::new(crate::ccl::lower::std_instances());
        let trait_ = table.std_trait(StdTrait::Equatable);
        let option = table
            .instances(&trait_)
            .iter()
            .find_map(|candidate| match candidate.operands.first() {
                Some(Type::Nominal(decl, _)) if decl.is_option() => Some(Rc::clone(decl)),
                _ => None,
            })
            .expect("the standard Option instance");
        let node = provenance::NodeId::fresh();
        let obligation = TraitObligation::new(
            &table,
            trait_,
            Vec::new(),
            node,
            crate::ccl::infer_var::Origin::Node(node),
        );
        let key = Name::fresh("key");
        let int = Type::Base(BaseType::Int);
        let telescope = Telescope::empty().extended(key.clone());
        solver.binder_domains.insert(key.clone(), int.clone());
        let predicate = TypedExpr::binop(
            TypedExpr::var(Name::elem()).with_ty(int.clone()),
            BinOpKind::Compare(CompareKind::Equals),
            TypedExpr::var(key).with_ty(int.clone()),
        );
        let input = Type::option_of(
            &option,
            crate::ccl::ccl_utils::refine_with_bare(int, &predicate),
        );
        let mut cache = ConstrainCache::new();
        for pos in 0..2 {
            let operand = Type::Infer(InferVar::fresh_in(solver, 1, &telescope));
            obligation.watch(solver, &operand, pos);
            constrain_subtype(solver, &input, &operand, &mut cache).unwrap();
        }
        assert!(obligation.selected.get());
    }

    #[test]
    fn a_deferred_method_instantiates_its_exception_at_the_source_use() {
        use crate::ccl::capabilities::{
            Capabilities, Capability, CapabilityVar, Effect, LocatedCapability, Raised,
        };
        use crate::ccl::infer::solver::scheme::{InstanceCopy, PolyScheme};
        use crate::ccl::infer_var::Telescope;
        let solver = &mut Solver::new();
        let raise = provenance::NodeId::fresh();
        let source = provenance::NodeId::fresh();
        let copied = provenance::NodeId::fresh();
        let outer = provenance::NodeId::fresh();
        let telescope = Telescope::empty();
        let int = Type::Base(BaseType::Int);
        let declared = Raised::at(raise, int.clone());
        let effects = CapabilityVar::fresh(solver, 1, &telescope);
        effects.record(
            solver,
            LocatedCapability {
                item: Capability::Causes(Effect::Raise(declared.clone())),
                at: None,
            },
        );
        let function = |effects| Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind: crate::ccl::FunKind::Compute,
            domain: Box::new(int.clone()),
            codomain: Box::new(int.clone()),
            capabilities: Capabilities::var(effects),
        };
        let scheme = PolyScheme::poly(0, function(effects)).generalize(solver);
        let received = CapabilityVar::fresh(solver, 1, &telescope);
        let site = InstantiationSite::in_copies(
            copied,
            &[InstanceCopy {
                site: outer.into(),
                origins: Rc::new(HashMap::from([(copied, source)])),
            }],
        );
        let call = TraitObligation::new_method(
            solver,
            &Rc::new(crate::ccl::lower::std_instances()),
            "throw",
            MethodCall {
                at: RefCell::new((1, telescope)),
                rows: vec![MethodRow {
                    decl: crate::ccl::nominal::effect(),
                    target: Ok(MethodTarget::Scheme(scheme.clone())),
                }],
                selected: Rc::default(),
            },
            function(Rc::clone(&received)),
            site,
            crate::ccl::infer_var::Origin::Node(copied),
        );
        let at = call.method_use();
        let instance = scheme.instantiate_with_params(
            solver,
            at.level,
            &at.telescope,
            at.site,
            &at.assumptions,
            Default::default(),
        );
        instance.capability_scheme.emit(solver, copied);
        call.deposit_method(solver, instance.ty, &mut ConstrainCache::new())
            .unwrap();
        let observed: Vec<_> = received
            .resolved(solver)
            .into_iter()
            .filter_map(|item| match item.item {
                Capability::Causes(Effect::Raise(raised)) => Some(raised.key()),
                _ => None,
            })
            .collect();
        let expected = declared
            .instantiated(int.clone(), Some(source))
            .instantiated(int, Some(outer));
        assert_eq!(observed, [expected.key()]);
    }

    #[test]
    fn copied_requirements_release_their_ancestors_with_the_solver() {
        let (original, copied) = {
            let solver = &mut Solver::new();
            let node = provenance::NodeId::fresh();
            let original_value = fresh_var(solver, 0);
            let copied_value = fresh_var(solver, 0);
            let instances = Rc::new(crate::ccl::lower::std_instances());
            let original = TraitObligation::new(
                &instances,
                instances.std_trait(StdTrait::Addable),
                vec![(Assoc::output(), original_value.clone())],
                node,
                crate::ccl::infer_var::Origin::Node(node),
            );
            original.watch(solver, &original_value, 0);
            let copied = TraitObligation::new_from(solver, &original, None);
            copied.set_assoc_types(vec![copied_value.clone()]);
            copied.watch(solver, &copied_value, 0);
            (Rc::downgrade(&original), Rc::downgrade(&copied))
        };
        assert!(original.upgrade().is_none());
        assert!(copied.upgrade().is_none());
    }

    /// Both narrowing orders reach the same answer — the property that lets the
    /// obligation be resolved incrementally instead of by a final sweep.
    #[rstest::rstest]
    #[case(&[(0, BaseType::Int), (1, BaseType::Int)])]
    #[case(&[(1, BaseType::Int), (0, BaseType::Int)])]
    fn narrowing_is_order_independent(#[case] steps: &[(u8, BaseType)]) {
        let solver = &mut Solver::new();
        let node_id = provenance::NodeId::fresh();
        let out = fresh_var(solver, 0);
        let instances = Rc::new(crate::ccl::lower::std_instances());
        let ob = TraitObligation::new(
            &instances,
            instances.std_trait(StdTrait::Addable),
            vec![(Assoc::output(), out.clone())],
            node_id,
            crate::ccl::infer_var::Origin::Node(node_id),
        );
        let mut cache = ConstrainCache::new();

        for (pos, base) in steps {
            ob.narrow(solver, *pos, &Type::Base(base.clone()), &mut cache)
                .expect("Int + Int is addable");
        }

        assert_eq!(ob.candidates().len(), 1);
        let Type::Infer(v) = &out else { unreachable!() };
        assert!(
            v.bounds(solver)
                .lower()
                .iter()
                .any(|b| b.ty.peel_refinements() == &Type::Base(BaseType::Int)),
            "the settled output type is deposited as a lower bound on O",
        );
    }

    /// One known operand is enough to settle the output when every remaining
    /// instance agrees on it — without concluding anything about the *other*
    /// operand, which stays open for a future heterogeneous instance.
    #[test]
    fn one_known_operand_settles_an_agreed_output() {
        let solver = &mut Solver::new();
        let node_id = provenance::NodeId::fresh();
        let out = fresh_var(solver, 0);
        let instances = Rc::new(crate::ccl::lower::std_instances());
        let ob = TraitObligation::new(
            &instances,
            instances.std_trait(StdTrait::Addable),
            vec![(Assoc::output(), out.clone())],
            node_id,
            crate::ccl::infer_var::Origin::Node(node_id),
        );
        let mut cache = ConstrainCache::new();

        ob.narrow(solver, 1, &Type::Base(BaseType::Int), &mut cache)
            .expect("Int is addable");

        assert!(
            matches!(
                ob.agreed_assoc(&Assoc::output()),
                Some(Type::Base(BaseType::Int))
            ),
            "(Int, Int) ⇝ Int is the only row left, so its Output is settled, and \
             `+` leaves that output unrefined",
        );
        let candidates = ob.candidates();
        let [only] = candidates.as_slice() else {
            panic!("(Int, Int) ⇝ Int is the only Addable row left, got {candidates:?}");
        };
        assert_eq!(
            only.heads(),
            &[
                InstanceHead::Base(BaseType::Int),
                InstanceHead::Base(BaseType::Int)
            ]
        );
        assert_eq!(only.assoc, [(Assoc::output(), Type::Base(BaseType::Int))]);

        let int = Type::Base(BaseType::Int);
        assert_eq!(
            ob.settle_requested_associations(solver, &[&Type::Hole, &int]),
            vec![out]
        );
        assert_eq!(
            ob.settle_requested_associations(solver, &[&int, &int]),
            vec![int]
        );
    }

    /// The sweep deposits the base its requirements determine on the variable they land on, and
    /// not on a suspension of it, which the deposit already bounds: recording it there would
    /// compose the suspension's substitution and mint more suspensions to deposit on.
    #[test]
    fn a_suspension_of_a_deposited_variable_takes_no_deposit() {
        let solver = &mut Solver::new();
        let node_id = provenance::NodeId::fresh();
        let x = Name::raw("x");
        let telescope = crate::ccl::infer_var::Telescope::empty().extended(x.clone());
        let kind = crate::ccl::ty::FunKindVar::fresh(
            solver,
            0,
            &crate::ccl::infer_var::Telescope::empty(),
        );
        let v = InferVar::fresh_over(solver, 0, &telescope, kind);
        let operand = Type::Infer(Rc::clone(&v));
        let instances = Rc::new(crate::ccl::lower::std_instances());
        let ob = TraitObligation::new(
            &instances,
            instances.std_trait(StdTrait::Addable),
            vec![(Assoc::output(), fresh_var(solver, 0))],
            node_id,
            crate::ccl::infer_var::Origin::Node(node_id),
        );
        let mut cache = ConstrainCache::new();
        ob.narrow(solver, 1, &Type::Base(BaseType::Int), &mut cache)
            .expect("Int is addable");
        ob.watch(solver, &operand, 0);
        let Type::Infer(held) =
            crate::ccl::subst::Subst::rename(x, Name::raw("y")).apply_type_in(solver, &operand)
        else {
            panic!("a renaming of a binder the variable may read suspends on it");
        };
        assert!(!Rc::ptr_eq(&held, &v));
        let held_uppers = held.bounds(solver).upper().len();

        let failures = resolve_operand_requirements(solver, 0, &mut cache);

        assert!(failures.is_empty());
        let int = Type::Base(BaseType::Int);
        assert!(
            v.bounds(solver).upper().iter().any(|b| b.ty == int),
            "the requirement determines Int, so the operand is bounded by it",
        );
        assert_eq!(
            held.bounds(solver).upper().len(),
            held_uppers,
            "the suspension is below Int through the operand, and takes no bound of its own",
        );
    }

    #[test]
    fn a_chain_of_suspensions_entails_the_original_deposit() {
        let solver = &mut Solver::new();
        let x = Name::raw("x");
        let telescope = crate::ccl::infer_var::Telescope::empty().extended(x.clone());
        let kind = crate::ccl::ty::FunKindVar::fresh(solver, 0, &telescope);
        let original = InferVar::fresh_over(solver, 0, &telescope, kind);
        let y = Name::raw("y");
        let first = crate::ccl::subst::Subst::rename(x, y.clone())
            .apply_type_in(solver, &Type::Infer(Rc::clone(&original)));
        let Type::Infer(second) =
            crate::ccl::subst::Subst::rename(y, Name::raw("z")).apply_type_in(solver, &first)
        else {
            panic!("the second renaming also suspends");
        };
        let deposits = OperandDeposits {
            attempted: [(original.uid, BaseType::Int)].into_iter().collect(),
        };
        assert!(deposits.entails(solver, &second, &BaseType::Int));
        assert!(!deposits.entails(solver, &second, &BaseType::Bool));
    }

    #[test]
    fn the_requirement_sweep_starts_at_the_given_variable() {
        let solver = &mut Solver::new();
        let mut cache = ConstrainCache::new();
        let instances = Rc::new(crate::ccl::lower::std_instances());
        let mut operand = |solver: &mut Solver| {
            let node = provenance::NodeId::fresh();
            let v = InferVar::fresh(solver, 0);
            let ob = TraitObligation::new(
                &instances,
                instances.std_trait(StdTrait::Addable),
                vec![(Assoc::output(), fresh_var(solver, 0))],
                node,
                crate::ccl::infer_var::Origin::Node(node),
            );
            ob.narrow(solver, 1, &Type::Base(BaseType::Int), &mut cache)
                .unwrap();
            ob.watch(solver, &Type::Infer(Rc::clone(&v)), 0);
            v
        };
        let earlier = operand(solver);
        let first_var = solver.infer_vars().len();
        let later = operand(solver);
        assert!(resolve_operand_requirements(solver, first_var, &mut cache).is_empty());
        let has_int = |v: &InferVar| {
            v.bounds(solver)
                .upper()
                .iter()
                .any(|b| b.ty == Type::Base(BaseType::Int))
        };
        assert!(has_int(&later));
        assert!(!has_int(&earlier));
    }

    /// `^+`'s obligation deposits the sum on its output; `+`'s deposits a bare `Int`. The
    /// refinement is the operator's, stated on its obligation, so one obligation of each
    /// pins it.
    #[test]
    fn only_the_refining_addition_carries_a_predicate() {
        let solver = &mut Solver::new();
        let instances = Rc::new(crate::ccl::lower::std_instances());
        let mut deposited = |trait_: Trait, refined: bool| {
            let node_id = provenance::NodeId::fresh();
            let out = fresh_var(solver, 0);
            let ob = TraitObligation::new(
                &instances,
                trait_,
                vec![(Assoc::output(), out.clone())],
                node_id,
                crate::ccl::infer_var::Origin::Node(node_id),
            );
            if refined {
                ob.refine_output(OutputRefinement {
                    assoc: Assoc::output(),
                    template: crate::ccl::RefinementTemplate::BinOp(BinOpKind::Arithmetic(
                        ArithmeticKind::AddRefined,
                    )),
                    operands: operands()
                        .into_iter()
                        .map(crate::ccl::ty::HeldTerm::new)
                        .collect(),
                });
            }
            ob.narrow(
                solver,
                0,
                &Type::Base(BaseType::Int),
                &mut ConstrainCache::new(),
            )
            .expect("Int adds to Int under either trait");
            let Type::Infer(v) = &out else { unreachable!() };
            let bounds = v.bounds(solver);
            bounds
                .lower()
                .iter()
                .map(|b| b.ty.to_string())
                .collect::<Vec<_>>()
        };

        assert_eq!(
            deposited(instances.std_trait(StdTrait::Addable), false),
            vec!["Int"]
        );
        assert_eq!(
            deposited(instances.std_trait(StdTrait::AddableRefined), true),
            vec!["{Int | __elem == 1 + 2}"],
        );
    }

    #[rstest::rstest]
    #[case::primitive(BaseType::Int, true)]
    #[case::assumption(BaseType::String, false)]
    fn agreement_on_int_bounds_the_result_until_the_operation_is_known(
        #[case] left: BaseType,
        #[case] refined: bool,
    ) {
        let mut solver = Solver::new();
        let mut cache = ConstrainCache::new();
        let instances = Rc::new(crate::ccl::lower::std_instances());
        let trait_ = instances.std_trait(StdTrait::Subtractable);
        let node = provenance::NodeId::fresh();
        let v = InferVar::fresh(&mut solver, 0);
        let int = Type::Base(BaseType::Int);
        let given = TraitRequirement {
            trait_: trait_.clone(),
            args: vec![Type::Base(BaseType::String), int.clone()],
            assoc: vec![(Assoc::output(), int.clone())],
            binders: Vec::new(),
            terms: Vec::new(),
            effect_assoc: Vec::new(),
            output_refinement: None,
            at: None,
            obligation_source: None,
        };
        let op = TraitObligation::new(
            &instances,
            trait_,
            vec![(Assoc::output(), Type::Infer(Rc::clone(&v)))],
            node,
            crate::ccl::infer_var::Origin::Node(node),
        );
        op.assume(&[Rc::new(given)]);
        op.refine_output(OutputRefinement {
            assoc: Assoc::output(),
            template: crate::ccl::RefinementTemplate::BinOp(BinOpKind::Arithmetic(
                ArithmeticKind::SubRefined,
            )),
            operands: operands()
                .into_iter()
                .map(crate::ccl::ty::HeldTerm::new)
                .collect(),
        });
        op.narrow(&mut solver, 1, &Type::Base(BaseType::Int), &mut cache)
            .unwrap();
        op.try_deposit(&mut solver, &mut cache).unwrap();
        let before = v.bounds(&solver);
        assert!(before.lower().is_empty());
        assert_eq!(before.upper().len(), 1);
        assert_eq!(before.upper()[0].ty, int);

        op.narrow(&mut solver, 0, &Type::Base(left), &mut cache)
            .unwrap();
        let bounds = v.bounds(&solver);
        let [actual] = bounds.lower().as_slice() else {
            panic!("one result contribution")
        };
        assert_eq!(actual.ty.peel_refinements(), &int);
        assert_eq!(matches!(&actual.ty, Type::Refinement(..)), refined);
    }

    /// A comparison associates **nothing**: its `Bool` is the operator's, not the
    /// trait's, so there is no position for the obligation to settle and the whole
    /// claim is the requirement on its operands.
    ///
    /// This is the shape that made associated types a *set* rather than one
    /// distinguished output — and it is exercised by every comparison in the suite,
    /// not just here.
    #[test]
    fn a_comparison_associates_nothing() {
        let solver = &mut Solver::new();
        let node_id = provenance::NodeId::fresh();
        let instances = Rc::new(crate::ccl::lower::std_instances());
        let ob = TraitObligation::new(
            &instances,
            instances.std_trait(StdTrait::Equatable),
            Vec::new(),
            node_id,
            crate::ccl::infer_var::Origin::Node(node_id),
        );
        let mut cache = ConstrainCache::new();

        ob.try_deposit(solver, &mut cache)
            .expect("nothing to deposit");
        assert_eq!(ob.agreed_assoc(&Assoc::output()), None);

        // The requirement half is untouched.
        ob.narrow(solver, 0, &Type::Base(BaseType::Int), &mut cache)
            .expect("Int is equatable");
        assert!(
            ob.narrow(solver, 1, &Type::Base(BaseType::String), &mut cache)
                .is_err(),
            "nothing equates an Int to a String",
        );
    }

    /// Operands that no instance accepts together are rejected, and the error
    /// says what the position could still have taken.
    #[test]
    fn incompatible_operands_have_no_instance() {
        let solver = &mut Solver::new();
        let node_id = provenance::NodeId::fresh();
        let out = fresh_var(solver, 0);
        let instances = Rc::new(crate::ccl::lower::std_instances());
        let ob = TraitObligation::new(
            &instances,
            instances.std_trait(StdTrait::Orderable),
            vec![(Assoc::output(), out)],
            node_id,
            crate::ccl::infer_var::Origin::Node(node_id),
        );
        let mut cache = ConstrainCache::new();

        ob.narrow(solver, 0, &Type::Base(BaseType::Int), &mut cache)
            .expect("Int is orderable");
        let err = ob
            .narrow(solver, 1, &Type::Base(BaseType::String), &mut cache)
            .expect_err("nothing compares an Int to a String");

        let ConstrainError::NoTraitInstance {
            trait_,
            position,
            found,
            accepted,
            ..
        } = err
        else {
            panic!("expected NoTraitInstance, got {err:?}");
        };
        assert_eq!(trait_, instances.std_trait(StdTrait::Orderable));
        assert_eq!(position, 1);
        assert_eq!(found, Type::Base(BaseType::String));
        assert_eq!(accepted, vec![Type::Base(BaseType::Int)]);
    }

    /// The comparison rule pairs components by field, one condition position per operand:
    /// each operand is bounded above by the shape over variables of its own, and the
    /// variables at one field stand at different positions of the same condition.
    #[test]
    fn the_comparison_rule_pairs_components_by_field() {
        let solver = &mut Solver::new();
        use crate::ccl::infer::solver::constrain_subtype;
        let node_id = provenance::NodeId::fresh();
        let instances = Rc::new(crate::ccl::lower::std_instances());
        let ob = TraitObligation::new(
            &instances,
            instances.std_trait(StdTrait::Equatable),
            Vec::new(),
            node_id,
            crate::ccl::infer_var::Origin::Node(node_id),
        );
        let (a, b) = (fresh_var(solver, 1), fresh_var(solver, 1));
        ob.watch(solver, &a, 0);
        ob.watch(solver, &b, 1);
        let mut cache = ConstrainCache::new();
        let pair = |x: BaseType, y: BaseType| Type::Tuple(vec![Type::Base(x), Type::Base(y)]);
        constrain_subtype(
            solver,
            &pair(BaseType::Int, BaseType::String),
            &a,
            &mut cache,
        )
        .expect("a pair of equatable bases is a product the rule answers");
        constrain_subtype(
            solver,
            &pair(BaseType::Int, BaseType::String),
            &b,
            &mut cache,
        )
        .expect("the same shape over the same bases");

        // The variables each operand's upper bound holds, by field.
        let slots = |v: &Type| -> Vec<Rc<InferVar>> {
            let Type::Infer(v) = v else { unreachable!() };
            let upper = Rc::clone(v.bounds(solver).upper());
            let tuples: Vec<Vec<Rc<InferVar>>> = upper
                .iter()
                .filter_map(|bound| match &bound.ty {
                    Type::Tuple(elems) => Some(
                        elems
                            .iter()
                            .map(|e| match e {
                                Type::Infer(s) => Rc::clone(s),
                                other => panic!("a slot is a variable, got {other:?}"),
                            })
                            .collect(),
                    ),
                    _ => None,
                })
                .collect();
            let [only] = tuples.as_slice() else {
                panic!("one shape bound per operand, got {tuples:?}");
            };
            only.clone()
        };
        let (a_slots, b_slots) = (slots(&a), slots(&b));
        for (field, (sa, sb)) in a_slots.iter().zip(&b_slots).enumerate() {
            assert_ne!(
                sa.uid, sb.uid,
                "field {field}: each operand has its own slot"
            );
            let watched = |s: &Rc<InferVar>| -> Vec<(TraitObligationId, u8)> {
                s.watches(solver).iter().map(|(o, p)| (o.uid, *p)).collect()
            };
            let (wa, wb) = (watched(sa), watched(sb));
            let [(ca, 0)] = wa.as_slice() else {
                panic!(
                    "field {field}: operand 0's slot is position 0 of one condition, got {wa:?}"
                );
            };
            let [(cb, 1)] = wb.as_slice() else {
                panic!(
                    "field {field}: operand 1's slot is position 1 of one condition, got {wb:?}"
                );
            };
            assert_eq!(ca, cb, "field {field}: both slots belong to one condition");
        }
        assert_ne!(
            ob.answered_by_comparison(),
            None,
            "the rule was applied at the first product"
        );
    }

    #[test]
    fn variant_comparison_receives_existing_and_later_tags() {
        let solver = &mut Solver::new();
        let node_id = provenance::NodeId::fresh();
        let instances = Rc::new(crate::ccl::lower::std_instances());
        let ob = TraitObligation::new(
            &instances,
            instances.std_trait(StdTrait::Equatable),
            Vec::new(),
            node_id,
            crate::ccl::infer_var::Origin::Node(node_id),
        );
        let (a, b, lower) = (
            fresh_var(solver, 1),
            fresh_var(solver, 1),
            fresh_var(solver, 1),
        );
        let mut cache = ConstrainCache::new();
        let tag = |name: &str, payload| {
            Type::variant(vec![(FieldKey::Name(name.into()), Type::Base(payload))])
        };
        constrain_subtype(solver, &tag("first", BaseType::Int), &lower, &mut cache)
            .expect("existing variant contribution");
        ob.watch(solver, &a, 0);
        ob.watch(solver, &b, 1);
        constrain_subtype(solver, &lower, &a, &mut cache)
            .expect("comparison reaches the existing lower bound");
        constrain_subtype(solver, &tag("second", BaseType::String), &b, &mut cache)
            .expect("comparison accepts another tag");
        let Some(Type::Variant(arms, _)) = ob.answered_by_comparison() else {
            panic!("comparison answered by the combined variant");
        };
        assert_eq!(arms.len(), 2);
        assert!(
            constrain_subtype(solver, &tag("first", BaseType::String), &b, &mut cache).is_err()
        );
    }

    /// A base after a product, and a product after a base, each contradict the candidate
    /// the first contribution left.
    #[rstest::rstest]
    #[case::base_then_product(true)]
    #[case::product_then_base(false)]
    fn a_base_and_a_product_exclude_each_other(#[case] base_first: bool) {
        let solver = &mut Solver::new();
        let node_id = provenance::NodeId::fresh();
        let instances = Rc::new(crate::ccl::lower::std_instances());
        let ob = TraitObligation::new(
            &instances,
            instances.std_trait(StdTrait::Equatable),
            Vec::new(),
            node_id,
            crate::ccl::infer_var::Origin::Node(node_id),
        );
        let (a, b) = (fresh_var(solver, 1), fresh_var(solver, 1));
        ob.watch(solver, &a, 0);
        ob.watch(solver, &b, 1);
        let mut cache = ConstrainCache::new();
        let product = Type::Tuple(vec![Type::Base(BaseType::Int)]);
        let result = if base_first {
            ob.narrow(solver, 0, &Type::Base(BaseType::Int), &mut cache)
                .expect("Int is equatable");
            ob.narrow_product(solver, 1, &product, &mut cache)
        } else {
            ob.narrow_product(solver, 0, &product, &mut cache)
                .expect("a tuple of Int is equatable");
            ob.narrow(solver, 1, &Type::Base(BaseType::Int), &mut cache)
        };
        assert!(
            matches!(result, Err(ConstrainError::NoTraitInstance { .. })),
            "got {result:?}"
        );
    }

    /// Every `std` instance of a compiler trait agrees with its declaration's **shape** — how
    /// many types it is over, and which types it associates.
    #[test]
    fn every_trait_has_a_consistent_shape() {
        let instances = crate::ccl::lower::std_instances();
        for trait_ in StdTrait::ALL.map(|named| instances.std_trait(named)) {
            let (arity, assocs) = (trait_.arity(), trait_.assocs());
            for row in &instances.instances(&trait_) {
                assert_eq!(
                    row.operands.len(),
                    arity,
                    "{trait_} has rows of differing arity: {row:?}",
                );
                let names: Vec<Assoc> = row.assoc.iter().map(|(n, _)| n.clone()).collect();
                assert_eq!(
                    names, assocs,
                    "{trait_} has rows associating different names: {row:?}",
                );
            }
        }
    }

    /// A refinement is transparent: `{Int | __elem == 1}` narrows exactly as `Int`
    /// does. This is the property the emit-time strip could not deliver, because at
    /// emission an operand is usually still a variable with nothing to strip.
    #[test]
    fn a_refinement_narrows_as_its_base() {
        let refined = Type::refined_one(
            Type::Base(BaseType::String),
            Refinement::born(crate::ccl::ty::HeldTerm::new(TypedExpr::lit(
                crate::ccl::Lit::Bool(true),
            ))),
        );
        assert_eq!(offered_base(&refined), Some(&BaseType::String));
    }

    #[test]
    fn a_range_offers_its_uint_base() {
        assert_eq!(offered_base(&Type::UIntRange(3)), Some(&BaseType::UInt));
    }

    /// A product supplies a shape for a structural comparison and no base.
    #[test]
    fn a_non_base_shape_offers_nothing() {
        let solver = &mut Solver::new();
        let pair = Type::Tuple(vec![fresh_var(solver, 0), fresh_var(solver, 0)]);
        assert!(matches!(offered(&pair), Offered::Product(_)));
        assert_eq!(offered_base(&pair), None);
        assert_eq!(offered_base(&Type::default_txn_for_tests()), None);
        assert_eq!(offered_base(&fresh_var(solver, 0)), None);
    }
}
