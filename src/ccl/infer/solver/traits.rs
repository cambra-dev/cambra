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
use crate::ccl::ty::TraitRequirement;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::rc::Rc;
use std::sync::atomic::{AtomicU32, Ordering};

use chl_parser::ast::Span;
use smol_str::SmolStr;

use crate::ccl::nominal::NominalDecl;
use crate::ccl::ty::{TypeParam, TypeParamId};
use crate::ccl::{
    ArithmeticKind, BaseType, BinOpKind, CompareKind, FieldKey, FunKind, InferVar, InferVarId,
    Name, Type, TypedExpr, TypedExprNode, UnaryOpKind, provenance,
};

use super::constrain::{ConstrainCache, ConstrainError, constrain_subtype};
use super::record_refinements;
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

/// A compiler rule over its operands' structure, beside the instance table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StructuralReading {
    /// The collection rule: a structural collection is its own associated type.
    Collection,
    /// The deferred comparison of a lookup key with a collection's positions.
    LookupKey,
    /// The proof that a lookup's key is among a collection's positions.
    LookupMembership,
    /// A place's read type is its `Output`.
    PlaceValue,
    /// Two records satisfy the trait by their labels, and the compiler supplies its function
    /// (`docs/chl-spec.md`, "Replacing and appending fields"): `Replaces` and `Appends`.
    Records(RecordCopy),
}

/// The refusal of a copy that reads `record`, a record with a refinement that reads it other than
/// through its fields, which the copy's type cannot restate over the copy's fields.
fn unrestated(copy: RecordCopy, record: &Type) -> ConstrainError {
    ConstrainError::NotCompiledYet(format!(
        "`.{}(…)` over `{record}`, whose refinement reads the record other than through its fields,",
        copy.function()
    ))
}

/// What a copy of a record does with the fields of a second record
/// (`docs/chl-spec.md`, "Replacing and appending fields").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecordCopy {
    /// `Replaces(A, B)`: each label of `B` is one of `A`, and each field of `B` is below `A`'s,
    /// so the copy is an `A`.
    Replacing,
    /// `Appends(A, B)`: no label of `B` is one of `A`, and the copy's `Output` has the fields of
    /// both.
    Appending,
}

impl RecordCopy {
    /// The function the trait declares, which `r.replacing(s)` and `r.appending(s)` call.
    pub fn function(self) -> &'static str {
        match self {
            RecordCopy::Replacing => "replacing",
            RecordCopy::Appending => "appending",
        }
    }

    /// The trait `std` declares the copy's function in.
    pub fn trait_(self) -> StdTrait {
        match self {
            RecordCopy::Replacing => StdTrait::Replaces,
            RecordCopy::Appending => StdTrait::Appends,
        }
    }

    /// The copy a method call's name calls, if it names one: `x.replacing(y)` and
    /// `x.appending(y)` are calls of `std`'s traits' functions, not methods.
    pub fn of_method(name: &str) -> Option<RecordCopy> {
        [RecordCopy::Replacing, RecordCopy::Appending]
            .into_iter()
            .find(|c| c.function() == name)
    }

    /// Whether the labels of the receiver's fields `a` and the argument's fields `b` fit the
    /// copy: each of `b`'s among `a`'s for replacing, none of them for appending. The error is
    /// the first label of `b` that does not fit.
    pub fn labels_fit<'b>(
        self,
        a: &[(crate::ccl::Label, Type)],
        b: &'b [(crate::ccl::Label, Type)],
    ) -> Result<(), &'b crate::ccl::Label> {
        let replacing = self == RecordCopy::Replacing;
        match b
            .iter()
            .find(|(label, _)| a.iter().any(|(l, _)| l == label) != replacing)
        {
            Some((label, _)) => Err(label),
            None => Ok(()),
        }
    }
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
    /// Which collections satisfy the trait when their positions and their values do.
    pub collections: CollectionReading,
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

/// Which collections a trait's comparison rule reads: two structural collections satisfy the
/// trait when their positions and their values do (`docs/chl-spec.md`, "Equality and order").
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CollectionReading {
    /// No collection satisfies the trait by its entries.
    None,
    /// Two collections, by their positions and their values: `Equatable`.
    ByEntries,
}

/// What the compiler answers a `@Builtin` trait with beyond its instances
/// ([`StdTrait::builtin_reading`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BuiltinReading {
    /// The products that satisfy it when their components do.
    pub products: ProductReading,
    /// The collections that satisfy it when their positions and their values do.
    pub collections: CollectionReading,
    /// Whether a structural collection satisfies it as itself.
    pub collection_rule: bool,
    /// The copy two records satisfy it by, when their labels fit.
    pub records: Option<RecordCopy>,
}

impl BuiltinReading {
    /// A trait the compiler answers by its instances alone.
    pub const NONE: BuiltinReading = BuiltinReading {
        products: ProductReading::None,
        collections: CollectionReading::None,
        collection_rule: false,
        records: None,
    };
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
        collections: CollectionReading::None,
        structural_reading: Some(StructuralReading::PlaceValue),
        method: false,
        prelude_shadowed: false,
    });
    static LOOKUP_KEY: Trait = Trait::compiler(TraitDecl {
        module: vec![SmolStr::new_static(STD_MODULE)],
        name: "__LookupKey".into(),
        span: Span::new(chl_parser::FileId::ROOT, 0, 0),
        operands: vec![TypeParam::declared("Values"), TypeParam::declared("K")],
        term_params: Vec::new(),
        supplied_by: Supplier::Instances,
        effect_assocs: Vec::new(),
        assocs: Vec::new(),
        assoc_bounds: Vec::new(),
        functions: Vec::new(),
        requires: Vec::new(),
        named: Vec::new(),
        products: ProductReading::None,
        collections: CollectionReading::None,
        structural_reading: Some(StructuralReading::LookupKey),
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

/// `__LookupMember(D, K)`, the deferred demand that a checked lookup's key lies in each domain
/// `D` its collection delivers (`src/ccl/design/collections.md`, "The checked lookup's
/// refinement"). Built at each use: a `Trait` compares by its declaration's key, so every copy
/// is the same trait.
fn lookup_membership_trait() -> Trait {
    Trait::compiler(TraitDecl {
        module: vec![SmolStr::new_static(STD_MODULE)],
        name: "__LookupMember".into(),
        span: Span::new(chl_parser::FileId::ROOT, 0, 0),
        operands: vec![TypeParam::declared("D"), TypeParam::declared("K")],
        term_params: Vec::new(),
        supplied_by: Supplier::Instances,
        effect_assocs: Vec::new(),
        assocs: Vec::new(),
        assoc_bounds: Vec::new(),
        functions: Vec::new(),
        requires: Vec::new(),
        named: Vec::new(),
        products: ProductReading::None,
        collections: CollectionReading::None,
        structural_reading: Some(StructuralReading::LookupMembership),
        method: false,
        prelude_shadowed: false,
    })
}

fn refined_open_base(domain: &Type) -> Option<&crate::ccl::RefinementSet> {
    match domain {
        Type::Refinement(base, refinements) if matches!(&**base, Type::Infer(_)) => {
            Some(refinements)
        }
        _ => None,
    }
}

fn prove_lookup_membership(
    solver: &mut Solver,
    proof: &super::smt::MembershipProof,
    domain: &Type,
) -> Result<bool, ConstrainError> {
    if proof.facts.is_empty() {
        return Ok(false);
    }
    super::smt::proves_membership(solver, &proof.key, domain, proof).map_err(|why| {
        ConstrainError::NotProven {
            lhs: Box::new(proof.key.ty.clone()),
            rhs: Box::new(domain.clone()),
            why: Box::new(why),
        }
    })
}

/// `Iterable`'s function, the collection a loop walks.
pub const ITERABLE_ELEMENTS: &str = "elements";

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
    /// The key-to-value function of a collection.
    Indexable,
    /// `r.replacing(s)`.
    Replaces,
    /// `r.appending(s)`.
    Appends,
}

impl StdTrait {
    pub const ALL: [StdTrait; 13] = [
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
        StdTrait::Indexable,
        StdTrait::Replaces,
        StdTrait::Appends,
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
            StdTrait::Indexable => "Indexable",
            StdTrait::Replaces => "Replaces",
            StdTrait::Appends => "Appends",
        }
    }

    /// The trait `std` declares under `name`, if the compiler names it.
    pub fn named(name: &str) -> Option<StdTrait> {
        StdTrait::ALL.into_iter().find(|t| t.name() == name)
    }

    /// What the compiler answers a `@Builtin` trait with beyond its instances. `None` for a
    /// trait the compiler answers by its instances alone, which is not `@Builtin`.
    pub fn builtin_reading(self) -> Option<BuiltinReading> {
        let none = BuiltinReading::NONE;
        match self {
            // Comparisons are by value, so a product compares by its components: any product
            // for equality, and a tuple, lexicographically, for order. Two collections are
            // equal by their entries, and have no order.
            StdTrait::Equatable => Some(BuiltinReading {
                products: ProductReading::AnyProduct,
                collections: CollectionReading::ByEntries,
                ..none
            }),
            StdTrait::Orderable => Some(BuiltinReading {
                products: ProductReading::Tuples,
                ..none
            }),
            StdTrait::Iterable | StdTrait::Indexable => Some(BuiltinReading {
                collection_rule: true,
                ..none
            }),
            StdTrait::Replaces => Some(BuiltinReading {
                records: Some(RecordCopy::Replacing),
                ..none
            }),
            StdTrait::Appends => Some(BuiltinReading {
                records: Some(RecordCopy::Appending),
                ..none
            }),
            _ => None,
        }
    }

    /// The primitive a `@Builtin` instance of this trait runs for its function `function`
    /// at the base types `bases`, or `None` where the compiler has none.
    pub fn primitive(self, function: &str, bases: &[BaseType]) -> Option<InstanceBody> {
        use BaseType::{Int, String};
        let numeric = |kind| match bases {
            [Int, Int] => Some(InstanceBody::Binary(BinOpKind::Arithmetic(kind))),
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
        collections: CollectionReading::None,
        structural_reading: None,
        method: false,
        prelude_shadowed: false,
    })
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
            collections: CollectionReading::None,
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

    /// The deferred comparison of a lookup key with a collection's positions.
    pub(crate) fn lookup_key() -> Trait {
        LOOKUP_KEY.with(Clone::clone)
    }

    pub(crate) fn reads_lookup_key(&self) -> bool {
        self.0.structural_reading == Some(StructuralReading::LookupKey)
    }

    fn reads_lookup_membership(&self) -> bool {
        self.0.structural_reading == Some(StructuralReading::LookupMembership)
    }

    /// Whether two collections satisfy this trait by their entries ([`CollectionReading`]).
    pub(crate) fn compares_collections(&self) -> bool {
        self.collections == CollectionReading::ByEntries
    }

    fn reads_collection_shape(&self) -> bool {
        self.reads_collections() || self.reads_lookup_key() || self.compares_collections()
    }

    fn reads_places(&self) -> bool {
        self.0.structural_reading == Some(StructuralReading::PlaceValue)
    }

    /// Whether this trait has the collection rule: a structural collection satisfies it as
    /// itself.
    pub fn reads_collections(&self) -> bool {
        self.0.structural_reading == Some(StructuralReading::Collection)
    }

    /// The associated type that the collection rule equates to its operand.
    pub fn collection_assoc(&self) -> Assoc {
        assert!(self.reads_collections(), "`{self}` has no collection rule");
        let [(assoc, _)] = self.0.assocs.as_slice() else {
            panic!("`{self}` has a collection rule but not one associated type");
        };
        assoc.clone()
    }

    /// The copy of a record whose rule satisfies this trait, for `Replaces` and `Appends`
    /// (`docs/chl-spec.md`, "Replacing and appending fields").
    pub fn reads_records(&self) -> Option<RecordCopy> {
        match self.0.structural_reading {
            Some(StructuralReading::Records(copy)) => Some(copy),
            _ => None,
        }
    }

    /// Whether the structural rule admits these operands and associated types.
    /// A collection supplies itself; a place supplies its read type as `Output`; two records
    /// whose labels the copy accepts supply its function.
    pub fn structural_rule_admits(&self, args: &[Type], assoc: &[(Assoc, Type)]) -> bool {
        if let Some(copy) = self.reads_records() {
            let [a, b] = args else {
                return false;
            };
            let may_be_record = |t: &Type| {
                matches!(
                    t.peel_refinements(),
                    Type::Record(_) | Type::Param(_) | Type::Hole | Type::Infer(_)
                )
            };
            return may_be_record(a)
                && may_be_record(b)
                && match (a.peel_refinements(), b.peel_refinements()) {
                    (Type::Record(a), Type::Record(b)) => copy.labels_fit(a, b).is_ok(),
                    _ => true,
                };
        }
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
        // A hole in a summon can become a collection even when no table row is in scope.
        if !matches!(
            operand.peel_refinements(),
            Type::Hole | Type::Param(_) | Type::Fun { .. }
        ) || matches!(
            operand.peel_refinements(),
            Type::Fun {
                fun_kind: FunKind::Compute,
                ..
            }
        ) {
            return false;
        }
        assoc
            .iter()
            .filter(|(name, _)| *name == self.collection_assoc())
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
            ProductReading::Tuples => matches!(product.peel_refinements(), Type::Tuple(_)),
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
                Some(b) => b.same_with_witnesses(&stated),
                None => {
                    bound.insert(p.id, stated);
                    true
                }
            }
        }
        Type::Base(b) => matches!(ty, Type::Base(c) if c == b),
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
    let ty = crate::ccl::ccl_utils::strip_refinements_in(solver, ty);
    let pair = [ty.clone(), ty.clone()];
    let mut each = |t: &Type| compares_by_value_given(solver, trait_, t, instances, parameter);
    match &ty {
        Type::Tuple(_) | Type::Record(_) if !trait_.admits_product(&ty) => false,
        Type::Tuple(elems) => elems.iter().all(each),
        Type::Record(fields) => fields.iter().all(|(_, t)| each(t)),
        Type::Variant(arms, _) => trait_.admits_variant() && arms.iter().all(|(_, t)| each(t)),
        Type::Param(_) => parameter(trait_, &ty),
        // A data function compares by its positions and values. Two alternatives of one view
        // at the same type compare as that type does; others go through the instances.
        Type::Fun { .. } if trait_.compares_collections() => {
            collection_comparison_holds(solver, &ty, &ty, &mut |solver, a, b| {
                if a.same_with_witnesses(b) {
                    compares_by_value_given(solver, trait_, a, instances, parameter)
                } else {
                    let requirement = TraitRequirement {
                        trait_: trait_.clone(),
                        args: vec![a.clone(), b.clone()],
                        terms: Vec::new(),
                        effect_assoc: Vec::new(),
                        assoc: Vec::new(),
                        binders: Vec::new(),
                        at: None,
                    };
                    entailed(solver, &requirement, &[], instances)
                }
            })
        }
        _ => instances.instances(trait_).iter().any(|i| {
            i.bind(solver, &pair).is_some_and(|bound| {
                i.requires.iter().all(|r| {
                    let r = r.map_types(|t| replace_params(t, &bound));
                    r.args.first().is_some_and(|t| {
                        r.args.iter().all(|a| a == t)
                            && compares_by_value_given(solver, &r.trait_, t, instances, parameter)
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
            BinOpKind::Compare(CompareKind::SameValue) => return None,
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

    /// The associated type `name` of the instance of `trait_` that accepts `args`, at those
    /// types: what a requirement's associated type is once its operands are known
    /// (`src/ccl/design/type-parameters.md`, "Specialization"). `None` where no instance
    /// accepts them or the one that does associates no `name`. No two instances accept one
    /// list of operands, so the first that accepts them is the one.
    pub fn associated_at(
        &self,
        solver: &mut Solver,
        trait_: &Trait,
        args: &[Type],
        name: &Assoc,
    ) -> Option<Type> {
        if let [operand] = args
            && trait_.reads_places()
            && *name == Assoc::output()
            && operand.is_place()
        {
            return Some(operand.read_value_type().clone());
        }
        // The collection rule associates the structural collection itself.
        if let [operand] = args
            && trait_.reads_collections()
            && *name == trait_.collection_assoc()
            && is_structural_collection(solver, operand)
        {
            return Some(operand.clone());
        }
        self.instances(trait_).into_iter().find_map(|row| {
            let mut at = HashMap::new();
            let accepts = row.operands.len() == args.len()
                && row
                    .operands
                    .iter()
                    .zip(args)
                    .all(|(pattern, ty)| matches_pattern(pattern, ty, &mut at));
            if !accepts {
                return None;
            }
            row.assoc
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, t)| replace_params(t, &at))
        })
    }
}

/// Whether the closed type `ty` is an instance of the head pattern `pattern`, binding each of
/// the pattern's type variables in `at` to the type it stands at. A pattern is built from base
/// types and nominal types applied to patterns ([`TraitInstance::operands`]); a refinement on
/// `ty` is set aside, as instance selection sets it aside.
fn matches_pattern(pattern: &Type, ty: &Type, at: &mut HashMap<TypeParamId, Type>) -> bool {
    let ty = ty.peel_refinements();
    match (pattern, ty) {
        (Type::Param(v), _) => match at.get(&v.id) {
            Some(bound) => bound == ty,
            None => {
                at.insert(v.id, ty.clone());
                true
            }
        },
        // A structure matches one of its shape whose parts match.
        _ => match crate::ccl::pairing::paired_parts(pattern, ty) {
            Some(pairing) if pairing.exact => pairing
                .parts
                .iter()
                .all(|part| matches_pattern(part.left, part.right, at)),
            Some(_) => false,
            None => pattern == ty,
        },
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
    /// The record rule: two records copied as [`RecordCopy`] says, the compiler's copy the
    /// function ([`TraitObligation::narrow_record`]).
    Record(RecordCopy),
    /// An assumption of a `requires` clause in scope, which each use of the definition
    /// stating it answers in turn.
    Assumption,
}

/// The part of two collections that a condition of the collection rule compares
/// ([`CollectionReading::ByEntries`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CollectionPart {
    Positions,
    Values,
}

/// What a condition of the collection rule compares: a part of two collections. A rejection
/// under it names the collections ([`ConstrainError::CollectionsNotComparable`]).
#[derive(Clone, Debug)]
pub(crate) struct ComparedPart {
    part: CollectionPart,
    collections: Vec<Type>,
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
    /// The obligation this instantiation copied. An unchanged copy carries the same
    /// requirement; narrowing its candidates can introduce a different failure.
    copied_from: Option<Rc<TraitObligation>>,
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
    /// The types a lookup requirement has checked: the position comparison types for which
    /// `__LookupKey` has emitted its comparison requirement, or the actual domains in which
    /// `__LookupMember` checks membership.
    lookup_types: RefCell<Vec<Type>>,
    /// A `__LookupMember` obligation's key and the facts in scope where it was demanded, which
    /// its check reads once the domain arrives ([`super::smt::MembershipProof`]).
    pub(super) membership_proof: RefCell<Option<Rc<super::smt::MembershipProof>>>,
    /// Each operand's independently delivered position and value comparison types, each with
    /// the collection it is a view of.
    collection_views: RefCell<[Vec<(Type, Type)>; 2]>,
    /// The part of two collections this obligation compares, when it is a condition of the
    /// collection rule or one of a condition's components.
    compared: RefCell<Option<Rc<ComparedPart>>>,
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
    method: Option<Rc<MethodCall>>,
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
    /// The records that have reached each operand position of a record copy's trait, by
    /// position, refinements peeled ([`narrow_record`](Self::narrow_record)). Each pair of a
    /// receiver's and an argument's is checked once both arrive.
    records: RefCell<Vec<(u8, Type)>>,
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
    /// The call's `Method` placeholder.
    pub node: provenance::NodeId,
    /// Where selecting a [`MethodTarget::Member`] row places the call, for emission to bind
    /// that function and instantiate it.
    pub selected: Rc<RefCell<Vec<Rc<TraitObligation>>>>,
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
        if trait_.reads_collection_shape()
            || trait_.reads_places()
            || trait_.reads_lookup_membership()
            || trait_.reads_records().is_some()
        {
            StructuralRule::Open
        } else {
            StructuralRule::Absent
        }
    }
}

/// A refinement an operator states of the associated type it asks for, which no instance
/// states: `^-`'s result is the difference of its operands on whichever numeric row answers.
pub struct OutputRefinement {
    /// The associated type it refines.
    pub assoc: Assoc,
    /// Builds the predicate from the operands.
    pub template: crate::ccl::RefinementTemplate,
    /// The operator's operand expressions, in argument order.
    pub operands: Vec<TypedExpr>,
}

impl Duplicate for OutputRefinement {
    fn copied(&self, ids: crate::ccl::Ids) -> Self {
        OutputRefinement {
            assoc: self.assoc.clone(),
            template: self.template,
            operands: self.operands.copied(ids),
        }
    }
}

/// One associated position of an obligation: the name, the type standing in for it,
/// and whether that type has been settled yet.
struct AssocPosition {
    name: Assoc,
    /// A `RefCell` because freshening rewrites it to the instantiation's own variable
    /// after the clone exists — the obligation graph is cyclic (obligation → position
    /// → variable → watches → obligation), so the clone has to be reachable before
    /// its positions can be built.
    ty: RefCell<Type>,
    /// Set before constraining, so a re-entrant narrow cannot deposit twice.
    deposited: Cell<bool>,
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

    /// A proof requirement reads only structural domains. It has no declared rows
    /// and does not consult program instances.
    pub(super) fn lookup_membership(
        node: provenance::NodeId,
        origin: crate::ccl::infer_var::Origin,
        proof: Option<super::smt::MembershipProof>,
    ) -> Rc<Self> {
        let obligation = Self::with_candidates(
            &Rc::default(),
            lookup_membership_trait(),
            Vec::new(),
            Vec::new(),
            None,
            node,
            origin,
        );
        *obligation.membership_proof.borrow_mut() = proof.map(Rc::new);
        obligation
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
        operator_node_id: provenance::NodeId,
        required_at: crate::ccl::infer_var::Origin,
    ) -> Rc<TraitObligation> {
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
            Some(Rc::new(call)),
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
        method: Option<Rc<MethodCall>>,
        operator_node_id: provenance::NodeId,
        required_at: crate::ccl::infer_var::Origin,
    ) -> Rc<TraitObligation> {
        Rc::new(TraitObligation {
            uid: TraitObligationId(OBLIGATION_COUNTER.fetch_add(1, Ordering::Relaxed)),
            copied_from: None,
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
            lookup_types: RefCell::default(),
            membership_proof: RefCell::default(),
            collection_views: RefCell::default(),
            compared: RefCell::default(),
            assoc: assoc
                .into_iter()
                .map(|(name, ty)| AssocPosition {
                    name,
                    ty: RefCell::new(ty),
                    deposited: Cell::new(false),
                })
                .collect(),
            output_refinement: RefCell::new(None),
            operator_node_id,
            required_at,
            method,
            frames: RefCell::new(HashMap::new()),
            held: RefCell::new(BTreeMap::new()),
            records: RefCell::new(Vec::new()),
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
    ) -> Rc<TraitObligation> {
        // A provenance recording for the cloning of the refinement's operands into the copy.
        let _f = provenance::copy_frame("infer.freshen_obligation");
        let copy = Rc::new(TraitObligation {
            uid: TraitObligationId(OBLIGATION_COUNTER.fetch_add(1, Ordering::Relaxed)),
            copied_from: Some(Rc::clone(original)),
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
            lookup_types: RefCell::default(),
            membership_proof: RefCell::default(),
            collection_views: RefCell::default(),
            compared: RefCell::new(original.compared.borrow().clone()),
            assoc: original
                .assoc
                .iter()
                .map(|p| AssocPosition {
                    name: p.name.clone(),
                    ty: RefCell::new(p.ty.borrow().clone()),
                    deposited: Cell::new(p.deposited.get()),
                })
                .collect(),
            output_refinement: RefCell::new(original.output_refinement.borrow().duplicate()),
            operator_node_id: original.operator_node_id,
            required_at: original.required_at,
            method: original.method.clone(),
            // Freshening sets the copy's own ([`Self::set_effects`]).
            effects: RefCell::default(),
            frames: RefCell::new(HashMap::new()),
            held: RefCell::new(original.held.borrow().clone()),
            records: RefCell::new(original.records.borrow().clone()),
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

    /// The earliest copy with the same candidates, before this use narrowed them.
    fn requirement_source(&self, pos: u8) -> TraitObligationId {
        let mut source = self;
        while let Some(parent) = &source.copied_from {
            let current = source.candidates.borrow();
            let earlier = parent.candidates.borrow();
            if current.len() != earlier.len()
                || !current
                    .iter()
                    .zip(earlier.iter())
                    .all(|(a, b)| Rc::ptr_eq(a, b))
                || !parent.is_operand_requirement(pos)
            {
                break;
            }
            source = parent;
        }
        source.uid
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

    /// The operands the output refinement is built from, if there is one. Freshening reads
    /// these, freshens their type slots, and writes them back with
    /// [`set_refinement_operands`](Self::set_refinement_operands).
    pub(super) fn refinement_operands(&self) -> Option<Vec<TypedExpr>> {
        self.output_refinement
            .borrow()
            .as_ref()
            .map(|r| r.operands.duplicate())
    }

    /// Rewrite the output refinement's operands. Freshening's second phase.
    pub(super) fn set_refinement_operands(&self, operands: Vec<TypedExpr>) {
        if let Some(r) = self.output_refinement.borrow_mut().as_mut() {
            r.operands = operands;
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
    ) {
        self.copy_frame(original, pos, from, to.uid);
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
    /// Rewrite the substitution each watched operand is read under through `f`: a copy's frames
    /// spell the copy's binders ([`frames`](Self::frames)).
    pub(crate) fn map_frames(
        &self,
        mut f: impl FnMut(&crate::ccl::subst::Subst) -> crate::ccl::subst::Subst,
    ) {
        for frame in self.frames.borrow_mut().values_mut() {
            *frame = f(frame);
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
        self.map_assumptions(|t| match t {
            Type::Infer(_) => resolve(t).unwrap_or_else(|| t.clone()),
            _ => t.clone(),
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
            position.deposited.set(false);
        }
        self.held.borrow_mut().clear();
        self.lookup_types.borrow_mut().clear();
        *self.collection_views.borrow_mut() = Default::default();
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
            // Compose the bound substitutions on the way down. Each contribution is offered
            // in the operand's frame.
            let mut stack = vec![(Rc::clone(var), crate::ccl::subst::Subst::id())];
            let mut seen = std::collections::HashSet::new();
            let mut contributions = Vec::new();
            while let Some((v, frame)) = stack.pop() {
                if !seen.insert(v.uid) {
                    continue;
                }
                let lowers = Rc::clone(v.bounds(solver).lower());
                for bound in lowers.iter() {
                    let rendered = bound.render_subst(solver);
                    let into = crate::ccl::subst::Subst::then(solver, &rendered, &frame);
                    match &bound.ty {
                        Type::Infer(below) => stack.push((Rc::clone(below), into)),
                        ty => {
                            if self.follows_bound(ty)
                                && let Type::Infer(below) = ty.peel_refinements()
                            {
                                stack.push((Rc::clone(below), into.clone()));
                            }
                            let at = into
                                .copying(crate::ccl::Ids::Kept)
                                .apply_type_in(solver, ty);
                            contributions.push((at, bound.origin));
                        }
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
            a.args
                .get(path[0] as usize)
                .and_then(|arg| type_at(arg, &path[1..]))
                .is_some_and(|t| {
                    *t == stated || (head.is_some() && offered_head(t).as_ref() == head.as_ref())
                })
        });
        self.candidates.borrow_mut().retain(|i| match &head {
            Some(h) => i.admits_at(&path, h),
            None => matches!(i.pattern_at(&path), PatternAt::Any),
        });
        self.narrowed.set(true);
        if self.exhausted() {
            return Err(self.no_instance(operand, around, accepted));
        }
        if let Type::Nominal(decl, args) = contribution.peel_refinements() {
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
            match arg.peel_refinements() {
                Type::Infer(var) => {
                    let watched = Type::Infer(Rc::clone(var));
                    self.watch(solver, &watched, slot);
                    // What the variable already carries arrived before the watch.
                    let lower: Vec<(Type, crate::ccl::subst::Subst)> =
                        Rc::clone(var.bounds(solver).lower())
                            .iter()
                            .map(|b| (b.ty.clone(), b.render_subst(solver)))
                            .collect();
                    for (bound, into) in lower {
                        match &bound {
                            Type::Infer(_) => link_watches(solver, &bound, var, &into, cache)?,
                            other => deliver(solver, self, slot, other, None, cache)?,
                        }
                    }
                }
                other => deliver(solver, self, slot, other, None, cache)?,
            }
        }
        Ok(())
    }

    /// Narrow by a type parameter arriving at `pos`, inside the definition that
    /// declares it.
    ///
    /// An assumption naming the parameter there is what answers it. The instances accept
    /// bases only and the comparison rule products only, so both drop out. With no such
    /// assumption, the parameter offers its bound in its place, and an unbounded
    /// parameter supports nothing (`src/ccl/design/type-parameters.md`, "Obligations
    /// under assumptions").
    fn narrow_param(
        self: &Rc<Self>,
        solver: &mut Solver,
        pos: u8,
        param: &Rc<TypeParam>,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let stated = Type::Param(Rc::clone(param));
        let assumed = self
            .assumptions
            .borrow()
            .iter()
            .any(|a| a.args.get(pos as usize) == Some(&stated));
        if assumed {
            self.candidates.borrow_mut().clear();
            self.rule_out_comparison_rule();
            self.assumptions
                .borrow_mut()
                .retain(|a| a.args.get(pos as usize) == Some(&stated));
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

    /// Deposit the answer held at one set of terms, which no application at other terms
    /// followed ([`Held`]).
    fn settle_held(
        self: &Rc<Self>,
        solver: &mut Solver,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        if self.trait_.reads_lookup_membership() {
            return self
                .settle_lookup_membership(solver, cache)
                .inspect_err(|_| {
                    self.failed.set(true);
                    cache.note_failure_with(None, Some(self.required_at()));
                });
        }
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
        self.try_deposit(solver, cache)
    }

    /// Whether every held family's declaration is among `params`.
    fn held_families_are(&self, params: &[TypeParamId]) -> bool {
        !self.trait_.reads_lookup_membership()
            && self.held.borrow().values().all(|h| match h {
                Held::AtOneKey { app } => params.contains(&app.param.id),
                _ => true,
            })
    }

    /// An observer of a head can read the base of a refined bound. A proof of
    /// membership reads the entire bound, with its base joined before the check.
    fn follows_bound(&self, bound: &Type) -> bool {
        !self.trait_.reads_lookup_membership() || matches!(bound, Type::Infer(_))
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
        let frame = original.frames.borrow().get(&(pos, from)).cloned();
        if let Some(frame) = frame {
            self.frames.borrow_mut().insert((pos, to), frame);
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
        self.assoc.iter().map(|p| p.ty.borrow().clone()).collect()
    }

    /// The requirement this obligation states, as its operand and associated
    /// positions: `None` before every operand is watched, and for an obligation a
    /// product answered, whose conditions state it instead
    /// ([`narrow_product`](Self::narrow_product)).
    pub(super) fn stated_requirement(&self) -> Option<TraitRequirement> {
        // A method call is no requirement: its definition resolves it, or is refused
        // (`src/ccl/design/nominal-types.md`, "Method calls").
        if self.answered_by_comparison().is_some()
            || (self.answered_structurally() && !self.trait_.compares_collections())
            || self.trait_.is_method()
        {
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
            .map(|p| (p.name.clone(), p.ty.borrow().clone()))
            .collect();
        Some(TraitRequirement {
            trait_: self.trait_.clone(),
            args,
            terms: Vec::new(),
            effect_assoc: Vec::new(),
            assoc,
            binders: Vec::new(),
            at: None,
        })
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
        Err(self.no_instance(pos, found.clone(), accepted))
    }

    /// The error for a position no instance accepts `found` at: about the collections, where
    /// this obligation compares a part of two ([`ComparedPart`]).
    fn no_instance(&self, position: u8, found: Type, accepted: Vec<Type>) -> ConstrainError {
        match self.compared.borrow().as_deref() {
            Some(compared) => ConstrainError::CollectionsNotComparable {
                trait_: self.trait_.clone(),
                part: compared.part,
                collections: compared.collections.clone(),
                operator: self.operator_node_id,
            },
            None => ConstrainError::NoTraitInstance {
                trait_: self.trait_.clone(),
                position,
                found,
                accepted,
                operator: self.operator_node_id,
            },
        }
    }

    /// Make `condition` compare what this obligation compares: a component of a compared part
    /// is part of it.
    fn pass_compared_to(&self, condition: &TraitObligation) {
        *condition.compared.borrow_mut() = self.compared.borrow().clone();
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
        head: &InstanceHead,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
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
        // An assumption accepts a head where it states a type of that head.
        self.assumptions.borrow_mut().retain(|a| {
            a.args
                .get(pos as usize)
                .is_some_and(|arg| offered_head(arg).as_ref() == Some(head))
        });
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
                return Err(self.no_instance(pos, head.as_type(), accepted_types));
            }
        }
        self.try_deposit(solver, cache)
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
        if self.structural_rule.get() == StructuralRule::Applied {
            return self.reject(pos, product);
        }
        if self.structural_rule.get() == StructuralRule::Open {
            self.structural_rule.set(StructuralRule::RuledOut);
        }
        let peeled = peel_components(product);
        let mut stated = peeled.canonical();
        let mut assumed = self
            .assumptions
            .borrow()
            .iter()
            .any(|a| a.args.get(pos as usize) == Some(&stated));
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
            stated = arg;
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
        self.assumptions
            .borrow_mut()
            .retain(|a| a.args.get(pos as usize) == Some(&stated));
        self.candidates.borrow_mut().clear();
        let any_assumed = !self.assumptions.borrow().is_empty();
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
                } else if any_assumed {
                    (ComparisonRule::Pending(settled), None)
                } else {
                    (ComparisonRule::Applied(settled.clone()), Some(settled))
                }
            }
            ComparisonRule::Open => {
                if any_assumed {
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
        self.pass_compared_to(&condition);
        for (pos, operand) in operands.iter().enumerate() {
            condition.watch(solver, operand, pos as u8);
        }
    }

    /// Deliver the comparison types of a data function, not the domain its keys are members of.
    /// Each alternative is checked against every alternative of the other operand.
    fn narrow_collection_equality(
        self: &Rc<Self>,
        solver: &mut Solver,
        pos: u8,
        contribution: &Type,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let stated = crate::ccl::ccl_utils::strip_refinements_in(solver, contribution);
        // A written requirement may pair a collection with a parameter. It names that
        // parameter at its own type rather than demanding a structural shape of it.
        let matches_assumption = |a: &TraitRequirement| {
            a.args
                .get(pos as usize)
                .is_some_and(|t| t.same_with_witnesses(&stated))
        };
        if self
            .assumptions
            .borrow()
            .iter()
            .any(|a| matches_assumption(a))
        {
            self.assumptions
                .borrow_mut()
                .retain(|a| matches_assumption(a));
            self.candidates.borrow_mut().clear();
            self.rule_out_comparison_rule();
            return self.try_deposit(solver, cache);
        }
        if matches!(
            self.structural_rule.get(),
            StructuralRule::Absent | StructuralRule::RuledOut
        ) {
            return self.reject(pos, contribution);
        }
        let Type::Fun { fun_kind, .. } = contribution.peel_refinements() else {
            unreachable!("a collection comparison receives a function");
        };
        if matches!(fun_kind, FunKind::Var(_)) {
            return Ok(());
        }
        // A computation is not a collection, so no rule answers it.
        if !contribution.is_collection() {
            return self.reject(pos, contribution);
        }
        let Some(mut comparison) = collection_comparison_views(solver, contribution) else {
            return Err(self.positions_unknown(&stated));
        };
        let operands = self.operands.borrow().clone();
        while let Some(view) = comparison.next(solver) {
            if !crate::ccl::ty::free_witness_refs(&view, &[]).is_empty() {
                return Err(self.positions_unknown(&stated));
            }
            self.structural_rule.set(StructuralRule::Applied);
            self.candidates.borrow_mut().clear();
            self.rule_out_comparison_rule();
            let other_views = {
                let mut views = self.collection_views.borrow_mut();
                if views[pos as usize]
                    .iter()
                    .any(|(seen, _)| seen.same_with_witnesses(&view))
                {
                    continue;
                }
                views[pos as usize].push((view.clone(), stated.clone()));
                views[1 - pos as usize].clone()
            };
            for (other, other_collection) in other_views {
                let (views, collections) = if pos == 0 {
                    ([&view, &other], [&stated, &other_collection])
                } else {
                    ([&other, &view], [&other_collection, &stated])
                };
                let parts = views.map(view_parts);
                // The positions and the values are compared independently, each pair under a
                // condition of its own, so a rejection names the part that fails.
                for (part, index) in [(CollectionPart::Positions, 0), (CollectionPart::Values, 1)] {
                    let condition = TraitObligation::new(
                        &self.table,
                        self.trait_.clone(),
                        Vec::new(),
                        self.operator_node_id,
                        self.required_at,
                    );
                    condition.assume(&self.context.borrow());
                    *condition.compared.borrow_mut() = Some(Rc::new(ComparedPart {
                        part,
                        collections: collections.iter().map(|c| (*c).clone()).collect(),
                    }));
                    let slots = operands
                        .iter()
                        .take(2)
                        .enumerate()
                        .map(|(i, operand)| {
                            let Some(Type::Infer(v)) = operand else {
                                unreachable!("comparison operands are watched variables");
                            };
                            let ty = Type::Infer(InferVar::fresh_in(
                                solver,
                                v.level(solver),
                                &v.telescope,
                            ));
                            condition.watch(solver, &ty, i as u8);
                            ty
                        })
                        .collect::<Vec<_>>();
                    condition.try_deposit(solver, cache)?;
                    for (side, slot) in parts.iter().zip(slots) {
                        constrain_subtype(solver, &side[index], &slot, cache)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// The error for comparing `collection`, whose positions are not known.
    fn positions_unknown(&self, collection: &Type) -> ConstrainError {
        ConstrainError::CollectionsNotComparable {
            trait_: self.trait_.clone(),
            part: CollectionPart::Positions,
            collections: vec![collection.clone()],
            operator: self.operator_node_id,
        }
    }

    fn narrow_lookup_key(
        self: &Rc<Self>,
        solver: &mut Solver,
        contribution: &Type,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        // A kind variable is a demand, not evidence of which positions the collection has.
        // Another bound will deliver the concrete data function.
        let Type::Fun { fun_kind, .. } = contribution.peel_refinements() else {
            return Ok(());
        };
        if matches!(fun_kind, FunKind::Var(_)) {
            return Ok(());
        }
        let Some(mut comparison) = lookup_comparison_types(solver, contribution) else {
            return self.reject(0, contribution);
        };
        let key = self.operands.borrow()[1]
            .clone()
            .expect("lookup has a key operand");
        let Type::Infer(key_var) = &key else {
            unreachable!("a requirement's operand is a variable")
        };
        let level = key_var.level(solver);
        let telescope = key_var.telescope.clone();
        while let Some(position) = comparison.next(solver) {
            if tags_a_part(&position) {
                return self.reject(0, contribution);
            }
            // A position naming a witness that its view has not materialized would supply no
            // comparison type outside that witness's binder. No program reaches one.
            assert!(
                crate::ccl::ty::free_witness_refs(&position, &[]).is_empty(),
                "a lookup position names a witness its view has not materialized: {position}"
            );
            self.structural_rule.set(StructuralRule::Applied);
            self.candidates.borrow_mut().clear();
            {
                let mut seen = self.lookup_types.borrow_mut();
                if seen.iter().any(|seen| seen.same_with_witnesses(&position)) {
                    continue;
                }
                seen.push(position.clone());
            }
            let condition = TraitObligation::new(
                &self.table,
                self.table.std_trait(StdTrait::Equatable),
                Vec::new(),
                self.operator_node_id,
                self.required_at,
            );
            condition.assume(&self.context.borrow());
            let positions = [0, 1].map(|pos| {
                let ty = Type::Infer(InferVar::fresh_in(solver, level, &telescope));
                condition.watch(solver, &ty, pos);
                ty
            });
            condition.try_deposit(solver, cache)?;
            constrain_subtype(solver, &key, &positions[0], cache)?;
            constrain_subtype(solver, &position, &positions[1], cache)?;
        }
        Ok(())
    }

    /// The domain arrived along the collection's domain equation. It supplies
    /// the proof without receiving a bound from the key.
    fn narrow_lookup_membership(
        self: &Rc<Self>,
        solver: &mut Solver,
        domain: &Type,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        if matches!(domain, Type::Infer(_)) {
            return Ok(());
        }
        let open_refinements = refined_open_base(domain);
        if open_refinements.is_none()
            && domain.holds_type(&|t| {
                t.is_unresolved_variable()
                    || matches!(
                        t,
                        Type::Hole
                            | Type::Fun {
                                fun_kind: FunKind::Var(_),
                                ..
                            }
                    )
                    || matches!(t, Type::WitnessProjection(p)
                    if p.witness().is_some_and(|w| w.types()
                        .any(crate::ccl::subst::type_contains_infer)))
            })
        {
            let domain = crate::ccl::chl_print::chl_type_in_run(solver, domain);
            return Err(ConstrainError::NotCompiledYet(format!(
                "proving lookup membership in `{domain}` while its structure is open"
            )));
        }
        {
            let mut seen = self.lookup_types.borrow_mut();
            if seen.iter().any(|d| d.same_with_witnesses(domain)) {
                return Ok(());
            }
            if seen.is_empty() {
                hold(solver, self);
            }
            seen.push(domain.clone());
        }
        let key = self.operands.borrow()[1]
            .clone()
            .expect("lookup membership has a key operand");
        let proof = self.membership_proof.borrow().clone();
        if let Some(proof) = &proof
            && !proof.facts.is_empty()
        {
            // While the domain's base is open, the key's base can type a query about
            // the domain predicate. The whole domain still needs settlement.
            let predicate_domain = open_refinements.and_then(|refinements| {
                let ty = crate::ccl::infer::solve::value_type(solver, &proof.key.ty)?;
                Some(Type::refined(
                    ty.peel_refinements().clone(),
                    refinements.clone(),
                ))
            });
            let goal = predicate_domain.as_ref().unwrap_or(domain);
            if prove_lookup_membership(solver, proof, goal)? {
                if open_refinements.is_none() {
                    self.structural_rule.set(StructuralRule::Applied);
                }
                return Ok(());
            }
        }
        let expected = if let Some(refinements) = open_refinements {
            let Type::Infer(v) = &key else {
                unreachable!("lookup membership watches a key variable")
            };
            let base = Type::Infer(InferVar::fresh_in(solver, v.level(solver), &v.telescope));
            // A private base lets the predicate constrain the key during inference.
            // Settlement checks the actual base after all of its contributions arrive.
            // The edge into the refined base implies `key <: base`. Stated first, it gives the
            // base the key's types before the predicate is checked, so a rejection reads the
            // domain at the key's type rather than at an unbounded variable.
            constrain_subtype(solver, &key, &base, cache)?;
            Type::refined(base, refinements.clone())
        } else {
            self.structural_rule.set(StructuralRule::Applied);
            domain.clone()
        };
        let scope: &dyn super::smt::ScopeEnv = match &proof {
            Some(proof) => proof.as_ref(),
            None => &super::smt::NoScope,
        };
        super::constrain::constrain_subtype_in(solver, &key, &expected, cache, scope)
    }

    /// Check membership with the types later passes will see. The domain's base is
    /// the join of its producers, and a join on the key side can lose a
    /// predicate that each key contribution established separately.
    fn settle_lookup_membership(
        &self,
        solver: &mut Solver,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let key = self.operands.borrow()[1]
            .clone()
            .expect("lookup membership has a key operand");
        let key = crate::ccl::infer::solve::value_type(solver, &key).unwrap_or(key);
        let proof = self.membership_proof.borrow().clone();
        let scope: &dyn super::smt::ScopeEnv = match &proof {
            Some(proof) => proof.as_ref(),
            None => &super::smt::NoScope,
        };
        let domains = self.lookup_types.borrow().clone();
        for domain in domains {
            let Some(actual) = crate::ccl::infer::solve::value_type(solver, &domain) else {
                continue;
            };
            if refined_open_base(&actual).is_some() {
                continue;
            }
            if let Some(proof) = &proof
                && prove_lookup_membership(solver, proof, &actual)?
            {
                self.structural_rule.set(StructuralRule::Applied);
                continue;
            }
            super::constrain::constrain_subtype_in(solver, &key, &actual, cache, scope)?;
            self.structural_rule.set(StructuralRule::Applied);
        }
        Ok(())
    }

    /// Watch the domain itself and replay the original contributions that
    /// reached it before the proof was requested.
    pub(crate) fn watch_lookup_domain(
        self: &Rc<Self>,
        solver: &mut Solver,
        domain: &Rc<InferVar>,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        self.watch(solver, &Type::Infer(Rc::clone(domain)), 0);
        replay_watches(solver, domain, &[(Rc::clone(self), 0)], cache)
    }

    /// Answer the obligation by the record rule: `contribution`, arriving at `pos`, is a record,
    /// and `copy` relates it to each record that has reached the other position
    /// (`docs/chl-spec.md`, "Replacing and appending fields").
    ///
    /// A record at the receiver's position selects the rule. Each pair of a receiver's record
    /// and an argument's is related as its second arrives ([`copy_records`](Self::copy_records)),
    /// and the argument's fields are checked against the receiver's resolved type
    /// ([`check_resolved_copy`](Self::check_resolved_copy)). No edge runs from the argument's
    /// fields into the receiver's variable, which would join them into the receiver's type that
    /// `replacing` keeps. Each record is kept as it arrived, refinements included, since a copy
    /// keeps the refinements of the records it copies. An assumption stating the record answers
    /// it instead, as it answers any product.
    fn narrow_record(
        self: &Rc<Self>,
        solver: &mut Solver,
        pos: u8,
        contribution: &Type,
        copy: RecordCopy,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let record = contribution.peel_refinements().clone();
        let stated = peel_components(&record).canonical();
        let assumed = self
            .assumptions
            .borrow()
            .iter()
            .any(|a| a.args.get(pos as usize) == Some(&stated))
            || self.sole_assumption_it_can_become(pos, &stated).is_some();
        if assumed {
            return self.narrow_product(solver, pos, &record, cache);
        }
        if matches!(
            self.structural_rule.get(),
            StructuralRule::Absent | StructuralRule::RuledOut
        ) {
            return self.reject(pos, contribution);
        }
        self.assumptions
            .borrow_mut()
            .retain(|a| a.args.get(pos as usize) == Some(&stated));
        if pos == 0 {
            self.structural_rule.set(StructuralRule::Applied);
            self.candidates.borrow_mut().clear();
            self.rule_out_comparison_rule();
        }
        let others: Vec<Type> = {
            let records = self.records.borrow();
            // The same record delivered twice, through a variable and its copy, is checked once.
            if records.iter().any(|(p, r)| *p == pos && r == contribution) {
                return Ok(());
            }
            records
                .iter()
                .filter(|(p, _)| *p != pos)
                .map(|(_, r)| r.clone())
                .collect()
        };
        self.records.borrow_mut().push((pos, contribution.clone()));
        for other in others {
            let (a, b) = if pos == 0 {
                (contribution, &other)
            } else {
                (&other, contribution)
            };
            self.copy_records(solver, copy, a, b, cache)?;
        }
        Ok(())
    }

    /// Relate the receiver's record `a` and the argument's `b` as `copy` does: for replacing,
    /// check that each label of `b` is one of `a`'s; for appending, bound `Output` below by `a`'s
    /// fields beside `b`'s, refined by the whole-record refinements of both
    /// ([`record_refinements::appended_refinements`]).
    ///
    /// The receiver's type is the join of the records reaching it, which has the labels they
    /// share. A label of `b` is therefore one of the receiver's type exactly when it is one of
    /// each record's, and replacing checks it per pair. A label of `b` that one record has and
    /// another lacks is not one of the join's, so appending leaves `a`'s field of that label out
    /// of `Output` and checks the labels against the resolved receiver
    /// ([`check_resolved_copy`](Self::check_resolved_copy)), as replacing checks its fields.
    fn copy_records(
        &self,
        solver: &mut Solver,
        copy: RecordCopy,
        a: &Type,
        b: &Type,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let (Type::Record(a_fields), Type::Record(b_fields)) =
            (a.peel_refinements(), b.peel_refinements())
        else {
            unreachable!("the record rule pairs records, got {a} and {b}")
        };
        match copy {
            RecordCopy::Replacing => match copy.labels_fit(a_fields, b_fields) {
                Ok(()) => Ok(()),
                Err(label) => Err(ConstrainError::RecordLabel {
                    copy,
                    label: label.clone(),
                    receiver: a.peel_refinements().clone(),
                }),
            },
            RecordCopy::Appending => {
                let _f = provenance::enter(
                    self.operator_node_id,
                    "infer.apply_record_rule",
                    provenance::Nature::Machinery,
                );
                let kept = a_fields
                    .iter()
                    .filter(|(label, _)| b_fields.iter().all(|(l, _)| l != label));
                let both = Type::record(kept.chain(b_fields).cloned().collect()).canonical();
                let refinements = record_refinements::appended_refinements(a, b, &both)
                    .map_err(|record| unrestated(copy, record))?;
                let both = Type::refined(both, refinements);
                let output = self
                    .assoc
                    .iter()
                    .find(|p| p.name == Assoc::output())
                    .expect("`Appends` associates its `Output`")
                    .ty
                    .borrow()
                    .clone();
                constrain_subtype(solver, &both, &output, cache)
            }
        }
    }

    /// Answer the obligation by the collection rule: `contribution`, arriving at `pos`, is a
    /// structural collection, so the operand is its own associated collection.
    ///
    /// The first collection relates the operand's variable to the associated type. Every later
    /// contribution reaches that type along the edge. Copying each contribution instead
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
            (operand, self.trait_.collection_assoc())
        };
        let elements = self
            .assoc
            .iter()
            .find(|p| p.name == associated)
            .expect("a structural reading has its associated value type")
            .ty
            .borrow()
            .clone();
        let _f = provenance::enter(
            self.operator_node_id,
            "infer.apply_structural_rule",
            provenance::Nature::Machinery,
        );
        constrain_subtype(solver, &operand, &elements, cache)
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
            return if let Some(copy) = self.trait_.reads_records() {
                Answer::Record(copy)
            } else if self.trait_.reads_places() {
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

    /// Check a record copy's argument against its receiver's type once inference has resolved
    /// both operands (`docs/chl-spec.md`, "Replacing and appending fields"): for replacing, each
    /// field of the argument against the receiver's field of its label, both without their
    /// refinements; for appending, that no label of the argument is one of the receiver's. The
    /// receiver's type is the join of the records reaching it, whose labels and fields no single
    /// record states. Operands that do not resolve to records are left to the specialization
    /// that resolves them.
    ///
    /// The refinements of a replacing copy are checked where the copy is built, under the
    /// binders in scope at the call, which an obligation does not hold
    /// (`src/ccl/design/type-inference.md`, "A check reads a term as its value").
    fn check_resolved_copy(
        self: &Rc<Self>,
        solver: &mut Solver,
        cache: &mut ConstrainCache,
        resolve: &impl Fn(&mut Solver, &Type) -> Option<Type>,
    ) -> Result<(), ConstrainError> {
        let Some(copy) = self.trait_.reads_records() else {
            return Ok(());
        };
        if !self.answered_structurally() {
            return Ok(());
        }
        let operands = self.operands.borrow().clone();
        let [Some(receiver), Some(argument), ..] = operands.as_slice() else {
            return Ok(());
        };
        let (Some(receiver), Some(argument)) =
            (resolve(solver, receiver), resolve(solver, argument))
        else {
            return Ok(());
        };
        let (Type::Record(receivers), Type::Record(arguments)) =
            (receiver.peel_refinements(), argument.peel_refinements())
        else {
            return Ok(());
        };
        if copy == RecordCopy::Appending {
            return match copy.labels_fit(receivers, arguments) {
                Ok(()) => Ok(()),
                Err(label) => Err(ConstrainError::RecordLabel {
                    copy,
                    label: label.clone(),
                    receiver: receiver.peel_refinements().clone(),
                }),
            };
        }
        let _f = provenance::enter(
            self.operator_node_id,
            "infer.apply_record_rule",
            provenance::Nature::Machinery,
        );
        for (label, field) in arguments {
            let Some((_, below)) = receivers.iter().find(|(l, _)| l == label) else {
                continue;
            };
            let unrefined = crate::ccl::ccl_utils::strip_refinements;
            constrain_subtype(solver, &unrefined(field), &unrefined(below), cache)?;
        }
        Ok(())
    }

    /// Independent argument deliveries cannot compare two occurrences of one head parameter.
    /// Once the operands are determined, match all their positions with one parameter binding.
    fn check_repeated_parameters(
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
        let mut conflict = None;
        let candidates = self.candidates.borrow();
        let mut kept = Vec::with_capacity(candidates.len());
        for row in candidates.iter() {
            if row.repeats_parameter()
                && let Some(position) = row.conflicting_parameter(solver, &resolved)
                && !self.compares_at_common_supertype(solver, row, &resolved)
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
            if position.deposited.get() {
                continue;
            }
            let Some(settled) = self.agreed_assoc(&position.name) else {
                continue;
            };
            position.deposited.set(true);
            let _f = provenance::enter(
                self.operator_node_id,
                "infer.try_deposit",
                provenance::Nature::Machinery,
            );
            let target = position.ty.borrow().clone();
            let ty = match &*self.output_refinement.borrow() {
                Some(r) if r.assoc == position.name => {
                    r.template.refine(solver, settled, &r.operands)
                }
                _ => settled,
            };
            constrain_subtype(solver, &ty, &target, cache)?;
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
        if let Some(call) = &self.method {
            return self.select_method(solver, call, &declared, cache);
        }
        let operands = self.operands.borrow().clone();
        let level = operands
            .iter()
            .flatten()
            .map(|x| super::type_level(solver, x))
            .max()
            .unwrap_or(0);
        let fresh: HashMap<TypeParamId, Type> = declared
            .params
            .iter()
            .map(|p| (p.id, crate::ccl::infer::solver::fresh_var(solver, level)))
            .collect();
        let open = |ty: &Type| replace_params(ty, &fresh);
        for (operand, stated) in operands.iter().zip(&declared.operands) {
            if let Some(operand) = operand {
                constrain_subtype(solver, operand, &open(stated), cache)?;
            }
        }
        for position in &self.assoc {
            if position.deposited.get() {
                continue;
            }
            let Some((_, stated)) = declared.assoc.iter().find(|(n, _)| *n == position.name) else {
                continue;
            };
            position.deposited.set(true);
            let target = position.ty.borrow().clone();
            constrain_subtype(solver, &open(stated), &target, cache)?;
        }
        for requirement in &declared.requires {
            self.require_condition(solver, &requirement.map_types(&open), level, cache)?;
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

    /// Select the method of the type `selected` is the row of
    /// (`src/ccl/design/nominal-types.md`, "Method calls"): instantiate its scheme, or, for a
    /// function of a block emission has yet to emit, leave that to emission.
    fn select_method(
        self: &Rc<Self>,
        solver: &mut Solver,
        call: &MethodCall,
        selected: &TraitInstance,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        match self.selected_row(selected) {
            Err(error) => Err(ConstrainError::MethodCall(error.clone())),
            Ok(MethodTarget::Scheme(scheme)) => self.instantiate_method(solver, scheme, cache),
            Ok(MethodTarget::Member(_)) => {
                call.selected.borrow_mut().push(Rc::clone(self));
                Ok(())
            }
        }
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
            .rows
            .iter()
            .find(|row| row.decl == *decl)
            .expect("each candidate of a method call is one of its rows")
            .target
    }

    /// The function of a block a selected method call reaches, which emission is to emit
    /// and instantiate ([`MethodTarget::Member`]), and the call's placeholder.
    pub fn selected_member(&self) -> (Name, provenance::NodeId) {
        let selected = self
            .selected_instance()
            .expect("a method call is placed for emission once selected");
        let Ok(MethodTarget::Member(name)) = self.selected_row(&selected) else {
            unreachable!("only a block's function is left for emission to instantiate")
        };
        let call = self.method.as_ref().expect("a method call's obligation");
        (name.clone(), call.node)
    }

    /// Instantiate the selected method's scheme where the call stands, as the `Var` rule
    /// instantiates a use of it, and give the call's function that type. Each bound of a type
    /// parameter the instantiation opens is checked, and each requirement becomes a
    /// condition, as an instance's do.
    pub fn instantiate_method(
        &self,
        solver: &mut Solver,
        scheme: &super::scheme::PolyScheme,
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let call = self
            .method
            .as_ref()
            .expect("only a method call's obligation instantiates a method");
        let (level, telescope) = call.at.borrow().clone();
        let instance = scheme.instantiate_with_params(
            solver,
            level,
            &telescope,
            self.operator_node_id,
            &self.context.borrow(),
        );
        for (instantiation, bound, _) in &instance.bounds {
            constrain_subtype(solver, instantiation, bound, cache)?;
        }
        for requirement in &instance.requires {
            self.require_condition(solver, requirement, level, cache)?;
        }
        let [position] = self.assoc.as_slice() else {
            unreachable!("a method's trait associates the function its call reaches")
        };
        position.deposited.set(true);
        let function = position.ty.borrow().clone();
        constrain_subtype(solver, &instance.ty, &function, cache)
    }

    /// The function a method call reaches: the type its selected method's flows into.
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
        let call = self
            .method
            .as_ref()
            .expect("only a method call is passed out of its definition");
        *call.at.borrow_mut() = (level, telescope);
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
        cache: &mut ConstrainCache,
    ) -> Result<(), ConstrainError> {
        let positions: Vec<Type> = requirement
            .args
            .iter()
            .map(|_| crate::ccl::infer::solver::fresh_var(solver, level))
            .collect();
        let assoc: Vec<(Assoc, Type)> = requirement
            .assoc
            .iter()
            .map(|(name, _)| {
                (
                    name.clone(),
                    crate::ccl::infer::solver::fresh_var(solver, level),
                )
            })
            .collect();
        let condition = TraitObligation::new(
            &self.table,
            requirement.trait_.clone(),
            assoc.clone(),
            self.operator_node_id,
            self.required_at,
        );
        condition.assume(&self.context.borrow());
        self.pass_compared_to(&condition);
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
        Ok(())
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
            // A collection fits a trait whose structural rule reads collections and can still
            // answer. A comparison compares the entries, so they must compare by value too.
            collection @ Type::Fun { .. } if collection.is_collection() => {
                self.trait_.reads_collection_shape()
                    && self.structural_rule_can_answer()
                    && (!self.trait_.compares_collections()
                        || compares_by_value(
                            solver,
                            &self.trait_,
                            collection,
                            &self.context.borrow(),
                            &self.table,
                        ))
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

/// Deposit answers held at one set of terms of a family `params` names ([`Held`]).
/// With no parameter filter, also settle lookup membership against the joined types.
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
    for obligation in settling {
        obligation.settle_held(solver, cache)?;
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
/// So the argument is checked rather than trusted. After emission, every watched
/// operand is resolved against the completed graph, and a resolved base must already
/// have narrowed its obligation. A fifth writer added later surfaces here, on
/// whichever program exercises it, naming the operand and the stale candidate set.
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
    resolve: impl Fn(&mut Solver, &Type) -> Option<Type>,
) {
    let log = solver.watch_log.clone();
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
             — some path wrote this variable's lower bounds without delivering to \
             its watches (see `verify_narrowing_is_complete`)",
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
        // Every variable being a root is what makes the sweep complete, without traversing a
        // function's domain from another place.
        let vars = solver.infer_vars().to_vec();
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

/// A use can determine any variable of `vars` connected, above a generalized definition's
/// cutoff, to a variable its type names ([`InferVar::generalized_above`]).
/// Visit smaller cutoffs first. A smaller cutoff allows every path a larger cutoff allows,
/// so each variable and each obligation needs only one visit.
fn use_dependent_vars(
    solver: &Solver,
    vars: &[Rc<InferVar>],
) -> std::collections::HashSet<InferVarId> {
    let mut roots: Vec<(crate::ccl::Level, &Rc<InferVar>)> = vars
        .iter()
        .flat_map(|v| {
            v.generalized_above(solver)
                .iter()
                .map(move |cutoff| (*cutoff, v))
        })
        .collect();
    let mut seen = std::collections::HashSet::new();
    if roots.is_empty() {
        return seen;
    }
    roots.sort_by_key(|(cutoff, _)| *cutoff);
    // An obligation can watch more variables than its recorded operands name.
    let mut watchers = HashMap::new();
    for v in vars {
        for (obligation, _) in v.watches(solver) {
            watchers
                .entry(obligation.uid)
                .or_insert_with(Vec::new)
                .push(Rc::clone(v));
        }
    }
    let mut pending = Vec::new();
    for (cutoff, root) in roots {
        pending.push(Rc::clone(root));
        while let Some(v) = pending.pop() {
            if v.level(solver) <= cutoff || !seen.insert(v.uid) {
                continue;
            }
            let bounds = v.bounds(solver);
            for bound in bounds.lower().iter().chain(bounds.upper().iter()) {
                bound
                    .ty
                    .walk_infer_vars(&mut |u| pending.push(Rc::clone(u)));
            }
            for (obligation, _) in v.watches(solver) {
                if let Some(others) = watchers.remove(&obligation.uid) {
                    pending.extend(others);
                    for ty in obligation
                        .watched_operands()
                        .iter()
                        .chain(&obligation.assoc_types())
                    {
                        ty.walk_infer_vars(&mut |u| pending.push(Rc::clone(u)));
                    }
                }
            }
        }
    }
    seen
}

/// Offer a watched variable its resolution only if no lower bound reaches it and no
/// use can determine it. A copy of a definition still contains generic nested definitions
/// (`src/ccl/design/type-inference.md`, "An operand nothing reaches is judged by its resolution").
pub(in crate::ccl::infer) fn deliver_resolutions(
    solver: &mut Solver,
    vars: &[Rc<InferVar>],
    cache: &mut ConstrainCache,
    resolve: impl Fn(&mut Solver, &Type) -> Option<Type>,
) -> Result<(), (ConstrainError, provenance::NodeId)> {
    let deferred = use_dependent_vars(solver, vars);
    let mut repeated = BTreeMap::new();
    let mut copies = BTreeMap::new();
    for var in vars {
        if deferred.contains(&var.uid) {
            continue;
        }
        deliver_resolution(solver, var, cache, &resolve)?;
        for (obligation, _) in var.watches(solver) {
            if obligation
                .candidates
                .borrow()
                .iter()
                .any(|row| row.repeats_parameter())
            {
                repeated
                    .entry(obligation.uid)
                    .or_insert_with(|| Rc::clone(obligation));
            }
            if obligation.trait_.reads_records().is_some() {
                copies
                    .entry(obligation.uid)
                    .or_insert_with(|| Rc::clone(obligation));
            }
        }
    }
    for obligation in repeated.into_values() {
        obligation
            .check_repeated_parameters(solver, cache, &resolve)
            .map_err(|e| (e, obligation.operator_node_id))?;
    }
    for obligation in copies.into_values() {
        obligation
            .check_resolved_copy(solver, cache, &resolve)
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
    if watches.is_empty() || !var.bounds(solver).lower().is_empty() {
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
/// exactly as `𝑇` does, so structure underneath a refinement is still structure.
fn peel_refinements(ty: &Type) -> &Type {
    let mut cur = ty;
    while let Type::Refinement(inner, _) = cur {
        cur = inner;
    }
    cur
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
                | Type::WitnessProjection(_)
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
                Type::Refinement(_, _) => unreachable!("refinements are peeled above"),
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
                    let mut sources: Vec<_> = place
                        .reqs
                        .iter()
                        .map(|(o, pos)| (o.requirement_source(*pos), *pos))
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
                        let head = InstanceHead::Base(only.clone());
                        if let Err(error) = obligation.narrow(solver, *pos, &head, cache) {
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
    bound: &Type,
    upper: &Rc<InferVar>,
    into: &crate::ccl::subst::Subst,
    cache: &mut ConstrainCache,
) -> Result<(), ConstrainError> {
    let Type::Infer(lower) = bound.peel_refinements() else {
        unreachable!("a watch follows a variable bound");
    };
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
            .filter(|(ob, _)| ob.follows_bound(bound))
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
        let frame = crate::ccl::subst::Subst::then(solver, into, &obligation.frame_of(*pos, upper));
        if !frame.is_id() {
            obligation
                .frames
                .borrow_mut()
                .insert((*pos, lower.uid), frame);
        }
    }

    replay_watches(solver, lower, &added, cache)
}

fn replay_watches(
    solver: &mut Solver,
    lower: &Rc<InferVar>,
    added: &[(Rc<TraitObligation>, u8)],
    cache: &mut ConstrainCache,
) -> Result<(), ConstrainError> {
    // Whatever `lower` already carries is information the obligation has not been
    // offered — it arrived before the edge existed. Each lower bound that is not a variable
    // is delivered as `notify_lower` delivers one arriving later, and `offer` decides what
    // it says to the obligation. A variable below `lower` gains the watch in turn.
    let (contributions, above, below, barriers_below) = {
        let (lowers, uppers) = {
            let bounds = lower.bounds(solver);
            (Rc::clone(bounds.lower()), Rc::clone(bounds.upper()))
        };
        let rendered = |solver: &mut Solver, b: &crate::ccl::Bound| {
            let into = b.render_subst(solver);
            if into.is_id() {
                b.ty.clone()
            } else {
                into.copying(crate::ccl::Ids::Kept)
                    .apply_type_in(solver, &b.ty)
            }
        };
        let contributions: Vec<(Type, Option<crate::ccl::infer_var::Origin>)> = lowers
            .iter()
            .filter(|b| !matches!(b.ty, Type::Infer(_)))
            // Each bound is rendered where `lower` stands and read by each obligation in its
            // operand's frame ([`deliver_in_frame`]).
            .map(|b| (rendered(solver, b), b.origin))
            .collect();
        // An obligation that reads upper bounds reads `lower`'s as [`notify_upper`] delivers
        // them.
        let above: Vec<(Type, Option<crate::ccl::infer_var::Origin>)> = uppers
            .iter()
            .map(|b| (rendered(solver, b), b.origin))
            .collect();
        let below: Vec<(Type, crate::ccl::subst::Subst)> = lowers
            .iter()
            .filter_map(|b| match b.ty.peel_refinements() {
                Type::Infer(v) if !v.is_barrier() => Some((b.ty.clone(), b.render_subst(solver))),
                _ => None,
            })
            .collect();
        let barriers_below: Vec<Type> = lowers
            .iter()
            .filter_map(|b| match b.ty.peel_refinements() {
                Type::Infer(barrier) if barrier.is_barrier() => Some(b.ty.clone()),
                _ => None,
            })
            .collect();
        (contributions, above, below, barriers_below)
    };
    for (obligation, pos) in added {
        // A membership obligation reads only the domain, at its first position.
        if obligation.trait_.reads_lookup_membership() {
            if *pos == 0 {
                for (domain, origin) in &contributions {
                    deliver_in_frame(solver, obligation, *pos, lower, domain, *origin, cache)?;
                }
            }
            continue;
        }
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
                deliver_in_frame(solver, obligation, *pos, lower, bound, *origin, cache)?;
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
    bound: &Type,
    upper: &Rc<InferVar>,
    cache: &mut ConstrainCache,
) -> Result<(), ConstrainError> {
    let Type::Infer(lower) = bound.peel_refinements() else {
        unreachable!("a barrier watch follows a variable bound");
    };
    let incoming = upper.watches(solver).to_vec();
    let added: Vec<(Rc<TraitObligation>, u8)> = {
        let watches = lower.watches_mut(solver);
        incoming
            .into_iter()
            .filter(|(ob, _)| ob.follows_bound(bound))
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
/// The contribution is read in the holder's frame.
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
/// `pos`: the edges the watch was carried down rename and discharge binders
/// ([`TraitObligation::frames`]).
fn deliver_in_frame(
    solver: &mut Solver,
    obligation: &Rc<TraitObligation>,
    pos: u8,
    var: &InferVar,
    contribution: &Type,
    value: Option<crate::ccl::infer_var::Origin>,
    cache: &mut ConstrainCache,
) -> Result<(), ConstrainError> {
    let frame = obligation.frame_of(pos, var);
    if !frame.is_id() {
        let at = frame
            .copying(crate::ccl::Ids::Kept)
            .apply_type_in(solver, contribution);
        return deliver(solver, obligation, pos, &at, value, cache);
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
        deliver_in_frame(solver, &obligation, pos, var, bound, None, cache)?;
    }
    Ok(())
}

/// Whether `obligation` reads the upper bound `bound` of a variable it watches: a structural
/// collection or a place where it reads collections or places, and a nominal type where it is
/// a method call ([`notify_upper`]).
fn reads_upper(solver: &Solver, obligation: &TraitObligation, bound: &Type) -> bool {
    (obligation.trait_.reads_collection_shape() && is_structural_collection(solver, bound))
        || (obligation.trait_.reads_places() && bound.is_place())
        || (obligation.trait_.is_method() && matches!(bound.peel_refinements(), Type::Nominal(..)))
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
    // further in, failing first, has already recorded its own.
    if delivered.is_err() {
        obligation.failed.set(true);
        cache.note_failure_with(value, Some(obligation.required_at()));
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
    if obligation.trait_.reads_lookup_membership() {
        return if pos == 0 {
            obligation.narrow_lookup_membership(solver, contribution, cache)
        } else {
            Ok(())
        };
    }
    if obligation.trait_.reads_lookup_key() {
        // The second operand is the key; the comparison conditions link to it.
        // The collection supplies each condition when its position kind arrives.
        if pos == 1 {
            return Ok(());
        }
        return obligation.narrow_lookup_key(solver, contribution, cache);
    }
    if obligation.is_arg_slot(pos) {
        return obligation.narrow_arg(solver, pos, contribution, cache);
    }
    if obligation.trait_.compares_collections()
        && matches!(contribution.peel_refinements(), Type::Fun { .. })
    {
        return obligation.narrow_collection_equality(solver, pos, contribution, cache);
    }
    if !obligation.has_variable_at(pos)
        && ((obligation.trait_.reads_collections()
            && is_structural_collection(solver, contribution))
            || (obligation.trait_.reads_places() && contribution.is_place()))
    {
        return obligation.narrow_structural(solver, pos, contribution, cache);
    }
    if let Some(copy) = obligation.trait_.reads_records()
        && !obligation.has_variable_at(pos)
        && matches!(contribution.peel_refinements(), Type::Record(_))
    {
        return obligation.narrow_record(solver, pos, contribution, copy, cache);
    }
    match offered(contribution) {
        // A type variable standing as a candidate's whole operand takes what no head names.
        Offered::Product(_) | Offered::NotABase | Offered::Param(_) | Offered::Family(_)
            if obligation.has_variable_at(pos) =>
        {
            obligation.narrow_to_variables(solver, pos, contribution, cache)
        }
        Offered::Base(base) => {
            obligation.narrow(solver, pos, &InstanceHead::Base(base.clone()), cache)
        }
        // A nominal type narrows by its declaration, then by its arguments where the
        // instances left tell apart by them.
        Offered::Nominal(decl) => obligation
            .narrow(solver, pos, &InstanceHead::Nominal(Rc::clone(decl)), cache)
            .and_then(|()| match contribution.peel_refinements() {
                Type::Nominal(decl, args) => obligation.expand(solver, pos, decl, args, cache),
                _ => Ok(()),
            }),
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

/// Comparison types of the collection's actual positions. Alternatives of each binder
/// are kept separately so checking a key does not allocate their cross-product.
pub(crate) struct CollectionComparison {
    domains: Vec<Type>,
    binders: Vec<(crate::ccl::ty::WitnessId, Vec<Type>)>,
    value: Option<Type>,
    indices: Option<Vec<usize>>,
}

impl CollectionComparison {
    pub(crate) fn next(&mut self, solver: &mut Solver) -> Option<Type> {
        let indices = self.indices.as_mut()?;
        let domain = self.domains[indices[0]].clone();
        let mut comparison = match &self.value {
            Some(value) => Type::Tuple(vec![domain, value.clone()]),
            None => domain,
        };
        for ((binder, choices), index) in self.binders.iter().zip(&indices[1..]).rev() {
            comparison =
                crate::ccl::ty::instantiate_witness(solver, &comparison, binder, &choices[*index]);
        }
        let comparison = crate::ccl::infer::solver::constrain::comparison_type(solver, &comparison);
        for at in (0..indices.len()).rev() {
            let len = if at == 0 {
                self.domains.len()
            } else {
                self.binders[at - 1].1.len()
            };
            indices[at] += 1;
            if indices[at] < len {
                return Some(comparison);
            }
            indices[at] = 0;
        }
        self.indices = None;
        Some(comparison)
    }
}

pub(crate) fn lookup_comparison_types(
    solver: &mut Solver,
    collection: &Type,
) -> Option<CollectionComparison> {
    collection_comparison(solver, collection, false)
}

/// The comparison view is the tuple of a collection's key and payload comparison types.
pub(crate) fn collection_comparison_views(
    solver: &mut Solver,
    collection: &Type,
) -> Option<CollectionComparison> {
    collection_comparison(solver, collection, true)
}

fn collection_comparison(
    solver: &mut Solver,
    collection: &Type,
    include_payload: bool,
) -> Option<CollectionComparison> {
    let Type::Fun {
        fun_kind: FunKind::Data(witnesses),
        domain,
        codomain,
        ..
    } = collection.peel_refinements()
    else {
        return None;
    };
    use super::constrain::kind_comparison_choices;
    let domains = match domain.peel_refinements() {
        Type::WitnessProjection(p) if p.witness().is_some() => {
            let scope = p.term.ty.peel_refinements().sum()?;
            kind_comparison_choices(solver, &p.witness()?.type_kind(), &scope[..p.position])?
        }
        _ => vec![crate::ccl::infer::solver::constrain::comparison_type(
            solver, domain,
        )],
    };
    // Only the binders a comparison reads vary it: the domain's, the payload's where it is
    // compared, and those their choices read in turn. A binder's kind reads only the binders
    // before it, so one pass from the last binder finds them all.
    let mut read: Vec<crate::ccl::ty::WitnessId> = domains
        .iter()
        .chain(include_payload.then_some(&**codomain))
        .flat_map(|d| crate::ccl::ty::free_witness_refs(d, &[]))
        .collect();
    let mut binders = Vec::new();
    if let Some(witnesses) = witnesses {
        for (index, witness) in witnesses.iter().enumerate().rev() {
            if !read.contains(witness.id()) {
                continue;
            }
            let choices =
                kind_comparison_choices(solver, &witness.type_kind(), &witnesses[..index])?;
            read.extend(
                choices
                    .iter()
                    .flat_map(|c| crate::ccl::ty::free_witness_refs(c, &[])),
            );
            binders.push((*witness.id(), choices));
        }
        binders.reverse();
    }
    let indices = (!domains.is_empty() && binders.iter().all(|(_, cs)| !cs.is_empty()))
        .then(|| vec![0; binders.len() + 1]);
    Some(CollectionComparison {
        domains,
        binders,
        value: include_payload.then(|| (**codomain).clone()),
        indices,
    })
}

/// The part of the collections `one` and `other` that fails `trait_`'s collection rule by the
/// instances `table` holds, with the collections an error names: one whose positions are not
/// known, or both. `None` where every pair of their views compares.
pub(crate) fn failing_collection_part(
    solver: &mut Solver,
    trait_: &Trait,
    one: &Type,
    other: &Type,
    table: &InstanceTable,
) -> Option<(CollectionPart, Vec<Type>)> {
    for collection in [one, other] {
        if collection_comparison_views(solver, collection).is_none() {
            return Some((CollectionPart::Positions, vec![collection.clone()]));
        }
    }
    let requirement = |args: [Type; 2]| TraitRequirement {
        trait_: trait_.clone(),
        args: args.to_vec(),
        terms: Vec::new(),
        effect_assoc: Vec::new(),
        assoc: Vec::new(),
        binders: Vec::new(),
        at: None,
    };
    let mut failing = None;
    collection_comparison_holds(solver, one, other, &mut |solver, a, b| {
        let [a_position, a_value] = view_parts(a);
        let [b_position, b_value] = view_parts(b);
        for (part, pair) in [
            (CollectionPart::Positions, [a_position, b_position]),
            (CollectionPart::Values, [a_value, b_value]),
        ] {
            if !entailed(solver, &requirement(pair), &[], table) {
                failing = Some(part);
                return false;
            }
        }
        true
    });
    failing.map(|part| (part, vec![one.clone(), other.clone()]))
}

/// A comparison view's position and value comparison types ([`collection_comparison_views`]).
fn view_parts(view: &Type) -> [Type; 2] {
    match view.peel_refinements() {
        Type::Tuple(parts) if parts.len() == 2 => [parts[0].clone(), parts[1].clone()],
        other => panic!("a collection's comparison view pairs a position with a value: {other}"),
    }
}

/// Check each alternative of the two comparison views without joining their types.
pub(crate) fn collection_comparison_holds(
    solver: &mut Solver,
    left: &Type,
    right: &Type,
    compare: &mut dyn FnMut(&mut Solver, &Type, &Type) -> bool,
) -> bool {
    let Some(mut left) = collection_comparison_views(solver, left) else {
        return false;
    };
    while let Some(a) = left.next(solver) {
        let Some(mut right) = collection_comparison_views(solver, right) else {
            return false;
        };
        while let Some(b) = right.next(solver) {
            if !compare(solver, &a, &b) {
                return false;
            }
        }
    }
    true
}

/// Whether a position of `collection` is a concatenation's, which no key compares with.
pub(crate) fn positions_tag_their_parts(solver: &mut Solver, collection: &Type) -> bool {
    lookup_comparison_types(solver, collection).is_some_and(|mut comparison| {
        std::iter::from_fn(|| comparison.next(solver)).any(|position| tags_a_part(&position))
    })
}

/// Whether `position` is a concatenation's position: a sum tagged with the part the position
/// comes from (`docs/chl-spec.md`, "Ordered loops").
pub(crate) fn tags_a_part(position: &Type) -> bool {
    matches!(
        position.peel_refinements(),
        Type::Variant(tags, _) if tags.iter().any(|(tag, _)| matches!(tag, FieldKey::Index(_)))
    )
}

/// Whether `ty`, refinements peeled, is a structural collection: a data function, a sum over
/// one. A function whose kind is not settled
/// yet counts, and a compute function does not: a function that is only called is no collection.
pub fn is_structural_collection(solver: &Solver, ty: &Type) -> bool {
    match ty.peel_refinements() {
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
                binders: Vec::new(),
                at: requirement.at,
            };
            entailed(solver, &at_payload, assumptions, table)
        });
    }
    if requirement.trait_.compares_collections()
        && args
            .iter()
            .any(|ty| matches!(ty.peel_refinements(), Type::Fun { .. }))
    {
        let [left, right] = args.as_slice() else {
            return false;
        };
        return collection_comparison_holds(solver, left, right, &mut |solver, a, b| {
            let condition = TraitRequirement {
                trait_: requirement.trait_.clone(),
                args: vec![a.clone(), b.clone()],
                terms: Vec::new(),
                effect_assoc: Vec::new(),
                assoc: Vec::new(),
                binders: Vec::new(),
                at: requirement.at,
            };
            entailed(solver, &condition, assumptions, table)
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
                at: requirement.at,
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
            let copied = TraitObligation::new_from(solver, &original);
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
            ob.narrow(solver, *pos, &InstanceHead::Base(base.clone()), &mut cache)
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

        ob.narrow(solver, 1, &InstanceHead::Base(BaseType::Int), &mut cache)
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
        ob.narrow(solver, 1, &InstanceHead::Base(BaseType::Int), &mut cache)
            .expect("Int is addable");
        ob.watch(solver, &operand, 0);
        let Type::Infer(held) =
            crate::ccl::subst::Subst::rename(x, Name::raw("y")).apply_type_in(solver, &operand)
        else {
            panic!("a renaming of a binder the variable may read suspends on it");
        };
        assert!(!Rc::ptr_eq(&held, &v));
        let held_uppers = held.bounds(solver).upper().len();

        let failures = resolve_operand_requirements(solver, &mut cache);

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
                    operands: operands(),
                });
            }
            ob.narrow(
                solver,
                0,
                &InstanceHead::Base(BaseType::Int),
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
        ob.narrow(solver, 0, &InstanceHead::Base(BaseType::Int), &mut cache)
            .expect("Int is equatable");
        assert!(
            ob.narrow(solver, 1, &InstanceHead::Base(BaseType::String), &mut cache)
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

        ob.narrow(solver, 0, &InstanceHead::Base(BaseType::Int), &mut cache)
            .expect("Int is orderable");
        let err = ob
            .narrow(solver, 1, &InstanceHead::Base(BaseType::String), &mut cache)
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
            ob.narrow(solver, 0, &InstanceHead::Base(BaseType::Int), &mut cache)
                .expect("Int is equatable");
            ob.narrow_product(solver, 1, &product, &mut cache)
        } else {
            ob.narrow_product(solver, 0, &product, &mut cache)
                .expect("a tuple of Int is equatable");
            ob.narrow(solver, 1, &InstanceHead::Base(BaseType::Int), &mut cache)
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
            Refinement::born(Rc::new(TypedExpr::lit(crate::ccl::Lit::Bool(true)))),
        );
        assert_eq!(offered_base(&refined), Some(&BaseType::String));
    }

    #[test]
    fn specialization_replays_a_collection_in_the_lookup_operands_scope() {
        use crate::ccl::infer_var::WitnessScope;
        use crate::ccl::subst::Subst;
        use crate::ccl::{Bound, TypeKind, Witness};

        let solver = &mut Solver::new();
        let cache = &mut ConstrainCache::new();
        let source = fresh_var(solver, 0);
        let Type::Infer(source_var) = &source else {
            unreachable!()
        };
        let range = Type::UIntRange(3);
        let witness = Witness::mint(TypeKind::Enumerated(vec![range.clone()]));
        source_var.place_under(solver, WitnessScope::Binders(vec![*witness.id()]));
        let collection = Type::data_fun(Type::WitnessRef(*witness.id()), Type::Base(BaseType::Int));
        source_var
            .bounds_mut(solver)
            .lower_mut()
            .push(Bound::conc(collection));
        let specialized =
            Subst::discharge_witness(witness.id(), &range).apply_type_in(solver, &source);

        let node = provenance::NodeId::fresh();
        let instances = Rc::new(crate::ccl::lower::std_instances());
        let lookup = TraitObligation::new(
            &instances,
            Trait::lookup_key(),
            Vec::new(),
            node,
            crate::ccl::infer_var::Origin::Node(node),
        );
        let key = fresh_var(solver, 0);
        lookup.watch(solver, &specialized, 0);
        lookup.watch(solver, &key, 1);
        lookup.redeliver(solver, cache).unwrap();

        assert_eq!(&*lookup.lookup_types.borrow(), &[Type::Base(BaseType::Int)]);
    }

    /// A bound reaches an obligation watching below a renaming edge in the operand's frame, for
    /// a trait other than the lookup ([`deliver_in_frame`]): a borrowed place read through
    /// `[𝑎 ↦ 𝑏]` reads a value whose predicate names `𝑏`.
    #[test]
    fn a_place_read_below_a_renaming_edge_reads_the_renamed_value() {
        use crate::ccl::infer::solver::constrain_subtype;
        use crate::ccl::infer_var::Telescope;
        use crate::ccl::subst::Subst;

        let solver = &mut Solver::new();
        let cache = &mut ConstrainCache::new();
        let (a, b) = (Name::fresh("a"), Name::fresh("b"));
        let singleton = |n: &Name| {
            Type::refined_one(
                Type::Base(BaseType::Int),
                Refinement::born(Rc::new(TypedExpr::binop(
                    TypedExpr::var(Name::elem()),
                    BinOpKind::Compare(CompareKind::Equals),
                    TypedExpr::var(n.clone()),
                ))),
            )
        };
        let over = |n: &Name| Telescope::empty().extended(n.clone());
        let source = Type::Infer(InferVar::fresh_in(solver, 0, &over(&a)));
        let renamed = Subst::rename(a.clone(), b.clone()).apply_type_in(solver, &source);
        assert_ne!(
            renamed, source,
            "the rename acts on a variable that can name `a`"
        );

        let node = provenance::NodeId::fresh();
        let instances = Rc::new(crate::ccl::lower::std_instances());
        let operand = Type::Infer(InferVar::fresh_in(solver, 0, &over(&b)));
        let value = Type::Infer(InferVar::fresh_in(solver, 0, &over(&b)));
        let read = TraitObligation::new(
            &instances,
            Trait::place_value(),
            vec![(Assoc::output(), value.clone())],
            node,
            crate::ccl::infer_var::Origin::Node(node),
        );
        read.watch(solver, &operand, 0);
        constrain_subtype(solver, &renamed, &operand, cache)
            .expect("the renamed variable flows into the watched operand");
        constrain_subtype(
            solver,
            &Type::mutable(Type::Base(BaseType::Unit), singleton(&a)),
            &source,
            cache,
        )
        .expect("a mutable variable is a place");

        let Type::Infer(value) = &value else {
            unreachable!()
        };
        let read: Vec<String> = value
            .bounds(solver)
            .lower()
            .iter()
            .map(|bound| bound.ty.to_string())
            .collect();
        assert_eq!(read, vec![singleton(&b).to_string()]);
    }

    #[rstest::rstest]
    #[case::domain_first(true)]
    #[case::proof_first(false)]
    fn lookup_membership_delivers_only_to_the_key(#[case] domain_first: bool) {
        let solver = &mut Solver::new();
        let cache = &mut ConstrainCache::new();
        let domain = fresh_var(solver, 0);
        let key = fresh_var(solver, 0);
        let actual = Type::UIntRange(3);
        if domain_first {
            constrain_subtype(solver, &actual, &domain, cache).unwrap();
        }
        let node = provenance::NodeId::fresh();
        let proof = TraitObligation::lookup_membership(
            node,
            crate::ccl::infer_var::Origin::Node(node),
            None,
        );
        proof.watch(solver, &key, 1);
        let Type::Infer(domain_var) = &domain else {
            unreachable!()
        };
        proof
            .watch_lookup_domain(solver, domain_var, cache)
            .unwrap();
        if !domain_first {
            constrain_subtype(solver, &actual, &domain, cache).unwrap();
        }
        let Type::Infer(key_var) = key else {
            unreachable!()
        };
        assert!(proof.answered_structurally());
        assert_eq!(key_var.bounds(solver).upper()[0].ty, actual);
        let bounds = domain_var.bounds(solver);
        assert_eq!(bounds.lower().len(), 1);
        assert_eq!(bounds.lower()[0].ty, actual);
        assert!(bounds.upper().is_empty());
    }

    #[rstest::rstest]
    #[case::domain_first(true)]
    #[case::proof_first(false)]
    fn lookup_membership_replays_lexical_facts(#[case] domain_first: bool) {
        use crate::ccl::{BinOpKind, CompareKind, Lit};

        let solver = &mut Solver::new();
        let cache = &mut ConstrainCache::new();
        let domain = fresh_var(solver, 0);
        let key_slot = fresh_var(solver, 0);
        let actual = Type::UIntRange(3);
        let int = Type::Base(BaseType::Int);
        let key = TypedExpr::var(Name::fresh("key")).with_ty(int.clone());
        let bound = |compare, n| {
            TypedExpr::binop(
                key.clone_preserving_ids(),
                BinOpKind::Compare(compare),
                TypedExpr::lit(Lit::int(n)).with_ty(int.clone()),
            )
            .with_ty(Type::Base(BaseType::Bool))
        };
        let guards = [
            bound(CompareKind::GreaterOrEq, 0),
            bound(CompareKind::Less, 3),
        ];
        let scope = super::super::smt::WithFacts {
            inner: &super::super::smt::NoScope,
            facts: &guards,
        };
        let evidence = super::super::smt::MembershipProof::capture(solver, &key, &scope);
        if domain_first {
            constrain_subtype(solver, &actual, &domain, cache).unwrap();
        }
        let node = provenance::NodeId::fresh();
        let proof = TraitObligation::lookup_membership(
            node,
            crate::ccl::infer_var::Origin::Node(node),
            Some(evidence),
        );
        proof.watch(solver, &key_slot, 1);
        constrain_subtype(solver, &int, &key_slot, cache).unwrap();
        let (Type::Infer(domain_var), Type::Infer(key_var)) = (&domain, &key_slot) else {
            unreachable!()
        };
        proof
            .watch_lookup_domain(solver, domain_var, cache)
            .unwrap();
        if !domain_first {
            constrain_subtype(solver, &actual, &domain, cache).unwrap();
        }
        assert!(proof.answered_structurally());
        assert!(key_var.bounds(solver).upper().is_empty());
        assert!(domain_var.bounds(solver).upper().is_empty());
    }

    #[rstest::rstest]
    #[case::domain_first(true)]
    #[case::proof_first(false)]
    fn lookup_membership_follows_a_refined_open_base(#[case] domain_first: bool) {
        let solver = &mut Solver::new();
        let cache = &mut ConstrainCache::new();
        let domain = fresh_var(solver, 0);
        let base = fresh_var(solver, 0);
        let key = fresh_var(solver, 0);
        let refinement = Refinement::born(Rc::new(TypedExpr::lit(crate::ccl::Lit::Bool(true))));
        let actual = Type::refined_one(base.clone(), refinement.clone());
        if domain_first {
            constrain_subtype(solver, &actual, &domain, cache).unwrap();
        }
        let node = provenance::NodeId::fresh();
        let proof = TraitObligation::lookup_membership(
            node,
            crate::ccl::infer_var::Origin::Node(node),
            None,
        );
        proof.watch(solver, &key, 1);
        let (Type::Infer(domain_var), Type::Infer(base_var), Type::Infer(key_var)) =
            (&domain, &base, &key)
        else {
            unreachable!()
        };
        proof
            .watch_lookup_domain(solver, domain_var, cache)
            .unwrap();
        if !domain_first {
            constrain_subtype(solver, &actual, &domain, cache).unwrap();
        }
        assert!(key_var.bounds(solver).upper().iter().any(|bound| {
            bound.ty.refinements().contains(&refinement) && bound.ty.peel_refinements() != &base
        }));
        assert!(base_var.bounds(solver).lower().is_empty());
        assert!(!proof.answered_structurally());

        let range = Type::UIntRange(3);
        constrain_subtype(solver, &range, &base, cache).unwrap();
        assert!(!proof.answered_structurally());
        settle_held_answers(solver, None, cache).unwrap();
        assert!(proof.answered_structurally());
        let resolved = Type::refined_one(range.clone(), refinement);
        assert!(
            key_var
                .bounds(solver)
                .upper()
                .iter()
                .any(|b| b.ty == resolved)
        );
        let bounds = base_var.bounds(solver);
        assert_eq!(bounds.lower().len(), 1);
        assert_eq!(bounds.lower()[0].ty, range);
        assert!(bounds.upper().is_empty());
    }

    /// A shape the table has no row for offers nothing rather than failing — see
    /// [`offered_base`].
    #[test]
    fn a_non_base_shape_offers_nothing() {
        let solver = &mut Solver::new();
        assert_eq!(offered_base(&Type::UIntRange(3)), None);
        assert_eq!(offered_base(&Type::default_txn_for_tests()), None);
        assert_eq!(offered_base(&fresh_var(solver, 0)), None);
    }
}
