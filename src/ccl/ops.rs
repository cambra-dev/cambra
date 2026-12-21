//! Scalar primitives shared across the CCL pipeline: base types, literal
//! constants, the binary / unary operator kinds, the [`Builtin`] combinator
//! enum, and projection keys.

use smol_str::SmolStr;

use crate::int::Int;
use std::fmt;

use crate::ccl::{AggregateKind, FieldKey, Label};

/// Whether an operator with a `^` sibling refines its result as that sibling does: `+` by
/// `__elem == 𝑎 + 𝑏`, `<` by `__elem == (𝑎 < 𝑏)`, `not` by `__elem == not 𝑎`
/// (`refinement_of_binop` in `src/ccl/infer/schemes.rs`). The `^` siblings refine their
/// result either way. The `refine-ops` feature turns it on. It is temporary scaffolding, removed
/// with the `^` siblings: see `src/ccl/design/type-inference.md`, "An operator is refined by the
/// operation it computes".
pub const REFINE_OPS: bool = cfg!(feature = "refine-ops");

/// Primitive base types shared between the CCL type system and the interpreter.
///
/// Defined here (in `ccl`) and re-exported by the interpreter so that
/// `ccl` does not depend upward on `interpreter`. See `interpreter/types/`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BaseType {
    /// An integer of any size.
    Int,
    /// Unicode string.
    String,
    /// Boolean value.
    Bool,
    /// The unit type (equivalent to Python `None`).
    Unit,
}

impl BaseType {
    /// The CHL/CCL surface spelling of this primitive (`Caps` means type —
    /// `docs/chl-spec.md`). Single source of truth for the reader
    /// ([`from_keyword`](Self::from_keyword)) and every `Display`/pretty site,
    /// so a new variant fails to compile until all of them are updated rather
    /// than silently diverging.
    pub const fn keyword(&self) -> &'static str {
        match self {
            BaseType::Int => "Int",
            BaseType::String => "String",
            BaseType::Bool => "Bool",
            BaseType::Unit => "Unit",
        }
    }

    /// Inverse of [`keyword`](Self::keyword): recognise a primitive-type name.
    /// Total round-trip over every variant (`from_keyword(b.keyword()) ==
    /// Some(b)`), so all four spellings — `Unit` included — are
    /// accepted wherever a primitive annotation is read.
    pub fn from_keyword(s: &str) -> Option<Self> {
        Some(match s {
            "Int" => BaseType::Int,
            "String" => BaseType::String,
            "Bool" => BaseType::Bool,
            "Unit" => BaseType::Unit,
            _ => return None,
        })
    }
}

/// A literal constant value.
///
/// Covers the subset of [`crate::interpreter::Value`] that can appear as
/// compile-time constants.
///
/// Named `Lit` to avoid shadowing `crate::interpreter::Literal`, which is
/// an unrelated operator struct.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Lit {
    /// An integer constant, of any size.
    Int(Int),
    /// A string constant.
    String(SmolStr),
    /// A boolean constant.
    Bool(bool),
    /// The unit (null/None) constant.
    Unit,
}

impl Lit {
    /// The integer constant `n`.
    pub fn int(n: impl Into<Int>) -> Lit {
        Lit::Int(n.into())
    }

    /// The base type every value of this literal's kind has.
    pub fn base_type(&self) -> BaseType {
        match self {
            Lit::Int(_) => BaseType::Int,
            Lit::String(_) => BaseType::String,
            Lit::Bool(_) => BaseType::Bool,
            Lit::Unit => BaseType::Unit,
        }
    }
}

/// Arithmetic sub-operations for [`BinOpKind::Arithmetic`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ArithmeticKind {
    /// Integer addition (`+`).
    Add,
    /// Integer addition whose result type records the sum (`^+`).
    ///
    /// Computes exactly what [`Add`](Self::Add) computes; the two differ only in
    /// the trait each states, and so in the type the result takes. `+` is
    /// `Addable` — `Int` or `String` operands, and an unrefined result.
    /// `^+` is `AddableRefined`, whose one row accepts `Int` operands and refines
    /// the result by `__elem == a₁ + a₂` (`src/ccl/infer/solver/traits.rs`).
    AddRefined,
    /// Integer subtraction (`-`).
    Sub,
    /// Subtraction whose result type records the difference (`^-`): `Subtractable`, as
    /// [`Sub`](Self::Sub) is, with the result refined by `__elem == a₁ - a₂`.
    SubRefined,
    /// Integer multiplication (`*`).
    Mul,
    /// Multiplication whose result type records the product (`^*`), as
    /// [`SubRefined`](Self::SubRefined) is to [`Sub`](Self::Sub).
    MulRefined,
    /// Floor division (`//`).
    FloorDiv,
    /// Exponentiation (`**`).
    ///
    /// The exponent is non-negative, which is what makes this total: lowering states
    /// `{Int | __elem >= 0}` of it (`src/ccl/lower/exprs.rs`'s
    /// `pow_with_checked_exponent`), so a negative one is a type error and never reaches
    /// the interpreter.
    Pow,
}

/// Comparison sub-operations for [`BinOpKind::Compare`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum CompareKind {
    /// Equality (`==`).
    Equals,
    /// Identity established by construction or binding, in a compiler-born
    /// refinement. It states equality without a runtime comparison requirement.
    SameValue,
    /// Equality whose result type records the comparison (`^==`): `Equatable`, as
    /// [`Equals`](Self::Equals) is, with the result refined by `__elem == (a₁ == a₂)`.
    /// Every `…Refined` comparison is its operator's sibling in the same way.
    EqualsRefined,
    /// Inequality (`!=`).
    NotEquals,
    /// Less than (`<`).
    Less,
    /// `^<`.
    LessRefined,
    /// Less than or equal (`<=`).
    LessOrEq,
    /// `^<=`.
    LessOrEqRefined,
    /// Greater than (`>`).
    Greater,
    /// `^>`.
    GreaterRefined,
    /// Greater than or equal (`>=`).
    GreaterOrEq,
    /// `^>=`.
    GreaterOrEqRefined,
}

/// Boolean logic sub-operations for [`BinOpKind::BoolLogic`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum LogicKind {
    /// Logical AND.
    And,
    /// Logical AND whose result type records the operation (`^and`).
    AndRefined,
    /// Logical NAND.
    Nand,
    /// Logical OR.
    Or,
    /// Logical OR whose result type records the operation (`^or`).
    OrRefined,
    /// Logical NOR.
    Nor,
    /// Logical XOR.
    Xor,
    /// Logical XNOR.
    Xnor,
}

/// Binary operation kinds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum BinOpKind {
    /// An arithmetic operation (add, sub, mul, floor-div, pow).
    Arithmetic(ArithmeticKind),
    /// A boolean logic operation (and, or, xor, …).
    BoolLogic(LogicKind),
    /// String concatenation (`+` on strings).
    Concat,
    /// A comparison that produces a boolean result.
    Compare(CompareKind),
}

/// The runtime operator this one denotes.
///
/// `ccl` and `crate::scalar_ops` spell the operator set twice because the layering forbids
/// `ccl` from depending upward on `interpreter`, and the kernel sits below both. This is the
/// one place the two spellings meet: op-conversion takes it to build a `BinOp` operator, and
/// `const_fold` takes it to fold a closed computation through the same kernel the operator
/// will run.
impl From<BinOpKind> for crate::scalar_ops::BinOpKind {
    fn from(op: BinOpKind) -> Self {
        use crate::scalar_ops as rt;
        // A `^` sibling computes what its operator computes, so the two share one runtime
        // operation; the refinement the sibling carries is spent by the time either caller
        // runs.
        match op.unrefined() {
            BinOpKind::Arithmetic(ArithmeticKind::Add) => {
                rt::BinOpKind::Arithmetic(rt::ArithmeticKind::Add)
            }
            BinOpKind::Arithmetic(ArithmeticKind::Sub) => {
                rt::BinOpKind::Arithmetic(rt::ArithmeticKind::Sub)
            }
            BinOpKind::Arithmetic(ArithmeticKind::Mul) => {
                rt::BinOpKind::Arithmetic(rt::ArithmeticKind::Mul)
            }
            BinOpKind::Arithmetic(ArithmeticKind::FloorDiv) => {
                rt::BinOpKind::Arithmetic(rt::ArithmeticKind::FloorDiv)
            }
            BinOpKind::Arithmetic(ArithmeticKind::Pow) => {
                rt::BinOpKind::Arithmetic(rt::ArithmeticKind::Pow)
            }
            BinOpKind::Concat => rt::BinOpKind::Concat,
            BinOpKind::Compare(c) => rt::BinOpKind::Compare(match c {
                CompareKind::Equals => rt::CompareKind::Equals,
                CompareKind::SameValue => {
                    unreachable!("a same-value predicate is realized before execution")
                }
                CompareKind::NotEquals => rt::CompareKind::NotEquals,
                CompareKind::Less => rt::CompareKind::Less,
                CompareKind::LessOrEq => rt::CompareKind::LessOrEq,
                CompareKind::Greater => rt::CompareKind::Greater,
                CompareKind::GreaterOrEq => rt::CompareKind::GreaterOrEq,
                refined => unreachable!("`unrefined` answers no `{refined:?}`"),
            }),
            BinOpKind::BoolLogic(l) => rt::BinOpKind::BoolLogic(match l {
                LogicKind::And => rt::LogicKind::And,
                LogicKind::Nand => rt::LogicKind::Nand,
                LogicKind::Or => rt::LogicKind::Or,
                LogicKind::Nor => rt::LogicKind::Nor,
                LogicKind::Xor => rt::LogicKind::Xor,
                LogicKind::Xnor => rt::LogicKind::Xnor,
                refined => unreachable!("`unrefined` answers no `{refined:?}`"),
            }),
            refined => unreachable!("`unrefined` answers no `{refined:?}`"),
        }
    }
}

impl BinOpKind {
    /// Whether this is the `^` sibling of another operator (`^+`, `^<`, `^and`, …), whose
    /// result type records the operation.
    pub fn is_refined(self) -> bool {
        self != self.unrefined()
    }

    /// The operator computing what this one computes: `+` for `^+`, `<` for `^<`, itself for
    /// an operator with no `^`. A `^` sibling differs from its operator only in the type
    /// inference gives its result, so evaluation, solver encoding, folding and planning
    /// read an operator through this.
    pub fn unrefined(self) -> Self {
        use ArithmeticKind as A;
        use CompareKind as C;
        use LogicKind as L;
        match self {
            Self::Arithmetic(A::AddRefined) => Self::Arithmetic(A::Add),
            Self::Arithmetic(A::SubRefined) => Self::Arithmetic(A::Sub),
            Self::Arithmetic(A::MulRefined) => Self::Arithmetic(A::Mul),
            Self::Compare(C::EqualsRefined) => Self::Compare(C::Equals),
            Self::Compare(C::LessRefined) => Self::Compare(C::Less),
            Self::Compare(C::LessOrEqRefined) => Self::Compare(C::LessOrEq),
            Self::Compare(C::GreaterRefined) => Self::Compare(C::Greater),
            Self::Compare(C::GreaterOrEqRefined) => Self::Compare(C::GreaterOrEq),
            Self::BoolLogic(L::AndRefined) => Self::BoolLogic(L::And),
            Self::BoolLogic(L::OrRefined) => Self::BoolLogic(L::Or),
            op => op,
        }
    }

    /// Equality in the logic of refinement predicates. Unlike `unrefined`,
    /// this equivalence does not authorize execution of the operator.
    pub(crate) fn logical_form(self) -> Self {
        match self {
            Self::Compare(CompareKind::SameValue) => Self::Compare(CompareKind::Equals),
            other => other,
        }
    }

    /// The `^` sibling of this operator: `^+` for `+`, `^<` for `<`, and `None` for an
    /// operator with no sibling or one that is itself a sibling. The inverse of
    /// [`unrefined`](Self::unrefined) where it answers.
    pub fn refined(self) -> Option<Self> {
        use ArithmeticKind as A;
        use CompareKind as C;
        use LogicKind as L;
        let sibling = match self {
            Self::Arithmetic(A::Add) => Self::Arithmetic(A::AddRefined),
            Self::Arithmetic(A::Sub) => Self::Arithmetic(A::SubRefined),
            Self::Arithmetic(A::Mul) => Self::Arithmetic(A::MulRefined),
            Self::Compare(C::Equals) => Self::Compare(C::EqualsRefined),
            Self::Compare(C::Less) => Self::Compare(C::LessRefined),
            Self::Compare(C::LessOrEq) => Self::Compare(C::LessOrEqRefined),
            Self::Compare(C::Greater) => Self::Compare(C::GreaterRefined),
            Self::Compare(C::GreaterOrEq) => Self::Compare(C::GreaterOrEqRefined),
            Self::BoolLogic(L::And) => Self::BoolLogic(L::AndRefined),
            Self::BoolLogic(L::Or) => Self::BoolLogic(L::OrRefined),
            _ => return None,
        };
        debug_assert_eq!(sibling.unrefined(), self, "`refined` inverts `unrefined`");
        Some(sibling)
    }

    /// Returns the canonical infix symbol for this operator (e.g. `"+"`, `"and"`, `"<="`).
    ///
    /// Used by formatters such as the symbolic printer and the pretty-tree
    /// printer so that the mapping lives once on the type rather than being
    /// duplicated in each formatter.
    pub fn sym(&self) -> &'static str {
        match self {
            Self::Arithmetic(ArithmeticKind::Add) => "+",
            Self::Arithmetic(ArithmeticKind::AddRefined) => "^+",
            Self::Arithmetic(ArithmeticKind::Sub) => "-",
            Self::Arithmetic(ArithmeticKind::SubRefined) => "^-",
            Self::Arithmetic(ArithmeticKind::Mul) => "*",
            Self::Arithmetic(ArithmeticKind::MulRefined) => "^*",
            Self::Arithmetic(ArithmeticKind::FloorDiv) => "//",
            Self::Arithmetic(ArithmeticKind::Pow) => "**",
            Self::Concat => "++",
            Self::Compare(CompareKind::Less) => "<",
            Self::Compare(CompareKind::LessRefined) => "^<",
            Self::Compare(CompareKind::LessOrEq) => "<=",
            Self::Compare(CompareKind::LessOrEqRefined) => "^<=",
            Self::Compare(CompareKind::Greater) => ">",
            Self::Compare(CompareKind::GreaterRefined) => "^>",
            Self::Compare(CompareKind::GreaterOrEq) => ">=",
            Self::Compare(CompareKind::GreaterOrEqRefined) => "^>=",
            Self::Compare(CompareKind::Equals) => "==",
            Self::Compare(CompareKind::SameValue) => "≡",
            Self::Compare(CompareKind::EqualsRefined) => "^==",
            Self::Compare(CompareKind::NotEquals) => "!=",
            Self::BoolLogic(LogicKind::And) => "and",
            Self::BoolLogic(LogicKind::AndRefined) => "^and",
            Self::BoolLogic(LogicKind::Nand) => "nand",
            Self::BoolLogic(LogicKind::Or) => "or",
            Self::BoolLogic(LogicKind::OrRefined) => "^or",
            Self::BoolLogic(LogicKind::Nor) => "nor",
            Self::BoolLogic(LogicKind::Xor) => "xor",
            Self::BoolLogic(LogicKind::Xnor) => "xnor",
        }
    }

    /// Returns the operator's CHL spelling: [`BinOpKind::sym`], except xor, which CHL writes
    /// `^`, and string concatenation, which it writes `+`.
    pub fn chl_sym(&self) -> &'static str {
        match self {
            Self::BoolLogic(LogicKind::Xor) => "^",
            Self::Concat => "+",
            _ => self.sym(),
        }
    }

    /// Returns the function-style name used when this operator is referenced as
    /// a built-in primitive (e.g. `"add"`, `"lt"`, `"concat"`).
    ///
    /// Lambda elimination desugars `a op b` into
    /// `Apply(Tuple([a, b]), Builtin(BinOp(op)))`; this is the printable name
    /// of that built-in, used by [`Builtin::name`] and by the symbolic /
    /// pretty printers.
    pub fn fn_name(&self) -> &'static str {
        match self {
            Self::Arithmetic(ArithmeticKind::Add) => "add",
            Self::Arithmetic(ArithmeticKind::AddRefined) => "add_refined",
            Self::Arithmetic(ArithmeticKind::Sub) => "sub",
            Self::Arithmetic(ArithmeticKind::SubRefined) => "sub_refined",
            Self::Arithmetic(ArithmeticKind::Mul) => "mul",
            Self::Arithmetic(ArithmeticKind::MulRefined) => "mul_refined",
            Self::Arithmetic(ArithmeticKind::FloorDiv) => "floor_div",
            Self::Arithmetic(ArithmeticKind::Pow) => "pow",
            Self::Concat => "concat",
            Self::Compare(CompareKind::Equals) => "eq",
            Self::Compare(CompareKind::SameValue) => "same_value",
            Self::Compare(CompareKind::EqualsRefined) => "eq_refined",
            Self::Compare(CompareKind::NotEquals) => "neq",
            Self::Compare(CompareKind::Less) => "lt",
            Self::Compare(CompareKind::LessRefined) => "lt_refined",
            Self::Compare(CompareKind::LessOrEq) => "le",
            Self::Compare(CompareKind::LessOrEqRefined) => "le_refined",
            Self::Compare(CompareKind::Greater) => "gt",
            Self::Compare(CompareKind::GreaterRefined) => "gt_refined",
            Self::Compare(CompareKind::GreaterOrEq) => "ge",
            Self::Compare(CompareKind::GreaterOrEqRefined) => "ge_refined",
            Self::BoolLogic(LogicKind::And) => "and",
            Self::BoolLogic(LogicKind::AndRefined) => "and_refined",
            Self::BoolLogic(LogicKind::Nand) => "nand",
            Self::BoolLogic(LogicKind::Or) => "or",
            Self::BoolLogic(LogicKind::OrRefined) => "or_refined",
            Self::BoolLogic(LogicKind::Nor) => "nor",
            Self::BoolLogic(LogicKind::Xor) => "xor",
            Self::BoolLogic(LogicKind::Xnor) => "xnor",
        }
    }
}

/// Unary operation kinds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum UnaryOpKind {
    /// Arithmetic negation (`-x`).
    Neg,
    /// Boolean negation (`not x`).
    Not,
    /// Boolean negation whose result type records the operation (`^not x`).
    NotRefined,
}

impl UnaryOpKind {
    /// Whether this is the `^` sibling of another operator, whose result type records the
    /// operation.
    pub fn is_refined(self) -> bool {
        self != self.unrefined()
    }

    /// The operator computing what this one computes: `Not` for `NotRefined`, itself
    /// otherwise.
    pub fn unrefined(self) -> Self {
        match self {
            Self::NotRefined => Self::Not,
            op => op,
        }
    }

    /// The `^` sibling of this operator: `NotRefined` for `Not`, `None` otherwise.
    pub fn refined(self) -> Option<Self> {
        match self {
            Self::Not => Some(Self::NotRefined),
            _ => None,
        }
    }
}

/// Built-in primitive functions used by the lowered point-free CCL.
///
/// These are the named combinators that earlier passes used to refer to via
/// [`TypedExprNode::Var`](crate::ccl::TypedExprNode::Var) with hard-coded magic
/// strings.  Representing them as a dedicated enum makes it cheap and type-safe
/// for downstream passes (simplify, planning, operator_conversion, …) to
/// recognise primitives without string matching.
///
/// Built-in nodes are produced by [`crate::ccl::lambda_elim`] and
/// [`crate::ccl::planning`]; they never appear in source-lowered CCL prior
/// to lambda elimination, so type inference does not need to reason about
/// them — types are stamped onto the surrounding
/// [`TypedExpr`](crate::ccl::TypedExpr) at the point each built-in is emitted.
///
/// # Typing
///
/// **Every variant below opens its doc comment with its type**, written
/// `name : 𝑇`, so a built-in's signature is readable at the definition rather
/// than reconstructed from its emitters. Two conventions in those signatures:
///
/// - A built-in that takes a *static* argument before the value it transforms
///   (`restrict`, `permute_domain`, `flatten_domain`, `filter_values`, …) is
///   emitted as `arg ▷ builtin`, so its type is curried and reads
///   `Arg ⇒ (𝐴 ⇒ 𝐵)`. One that names its parameter *in the enum variant*
///   (`variant_project(c)`, `variant_wrap(c)`) instead appears bare, and its
///   type is the uncurried `𝐴 ⇒ 𝐵`.
/// - The handful of built-ins that *are* visible to inference (the binary
///   operators, the aggregations, `final_or_default`, `get_prev_seq`,
///   `get_prev_txn`, `await_final`) additionally carry a polymorphic scheme in
///   [`OperatorSchemes`](crate::ccl::infer::OperatorSchemes), which is the
///   authority for those. The rest are minted post-inference: their type is
///   stamped on the node at emission, and the post-phase CHECK-mode
///   `typecheck` trusts the stamp.
/// - A primitive ([`Builtin::Primitive`]) is visible to inference too, and carries no scheme:
///   lowering stamps on its node the type its `@Builtin def` declares, and inference reads that.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Builtin {
    // Categorical combinators (introduced by lambda elimination).
    /// `id : A → A` — identity morphism.
    Id,
    /// `box : ∀𝑎. 𝑎 ⇒ Σ (σ : [𝑎]). σ` — the **only** way into a dependent sum.
    ///
    /// Puts a value into the sum whose single candidate is its own type. Subtyping has
    /// no `𝑇 <: Σ` rule, so a sum is never formed by subsumption and a join can never
    /// produce one the program did not write (`src/ccl/design/type-inference.md`,
    /// "Only a term builds a sum"). What makes `box` useful is not the singleton it builds
    /// but what two of them do at a join: candidates union in the kind lattice, so
    /// `box(xs) if c else box(ys)` keeps *both* alternatives where the unboxed
    /// conditional has no upper bound at all.
    ///
    /// The candidate position is **invariant**, so `𝑎` is pinned to the argument's type
    /// exactly — `box(5)` is `Σ (σ : [5]). σ`, not `Σ (σ : [Int]). σ`. Retaining the
    /// alternatives rather than joining past them is the whole service.
    Box,
    /// `unbox : (𝑐 : Σ (σ : 𝐾). 𝐷[σ] ⤇ 𝑉) ⇒ 𝐷[σ ↦ σ₁(𝑐)] ⤇ 𝑉` — the collection a sum pairs with
    /// its witness, over the domain the witness names through the sum itself
    /// (`src/ccl/design/collections.md`, "Projecting a sum's witness"). The identity on the
    /// value: a sum's value is its collection, keys and all.
    ///
    /// **No scheme**: the body is a function of the witness, which a scheme cannot quantify
    /// over. Inference types each use `(𝑐 : 𝐴) ⇒ 𝐴‹elim(𝑐)›`, reading the binders of whatever
    /// sum `𝐴` turns out to be through `𝑐` ([`crate::ccl::subst::Elim`]). A use minted after
    /// inference stamps its own type ([`crate::ccl::ty::unbox_type`]), and the post-inference
    /// check holds every use to the rule (`check_unbox` in `src/ccl/infer/check.rs`).
    Unbox,
    /// `empty_map : Σ (σ : LosslessSubtypesOf(𝐾)). σ ⤇ 𝑉` — the collection with no entries.
    /// **\[Interim\].**
    ///
    /// The one collection term that **is** a sum rather than entering one through
    /// [`Box`](Self::Box). `box` pins its candidate to the argument's own type, while this
    /// term states the sum it is and leaves both parameters to the use site. See
    /// `src/ccl/design/collections.md`, "`empty_map()` \[Interim\]".
    ///
    /// A `Map(𝐾, 𝑉)` or `Set(𝐾)` annotation is what supplies them. Nothing else reaches
    /// them — a keyed write states its obligation on the value, not the key — so an
    /// unannotated `empty_map()` is an unresolved-variable error.
    ///
    /// TODO(witness-kind-var): what this term asserts is the witness *kind*,
    /// `LosslessSubtypesOf` against [`TypeKind::UIntRanges`](crate::ccl::ty::TypeKind::UIntRanges),
    /// and it exists because [`TypeKind`](crate::ccl::ty::TypeKind) has no variable to
    /// leave that open. The absence is justified by the membership check at materialization
    /// (`constrain::admits_resolved`) on a premise the empty literal breaks: membership is
    /// decidable from the classified type, so the only thing
    /// inference can be missing is that type. `[]` has a classified type, and its kind is
    /// therefore decided as `UIntRanges`, while zero rows witness no kind at all. A
    /// type-kind variable retires this term.
    EmptyMap,
    /// `curry : ((A, B) → C) → (A → (B → C))`.
    Curry,
    /// `curry_over : (𝐹 : (𝑥 : 𝐴) ⇒ (𝐷(𝑥) ⤇ 𝐷(𝑥)), ((𝑥 : 𝐴) × 𝐷(𝑥)) ⇒ 𝑉) ⇒ ((𝑥 : 𝐴) ⇒
    /// (𝐷(𝑥) ⤇ 𝑉))` — [`Curry`](Self::Curry) with the keys its result ranges over **named**
    /// per row by the key family 𝐹, for a site whose type is dependent.
    ///
    /// Planning rewrites a correlated `curry(𝑔)` to `const(𝐾) ▷ strength_over ≫ map(𝑔)`
    /// (`src/ccl/planning/correlated.rs`). A correlated filter narrows the inner domain by the
    /// outer value, `(𝑟 : 𝐴) ⇒ ({𝑣 : 𝐷 | 𝑣 > 𝑟} ⤇ 𝑉)`, and that chain cannot carry the
    /// dependency: the narrowed domain names the chain's input, which no element after the
    /// first takes. Such a site stays this one node under `curry`'s own type, and
    /// op-conversion builds the operators the chain compiles to.
    ///
    /// Op-conversion pairs each row with `𝐹`'s collection for it, `𝐹 ▷ strength_over`. Where
    /// every row reads one collection 𝐾, `𝐹` is `const(𝐾)`; where the site ranges over a
    /// dependent tuple, whose keys differ per row, it is the family the tuple's second
    /// component picks (`src/ccl/design/type-inference.md`, "Iterating a dependent tuple").
    ///
    /// **Born in planning**, and so carries no scheme: it stamps its own type, as planning's
    /// [`MapDomain`](Self::MapDomain) mint does.
    CurryOver,
    /// `strength_over : (𝐴 ⇒ Σ (𝐷 : 𝐾). 𝐷 ⤇ 𝑉) ⇒ (𝐴 ⇒ Σ (𝐷 : 𝐾). 𝐷 ⤇ (𝐴, 𝑉))` — pair each
    /// input with each value of its own collection, keeping the collection's keys: the
    /// tensorial strength of the collection functor, applied to a function from the input to a
    /// collection. `𝐹 ▷ strength_over` is `⟨id, 𝐹⟩` followed by the strength map
    /// `(𝐴, 𝐶) ⇒ 𝐶′`. The witness is the same on both sides, so the sum states the type with no
    /// further type former.
    ///
    /// **Born in simplify and in planning**, and so carries no scheme. Simplify rewrites a
    /// collection composed with a curried function of the enclosing value
    /// (`⟨𝑆, curry(𝑔)⟩ ≫ compose ⟹ 𝑆 ▷ strength_over ≫ map(𝑔)`), and planning rewrites a
    /// correlated `curry(𝑔)` to `const(𝐾) ▷ strength_over ≫ map(𝑔)`
    /// (`src/ccl/planning/correlated.rs`). Each stamps its own type, which the post-inference
    /// check holds to the rule above (`check_strength_over` in `src/ccl/infer/check.rs`).
    /// Compiles to `Product::per_row_values_at` over the input and `𝐹` applied to it, with no
    /// pair built between them.
    ///
    /// **With a part**, `strength_over : (𝐴 ⇒ Σ (𝐷 : 𝐾). 𝐷 ⤇ 𝑉, 𝐴 ⇒ 𝐵) ⇒
    /// (𝐴 ⇒ Σ (𝐷 : 𝐾). 𝐷 ⤇ (𝐵, 𝑉))`: `(𝐹, 𝑝) ▷ strength_over` pairs each value with `𝑝` of the
    /// input rather than the input whole. Projection pruning mints it from what the mapped body reads
    /// (`src/ccl/planning/projection_pruning.rs`).
    StrengthOver,
    /// `const : A → (B → A)` — lift a value to a constant function.
    Const,
    /// `zip : ((A → B), (A → C)) → (A → (B, C))` — point-free product/fanout.
    Zip,
    /// `apply : (B, B → C) → C` — function application as a morphism.
    Apply,
    /// `map : (B → C) → ((A → B) → (A → C))` — post-composition.
    Map,
    /// `map_domain : (A → B) → (A → A)` — domain-to-domain identity stream.
    MapDomain,
    /// `compose : ((A → B), (B → C)) → (A → C)` — composition as a morphism.
    Compose,
    /// `converse : (A → K) → (K → (A → A))` — group-by-key combinator.
    Converse,
    /// `uncurry(𝑛) : ((𝑘₁ : 𝐴₁) ⤇ (… ⤇ ((𝑘ₙ : 𝐴ₙ) ⤇ 𝑉))) ⇒ (((𝑘₁ : 𝐴₁) × … × 𝐴ₙ) ⤇ 𝑉)`, for
    /// `𝑛 ≥ 2`, each `𝐴ᵢ` reading the keys outside it — flatten `𝑛` collection levels into one
    /// collection keyed by the tuple of their keys, a dependent tuple where a level's keys read
    /// an outer key. Visible to inference
    /// ([`OperatorSchemes`](crate::ccl::infer::OperatorSchemes) builds the scheme for each
    /// arity).
    Uncurry(usize),
    /// `restrict : (D ⤇ Bool) ⇒ (D ⤇ T) ⇒ ({d: D | p(d)} ⤇ T)` —
    /// mid-chain filter step.
    ///
    /// `restrict` is a *codomain-parametric function transformer*: it
    /// narrows the domain of an upstream value-producer `D ⤇ T` to the
    /// subset satisfying `p`, passing the values `T` through unchanged.
    /// So the refinement lands on the **domain** and `T` is preserved on
    /// the codomain — not the unsound `D ⤇ {d: D | p(d)}` (which would
    /// claim every `d : D` satisfies `p`).  The transformer
    /// `Apply(p, Restrict)` is therefore **applied to** its upstream
    /// (`Apply(upstream, Apply(p, Restrict))`), not composed with it —
    /// its domain is a function type, so it cannot be a morphism in a CCC
    /// `Compose` chain.
    ///
    /// Op-conversion compiles the application via the generic
    /// applied-combinator arm: `upstream` is converted with `input=None`,
    /// then this `Restrict` arm consumes it as `input=Some(_)`, compiles
    /// the predicate against it, and wraps it in a `Restrict` tile.
    /// Emitted by [`crate::ccl::planning`] for every downstream filter —
    /// the outer layers of a nested-refinement iteration site, the
    /// residual predicate of `JoinPlan::Loop`, and the residual predicate
    /// of `JoinPlan::Hash`.  Chain-head iteration is the separate
    /// `Iterate` variant.  See [`crate::ccl::ccl_utils::make_restrict`].
    Restrict,
    /// `iterate : (D ⇒ Bool) ⇒ ({d: D | p(d)} ⤇ {d: D | p(d)})` —
    /// chain-head iteration source.
    ///
    /// `Apply(p, Iterate)` requires `input=None`; op-conversion compiles
    /// it to an `IterateExtent` over `D` (plus a `Restrict` filter when
    /// `p` is non-trivial).  Emitted by [`crate::ccl::planning`] at the
    /// head of every iteration site: aggregate arguments, top-level
    /// program results, sink-bound fields, mutation-loop sources, and
    /// `JoinPlan::Loop` / `JoinPlan::Hash` arm leaves.  Mid-chain
    /// filtering is the separate `Restrict` variant.
    ///
    /// Planning is the sole emitter; lambda elimination never produces
    /// `Iterate`.  The trivially-true predicate `Apply(Lit::Bool(true), Const)`
    /// marks unrefined sites — op-conversion recognises it and emits
    /// just `IterateExtent` (no filter).
    Iterate,
    /// `permute_domain : [Int] ⇒ ((𝐴 ⇒ 𝑋) ⇒ (𝐵 ⇒ 𝑋))` — reorder positions in a
    /// tuple-typed domain. Applied to its permutation list first
    /// (`perm ▷ permute_domain`), yielding the morphism rewriter: `𝐴` and `𝐵`
    /// are the same tuple type under two orderings, and `perm[j]` is where
    /// canonical position `j` sits in `𝐴`.
    PermuteDomain,
    /// `flatten_domain : [Int] ⇒ ((𝐴 ⇒ 𝑋) ⇒ (𝐵 ⇒ 𝑋))` — flatten selected
    /// nested-tuple positions in a domain. Applied to its index list first, like
    /// [`Self::PermuteDomain`]; `𝐵` is `𝐴` with the listed positions spliced open.
    FlattenDomain,

    /// `binop(op) : (𝐴, 𝐵) ⇒ 𝐶` — a binary scalar operation lifted to a function
    /// on a 2-tuple (`(a, b) ▷ BinOp(op)`). The concrete instance is the
    /// operator's own scheme in [`crate::ccl::infer::OperatorSchemes`]
    /// (`(Int, Int) ⇒ Int` for arithmetic, `(𝐴, 𝐴) ⇒ Bool` for comparison, …).
    ///
    /// Covers all arithmetic / string / comparison / boolean-logic operators;
    /// the inner [`BinOpKind`] is the single source of truth for which one.
    /// Lambda elimination desugars `a op b` into this form.
    BinOp(BinOpKind),

    // Unary scalar ops.
    /// `neg : Int → Int`.
    Neg,
    /// `not_fn : Bool → Bool` — boolean negation as a morphism.
    NotFn,

    /// `filter_values : (D ⤇ Bool) ⇒ ({d: D | p(d)} ⤇ V)` — a **value-preserving**
    /// mid-chain filter. `Apply(p, FilterValues)` requires `input=Some(_)` (the
    /// `D ⤇ V` collection to filter) and keeps each surviving element's **codomain
    /// value** `V` — unlike `Restrict`, which returns the domain identity
    /// `{D | p} ⤇ {D | p}` for a source a downstream map re-indexes. Compiles to
    /// the `Filter` tile operator (input stream + predicate, output = filtered
    /// input). Lambda elimination emits it to desugar a value-selecting `Case`
    /// whose gate varies with the element (`λ x → Case{[gᵢ(x) → eᵢ(x)]}`, a writer
    /// decision body) into a **union of domain-restricts** `⧺ᵢ (filter_values(π̂ᵢ)
    /// ≫ eᵢ)`: each arm filters the fed element stream to its first-match gate,
    /// then maps — so a partial op (`//`, `%`) in `eᵢ` runs only where its guard
    /// holds, never eagerly at a rejected position. Planning emits it too: ahead of a
    /// correlated site's per-pair morphism (`planning/correlated.rs`), and under `map` for a
    /// per-group filter (`sum([s.amount for s in g if s.qty > 2])`), where `map` lifts it
    /// over each group (`planning/per_group_filter.rs`).
    FilterValues,

    // Aggregations (codomain of a function-typed input → scalar).
    /// `sum : ∀α. (α ⤇ Int) ⇒ Int` — fold a collection's `Int` codomain.
    Sum,
    /// `max : ∀α γ. (α ⤇ γ) ⇒ γ` — fold a collection's codomain to one of the
    /// same type.
    Max,
    /// `min : ∀α γ. (α ⤇ γ) ⇒ γ` — fold a collection's codomain to one of the
    /// same type.
    Min,
    /// `drain` — the terminal aggregate: consume a collection of any element
    /// type and yield `unit` (see [`AggregateKind::Drain`]). Produced only by
    /// the `set` constructor's group collapse.
    Drain,
    /// `sole : ∀α γ. (α ⤇ γ) ⇒ γ` — a group's one element, faulting on a group
    /// holding more (see [`AggregateKind::Sole`]). Produced only by the `map`
    /// constructor's group collapse.
    Sole,
    /// `final_or_default : Tuple(Fun(D, T), T) → T` — extract the
    /// codomain value at the final position of an iteration stream, or
    /// fall back to the default scalar when the stream's domain is
    /// empty.  Compiles directly to the `ExtractFinal` tile operator
    /// (which receives both the stream and the default operator); not
    /// an aggregate fold (no identity element), so it does not
    /// participate in `AggregateKind`.
    ///
    /// Lambda elimination emits it for a guard-`Case`, whose trailing `true` arm supplies
    /// the default. A loop's trailing read is not one: it samples the store
    /// ([`Self::FinalRead`]).
    ///
    /// TODO: Make the ordering requirement on this explicit.  Right now
    /// all of our types can be implicitly ordered, but that might not
    /// hold forever, and the implicit ordering might be wrong.  Tracked
    /// jointly with the `.rev().find(…)` in `ExtractFinalProducer` —
    /// both assume the source's final position by emission order, not
    /// by sorted domain value.
    FinalOrDefault,

    /// `get_prev_seq : Tuple(Fun(I, V), I, V) → V` — the history value at its latest
    /// position *strictly before* the given one, or the default where it has none. A history
    /// need not hold every position: an accumulator's is the view of its writes, which holds
    /// only the positions that write it.
    ///
    /// Applied as a tupled argument, same convention as [`Self::FinalOrDefault`]:
    /// `Apply(Tuple([history, position, default]), Builtin(GetPrevSeq))`.
    /// The polymorphic scheme `∀ι ν. ((ι ⇒ ν), ι, ν) ⇒ ν` lives in
    /// [`crate::ccl::infer::OperatorSchemes`] (shared variables
    /// across positions, like `FinalOrDefault`).
    ///
    /// This is the **guard accessor** for induction-domain recursion in a
    /// [`crate::ccl::TypedExprNode::LetRec`]: a binding whose self-reference
    /// is consumed only as the history argument of `get_prev_seq` depends
    /// only on strictly earlier positions, which is what makes the group
    /// well-founded (see `src/ccl/design/mutability.md`, "The model: histories and causal recursion" /
    /// "Builtins", and [`crate::ccl::letrec::check_letrec_causal`]).
    ///
    /// Op-conversion never compiles this builtin directly: letrec pattern
    /// recognition consumes it (the causal self-cycle becomes the induction-store
    /// engine), so its op-conversion arm is a deliberate error, like
    /// `LetRec`'s.
    GetPrevSeq,

    /// `get_prev_txn : ((I ⤇ {time: D, write: V}), D, V) → V` —
    /// the write carried by the latest commit in the history stream *strictly
    /// before* the given time, or the default if none.
    ///
    /// Applied as a tupled argument, same convention as [`Self::GetPrevSeq`]:
    /// `Apply(Tuple([history, time, default]), Builtin(GetPrevTxn))`. Its
    /// polymorphic scheme `∀ι τ ν. ((ι ⤇ {time: τ, write: ν}), τ, ν) ⇒ ν`
    /// lives in [`crate::ccl::infer::OperatorSchemes`].
    ///
    /// This is the **transaction-domain guard accessor** for a
    /// [`crate::ccl::TypedExprNode::LetRec`]: a binding whose reference to a
    /// commit-record binding is consumed only as the history argument depends
    /// only on strictly earlier commit times, which is what makes the
    /// `mutable variable ↔ commits` cycle well-founded (see
    /// `src/ccl/design/mutability.md`, "Builtins", and
    /// [`crate::ccl::letrec::check_letrec_causal`]).
    ///
    /// Op-conversion never compiles this builtin directly — like
    /// [`Self::GetPrevSeq`], letrec pattern recognition (the commit-operator
    /// complex) consumes it, so its op-conversion arm is a deliberate error.
    GetPrevTxn,

    /// `begin_<site> : 𝐼 ⇒ 𝐷` — the commit-time **oracle** for one transaction site.
    /// It places the site's iteration `𝑟` in its store's commit order, of domain `𝐷`.
    /// Applied as `begin(r)` (`Apply(Var(r), Builtin(BeginTxn))`)
    /// inside a commit-record binding, it produces the transaction's commit time
    /// `t`, at which that writer's mutable variable snapshots are read (`balance(t)`).
    ///
    /// Minted by [`crate::ccl::transact_phase`] — one application per site,
    /// *after* inference, so it carries no scheme in
    /// [`crate::ccl::infer::OperatorSchemes`]. Its type `𝐼 ⇒ 𝐷` is
    /// stamped on the node at emission and the post-phase CHECK-mode `typecheck`
    /// (which trusts a builtin's recorded type) validates it directly. Opaque
    /// and consumed by [`crate::ccl::planning::plan_loops`], which reads the
    /// writer's source and body off the commit-record binding and discards the
    /// `begin`/`balance(t)` plumbing. Like [`Self::GetPrevSeq`] /
    /// [`Self::GetPrevTxn`] it never reaches op-conversion, so its op-conversion
    /// arm is a deliberate error. A single shared builtin serves every site: the
    /// site identity recognition needs (the source stream + iteration domain)
    /// lives in the commit-record binding, not in the oracle.
    BeginTxn {
        /// Storage labels survive factoring, which can reorder the snapshot slots.
        point_reads: Vec<Label>,
        /// The enclosing loop has a non-transactional accumulator.
        ordered: bool,
    },

    /// `await_final : Mut(𝑉, 𝐷) ⇒ 𝑉` — the **terminal read** of a root
    /// cell: its final committed value, once the whole commit history is
    /// complete. Applied to the mutable variable's *place* (`x ▷ await_final`), which is
    /// why its domain is a `Mut` and not a `𝑉`: `await_final` reduces the history rather than
    /// consuming one sampled value, so the operand is a place position like a
    /// borrowing argument or a write target (see
    /// `src/ccl/design/mutability.md`, "A mutable variable read is an explicit operation").
    /// Its scheme `∀τ ν. Mut(ν, τ) ⇒ ν` lives in
    /// [`crate::ccl::infer::OperatorSchemes`]. Lowering requires a declared transactional place.
    ///
    /// This is the only surface term that waits for a `Txn` history's
    /// *completeness*. It is a
    /// surface marker in the sense the `For` /
    /// `Begin` / `MutWrite` nodes are: [`crate::ccl::transact_phase`] consumes it,
    /// replacing each occurrence with [`Self::FinalRead`] over the mutable variable's
    /// history binding. So it never reaches op-conversion, and its arm there is a
    /// deliberate error like [`Self::BeginTxn`]'s.
    AwaitFinal,
    /// `history : Mut(𝑉, Txn(𝑅)) ⇒ Map(Txn(𝑅), 𝑉)` names a root cell's committed versions.
    History,
    /// A sparse read of one history binding or the component histories of a product.
    HistoryRead,
    /// Position zero of a commit domain, before its first successful write.
    TxnOrigin,
    /// A map's coalesced changed entries at each commit with their source position.
    /// The duration is the minimum age of a delivered commit, in nanoseconds.
    EditHistory(u64, std::rc::Rc<crate::ccl::nominal::NominalDecl>),
    /// The corresponding store projection after the transaction phase.
    EditHistoryRead(u64),
    /// A request on a resolved map-valued declaration before derivation.
    ViewChanges,
    /// One batch of unequal old/new bindings for each commit that changed a map.
    MapTransitions,
    /// The corresponding read of the transaction store.
    MapTransitionsRead,

    /// `ref(x)`: names a declared cell without reading its content. Inference types it from the
    /// cell's place and leaves [`Self::CellAddress`] in its place.
    CellRef(std::rc::Rc<crate::ccl::nominal::NominalDecl>),

    /// The address of a root cell, applied to `()`: what inference makes of `ref(x)` once it
    /// has typed it. It names the cell by its declaration site rather than by its binder, so a
    /// type that holds it, as a filter's predicate does, stays well scoped outside the cell's
    /// scope. Inlining materializes it as a value of the compiler's `Ref`
    /// ([`crate::ccl::transact_phase::materialize_root_refs`]).
    CellAddress(std::rc::Rc<CellAddress>),
    /// Read the cell at an opaque reference's address in the supplied transaction.
    CellDeref(std::rc::Rc<crate::ccl::nominal::NominalDecl>),
    /// Read committed versions through an address. Each possible target becomes
    /// an ordinary [`Self::History`] read after inlining.
    RefHistory(std::rc::Rc<crate::ccl::nominal::NominalDecl>),
    /// Await the selected address's final value, as [`Self::AwaitFinal`] does for a name.
    RefFinal(std::rc::Rc<crate::ccl::nominal::NominalDecl>),

    /// `copair : (Fun(A, B), Fun(C, D)) → Fun(Variant({.0: A, .1: C}), dedup(B, D))`
    ///
    /// Merges two function-typed (collection) values into a single collection whose
    /// domain is the discriminated union of both input domains and whose codomain is
    /// the deduplicated union of both input codomains.  Lowered from Python `a @ b`.
    Copair,

    /// `final_read : (𝐷 ⇒ 𝑉) ⇒ 𝑉` — the **terminal read** of a mutable variable: its value
    /// at the position its own writers finish, over its sequencing domain 𝐷 (`Txn`, or a
    /// loop's induction domain). [`crate::ccl::transact_phase`] mints it for a surface
    /// [`Self::AwaitFinal`] marker, and [`crate::ccl::mut_elim`] for a loop's trailing read,
    /// each naming the mutable variable's history binding. An inner loop's is one read per
    /// enclosing position.
    ///
    /// It is a *sample* of the carried value rather than a reduction of a stream, so it takes
    /// no seed operand — tick 0 of every store is its keys' seeds. The position comes from
    /// the store's own closure, and it compiles to the `StoreFinalRead` tile operator.
    ///
    /// Minted post-inference, so it carries its own recorded type and has no scheme.
    FinalRead,

    /// `variant_project(c) : Union({cᵢ: Pᵢ}) ⇒ P_c` — the elimination-side dual
    /// of [`crate::ccl::TypedExprNode::VariantCtor`]/`VariantWrap`. Projects the
    /// arm named `c` out of a tagged-union stream, **restricting to the sub-domain
    /// of positions that carry tag `c`** and yielding that arm's inner payload
    /// column.
    ///
    /// Minted by [`crate::ccl::lambda_elim`] when it compiles a scrutinee-`Case`
    /// over a [`crate::ccl::Type::Variant`] to the union-of-tag-restricts
    /// `⧺ᵢ (𝑑 ≫ variant_project(𝑐ᵢ) ≫ (λ 𝑤ᵢ → 𝑒ᵢ))` — a `≫`-chain, not an
    /// application chain: `𝑑` is the eliminated scrutinee *morphism* out of the
    /// enclosing binder, and both of the elements after it are functions of its
    /// output. It is applied as a
    /// compose element consuming the fed scrutinee stream (`input=Some`, like
    /// [`Self::Restrict`]/[`Self::FilterValues`]), so op-conversion reads the
    /// union extents off the fed input's tiling and builds the
    /// [`crate::interpreter::tile_operators::VariantProject`] tile op. The
    /// per-arm sub-streams are re-totaled by a **flat** `UnionOperator` (the
    /// tags partition the domain exhaustively).
    ///
    /// **Restrict and project are one op** because [`crate::interpreter::Tile::Union`]
    /// stores each arm against the rows that carry it (see the tile-op docs), so
    /// reading the arm *is* the restriction; there is no separate boolean
    /// `Restrict` step and no tag-discriminating `Predicate`.
    ///
    /// The projection narrows the domain but preserves keys, so a domain release
    /// forwards to the scrutinee verbatim and it can sit inside an induction
    /// writer body.
    ///
    /// **A tag the scrutinee does not carry is not an error** — it projects empty.
    /// That is what makes a width-subtype scrutinee well-formed here.
    ///
    /// Minted after inference, so it carries no [`crate::ccl::infer::OperatorSchemes`]
    /// scheme: its type `Union ⇒ P_c` is stamped on the node and the post-phase
    /// CHECK-mode `typecheck` trusts it (like [`Self::BeginTxn`]).
    VariantProject(FieldKey),

    /// `variant_wrap(c) : P_c ⇒ Union({cᵢ: Pᵢ})` — the introduction-side dual of
    /// [`Self::VariantProject`]: injects a payload at the arm named `c`,
    /// producing a tagged union value. The **point-free** form of
    /// [`crate::ccl::TypedExprNode::VariantCtor`].
    ///
    /// Minted by [`crate::ccl::lambda_elim`] when a `VariantCtor` appears inside
    /// a lambda body (``λ p → `𝑐ᵢ(eᵢ(p))``): the constructor elaborates to
    /// `eᵢ ≫ variant_wrap(𝑐ᵢ)`, a composable morphism `param_ty ⇒ Union` that can
    /// sit as the RHS of a `≫` — e.g. a writer-decision arm
    /// `filter_values(π̂ᵢ) ≫ eᵢ ≫ variant_wrap(Commit)`. (A genuinely scalar
    /// `VariantCtor` outside any lambda keeps its own node + op-conversion arm.)
    ///
    /// Applied as a compose element consuming the fed payload stream
    /// (`input=Some`, like [`Self::VariantProject`]); op-conversion reads the
    /// union extents off the node's codomain and builds the **existing**
    /// [`crate::interpreter::tile_operators::VariantWrap`] tile, which wraps the
    /// payload stream element-wise (preserving the domain).
    ///
    /// Minted after inference, so it carries no [`crate::ccl::infer::OperatorSchemes`]
    /// scheme: its type `P_c ⇒ Union` is stamped on the node and the post-phase
    /// CHECK-mode `typecheck` trusts it (like [`Self::BeginTxn`]).
    VariantWrap(FieldKey),

    /// `collection_contains : (𝐼 ⤇ 𝐾) ⇒ (𝐾 ⇒ Bool)` — the **characteristic predicate of a
    /// collection's outputs**. Applied to a key morphism it yields the predicate testing
    /// membership in what that morphism produces, which is how a re-keying producer states
    /// its key domain (`src/ccl/design/collections.md`, "The key domain is the key morphism's
    /// image"). Nothing enumerates the set; the image is tested.
    ///
    /// The `⤇` is load-bearing — membership in a collection's outputs is defined only where
    /// the domain is the data. Unlike the other type-carried builtins this one has an
    /// [`crate::ccl::infer::OperatorSchemes`] scheme, `∀ι κ. (ι ⤇ κ) ⇒ (κ ⇒ Bool)`, because
    /// `κ` is shared between the morphism's codomain and the predicate's domain.
    ///
    /// **Never executed.** Membership would be evaluated at a keyed lookup or an `x in s`
    /// filter, neither of which exists. Until then it is a carried refinement term: planning
    /// compiles it to point-free form like any other surviving predicate, but never lowers it
    /// to a `Restrict`, so no `collection_contains` reaches op-conversion as a term. That
    /// holds because nothing reifies it, not because a check rejects one that does.
    CollectionContains,

    /// `lookup? : ((𝑘: 𝐷) ⤇ 𝑉, 𝐾) → Option(𝑉[𝑘 ↦ key])` — the **checked** lookup `c[k]`,
    /// evaluating a finite function at a point not known to be in its domain
    /// (`docs/chl-spec.md`, "3.9 Subscript and attribute access").
    ///
    /// **Not an application**, so the key owes the collection's key *base* and presence is
    /// what the operator decides at runtime (`src/ccl/design/collections.md`,
    /// "The checked lookup `𝑐[𝑘]`"). A dependent codomain answers at the key, its
    /// binder discharging to the key term.
    ///
    /// Applied as a tupled argument, the convention [`Self::Insert`] and
    /// [`Self::GetPrevTxn`] share: `Apply(Tuple([collection, key]), Builtin(LookupChecked))`,
    /// so the read and the write of one keyed access take the same shape. It never carries a
    /// function value, so its point-free form is an ordinary morphism from a zip. A lookup
    /// whose collection does not vary takes the partial application `𝑐 ▷ lookup?` that
    /// `simplify`'s partial-lookup rule mints — the only shape [`Self::Curry`] takes that
    /// op-conversion compiles.
    ///
    /// Typed by a dedicated arm in [`emit_apply`](crate::ccl::infer) rather than by a
    /// scheme, which would have to name the codomain outside the key binder's scope.
    /// Emission computes the discharge and a check reads it back off this operator's
    /// stamped type rather than re-running it: planning point-free-compiles a predicate,
    /// and substituting into a compiled one leaves the `const` carrying the binder at the
    /// binder's type (`Typing::keyed_value_at`).
    LookupChecked,

    /// `insert : (Σ (𝐷 : LosslessSubtypesOf(𝐾)). 𝐷 ⤇ 𝑉, 𝐾, 𝑉) ⇒ (Σ (𝐷 : LosslessSubtypesOf(𝐾)). 𝐷 ⤇ 𝑉)` — the
    /// collection with one key's value replaced, inserting the key where it was
    /// absent. Applied as a tupled argument, the convention [`Self::GetPrevTxn`]
    /// shares: `Apply(Tuple([collection, key, value]), Builtin(Insert))`.
    ///
    /// This is what a keyed write `m[k] := v` denotes; the mutable variable's history stays
    /// `Txn ⇒ Map(𝐾, 𝑉)` under the overwrite law and the value written is the whole
    /// collection.
    ///
    /// The result's key domain is the argument's with `𝐾`'s key adjoined — the same domain
    /// where the key was already present, which is the read-modify-write shape. Both are
    /// members of the same [`TypeKind::LosslessSubtypesOf`](crate::ccl::TypeKind::LosslessSubtypesOf) kind, so the
    /// type above names neither: an abstract map ranges over every key domain over `𝐾`
    /// (`src/ccl/design/collections.md`).
    ///
    /// Mutation lowering emits this builtin after inference with its type on the node.
    /// The post-phase `typecheck` checks that type directly, so the builtin needs no
    /// scheme in [`crate::ccl::infer::OperatorSchemes`].
    Insert,
    /// `remove : (Σ (𝐷 : LosslessSubtypesOf(𝐾)). 𝐷 ⤇ 𝑉, 𝐾) ⇒ (Σ (𝐷 : LosslessSubtypesOf(𝐾)). 𝐷 ⤇ 𝑉)`
    /// — the collection without one key's entry, unchanged where the key was absent. The dual
    /// of [`Self::Insert`], applied the same way to a tupled argument:
    /// `Apply(Tuple([collection, key]), Builtin(Remove))`.
    ///
    /// This is what an entry removal `m.remove(k)` denotes, a
    /// [`crate::ccl::place::WriteKind::Remove`] write whose place ends in the index `k`. The
    /// result's key domain is the argument's without `k`, a member of the same
    /// `LosslessSubtypesOf(𝐾)` kind, so the type names neither.
    ///
    /// Emitted after inference with its type on the node, as [`Self::Insert`] is, and needs no
    /// scheme.
    Remove,
    /// Apply the ordered, guarded places to the input snapshot. A transaction
    /// decision carries this one typed expression until executable lowering.
    PlaceWrites,
    /// ``variant_is(c) : Union({cᵢ: Pᵢ}) ⇒ Bool`` — whether a union value carries
    /// the arm named `c`. **Total** where [`Self::VariantProject`] restricts:
    /// every position of the scrutinee's domain gets an answer, `true` on the
    /// rows the arm holds and `false` on the rest.
    ///
    /// Reading an arm *is* the tag restriction, so a `match` compiled as a
    /// fan-out of projections needs no predicate — but an induction writer
    /// decision selects on a predicate over its whole driver domain: its commit
    /// selector is a disjunction of the arms' guards, and each guard is
    /// complemented against the ones before it into a first-match predicate. A
    /// projection restricts that domain rather than answering over it, so it
    /// cannot stand there. A total boolean test answers every position, so a
    /// `match` in a for-loop body dispatches on `variant_is` guards and rides
    /// the same first-match `Case` machinery an `if` chain does.
    ///
    /// **A tag the scrutinee does not carry is not an error** — it answers `false`
    /// everywhere, matching [`Self::VariantProject`]'s empty projection.
    ///
    /// Minted after inference, so it carries no [`crate::ccl::infer::OperatorSchemes`]
    /// scheme: its type `Union ⇒ Bool` is stamped on the node and the post-phase
    /// CHECK-mode `typecheck` trusts it (like [`Self::VariantProject`]).
    VariantIs(FieldKey),

    /// `reading(i) : 𝐴 ⇒ 𝑉` — the reading `i` at the position its argument holds
    /// (`docs/chl-spec.md`, "Inputs from outside the program"): the run records one value per
    /// position, and returns it wherever the argument holds that position again.
    ///
    /// Minted by `ObserveWorld` elimination, applied to the positions of the loops around a
    /// [`TypedExprNode::Reading`] (`src/ccl/design/ir.md`, "Readings"). Its type is stamped on
    /// the node, as [`Self::VariantIs`]'s is.
    ///
    /// [`TypedExprNode::Reading`]: crate::ccl::TypedExprNode::Reading
    Reading(Reading),
    /// `ctor_is(N::c) : N(𝑃…) ⇒ Bool` — whether a value of the nominal type `N` was built by
    /// its constructor `c`. The refinement encoding reads it as a comparison of the value's
    /// constructor tag (`src/ccl/infer/solver/smt.rs`, "Nominal values").
    ///
    /// **Never executed.** It appears only in refinement predicates: the one a constructor
    /// states of the value it builds ([`crate::ccl::nominal::ctor_refinements`]), and those
    /// whose `.is_none()` resolves to `Option`'s reading of it.
    CtorIs(CtorRef),
    /// `ctor_payload(N::c) : N(𝑃…) ⇒ 𝑃ᶜ` — the payload of a value of `N` built by `c`, the
    /// argument the constructor took. It states nothing of a value another constructor built.
    ///
    /// **Never executed**, for the reason [`Self::CtorIs`] is not.
    CtorPayload(CtorRef),
    /// `primitive(p) : 𝐴 ⇒ 𝐵` — the scalar function `p` that a std module's `@Builtin def` with
    /// parameters runs (`docs/chl-spec.md`, "9.16 The std root"). `𝐴` is the declared type of the
    /// definition's one parameter, or the tuple of its parameters' declared types, and `𝐵` its
    /// declared result type, refinements included. Lowering stamps that type on the node and
    /// applies the node to the parameters as the definition's body. It checks the types under any
    /// refinement against [`crate::primitive::Signature`], which supplies no type.
    Primitive(crate::primitive::Primitive),
}

/// A constructor of a nominal type, as [`Builtin::CtorIs`] and [`Builtin::CtorPayload`] name
/// it.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CtorRef {
    pub decl: std::rc::Rc<crate::ccl::nominal::NominalDecl>,
    pub ctor: SmolStr,
}

impl PartialOrd for CtorRef {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for CtorRef {
    /// Structural term order, not the order of values built by the constructors.
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.decl
            .term_order(&other.decl)
            .then_with(|| self.ctor.cmp(&other.ctor))
    }
}

impl CtorRef {
    /// The constructor's position in its declaration: the value of the constructor tag the
    /// refinement encoding gives a value it built.
    pub fn index(&self) -> usize {
        self.decl.ctor_index(&self.ctor).unwrap_or_else(|| {
            panic!(
                "`{}` declares no constructor `{}`",
                self.decl.name, self.ctor
            )
        })
    }
}

/// One reading: which kind, and the site of the call
/// (`docs/chl-spec.md`, "Inputs from outside the program"; `src/ccl/design/sites.md`).
///
/// The site is the call's place, reached through each call of a function inlining copied it
/// through, outermost first. A pass that copies a term copies the site with it, so every copy of
/// one evaluation is one reading, and two calls are two. Equality includes the site, so two
/// calls are unequal terms (`src/ccl/design/ir.md`, "Readings").
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Reading {
    pub kind: ReadingKind,
    pub site: std::rc::Rc<crate::ccl::site::Site>,
}

impl Reading {
    /// This reading reached through the call `call`, which inlining replaced by the body
    /// holding it.
    pub fn through(&mut self, call: &crate::ccl::site::Site) {
        self.site = self.site.through(call);
    }
}

/// What a `@Builtin` std function whose value comes from outside the program reads: a reading
/// (`docs/chl-spec.md`, "Inputs from outside the program"). The compiler supplies the function's
/// body by its path (`docs/chl-spec.md`, "9.16 The std root").
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ReadingKind {
    /// `std::time::clock()`: the runtime's clock, in nanoseconds since the Unix epoch.
    Clock,
    /// `std::random::next()`: a random `Int`.
    Random,
}

impl ReadingKind {
    /// Every kind of reading.
    pub const ALL: [ReadingKind; 2] = [ReadingKind::Clock, ReadingKind::Random];

    /// The std module and the name of the `@Builtin` function whose body this reading is.
    pub fn declared_at(self) -> (&'static str, &'static str) {
        match self {
            ReadingKind::Clock => ("std::time", "clock"),
            ReadingKind::Random => ("std::random", "next"),
        }
    }

    /// The reading the `@Builtin` function `name` of the std module `module` takes, if any.
    pub fn supplied_by(module: &str, name: &str) -> Option<ReadingKind> {
        Self::ALL
            .into_iter()
            .find(|k| k.declared_at() == (module, name))
    }
}

impl fmt::Display for ReadingKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (module, name) = self.declared_at();
        write!(f, "{module}::{name}")
    }
}

/// A root cell's address ([`Builtin::CellAddress`]).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CellAddress {
    /// The compiler-supplied `Ref` ([`crate::ccl::nominal::NominalDecl::reference`]).
    pub decl: std::rc::Rc<crate::ccl::nominal::NominalDecl>,
    /// The tag of the cell's declaration site, which the reference's address type carries.
    pub site: Label,
    /// The cell's name as written, for display: `ref(x)`.
    pub cell: SmolStr,
}

impl Builtin {
    pub(crate) fn takes_cell_name(&self) -> bool {
        self.observes_cell() || matches!(self, Self::CellRef(_))
    }

    /// An observation consumes the place itself outside a transaction snapshot.
    pub(crate) fn observes_cell(&self) -> bool {
        matches!(
            self,
            Self::AwaitFinal | Self::History | Self::EditHistory(..) | Self::MapTransitions
        )
    }

    /// Stable, source-style display name for this built-in, used by
    /// [`crate::ccl::symbolic`] and the pretty-printer when rendering
    /// applied primitives.
    pub fn name(&self) -> &'static str {
        match self {
            Self::Id => "id",
            Self::Box => "box",
            Self::Unbox => "unbox",
            Self::EmptyMap => "empty_map",
            Self::Curry => "curry",
            Self::CurryOver => "curry_over",
            Self::StrengthOver => "strength_over",
            Self::Const => "const",
            Self::Zip => "zip",
            Self::Apply => "apply",
            Self::Map => "map",
            Self::MapDomain => "map_domain",
            Self::Compose => "compose",
            Self::Converse => "converse",
            Self::Uncurry(_) => "uncurry",
            Self::Restrict => "restrict",
            Self::Iterate => "iterate",
            Self::PermuteDomain => "permute_domain",
            Self::FlattenDomain => "flatten_domain",
            Self::BinOp(op) => op.fn_name(),
            Self::Neg => "neg",
            Self::NotFn => "not_fn",
            Self::FilterValues => "filter_values",
            Self::Sum => "sum",
            Self::Max => "max",
            Self::Min => "min",
            Self::Drain => "drain",
            Self::Sole => "sole",
            Self::FinalOrDefault => "final_or_default",
            Self::GetPrevSeq => "get_prev_seq",
            Self::GetPrevTxn => "get_prev_txn",
            Self::PlaceWrites => "place_writes",
            Self::BeginTxn { .. } => "begin",
            Self::AwaitFinal => "await_final",
            Self::History => "history",
            Self::HistoryRead => "history_read",
            Self::EditHistory(..) => "edit_history",
            Self::EditHistoryRead(_) => "edit_history_read",
            Self::ViewChanges => "view_changes",
            Self::MapTransitions => "map_transitions",
            Self::MapTransitionsRead => "map_transitions_read",
            Self::TxnOrigin => "txn_origin",
            Self::CellRef(_) | Self::CellAddress(_) => "ref",
            Self::CellDeref(_) => "deref",
            Self::RefHistory(_) => "history",
            Self::RefFinal(_) => "await_final",
            Self::Copair => "copair",
            Self::FinalRead => "final_read",
            // The arm index is rendered by `symbolic` (a `&'static str` cannot
            // carry it); this bare name is the fallback for other callers.
            Self::VariantProject(_) => "variant_project",
            Self::VariantWrap(_) => "variant_wrap",
            Self::CollectionContains => "collection_contains",
            Self::LookupChecked => "lookup?",
            Self::Insert => "insert",
            Self::Remove => "remove",
            Self::VariantIs(_) => "variant_is",
            Self::Reading(_) => "reading",
            Self::CtorIs(_) => "ctor_is",
            Self::CtorPayload(_) => "ctor_payload",
            Self::Primitive(p) => p.declared_at().1,
        }
    }

    /// Built-in name for a unary [`UnaryOpKind`].
    /// A `^` sibling takes its operator's: the refinement it states is on the node's type.
    pub fn for_unaryop(op: UnaryOpKind) -> Self {
        match op.unrefined() {
            UnaryOpKind::Neg => Self::Neg,
            UnaryOpKind::Not | UnaryOpKind::NotRefined => Self::NotFn,
        }
    }

    /// Built-in name for an [`AggregateKind`].
    pub fn for_aggregate(kind: AggregateKind) -> Self {
        match kind {
            AggregateKind::Sum => Self::Sum,
            AggregateKind::Max => Self::Max,
            AggregateKind::Min => Self::Min,
            AggregateKind::Drain => Self::Drain,
            AggregateKind::Sole => Self::Sole,
        }
    }

    /// The aggregate this builtin folds with, or `None` for a builtin that is not one
    /// — a total inverse of [`for_aggregate`](Self::for_aggregate).
    ///
    /// The single reader of which builtins are aggregates: op-conversion dispatches its
    /// `Aggregation` arms on it, and [`iterates_arg`](Self::iterates_arg) derives the
    /// aggregate half of the input-internalising group from it. A hand-maintained second
    /// list is what let `Sole` fall out of that group.
    pub fn as_aggregate(&self) -> Option<AggregateKind> {
        Some(match self {
            Self::Sum => AggregateKind::Sum,
            Self::Max => AggregateKind::Max,
            Self::Min => AggregateKind::Min,
            Self::Drain => AggregateKind::Drain,
            Self::Sole => AggregateKind::Sole,
            _ => return None,
        })
    }

    /// Op-conversion's `Apply { argument, function: Builtin(self) }` arm
    /// compiles `argument` (or, for tuple-shaped arguments, its
    /// iteration-source sub-parts) with `input=None`, treating it as a
    /// function-typed iteration source.  This is op-conversion's
    /// "input-internalising" group.
    ///
    /// Consulted by two helpers in [`crate::ccl::planning`]:
    ///
    /// - `is_internalising_builtin_function` — at `Apply { function }`
    ///   positions during the iteration-site walk, decides which
    ///   builtins' arguments to wrap with `iterate(_)`.  `Copair`
    ///   and `FinalOrDefault` are in this list because they self-iterate
    ///   from sub-parts of their tuple argument, but the walk's
    ///   per-shape match arms handle them before the catch-all that
    ///   consults this method — so the per-element wrapping fires first
    ///   and the catch-all is never reached for them.
    /// - `is_iteration_bearing` — at chain heads, decides which builtins
    ///   already provide their own iteration (and so should not be
    ///   wrapped with another `iterate(_)`).  Scalar-result builtins
    ///   (every aggregate, and `FinalOrDefault`) are in the group too;
    ///   the caller's `expr.ty.domain()` check filters them out at chain
    ///   heads independently.
    ///
    /// `Iterate` is NOT in this list — it is an iteration source, but
    /// it does not iterate *from* its argument (the argument is the
    /// predicate, threaded with `input=Some`).  `is_iteration_bearing`
    /// handles `Iterate` separately.  `Restrict` is also excluded: it
    /// threads its input through to the predicate (`input=Some`),
    /// neither iterating from arg nor providing its own iteration.
    ///
    /// Keep in sync with the corresponding arms in operator_conversion.rs.
    pub fn iterates_arg(self) -> bool {
        // Every aggregate folds a function-typed input to a scalar, so every aggregate
        // internalises its input. Deriving that half of the group from
        // [`as_aggregate`](Self::as_aggregate) keeps a newly added `AggregateKind` in it
        // by construction, rather than depending on two lists staying in agreement.
        self.as_aggregate().is_some()
            || matches!(
                self,
                Self::Converse
                    | Self::MapDomain
                    | Self::Uncurry(_)
                    | Self::PermuteDomain
                    | Self::FlattenDomain
                    | Self::Copair
                    // `GetPrevSeq`/`GetPrevTxn` share `FinalOrDefault`'s
                    // classification (a scalar-result builtin over a tuple whose
                    // stream sub-part self-iterates), but op-conversion never sees
                    // them: letrec pattern recognition consumes them first, and the
                    // op-conv arm errors deliberately (see the variant docs).
                    | Self::FinalOrDefault
                    | Self::GetPrevSeq
                    | Self::GetPrevTxn
            )
    }
}

impl From<BinOpKind> for Builtin {
    fn from(op: BinOpKind) -> Self {
        Self::BinOp(op)
    }
}

impl fmt::Display for Builtin {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// The key identifying which field a [`TypedExprNode::Proj`](crate::ccl::TypedExprNode::Proj) projects.
///
/// Supports both positional tuple fields (`.0`, `.1`, …) and named record
/// fields (`.name`).
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ProjKey {
    /// Integer-indexed tuple projection: `.0`, `.1`, …
    Index(usize),
    /// Named record-field projection: `.fieldname`.
    Field(Label),
}

impl ProjKey {
    /// The field a value's runtime record holds this component under: a record field's
    /// [`Label::runtime_key`], or `_i` for tuple position `i`.
    pub fn runtime_key(&self) -> SmolStr {
        match self {
            ProjKey::Index(i) => smol_str::format_smolstr!("_{i}"),
            ProjKey::Field(label) => label.runtime_key(),
        }
    }

    /// The position in a tuple, including the tuple field spelling `_0`, `_1`, etc.
    pub(crate) fn tuple_index(&self) -> Option<usize> {
        match self {
            ProjKey::Index(i) => Some(*i),
            ProjKey::Field(name) => name.name().strip_prefix('_')?.parse().ok(),
        }
    }
}

/// Renders bare — `0`, `name` — with the leading dot supplied by the caller, the
/// convention [`FieldKey`](crate::ccl::ty::FieldKey) follows for the dual keys of
/// a sum.
impl fmt::Display for ProjKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ProjKey::Index(n) => write!(f, "{n}"),
            ProjKey::Field(name) => write!(f, "{name}"),
        }
    }
}

/// Renders the paths of a [`TypedExprNode::Source`](crate::ccl::TypedExprNode::Source) as its
/// second argument: a path is its keys joined by `.`, and the argument is the path itself for
/// one path, or the list for several: `1`, `1.0`, `[0, 2]`.
pub fn source_projection_label(paths: &[Vec<ProjKey>]) -> String {
    let path = |keys: &Vec<ProjKey>| {
        keys.iter()
            .map(ProjKey::to_string)
            .collect::<Vec<_>>()
            .join(".")
    };
    match paths {
        [only] => path(only),
        paths => format!(
            "[{}]",
            paths.iter().map(path).collect::<Vec<_>>().join(", ")
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `from_keyword` is a total inverse of `keyword` over every variant — the
    /// law that lets the reader and all writer sites share one spelling table.
    #[test]
    fn base_type_keyword_round_trips() {
        for b in [
            BaseType::Int,
            BaseType::String,
            BaseType::Bool,
            BaseType::Unit,
        ] {
            assert_eq!(BaseType::from_keyword(b.keyword()), Some(b));
        }
        assert_eq!(BaseType::from_keyword("List"), None);
    }

    /// `as_aggregate` is a total inverse of `for_aggregate`, and every aggregate
    /// internalises its input — the two laws that make one mapping serve op-conversion's
    /// dispatch and the iteration-site walk's policy.
    #[test]
    fn aggregate_builtins_round_trip_and_internalise_their_input() {
        for kind in [
            AggregateKind::Sum,
            AggregateKind::Max,
            AggregateKind::Drain,
            AggregateKind::Sole,
        ] {
            let builtin = Builtin::for_aggregate(kind);
            assert_eq!(builtin.as_aggregate(), Some(kind));
            assert!(
                builtin.clone().iterates_arg(),
                "aggregate `{builtin}` folds a function-typed input, so it internalises it"
            );
        }
        assert_eq!(Builtin::Converse.as_aggregate(), None);
    }
}
