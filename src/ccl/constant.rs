//! Link-time constants (`docs/chl-spec.md`, "9.19 Constants").
//!
//! A `const` parameter is a [`ConstParam`], and the value a run passes it is a
//! [`ConstTerm`] over the `const` parameters of the module that writes the `run`. Linking
//! substitutes each of those in turn, from the root down, so every term a program holds
//! once linked is a value. A nominal type that reaches a `const` parameter records the term
//! among its implicit arguments, and two instances are one type when their terms are equal
//! (`docs/chl-spec.md`, "Nominal type identity").
//!
//! A term is kept in normal form: an operation whose operands are all values is replaced by
//! the value it computes. What is left is an operation over a parameter, which a module
//! checked alone compares as written, so `r` and `r + 0` are two arguments.
//!
//! A call whose arguments are all values is the value its function computes on them. Any other
//! call stays a call ([`ConstTerm::Call`]) that shares its function's body. Inlining that body
//! with each parameter replaced by its argument's term would copy the argument once per read,
//! so `f(f(x))` over `f(x) = x + x` would hold `x` four times and each level of such
//! definitions would square the term.

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::rc::Rc;

use smol_str::SmolStr;

use crate::ccl::nominal::NominalDecl;
use crate::ccl::{
    ArithmeticKind, BinOpKind, CompareKind, CtorRef, Label, Lit, LogicKind, ProjKey, TypeParam,
    TypeParamId,
};
use crate::primitive::{Primitive, ResultType, ScalarResult, ScalarValue};

/// A `const` value parameter of a module (`docs/chl-spec.md`, "9.4 Parameters").
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct ConstParam {
    /// Tells apart the parameters of two modules that share a spelling. Drawn from the
    /// [`TypeParam`] counter, so it is distinct from every type parameter's id too.
    pub id: TypeParamId,
    /// The parameter's name, for display.
    pub spelling: SmolStr,
}

impl ConstParam {
    /// A new parameter spelled `spelling`, equal to no other.
    pub(crate) fn declared(spelling: impl Into<SmolStr>) -> ConstParam {
        let spelling = spelling.into();
        ConstParam {
            id: TypeParam::declared(spelling.clone()).id,
            spelling,
        }
    }
}

/// A constant, as a term over `const` parameters, in normal form.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum ConstTerm {
    Lit(Lit),
    Param(ConstParam),
    /// A pure primitive over constant arguments.
    Primitive(ConstPrimitive, Vec<ConstTerm>),
    /// A nominal constructor of a known declaration, with its arguments in declaration order.
    Constructor(CtorRef, Vec<ConstTerm>),
    Tuple(Vec<ConstTerm>),
    /// A record, its fields in label order.
    Record(Vec<(Label, ConstTerm)>),
    List(Vec<ConstTerm>),
    BinOp(BinOpKind, Box<ConstTerm>, Box<ConstTerm>),
    Neg(Box<ConstTerm>),
    Not(Box<ConstTerm>),
    /// `then if cond else otherwise`, as `If(cond, then, otherwise)`.
    If(Box<ConstTerm>, Box<ConstTerm>, Box<ConstTerm>),
    /// A tuple's position or a record's field, `t.0` or `r.f`.
    Field(Box<ConstTerm>, ProjKey),
    /// A list's element, `xs[i]!`.
    Element(Box<ConstTerm>, Box<ConstTerm>),
    /// A call of `function`, which the program writes as `name`, at arguments not all values.
    Call {
        name: SmolStr,
        function: Rc<ConstFunction>,
        args: Vec<ConstTerm>,
    },
}

/// A primitive's operation and the constructors that represent its optional result.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct ConstPrimitive {
    operation: Primitive,
    option: Option<Rc<(CtorRef, CtorRef)>>,
}

impl ConstPrimitive {
    /// Bind the primitive's nominal result to the declaration reached by its module.
    pub(crate) fn new(operation: Primitive, option: Option<Rc<NominalDecl>>) -> Option<Self> {
        let option = match operation.signature().result {
            ResultType::Base(_) => None,
            ResultType::Option(_) => {
                let decl = option?;
                debug_assert!(decl.is_option());
                let ctor = |name: &str| CtorRef {
                    decl: Rc::clone(&decl),
                    ctor: name.into(),
                };
                Some(Rc::new((
                    ctor(crate::ccl::V_NONE.name()),
                    ctor(crate::ccl::V_SOME.name()),
                )))
            }
        };
        Some(Self { operation, option })
    }

    pub(crate) fn operation(&self) -> Primitive {
        self.operation
    }

    fn evaluate(
        &self,
        values: &[ScalarValue],
    ) -> Result<ConstTerm, crate::constant_eval::ConstEvalError> {
        let literal = |value| {
            ConstTerm::Lit(match value {
                ScalarValue::Int(n) => Lit::Int(n),
                ScalarValue::Bool(b) => Lit::Bool(b),
                ScalarValue::String(s) => Lit::String(s),
            })
        };
        Ok(match self.operation.evaluate(values)? {
            ScalarResult::Base(value) => literal(value),
            ScalarResult::Option(value) => {
                let (none, some) = self
                    .option
                    .as_deref()
                    .expect("an optional result has constructors");
                match value {
                    Some(value) => ConstTerm::Constructor(some.clone(), vec![literal(value)]),
                    None => ConstTerm::Constructor(none.clone(), Vec::new()),
                }
            }
        })
    }
}

/// A function that may be called in a constant (`docs/chl-spec.md`, "9.19 Constants"): its
/// body, as a term over its parameters and the `const` parameters of its module. A call at
/// values is the body with each parameter replaced by its argument; any other call stays a
/// [`ConstTerm::Call`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct ConstFunction {
    pub params: Vec<ConstParam>,
    pub body: ConstTerm,
}

impl ConstFunction {
    /// The term a call with `args`, one per parameter, computes.
    pub(crate) fn applied(&self, args: Vec<ConstTerm>) -> Result<ConstTerm, NoValue> {
        debug_assert_eq!(
            args.len(),
            self.params.len(),
            "a call passes each parameter"
        );
        let values = self.params.iter().map(|p| p.id).zip(args).collect();
        self.body.substituted(&values)
    }

    /// The function with each `const` parameter of its module that `values` maps replaced
    /// by its term, as [`ConstTerm::substituted`] does.
    pub(crate) fn substituted(
        &self,
        values: &HashMap<TypeParamId, ConstTerm>,
    ) -> Result<ConstFunction, NoValue> {
        Ok(ConstFunction {
            params: self.params.clone(),
            body: self.body.substituted(values)?,
        })
    }
}

/// Why a constant has no value: an operation the runtime gives no result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct NoValue(pub String);

impl ConstTerm {
    /// Whether the term is a value: it reads no parameter.
    pub(crate) fn is_value(&self) -> bool {
        match self {
            ConstTerm::Lit(_) => true,
            ConstTerm::Tuple(items) | ConstTerm::List(items) | ConstTerm::Constructor(_, items) => {
                items.iter().all(Self::is_value)
            }
            ConstTerm::Record(fields) => fields.iter().all(|(_, t)| t.is_value()),
            _ => false,
        }
    }

    /// The parameters the term reads, each once, in the order it reads them. A call reads its
    /// arguments' parameters and the `const` parameters its function's body reads.
    pub(crate) fn params(&self) -> Vec<&ConstParam> {
        /// `term`'s parameters other than `own`, the parameters of the function whose body
        /// `term` is. A function's body is walked once, however many calls reach it.
        fn go<'a>(
            term: &'a ConstTerm,
            own: &[ConstParam],
            out: &mut Vec<&'a ConstParam>,
            walked: &mut HashSet<*const ConstFunction>,
        ) {
            match term {
                ConstTerm::Lit(_) => {}
                ConstTerm::Param(p) => {
                    if !own.contains(p) && !out.contains(&p) {
                        out.push(p);
                    }
                }
                ConstTerm::Tuple(items)
                | ConstTerm::List(items)
                | ConstTerm::Primitive(_, items)
                | ConstTerm::Constructor(_, items) => {
                    items.iter().for_each(|t| go(t, own, out, walked));
                }
                ConstTerm::Record(fields) => {
                    fields.iter().for_each(|(_, t)| go(t, own, out, walked));
                }
                ConstTerm::BinOp(_, l, r) | ConstTerm::Element(l, r) => {
                    go(l, own, out, walked);
                    go(r, own, out, walked);
                }
                ConstTerm::Neg(t) | ConstTerm::Not(t) | ConstTerm::Field(t, _) => {
                    go(t, own, out, walked);
                }
                ConstTerm::If(c, t, e) => {
                    go(c, own, out, walked);
                    go(t, own, out, walked);
                    go(e, own, out, walked);
                }
                ConstTerm::Call { function, args, .. } => {
                    args.iter().for_each(|t| go(t, own, out, walked));
                    if walked.insert(Rc::as_ptr(function)) {
                        go(&function.body, &function.params, out, walked);
                    }
                }
            }
        }
        let mut out = Vec::new();
        go(self, &[], &mut out, &mut HashSet::new());
        out
    }

    /// The term with each call replaced by its function's body over its arguments, as a
    /// consumer that has no call reads it.
    ///
    /// # Errors
    ///
    /// An operation over values the inlined body computes that has no result.
    pub(crate) fn inlined(&self) -> Result<Self, NoValue> {
        let ConstTerm::Call { function, args, .. } = self else {
            return self.mapped(&mut |t| t.inlined());
        };
        let args = args
            .iter()
            .map(ConstTerm::inlined)
            .collect::<Result<Vec<_>, _>>()?;
        let values = function.params.iter().map(|p| p.id).zip(args).collect();
        function.body.inlined()?.substituted(&values)
    }

    /// The term with `f` applied to each immediate subterm, in normal form. A call's function
    /// is not a subterm.
    fn mapped(
        &self,
        f: &mut dyn FnMut(&ConstTerm) -> Result<Self, NoValue>,
    ) -> Result<Self, NoValue> {
        let mut boxed = |t: &ConstTerm| f(t).map(Box::new);
        let term = match self {
            ConstTerm::Lit(_) | ConstTerm::Param(_) => {
                return Ok(self.clone());
            }
            ConstTerm::Primitive(p, args) => ConstTerm::Primitive(
                p.clone(),
                args.iter().map(&mut *f).collect::<Result<_, _>>()?,
            ),
            ConstTerm::Constructor(ctor, args) => ConstTerm::Constructor(
                ctor.clone(),
                args.iter().map(&mut *f).collect::<Result<_, _>>()?,
            ),
            ConstTerm::Tuple(items) => {
                ConstTerm::Tuple(items.iter().map(&mut *f).collect::<Result<_, _>>()?)
            }
            ConstTerm::List(items) => {
                ConstTerm::List(items.iter().map(&mut *f).collect::<Result<_, _>>()?)
            }
            ConstTerm::Record(fields) => ConstTerm::Record(
                fields
                    .iter()
                    .map(|(l, t)| Ok((l.clone(), f(t)?)))
                    .collect::<Result<_, _>>()?,
            ),
            ConstTerm::BinOp(op, l, r) => ConstTerm::BinOp(*op, boxed(l)?, boxed(r)?),
            ConstTerm::Neg(t) => ConstTerm::Neg(boxed(t)?),
            ConstTerm::Not(t) => ConstTerm::Not(boxed(t)?),
            ConstTerm::If(c, t, e) => ConstTerm::If(boxed(c)?, boxed(t)?, boxed(e)?),
            ConstTerm::Field(t, k) => ConstTerm::Field(boxed(t)?, k.clone()),
            ConstTerm::Element(t, i) => ConstTerm::Element(boxed(t)?, boxed(i)?),
            ConstTerm::Call {
                name,
                function,
                args,
            } => ConstTerm::Call {
                name: name.clone(),
                function: Rc::clone(function),
                args: args.iter().map(&mut *f).collect::<Result<_, _>>()?,
            },
        };
        term.normalized()
    }

    /// The term with each parameter `values` maps replaced by its term, in normal form. As
    /// the runtime does, a decided condition leaves the other arm unread, and so does an
    /// operand of `and` or `or` that decides the answer.
    pub(crate) fn substituted(
        &self,
        values: &HashMap<TypeParamId, ConstTerm>,
    ) -> Result<Self, NoValue> {
        let sub = |t: &ConstTerm| t.substituted(values);
        let boxed = |t: &ConstTerm| sub(t).map(Box::new);
        let term = match self {
            ConstTerm::If(c, t, e) => match sub(c)? {
                ConstTerm::Lit(Lit::Bool(true)) => return sub(t),
                ConstTerm::Lit(Lit::Bool(false)) => return sub(e),
                c => ConstTerm::If(Box::new(c), boxed(t)?, boxed(e)?),
            },
            ConstTerm::BinOp(
                op @ BinOpKind::BoolLogic(kind @ (LogicKind::And | LogicKind::Or)),
                l,
                r,
            ) => {
                let l = sub(l)?;
                if l == ConstTerm::Lit(Lit::Bool(*kind == LogicKind::Or)) {
                    return Ok(l);
                }
                ConstTerm::BinOp(*op, Box::new(l), boxed(r)?)
            }
            ConstTerm::Lit(_) => return Ok(self.clone()),
            ConstTerm::Primitive(p, args) => {
                ConstTerm::Primitive(p.clone(), args.iter().map(sub).collect::<Result<_, _>>()?)
            }
            ConstTerm::Param(p) => match values.get(&p.id) {
                Some(term) => return Ok(term.clone()),
                None => return Ok(self.clone()),
            },
            ConstTerm::Constructor(ctor, args) => ConstTerm::Constructor(
                ctor.clone(),
                args.iter().map(sub).collect::<Result<_, _>>()?,
            ),
            ConstTerm::Tuple(items) => {
                ConstTerm::Tuple(items.iter().map(sub).collect::<Result<_, _>>()?)
            }
            ConstTerm::List(items) => {
                ConstTerm::List(items.iter().map(sub).collect::<Result<_, _>>()?)
            }
            ConstTerm::Record(fields) => ConstTerm::Record(
                fields
                    .iter()
                    .map(|(l, t)| Ok((l.clone(), sub(t)?)))
                    .collect::<Result<_, _>>()?,
            ),
            ConstTerm::BinOp(op, l, r) => ConstTerm::BinOp(*op, boxed(l)?, boxed(r)?),
            ConstTerm::Neg(t) => ConstTerm::Neg(boxed(t)?),
            ConstTerm::Not(t) => ConstTerm::Not(boxed(t)?),
            ConstTerm::Field(t, f) => ConstTerm::Field(boxed(t)?, f.clone()),
            ConstTerm::Element(t, i) => ConstTerm::Element(boxed(t)?, boxed(i)?),
            // The function's body is replaced too where it reads a parameter `values` maps: a
            // `const` parameter of its module, never the caller's own.
            ConstTerm::Call {
                name,
                function,
                args,
            } => {
                let reads = function.body.params();
                let function = if reads
                    .iter()
                    .any(|p| !function.params.contains(p) && values.contains_key(&p.id))
                {
                    Rc::new(function.substituted(values)?)
                } else {
                    Rc::clone(function)
                };
                ConstTerm::Call {
                    name: name.clone(),
                    function,
                    args: args.iter().map(sub).collect::<Result<_, _>>()?,
                }
            }
        };
        term.normalized()
    }

    /// The term with each operation over values replaced by the value it computes. The
    /// operands are already in normal form.
    ///
    /// # Errors
    ///
    /// An operation over values that has no result: a division by zero, a missing field, an
    /// index past the end, or an index into a tuple; or one whose result is larger than the
    /// compiler builds ([`binop`]).
    pub(crate) fn normalized(self) -> Result<Self, NoValue> {
        match self {
            ConstTerm::BinOp(op, l, r) => match (&*l, &*r) {
                (ConstTerm::Lit(a), ConstTerm::Lit(b)) => binop(op, a, b).map(ConstTerm::Lit),
                (a, b) if a.is_value() && b.is_value() && is_equality(op) => {
                    let equal = a == b;
                    let answer =
                        matches!(op.unrefined(), BinOpKind::Compare(CompareKind::Equals)) == equal;
                    Ok(ConstTerm::Lit(Lit::Bool(answer)))
                }
                _ => Ok(ConstTerm::BinOp(op, l, r)),
            },
            ConstTerm::Neg(t) => match *t {
                ConstTerm::Lit(Lit::Int(n)) => Ok(ConstTerm::Lit(Lit::Int(-n))),
                t => Ok(ConstTerm::Neg(Box::new(t))),
            },
            ConstTerm::Not(t) => match *t {
                ConstTerm::Lit(Lit::Bool(b)) => Ok(ConstTerm::Lit(Lit::Bool(!b))),
                t => Ok(ConstTerm::Not(Box::new(t))),
            },
            ConstTerm::If(c, t, e) => match *c {
                ConstTerm::Lit(Lit::Bool(true)) => Ok(*t),
                ConstTerm::Lit(Lit::Bool(false)) => Ok(*e),
                c => Ok(ConstTerm::If(Box::new(c), t, e)),
            },
            ConstTerm::Field(t, key) => match (*t, key) {
                (ConstTerm::Record(fields), ProjKey::Field(f)) => fields
                    .into_iter()
                    .find(|(l, _)| *l == f)
                    .map(|(_, t)| t)
                    .ok_or_else(|| NoValue(format!("the record has no field `{}`", f.name()))),
                (ConstTerm::Tuple(items), ProjKey::Index(i)) => {
                    let len = items.len();
                    items.into_iter().nth(i).ok_or_else(|| {
                        NoValue(format!("position {i} is past the end of {len} components"))
                    })
                }
                (t, key) => Ok(ConstTerm::Field(Box::new(t), key)),
            },
            ConstTerm::Element(t, i) => match (*t, *i) {
                (ConstTerm::List(items), ConstTerm::Lit(Lit::Int(i))) => {
                    let len = items.len();
                    i.to_u64()
                        .and_then(|i| usize::try_from(i).ok())
                        .and_then(|i| items.into_iter().nth(i))
                        .ok_or_else(|| {
                            NoValue(format!("index {i} is past the end of {len} elements"))
                        })
                }
                // A tuple is read by position with `t.0` (`Field`), never by `[i]!`, which the
                // rest of the language refuses on a tuple too.
                (ConstTerm::Tuple(_), i) => Err(NoValue(format!(
                    "a tuple has no `[{i}]!`; read a tuple's position with `.0`, `.1`, …"
                ))),
                (t, i) => Ok(ConstTerm::Element(Box::new(t), Box::new(i))),
            },
            ConstTerm::Primitive(p, args) if args.iter().all(Self::is_value) => {
                let values = args
                    .iter()
                    .map(|arg| match arg {
                        ConstTerm::Lit(Lit::Int(n)) => Some(ScalarValue::Int(n.clone())),
                        ConstTerm::Lit(Lit::Bool(b)) => Some(ScalarValue::Bool(*b)),
                        ConstTerm::Lit(Lit::String(s)) => Some(ScalarValue::String(s.clone())),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>();
                values
                    .ok_or(crate::constant_eval::ConstEvalError::Undefined)
                    .and_then(|values| p.evaluate(&values))
                    .map_err(|reason| {
                        NoValue(format!(
                            "`{}` {} at these arguments",
                            p.operation().spelling(),
                            reason.explanation(),
                        ))
                    })
            }
            ConstTerm::Call { function, args, .. } if args.iter().all(Self::is_value) => {
                function.applied(args)
            }
            term => Ok(term),
        }
    }
}

/// Whether `op` is `==` or `!=`, which compare compound values too.
fn is_equality(op: BinOpKind) -> bool {
    matches!(
        op.unrefined(),
        BinOpKind::Compare(CompareKind::Equals | CompareKind::NotEquals)
    )
}

/// An optional fold for callers that can leave the computation in place.
pub(crate) fn fold_binop(op: BinOpKind, a: &Lit, b: &Lit) -> Option<Lit> {
    evaluate_binop(op, a, b).ok()
}

fn evaluate_binop(
    op: BinOpKind,
    a: &Lit,
    b: &Lit,
) -> Result<Lit, crate::constant_eval::ConstEvalError> {
    let op = match (op.unrefined(), a, b) {
        (BinOpKind::Arithmetic(ArithmeticKind::Add), Lit::String(_), Lit::String(_)) => {
            BinOpKind::Concat
        }
        _ => op,
    };
    crate::ccl::planning::eval_binop(op, a, b)
}

fn binop(op: BinOpKind, a: &Lit, b: &Lit) -> Result<Lit, NoValue> {
    evaluate_binop(op, a, b).map_err(|reason| {
        let term = match (size_of_large(a), size_of_large(b)) {
            (None, None) => format!(
                "`{} {} {}`",
                ConstTerm::Lit(a.clone()),
                op.chl_sym(),
                ConstTerm::Lit(b.clone()),
            ),
            (a_size, b_size) => {
                let named = |lit: &Lit, size: Option<String>| {
                    size.unwrap_or_else(|| format!("`{}`", ConstTerm::Lit(lit.clone())))
                };
                format!(
                    "`{}` of {} and {}",
                    op.chl_sym(),
                    named(a, a_size),
                    named(b, b_size),
                )
            }
        };
        NoValue(format!("{term} {}", reason.explanation()))
    })
}

/// The most bits of an `Int`, and bytes of a `String`, that a refusal spells out. A larger
/// operand is named by its size, so refusing a constant too large to compute prints a line
/// rather than the operands' digits.
const SPELLED_OPERAND_LIMIT: u64 = 256;

/// The size of `lit` where it is past [`SPELLED_OPERAND_LIMIT`]: `an integer of 524001 bits`.
fn size_of_large(lit: &Lit) -> Option<String> {
    match lit {
        Lit::Int(n) if n.bits() > SPELLED_OPERAND_LIMIT => {
            Some(format!("an integer of {} bits", n.bits()))
        }
        Lit::String(s) if s.len() as u64 > SPELLED_OPERAND_LIMIT => {
            Some(format!("a string of {} bytes", s.len()))
        }
        _ => None,
    }
}

/// As CHL writes the term: `30`, `"us"`, `(a=1, b=2)`, `r + 1`.
impl fmt::Display for ConstTerm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let list = |f: &mut fmt::Formatter<'_>, items: &[ConstTerm]| -> fmt::Result {
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{item}")?;
            }
            Ok(())
        };
        match self {
            ConstTerm::Lit(Lit::Int(n)) => write!(f, "{n}"),
            ConstTerm::Lit(Lit::String(s)) => write!(f, "{s:?}"),
            ConstTerm::Lit(Lit::Bool(true)) => write!(f, "True"),
            ConstTerm::Lit(Lit::Bool(false)) => write!(f, "False"),
            ConstTerm::Lit(Lit::Unit) => write!(f, "()"),
            ConstTerm::Param(p) => write!(f, "{}", p.spelling),
            ConstTerm::Tuple(items) => {
                write!(f, "(")?;
                list(f, items)?;
                if items.len() == 1 {
                    write!(f, ",")?;
                }
                write!(f, ")")
            }
            ConstTerm::List(items) => {
                write!(f, "[")?;
                list(f, items)?;
                write!(f, "]")
            }
            ConstTerm::Record(fields) => {
                write!(f, "(")?;
                for (i, (label, term)) in fields.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}={term}", label.name())?;
                }
                write!(f, ")")
            }
            ConstTerm::BinOp(op, l, r) => write!(f, "({l} {} {r})", op.chl_sym()),
            ConstTerm::Neg(t) => write!(f, "-{t}"),
            ConstTerm::Not(t) => write!(f, "not {t}"),
            ConstTerm::If(c, t, e) => write!(f, "({t} if {c} else {e})"),
            ConstTerm::Field(t, ProjKey::Index(i)) => write!(f, "{t}.{i}"),
            ConstTerm::Field(t, ProjKey::Field(l)) => write!(f, "{t}.{}", l.name()),
            ConstTerm::Element(t, i) => write!(f, "{t}[{i}]!"),
            ConstTerm::Primitive(p, args) => {
                write!(f, "{}(", p.operation().spelling())?;
                list(f, args)?;
                write!(f, ")")
            }
            ConstTerm::Constructor(ctor, args) => {
                write!(f, "{}::{}", ctor.decl.spelled(), ctor.ctor)?;
                if !args.is_empty() {
                    write!(f, "(")?;
                    list(f, args)?;
                    write!(f, ")")?;
                }
                Ok(())
            }
            ConstTerm::Call { name, args, .. } => {
                write!(f, "{name}(")?;
                list(f, args)?;
                write!(f, ")")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rstest::rstest;

    fn int(n: i64) -> ConstTerm {
        ConstTerm::Lit(Lit::int(n))
    }

    fn op(kind: ArithmeticKind, l: ConstTerm, r: ConstTerm) -> ConstTerm {
        ConstTerm::BinOp(BinOpKind::Arithmetic(kind), Box::new(l), Box::new(r))
    }

    /// A call at a parameter stays a call that shares its function's body, and reads the
    /// parameter; at a value it is the value its function computes.
    #[test]
    fn a_call_stays_a_call_until_its_arguments_are_values() {
        let x = ConstParam::declared("x");
        let double = Rc::new(ConstFunction {
            params: vec![x.clone()],
            body: op(
                ArithmeticKind::Add,
                ConstTerm::Param(x.clone()),
                ConstTerm::Param(x),
            ),
        });
        let call = |arg: ConstTerm| {
            ConstTerm::Call {
                name: SmolStr::from("double"),
                function: Rc::clone(&double),
                args: vec![arg],
            }
            .normalized()
            .expect("a call has a value")
        };
        let y = ConstParam::declared("y");
        let nested = call(call(ConstTerm::Param(y.clone())));
        assert_eq!(nested.to_string(), "double(double(y))");
        assert_eq!(nested.params(), vec![&y]);
        assert_eq!(
            nested.inlined().expect("inlines").to_string(),
            "((y + y) + (y + y))"
        );
        let at = HashMap::from([(y.id, int(3))]);
        assert_eq!(nested.substituted(&at), Ok(int(12)));
        assert_eq!(call(int(5)), int(10));
    }

    #[test]
    fn a_constructor_holds_terms_and_preserves_its_declaration() {
        let ctor = |module: &str, arm: &str| CtorRef {
            decl: NominalDecl::declared_in(
                vec![module.into()],
                "Choice".into(),
                Vec::new(),
                chl_parser::ast::Span::new(chl_parser::FileId::ROOT, 0, 0),
                false,
            ),
            ctor: arm.into(),
        };
        let x = ConstParam::declared("x");
        let constructed = ConstTerm::Constructor(
            ctor("a", "first"),
            vec![ConstTerm::Tuple(vec![ConstTerm::Param(x.clone()), int(2)])],
        );
        assert!(!constructed.is_value());
        assert_eq!(constructed.params(), vec![&x]);
        let payload = vec![ConstTerm::Tuple(vec![int(1), int(2)])];
        let value = constructed
            .substituted(&HashMap::from([(x.id, int(1))]))
            .unwrap();
        assert!(value.is_value());
        assert_eq!(
            value,
            ConstTerm::Constructor(ctor("a", "first"), payload.clone())
        );
        for other in [ctor("b", "first"), ctor("a", "second")] {
            let other = ConstTerm::Constructor(other, payload.clone());
            assert_ne!(value, other);
            assert_ne!(value.cmp(&other), std::cmp::Ordering::Equal);
        }
        assert_eq!(value.inlined(), Ok(value));
    }

    /// An operation over values is the value it computes, and one over a parameter stays as
    /// written until the parameter has a value.
    #[test]
    fn a_term_reduces_once_its_parameters_have_values() {
        assert_eq!(
            op(ArithmeticKind::Add, int(2), int(3)).normalized(),
            Ok(int(5))
        );
        let r = ConstParam::declared("r");
        let over_r = op(ArithmeticKind::Add, ConstTerm::Param(r.clone()), int(1))
            .normalized()
            .unwrap();
        assert!(!over_r.is_value());
        assert_eq!(over_r.to_string(), "(r + 1)");
        let values = HashMap::from([(r.id, int(4))]);
        assert_eq!(over_r.substituted(&values), Ok(int(5)));
    }

    /// `r` and `r + 0` are two terms, which a module checked alone compares as written.
    #[test]
    fn a_term_over_a_parameter_compares_as_written() {
        let r = ConstTerm::Param(ConstParam::declared("r"));
        let plus_zero = op(ArithmeticKind::Add, r.clone(), int(0))
            .normalized()
            .unwrap();
        assert_ne!(r, plus_zero);
    }

    /// An operation the runtime gives no result has no value.
    #[test]
    fn a_division_by_zero_has_no_value() {
        let error = op(ArithmeticKind::FloorDiv, int(1), int(0))
            .normalized()
            .unwrap_err();
        assert_eq!(error.0, "`1 // 0` has no value");
    }

    /// A condition decided once its parameter has a value leaves the other arm unread, and
    /// so does an operand of `and` or `or` that decides the answer, as the runtime's
    /// ternary and boolean operators do.
    #[test]
    fn a_decided_operand_leaves_the_rest_unread() {
        let d = ConstParam::declared("d");
        let param = || ConstTerm::Param(d.clone());
        let nonzero = || {
            ConstTerm::BinOp(
                BinOpKind::Compare(CompareKind::NotEquals),
                Box::new(param()),
                Box::new(int(0)),
            )
        };
        let quotient = || op(ArithmeticKind::FloorDiv, int(10), param());
        let ternary = ConstTerm::If(Box::new(nonzero()), Box::new(quotient()), Box::new(int(0)));
        let both = ConstTerm::BinOp(
            BinOpKind::BoolLogic(LogicKind::And),
            Box::new(nonzero()),
            Box::new(ConstTerm::BinOp(
                BinOpKind::Compare(CompareKind::Greater),
                Box::new(quotient()),
                Box::new(int(1)),
            )),
        );
        let zero = HashMap::from([(d.id, int(0))]);
        assert_eq!(ternary.substituted(&zero), Ok(int(0)));
        assert_eq!(
            both.substituted(&zero),
            Ok(ConstTerm::Lit(Lit::Bool(false)))
        );
        let five = HashMap::from([(d.id, int(5))]);
        assert_eq!(ternary.substituted(&five), Ok(int(2)));
        assert_eq!(both.substituted(&five), Ok(ConstTerm::Lit(Lit::Bool(true))));
    }

    /// `+` on two strings concatenates them, as the runtime's operator does.
    #[test]
    fn adding_strings_concatenates() {
        let s = |v: &str| ConstTerm::Lit(Lit::String(v.into()));
        assert_eq!(
            op(ArithmeticKind::Add, s("a"), s("b")).normalized(),
            Ok(s("ab"))
        );
    }

    /// A constant term prints each operator as CHL writes it, including the two whose CHL spelling
    /// differs from `BinOpKind::sym`: xor `^` and string concatenation `+`.
    #[rstest]
    #[case::xor(BinOpKind::BoolLogic(LogicKind::Xor), "(p ^ 1)")]
    #[case::concat(BinOpKind::Concat, "(p + 1)")]
    #[case::add(BinOpKind::Arithmetic(ArithmeticKind::Add), "(p + 1)")]
    fn a_constant_term_spells_its_operator_as_chl_does(
        #[case] kind: BinOpKind,
        #[case] expected: &str,
    ) {
        let term = ConstTerm::BinOp(
            kind,
            Box::new(ConstTerm::Param(ConstParam::declared("p"))),
            Box::new(int(1)),
        );
        assert_eq!(term.to_string(), expected);
    }
}
