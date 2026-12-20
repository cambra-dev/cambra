//! A module's link-time constants as it lowers (`docs/chl-spec.md`, "9.19 Constants").
//!
//! [`ModuleConstants::of`] records the module's top-level bindings and its `const`
//! parameters before anything lowers, and [`LoweringContext::const_term`] reads a constant
//! expression as a [`ConstTerm`] over the module's `const` parameters. The term is built
//! from the syntax: a constant reads only literals, constants and `const` parameters, so no
//! lowering is needed to know its value, and the term is ready wherever a constant is
//! required, before the statements above it have lowered. A call is read through the
//! callee's term ([`LoweringContext::const_function`]): a function whose body is a constant
//! over its parameters is one a constant may call. A comprehension and any other form are
//! refused.
//!
//! A top-level `=` binding is a constant when its definition is one, with no marker
//! ([`LoweringContext::settle_constants`]). Whether it is one is reported only where a
//! constant is required: a binding that is not one is an ordinary value elsewhere.

use std::collections::HashMap;
use std::rc::Rc;

use smol_str::SmolStr;

use super::{LoweringContext, LoweringError};
use crate::ccl::constant::{ConstFunction, ConstParam, ConstPrimitive, ConstTerm};
use crate::ccl::{ArithmeticKind, BinOpKind, CompareKind, Lit, LogicKind, ProjKey};
use crate::chl_parser::ast::{
    AssignTarget, BinOp as ChlBinOp, BoolOp, CmpOp, Expr as ChlExpr, Lit as ChlLit,
    QualifiedName as ParserQualifiedName, Span, Spanned, Stmt as ChlStmt, UnaryOp,
};

/// The top-level bindings and `const` parameters of the module being lowered.
#[derive(Debug, Default)]
pub(in crate::ccl) struct ModuleConstants {
    /// Each top-level binding of a value, by name, in source order.
    bindings: HashMap<SmolStr, Vec<TopBinding>>,
    /// What each `=` binding read so far is as a constant, by name and the start of its
    /// statement: its term, or why its definition is not one.
    terms: HashMap<(SmolStr, usize), Result<ConstTerm, Refused>>,
    /// What each `def` read so far is as a function a constant may call, by name and the
    /// start of its statement: its term, or why it may not be called in a constant.
    functions: HashMap<(SmolStr, usize), Result<ConstFunction, Refused>>,
    /// Each `def` whose body is being read, which no read of its body reaches: a call reads
    /// only a function stated above it, so a body never calls its own.
    reading: std::collections::HashSet<(SmolStr, usize)>,
    /// The parameters and local bindings of the function whose body is being read, each with
    /// its term, innermost last ([`LoweringContext::const_function`]).
    locals: Vec<(SmolStr, ConstTerm)>,
    /// The functions the term of each `=` binding and each `def` read so far calls, at any
    /// depth, by name and the start of its statement.
    calls: HashMap<(SmolStr, usize), Vec<ConstCall>>,
    /// The functions the terms being read call, innermost term last.
    calling: Vec<Vec<ConstCall>>,
    /// Each read where the language requires a constant, in the order lowering met them
    /// ([`LoweringContext::required_const`]).
    required: Vec<RequiredConstant>,
}

/// A function a constant's term calls: one of the module's own `def`s, or another module's
/// public member. Whether a constant may call it depends on what it requires and causes, which
/// only inference knows (`docs/chl-spec.md`, "9.19 Constants").
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(in crate::ccl) enum ConstCall {
    Own(SmolStr),
    Member(chl_parser::ModulePath, SmolStr),
}

/// A read where the language requires a constant, at `at`, whose term calls `calls`. Each of
/// them requires and causes nothing, which the module's check confirms once inference has
/// inferred them.
#[derive(Debug, Clone)]
pub(in crate::ccl) struct RequiredConstant {
    pub(in crate::ccl) at: Span,
    pub(in crate::ccl) calls: Vec<ConstCall>,
}

/// One top-level binding of a name.
#[derive(Debug, Clone)]
struct TopBinding {
    /// Where its statement starts.
    start: usize,
    kind: BindingKind,
}

#[derive(Debug, Clone)]
enum BindingKind {
    /// `x = e`, a constant when `e` is one, or the element at `path` of the tuple `e` is,
    /// for a destructuring target.
    Value {
        definition: Spanned<ChlExpr>,
        path: Vec<usize>,
    },
    /// `const param x`.
    ConstParam(ConstParam),
    /// A value parameter without `const`.
    Param,
    /// A mutable variable.
    Mutable,
    /// `def f(…): …`, the statement itself.
    Function(Rc<ChlStmt>),
}

impl ModuleConstants {
    /// The bindings `stmts`, a module's top level, write, with a [`ConstParam`] minted for
    /// each `const param`.
    pub(super) fn of(stmts: &[Spanned<ChlStmt>]) -> ModuleConstants {
        let mut out = ModuleConstants::default();
        for stmt in stmts {
            let start = stmt.span.start;
            let stmt = match &stmt.node {
                ChlStmt::Pub { stmt, .. } => &stmt.node,
                other => other,
            };
            let mut push = |name: &SmolStr, kind: BindingKind| {
                out.bindings
                    .entry(name.clone())
                    .or_default()
                    .push(TopBinding { start, kind });
            };
            match stmt {
                ChlStmt::Assign { target, value, .. }
                | ChlStmt::AnnAssign { target, value, .. } => {
                    each_name(&target.node, &mut Vec::new(), &mut |name, path| {
                        let definition = value.clone();
                        push(name, BindingKind::Value { definition, path });
                    });
                }
                ChlStmt::MutAssign { target, .. } | ChlStmt::LoadFrom { target, .. } => {
                    each_name(&target.node, &mut Vec::new(), &mut |name, _| {
                        push(name, BindingKind::Mutable);
                    });
                }
                ChlStmt::FunctionDef {
                    owner: None, name, ..
                } => push(&name.node, BindingKind::Function(Rc::new(stmt.clone()))),
                ChlStmt::Param { name, constant, .. } => {
                    let kind = match constant {
                        Some(_) => BindingKind::ConstParam(ConstParam::declared(name.node.clone())),
                        None => BindingKind::Param,
                    };
                    push(&name.node, kind);
                }
                _ => {}
            }
        }
        out
    }

    /// The `const` parameter `name` names, if it names one.
    pub(super) fn param(&self, name: &str) -> Option<&ConstParam> {
        self.bindings
            .get(name)?
            .iter()
            .find_map(|binding| match &binding.kind {
                BindingKind::ConstParam(param) => Some(param),
                _ => None,
            })
    }

    /// Each `=` binding, by name, with where its statement starts, in source order.
    fn value_bindings(&self) -> Vec<(SmolStr, usize)> {
        self.bindings_where(|kind| matches!(kind, BindingKind::Value { .. }))
    }

    /// Each `def`, by name, with where its statement starts, in source order.
    fn function_bindings(&self) -> Vec<(SmolStr, usize)> {
        self.bindings_where(|kind| matches!(kind, BindingKind::Function(_)))
    }

    /// Each binding whose kind `wanted` admits, by name, with where its statement starts, in
    /// source order.
    fn bindings_where(&self, wanted: impl Fn(&BindingKind) -> bool) -> Vec<(SmolStr, usize)> {
        let mut out: Vec<(SmolStr, usize)> = self
            .bindings
            .iter()
            .flat_map(|(name, bindings)| {
                bindings
                    .iter()
                    .filter(|b| wanted(&b.kind))
                    .map(move |b| (name.clone(), b.start))
            })
            .collect();
        out.sort_by_key(|(_, start)| *start);
        out
    }

    /// What the last top-level binding of `name` is as a constant, when it is an `=` binding:
    /// its term, or why its definition is not one. [`LoweringContext::settle_constants`] has
    /// read every such binding.
    pub(super) fn settled(&self, name: &str) -> Option<Result<ConstTerm, Refused>> {
        let last = self.bindings.get(name)?.iter().max_by_key(|b| b.start)?;
        if !matches!(last.kind, BindingKind::Value { .. }) {
            return None;
        }
        self.terms.get(&(SmolStr::from(name), last.start)).cloned()
    }

    /// Note that the term being read calls what the binding or `def` `key` calls.
    fn note_calls_of(&mut self, key: &(SmolStr, usize)) {
        let calls = self.calls.get(key).cloned().unwrap_or_default();
        self.note_calls(calls);
    }

    /// Note that the term being read calls `calls`.
    fn note_calls(&mut self, calls: impl IntoIterator<Item = ConstCall>) {
        if let Some(frame) = self.calling.last_mut() {
            for call in calls {
                if !frame.contains(&call) {
                    frame.push(call);
                }
            }
        }
    }

    /// The functions the last top-level binding of `name` calls, when it is an `=` binding whose
    /// term has been read.
    pub(super) fn settled_calls(&self, name: &str) -> Vec<ConstCall> {
        let Some(last) = self
            .bindings
            .get(name)
            .and_then(|b| b.iter().max_by_key(|b| b.start))
        else {
            return Vec::new();
        };
        self.calls
            .get(&(SmolStr::from(name), last.start))
            .cloned()
            .unwrap_or_default()
    }

    /// Each read where the language requires a constant.
    pub(super) fn required(&self) -> &[RequiredConstant] {
        &self.required
    }

    /// What the last top-level binding of `name` is as a function a constant may call, when
    /// it is a `def`: its term, or why it may not be called in a constant.
    /// [`LoweringContext::settle_constants`] has read every `def`.
    pub(super) fn settled_function(&self, name: &str) -> Option<Result<ConstFunction, Refused>> {
        let last = self.bindings.get(name)?.iter().max_by_key(|b| b.start)?;
        if !matches!(last.kind, BindingKind::Function(_)) {
            return None;
        }
        self.functions
            .get(&(SmolStr::from(name), last.start))
            .cloned()
    }

    /// The binding a reference to `name` from a statement starting at `at` reads: the last
    /// above it.
    fn above(&self, name: &str, at: usize) -> Option<&TopBinding> {
        self.bindings
            .get(name)?
            .iter()
            .filter(|b| b.start < at)
            .max_by_key(|b| b.start)
    }
}

/// Call `f` on each name `target` binds, with the tuple indices that lead to it.
fn each_name(
    target: &AssignTarget,
    path: &mut Vec<usize>,
    f: &mut dyn FnMut(&SmolStr, Vec<usize>),
) {
    match target {
        AssignTarget::Name(name) => f(name, path.clone()),
        AssignTarget::Tuple(items) => {
            for (i, item) in items.iter().enumerate() {
                path.push(i);
                each_name(&item.node, path, f);
                path.pop();
            }
        }
        // A subscript target binds no name of its own.
        _ => {}
    }
}

/// An error at `span` that `what` is no constant.
fn refused(span: Span, what: impl Into<String>) -> LoweringError {
    LoweringError::unsupported(span, what.into())
}

/// Why an expression has no term: its error, or `None` when it reads a member of a module
/// with errors of its own, which those errors account for.
#[derive(Debug, Clone)]
pub(super) struct Refused(pub Option<LoweringError>);

impl From<LoweringError> for Refused {
    fn from(error: LoweringError) -> Self {
        Refused(Some(error))
    }
}

impl Refused {
    /// Record the error, if it has one of its own, in `errors`.
    pub(super) fn report(self, errors: &mut Vec<LoweringError>) {
        errors.extend(self.0);
    }

    /// The refusal of `name`, read at `span`, whose definition is not a constant for this
    /// reason: an error at the read, with the definition's own error beside it.
    fn of_definition(self, name: &str, span: Span) -> Refused {
        let Refused(Some(why)) = self else {
            return self;
        };
        let mut error = refused(
            span,
            format!("`{name}` is not a constant, since its definition is not one"),
        )
        .with_related(why.span(), why.to_string());
        error.related_mut().extend(why.related().iter().cloned());
        Refused(Some(error))
    }

    /// The refusal of a call, at `span`, of the function `name`, which may not be called in a
    /// constant for this reason: an error at the call, with the function's own error beside
    /// it.
    fn of_function(self, name: &str, span: Span) -> Refused {
        let Refused(Some(why)) = self else {
            return self;
        };
        let mut error = refused(span, format!("`{name}` may not be called in a constant"))
            .with_related(why.span(), why.to_string());
        error.related_mut().extend(why.related().iter().cloned());
        Refused(Some(error))
    }
}

impl LoweringContext {
    /// Read each `=` binding of the module as a constant, in source order, so the
    /// interface records which public members are constants. A binding that is not one
    /// reports nothing here: a read that requires a constant reports why.
    pub(super) fn settle_constants(&mut self) {
        for (name, start) in self.constants.value_bindings() {
            // The result is cached; nothing is reported unless a read requires it.
            let _ = self.const_binding_term(&name, start);
        }
        for (name, start) in self.constants.function_bindings() {
            let _ = self.const_function(&name, start);
        }
    }

    /// The `def` `name` whose statement starts at `start` as a function a constant may call,
    /// reading it once, or why it may not be called in one (`docs/chl-spec.md`, "9.19
    /// Constants").
    ///
    /// Its body is its local `=` bindings and its last expression, each a constant over its
    /// parameters, and it takes no mutable variable. Whether it requires and causes nothing is
    /// what inference infers, which the module's check confirms at each read that requires a
    /// constant ([`RequiredConstant`]).
    fn const_function(&mut self, name: &SmolStr, start: usize) -> Result<ConstFunction, Refused> {
        let key = (name.clone(), start);
        if let Some(function) = self.constants.functions.get(&key) {
            let function = function.clone();
            self.constants.note_calls_of(&key);
            return function;
        }
        let binding = self.constants.bindings[name]
            .iter()
            .find(|b| b.start == start)
            .cloned()
            .expect("a `def` is recorded");
        let BindingKind::Function(def) = binding.kind else {
            unreachable!("asked for the function of a binding that is not a `def`");
        };
        // A call names only a function stated above it, which the call refuses first, so a body
        // never reaches its own `def`.
        assert!(
            self.constants.reading.insert(key.clone()),
            "the body of `{name}` reaches its own `def`, which a call reads only above it"
        );
        let outer = std::mem::take(&mut self.constants.locals);
        let (function, calls) = self.calling(|this| this.read_const_function(&def, start));
        self.constants.locals = outer;
        self.constants.reading.remove(&key);
        self.constants
            .functions
            .insert(key.clone(), function.clone());
        self.constants.calls.insert(key.clone(), calls);
        self.constants.note_calls_of(&key);
        function
    }

    /// `f`, which reads a term, with the functions that term calls.
    fn calling<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> (T, Vec<ConstCall>) {
        self.constants.calling.push(Vec::new());
        let read = f(self);
        let calls = self
            .constants
            .calling
            .pop()
            .expect("the frame pushed above");
        (read, calls)
    }

    /// `f`, which reads a constant where the language requires one, at `at`: recorded with the
    /// functions its term calls, each of which the module's check confirms requires and causes
    /// nothing once inference has inferred it.
    pub(super) fn required_const<T>(
        &mut self,
        at: Span,
        f: impl FnOnce(&mut Self) -> Result<T, Refused>,
    ) -> Result<T, Refused> {
        let (read, calls) = self.calling(f);
        if read.is_ok() {
            self.constants.required.push(RequiredConstant { at, calls });
        }
        read
    }

    /// [`Self::const_function`] of `def`, a `def` statement starting at `start`, with no
    /// locals of an enclosing body in scope.
    fn read_const_function(
        &mut self,
        def: &ChlStmt,
        start: usize,
    ) -> Result<ConstFunction, Refused> {
        let ChlStmt::FunctionDef {
            name,
            params,
            body,
            builtin,
            ..
        } = def
        else {
            unreachable!("a function binding is a `def`");
        };
        let mut terms = Vec::new();
        for param in params {
            if let Some(annotation) = &param.annotation
                && matches!(&annotation.ty.node, ChlExpr::Call { func, .. }
                    if matches!(&func.node, ChlExpr::Name(n) if n == "Mut"))
            {
                return Err(refused(
                    param.name_span,
                    format!(
                        "`{}` is a mutable variable the caller passes, and a function called \
                         in a constant reads only values",
                        param.name
                    ),
                )
                .into());
            }
            let param = ConstParam::declared(param.name.clone());
            self.constants
                .locals
                .push((param.spelling.clone(), ConstTerm::Param(param.clone())));
            terms.push(param);
        }
        if let Some(at) = builtin {
            let primitive = self
                .module
                .labels
                .as_ref()
                .filter(|module| module.is_std())
                .and_then(|module| {
                    crate::primitive::Primitive::supplied_by(&module.to_string(), &name.node)
                });
            let Some(primitive) = primitive else {
                return Err(refused(
                    *at,
                    "a function called in a constant reads only its arguments and constants",
                )
                .into());
            };
            if primitive.arity() != terms.len() {
                return Err(refused(
                    *at,
                    "the primitive's declaration has the wrong parameter count",
                )
                .into());
            }
            let option = self.module.qualifiers.values().find_map(|qualifier| {
                qualifier
                    .reachable()?
                    .nominal
                    .values()
                    .find(|member| member.public && member.decl.is_option())
                    .map(|member| Rc::clone(&member.decl))
            });
            let primitive = ConstPrimitive::new(primitive, option).ok_or_else(|| {
                refused(
                    *at,
                    "a primitive returning Option must reach std's Option declaration",
                )
            })?;
            let body = ConstTerm::Primitive(
                primitive,
                terms.iter().cloned().map(ConstTerm::Param).collect(),
            );
            return Ok(ConstFunction {
                params: terms,
                body,
            });
        }
        let Some((last, bindings)) = body.split_last() else {
            unreachable!("a `def` has a body");
        };
        for stmt in bindings {
            match &stmt.node {
                ChlStmt::Assign { target, value, .. }
                | ChlStmt::AnnAssign { target, value, .. }
                    if matches!(target.node, AssignTarget::Name(_)) =>
                {
                    let AssignTarget::Name(local) = &target.node else {
                        unreachable!("guarded above");
                    };
                    let term = self.const_term(value, start)?;
                    self.constants.locals.push((local.clone(), term));
                }
                ChlStmt::Pass => {}
                _ => {
                    return Err(refused(
                        stmt.span,
                        "a function called in a constant holds `=` bindings and its value; \
                         this statement in one is not supported yet",
                    )
                    .into());
                }
            }
        }
        let ChlStmt::Expr(value) = &last.node else {
            return Err(refused(
                last.span,
                "a function called in a constant ends in its value; this statement in one is \
                 not supported yet",
            )
            .into());
        };
        let body = self.const_term(value, start)?;
        Ok(ConstFunction {
            params: terms,
            body,
        })
    }

    /// The term of the `=` binding `name` whose statement starts at `start`, reading it
    /// once, or why its definition is not a constant.
    fn const_binding_term(&mut self, name: &SmolStr, start: usize) -> Result<ConstTerm, Refused> {
        let key = (name.clone(), start);
        if let Some(term) = self.constants.terms.get(&key) {
            let term = term.clone();
            self.constants.note_calls_of(&key);
            return term;
        }
        let binding = self.constants.bindings[name]
            .iter()
            .find(|b| b.start == start)
            .cloned()
            .expect("an `=` binding is recorded");
        let BindingKind::Value { definition, path } = binding.kind else {
            unreachable!("asked for the term of a binding that is not an `=` binding");
        };
        // A definition reads only bindings above it, so a binding is never read while its own
        // term is computed; the entry keeps such a read from recurring if one were.
        self.constants.terms.insert(key.clone(), Err(Refused(None)));
        let (term, calls) = self.calling(|this| {
            this.const_term(&definition, start).and_then(|term| {
                path.iter().try_fold(term, |term, &i| {
                    ConstTerm::Field(Box::new(term), ProjKey::Index(i))
                        .normalized()
                        .map_err(|e| Refused::from(refused(definition.span, e.0)))
                })
            })
        });
        self.constants.terms.insert(key.clone(), term.clone());
        self.constants.calls.insert(key.clone(), calls);
        self.constants.note_calls_of(&key);
        term
    }

    /// `expr`, a constant written in a statement that starts at `at`, as a term over the
    /// module's `const` parameters.
    ///
    /// # Errors
    ///
    /// A form a constant does not take, a name that is not a constant, or an operation
    /// over values that has no result.
    pub(super) fn const_term(
        &mut self,
        expr: &Spanned<ChlExpr>,
        at: usize,
    ) -> Result<ConstTerm, Refused> {
        let span = expr.span;
        let no_value = |e: crate::ccl::constant::NoValue| Refused::from(refused(span, e.0));
        let not_constant = || {
            Refused::from(refused(
                span,
                "this is not a constant: a constant is built from literals, constants, \
                 operators, and tuples, records and lists of them",
            ))
        };
        match &expr.node {
            ChlExpr::Lit(lit) => Ok(ConstTerm::Lit(match lit {
                ChlLit::Int(n) => Lit::Int(n.clone()),
                ChlLit::String(s) => Lit::String(s.clone()),
                ChlLit::Bool(b) => Lit::Bool(*b),
            })),
            ChlExpr::Name(name) => self.const_name(name, span, at),
            ChlExpr::Qualified(q) => self.const_member(q, span),
            ChlExpr::BinOp { left, op, right } => {
                // A constant is a value, so a `^` sibling folds as its operator does.
                let op = match op {
                    ChlBinOp::Add | ChlBinOp::AddRefined => {
                        BinOpKind::Arithmetic(ArithmeticKind::Add)
                    }
                    ChlBinOp::Sub | ChlBinOp::SubRefined => {
                        BinOpKind::Arithmetic(ArithmeticKind::Sub)
                    }
                    ChlBinOp::Mul | ChlBinOp::MulRefined => {
                        BinOpKind::Arithmetic(ArithmeticKind::Mul)
                    }
                    ChlBinOp::FloorDiv => BinOpKind::Arithmetic(ArithmeticKind::FloorDiv),
                    ChlBinOp::Pow => BinOpKind::Arithmetic(ArithmeticKind::Pow),
                    ChlBinOp::LogicalAnd => BinOpKind::BoolLogic(LogicKind::And),
                    ChlBinOp::LogicalOr => BinOpKind::BoolLogic(LogicKind::Or),
                    ChlBinOp::LogicalXor => BinOpKind::BoolLogic(LogicKind::Xor),
                    ChlBinOp::CollectionUnion => {
                        return Err(refused(span, "`++` in a constant is not supported yet").into());
                    }
                };
                let left = self.const_term(left, at)?;
                let right = self.const_term(right, at)?;
                ConstTerm::BinOp(op, Box::new(left), Box::new(right))
                    .normalized()
                    .map_err(no_value)
            }
            ChlExpr::UnaryOp { op, operand } => {
                let make_term = match op.unrefined() {
                    UnaryOp::Neg => ConstTerm::Neg,
                    UnaryOp::Not | UnaryOp::NotRefined => ConstTerm::Not,
                    UnaryOp::Deref => {
                        return Err(refused(span, "a constant cannot read a cell").into());
                    }
                };
                make_term(Box::new(self.const_term(operand, at)?))
                    .normalized()
                    .map_err(no_value)
            }
            ChlExpr::BoolOp { op, operands } => {
                let op = op.unrefined();
                let kind = match op {
                    BoolOp::And | BoolOp::AndRefined => LogicKind::And,
                    BoolOp::Or | BoolOp::OrRefined => LogicKind::Or,
                };
                // As the runtime does, an operand that decides the answer leaves the rest
                // unread.
                let decides = Lit::Bool(matches!(op, BoolOp::Or));
                let mut acc: Option<ConstTerm> = None;
                for operand in operands {
                    if matches!(&acc, Some(ConstTerm::Lit(l)) if *l == decides) {
                        break;
                    }
                    let term = self.const_term(operand, at)?;
                    acc = Some(match acc {
                        None => term,
                        Some(acc) => ConstTerm::BinOp(
                            BinOpKind::BoolLogic(kind),
                            Box::new(acc),
                            Box::new(term),
                        )
                        .normalized()
                        .map_err(no_value)?,
                    });
                }
                Ok(acc.expect("a boolean operation has an operand"))
            }
            ChlExpr::Compare {
                left,
                ops,
                comparators,
                // A membership reads a collection, which is no constant's value.
            } if ops.iter().any(|op| op.is_membership()) => Err(not_constant()),
            ChlExpr::Compare {
                left,
                ops,
                comparators,
            } => {
                // `a < b < c` is `a < b and b < c`, reading `b` once.
                let mut lhs = self.const_term(left, at)?;
                let mut acc: Option<ConstTerm> = None;
                for (op, rhs) in ops.iter().zip(comparators) {
                    let rhs = self.const_term(rhs, at)?;
                    let kind = BinOpKind::Compare(match op.unrefined() {
                        CmpOp::Eq | CmpOp::EqRefined => CompareKind::Equals,
                        CmpOp::NotEq => CompareKind::NotEquals,
                        CmpOp::Lt | CmpOp::LtRefined => CompareKind::Less,
                        CmpOp::LtE | CmpOp::LtERefined => CompareKind::LessOrEq,
                        CmpOp::Gt | CmpOp::GtRefined => CompareKind::Greater,
                        CmpOp::GtE | CmpOp::GtERefined => CompareKind::GreaterOrEq,
                        CmpOp::In | CmpOp::NotIn => unreachable!("refused above"),
                    });
                    let step = ConstTerm::BinOp(kind, Box::new(lhs), Box::new(rhs.clone()))
                        .normalized()
                        .map_err(no_value)?;
                    acc = Some(match acc {
                        None => step,
                        Some(acc) => ConstTerm::BinOp(
                            BinOpKind::BoolLogic(LogicKind::And),
                            Box::new(acc),
                            Box::new(step),
                        )
                        .normalized()
                        .map_err(no_value)?,
                    });
                    lhs = rhs;
                }
                Ok(acc.expect("a comparison compares"))
            }
            ChlExpr::IfExp {
                cond,
                then_expr,
                else_expr,
            } => {
                let cond = self.const_term(cond, at)?;
                // A decided condition leaves the other arm unread.
                match cond {
                    ConstTerm::Lit(Lit::Bool(true)) => self.const_term(then_expr, at),
                    ConstTerm::Lit(Lit::Bool(false)) => self.const_term(else_expr, at),
                    cond => {
                        let then_term = self.const_term(then_expr, at)?;
                        let else_term = self.const_term(else_expr, at)?;
                        Ok(ConstTerm::If(
                            Box::new(cond),
                            Box::new(then_term),
                            Box::new(else_term),
                        ))
                    }
                }
            }
            ChlExpr::Tuple(items) => Ok(ConstTerm::Tuple(
                items
                    .iter()
                    .map(|item| self.const_term(item, at))
                    .collect::<Result<_, _>>()?,
            )),
            ChlExpr::List(items) => Ok(ConstTerm::List(
                items
                    .iter()
                    .map(|item| self.const_term(item, at))
                    .collect::<Result<_, _>>()?,
            )),
            ChlExpr::Record(fields) => {
                let mut terms = Vec::new();
                for field in fields {
                    let label = self.label(&field.qualifier, &field.name, field.name_span)?;
                    terms.push((label, self.const_term(&field.value, at)?));
                }
                terms.sort_by(|(a, _), (b, _)| a.cmp(b));
                Ok(ConstTerm::Record(terms))
            }
            ChlExpr::Attribute {
                target,
                attr,
                attr_span,
                attr_qualifier,
            } => {
                let key = self.projection_key(attr_qualifier, attr, *attr_span)?;
                let target = self.const_term(target, at)?;
                ConstTerm::Field(Box::new(target), key)
                    .normalized()
                    .map_err(no_value)
            }
            ChlExpr::Unwrap(operand) => {
                let ChlExpr::Subscript { target, index } = &operand.node else {
                    return Err(not_constant());
                };
                let target = self.const_term(target, at)?;
                let index = self.const_term(index, at)?;
                ConstTerm::Element(Box::new(target), Box::new(index))
                    .normalized()
                    .map_err(no_value)
            }
            ChlExpr::Call { func, args } => {
                let function = self.called_function(func, at)?;
                if function.params.len() != args.len() {
                    return Err(refused(
                        span,
                        format!(
                            "this call passes {} arguments to a function of {} parameters",
                            args.len(),
                            function.params.len()
                        ),
                    )
                    .into());
                }
                let args = args
                    .iter()
                    .map(|arg| self.const_term(arg, at))
                    .collect::<Result<Vec<_>, _>>()?;
                // A call at values is the value its function computes; any other stays a call,
                // whose function's body the term shares rather than copies
                // ([`ConstTerm::Call`]).
                let name = match &func.node {
                    ChlExpr::Qualified(q) => SmolStr::from(format!(
                        "{}::{}",
                        q.qualifier
                            .iter()
                            .map(|s| s.node.as_str())
                            .collect::<Vec<_>>()
                            .join("::"),
                        q.name.node
                    )),
                    ChlExpr::Name(name) => name.clone(),
                    _ => unreachable!("`called_function` refuses a callee that is not a name"),
                };
                ConstTerm::Call {
                    name,
                    function: Rc::new(function),
                    args,
                }
                .normalized()
                .map_err(no_value)
            }
            ChlExpr::MethodCall { .. } => Err(refused(
                span,
                "a method call in a constant is not supported yet; a constant calls a \
                 function by name",
            )
            .into()),
            _ => Err(not_constant()),
        }
    }

    /// The function a constant written in a statement starting at `at` calls through
    /// `func`: a `def` above, a `use` name, or another module's member.
    fn called_function(
        &mut self,
        func: &Spanned<ChlExpr>,
        at: usize,
    ) -> Result<ConstFunction, Refused> {
        let span = func.span;
        match &func.node {
            ChlExpr::Name(name) if !self.constants.locals.iter().any(|(l, _)| l == name) => {
                if self.constants.above(name, at).is_none()
                    && let Some(function) = self.used_function(name, span)
                {
                    return function;
                }
                match self.constants.above(name, at).cloned() {
                    Some(TopBinding {
                        kind: BindingKind::Function(_),
                        start,
                    }) => {
                        self.constants.note_calls([ConstCall::Own(name.clone())]);
                        self.const_function(name, start)
                            .map_err(|why| why.of_function(name, span))
                    }
                    Some(_) => Err(refused(
                        span,
                        format!("`{name}` is not a function, so a constant does not call it"),
                    )
                    .into()),
                    None => Err(refused(
                        span,
                        format!(
                            "`{name}` is not a function a constant may call: a constant calls \
                             a `def` above it, and builtins are not supported yet"
                        ),
                    )
                    .into()),
                }
            }
            ChlExpr::Qualified(q) => {
                let [qualifier] = q.qualifier.as_slice() else {
                    return Err(refused(
                        span,
                        "a function reached through more than one qualifier is not supported \
                         yet",
                    )
                    .into());
                };
                self.qualified_function(&qualifier.node, &q.name.node, span)
            }
            _ => Err(refused(span, "a constant calls a function by name").into()),
        }
    }

    /// The function the `use` name `name` reads, if it is a `use` name of a value: another
    /// module's member, which a constant may call if its interface says so.
    fn used_function(&mut self, name: &str, span: Span) -> Option<Result<ConstFunction, Refused>> {
        let used = self.module.uses.get(name)?;
        let super::modules::Reached::Value(reference) = &used.reached else {
            return None;
        };
        let Some(reference) = reference else {
            return Some(Err(Refused(None)));
        };
        let (qualifier, member) = reference.name.segments().split_first()?;
        let [member] = member else {
            return Some(Err(refused(
                span,
                "a function reached through more than one qualifier is not supported yet",
            )
            .into()));
        };
        let (qualifier, member) = (qualifier.clone(), member.clone());
        Some(self.qualified_function(&qualifier, &member, span))
    }

    /// The function `qualifier::member` is, as this module writes it: a term over this
    /// module's `const` parameters, which the run or import `qualifier` names passes.
    fn qualified_function(
        &mut self,
        qualifier: &str,
        member: &str,
        span: Span,
    ) -> Result<ConstFunction, Refused> {
        let Some(at) = self.module.qualifiers.get(qualifier) else {
            return Err(refused(span, format!("`{qualifier}` names no module")).into());
        };
        let Some(interface) = at.reachable() else {
            return Err(Refused(None));
        };
        let call = ConstCall::Member(interface.module.clone(), SmolStr::from(member));
        self.constants.note_calls([call]);
        match interface.const_functions.get(member) {
            Some(Ok(function)) => function
                .substituted(&at.types.consts)
                .map_err(|e| refused(span, e.0).into()),
            Some(Err(why)) => Err(why
                .clone()
                .of_function(&format!("{qualifier}::{member}"), span)),
            None => Err(refused(
                span,
                format!(
                    "`{qualifier}::{member}` is not a function a constant may call: module `{}` \
                     has no public `def` `{member}`",
                    interface.module
                ),
            )
            .into()),
        }
    }

    /// The constant `name` reads from a statement starting at `at`.
    fn const_name(&mut self, name: &SmolStr, span: Span, at: usize) -> Result<ConstTerm, Refused> {
        if let Some((_, term)) = self.constants.locals.iter().rev().find(|(l, _)| l == name) {
            return Ok(term.clone());
        }
        if self.constants.above(name, at).is_none()
            && let Some(term) = self.used_const(name, span)
        {
            return term;
        }
        let Some(binding) = self.constants.above(name, at).cloned() else {
            return Err(refused(
                span,
                format!("`{name}` is not a constant: no top-level binding above names it"),
            )
            .into());
        };
        let not_const = |what: &str| {
            refused(
                span,
                format!(
                    "`{name}` is {what}, so it is not a constant: a constant reads only \
                     literals, constants and `const` parameters"
                ),
            )
        };
        match binding.kind {
            BindingKind::Value { .. } => self
                .const_binding_term(name, binding.start)
                .map_err(|why| why.of_definition(name, span)),
            BindingKind::ConstParam(param) => Ok(ConstTerm::Param(param)),
            BindingKind::Param => Err(not_const("a parameter without `const`").into()),
            BindingKind::Mutable => Err(not_const("a mutable variable").into()),
            BindingKind::Function(_) => Err(not_const("a function").into()),
        }
    }

    /// The constant the top-level name `name` is, read at `span` from a declaration, which
    /// reads the last binding of a name, as the declaration stands ahead of the module's
    /// statements.
    pub(super) fn declared_const(
        &mut self,
        name: &SmolStr,
        span: Span,
    ) -> Result<ConstTerm, Refused> {
        self.const_name(name, span, usize::MAX)
    }

    /// The constant another module's member `q` is, `cfg::port`, as this module writes it.
    fn const_member(&mut self, q: &ParserQualifiedName, span: Span) -> Result<ConstTerm, Refused> {
        let [qualifier] = q.qualifier.as_slice() else {
            return Err(refused(
                span,
                "a constant reached through more than one qualifier is not supported yet",
            )
            .into());
        };
        self.qualified_const(&qualifier.node, &q.name.node, span)
    }

    /// The constant the `use` name `name` reads, if it is a `use` name of a value: another
    /// module's member, which is a constant if its definition is one.
    pub(super) fn used_const(
        &mut self,
        name: &str,
        span: Span,
    ) -> Option<Result<ConstTerm, Refused>> {
        let used = self.module.uses.get(name)?;
        if matches!(used.reached, super::modules::Reached::Unavailable { .. }) {
            return Some(Err(Refused(None)));
        }
        let super::modules::Reached::Value(reference) = &used.reached else {
            return None;
        };
        // A `use` name of a module with errors of its own reads nothing, as reported there.
        let Some(reference) = reference else {
            return Some(Err(Refused(None)));
        };
        let (qualifier, member) = reference.name.segments().split_first()?;
        let member = member
            .iter()
            .map(SmolStr::as_str)
            .collect::<Vec<_>>()
            .join("::");
        let qualifier = qualifier.clone();
        Some(self.qualified_const(&qualifier, &member, span))
    }

    /// The constant `qualifier::member` is, as this module writes it: a term over this
    /// module's `const` parameters, which the run or import `qualifier` names passes.
    pub(super) fn qualified_const(
        &mut self,
        qualifier: &str,
        member: &str,
        span: Span,
    ) -> Result<ConstTerm, Refused> {
        if member.contains("::") {
            return Err(refused(
                span,
                "a constant reached through more than one qualifier is not supported yet",
            )
            .into());
        }
        let Some(at) = self.module.qualifiers.get(qualifier) else {
            return Err(refused(span, format!("`{qualifier}` names no module")).into());
        };
        let Some(interface) = at.reachable() else {
            // The module's own errors account for the reference.
            return Err(Refused(None));
        };
        let read = ConstCall::Member(interface.module.clone(), SmolStr::from(member));
        self.constants.note_calls([read]);
        match interface.constants.get(member) {
            Some(Ok(term)) => term
                .substituted(&at.types.consts)
                .map_err(|e| refused(span, e.0).into()),
            Some(Err(why)) => Err(why
                .clone()
                .of_definition(&format!("{qualifier}::{member}"), span)),
            None => Err(refused(
                span,
                format!(
                    "`{qualifier}::{member}` is not a constant: module `{}` has no public \
                     binding `{member}`",
                    interface.module
                ),
            )
            .into()),
        }
    }
}
