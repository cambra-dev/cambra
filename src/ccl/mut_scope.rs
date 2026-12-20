//! The mutable variables in scope, over the pre-inference tree.
//!
//! Which names denote a mutable variable is a question two pre-inference passes
//! ask — [`crate::ccl::anf`], to sequence a read against the writes around it,
//! and [`crate::ccl::mut_read`], to name the value one denotes — and neither can
//! ask inference, which has not run. The answer is syntactic: a
//! [`TypedExprNode::MutDecl`] binder or a borrowed function or module parameter whose type is mutable.
//! An unresolved borrowed parameter may be mutable, so its reads are named conservatively
//! until inference distinguishes mutable and deferred places.
//!
//! Post-uniquify every binder is globally unique, so membership answers "is this
//! `Var` a mutable variable?" on the name alone.
//!

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::ccl::{Expr, Name, StorageKind, TypedBinding, TypedExprNode};

/// The mutable variables in scope, by the binder that introduced them.
#[derive(Clone, Default)]
pub struct Muts {
    /// Whether a call can write each variable through a capture.
    vars: HashMap<Name, bool>,
    /// The `let`-bound functions a call of which writes no mutable variable
    /// ([`functions_writing_nothing`]).
    silent: Rc<HashSet<Name>>,
}

impl Muts {
    /// No mutable variable.
    pub fn new() -> Self {
        Self::default()
    }

    /// No mutable variable, with the functions of `e` that write nothing known by name
    /// ([`functions_writing_nothing`]).
    pub fn over(e: &Expr) -> Self {
        Self {
            vars: HashMap::new(),
            silent: Rc::new(functions_writing_nothing(e)),
        }
    }

    /// Whether a call of `e` may write a mutable variable through a capture
    /// ([`may_write_captured`]), a call of a function known to write nothing excepted.
    pub fn call_may_write_captured(&self, e: &Expr) -> bool {
        if let TypedExprNode::Apply { function, .. } = &e.node
            && let TypedExprNode::Var(callee) = &function.node
            && self.silent.contains(callee)
        {
            return false;
        }
        may_write_captured(e)
    }

    /// Whether `name` is a mutable variable in scope.
    pub fn contains(&self, name: &Name) -> bool {
        self.vars.contains_key(name)
    }

    /// Mutable variables that an unresolved callback may write through captures.
    pub fn captured_writers(&self) -> impl Iterator<Item = &Name> {
        self.vars
            .iter()
            .filter_map(|(name, captured)| captured.then_some(name))
    }

    pub fn can_be_written_by_capture(&self, name: &Name) -> bool {
        self.vars.get(name).copied().unwrap_or(false)
    }

    fn with_bindings<'b>(&self, bindings: impl IntoIterator<Item = &'b TypedBinding>) -> Self {
        let mut out = self.clone();
        for binding in bindings {
            out.insert(binding);
        }
        out
    }

    fn insert(&mut self, binding: &TypedBinding) {
        use crate::ccl::place::ParameterMode;
        let ty = binding.annotation_ty().unwrap_or(&binding.ty);
        let captured = ty
            .as_place()
            .is_some_and(|place| place.kind.allows_captured_writes())
            || (binding.parameter_mode == ParameterMode::Borrow
                && match ty.history_parts() {
                    Some((domain, _, _)) => domain.is_unresolved(),
                    None => ty.is_unresolved(),
                });
        self.vars.insert(binding.name.clone(), captured);
    }
}

/// Is `e` a bare reference to a mutable variable — the shape a borrowed argument
/// requires (`src/ccl/design/mutability.md`, "A mutable variable read is an
/// explicit operation")?
pub fn is_mut_var(e: &Expr, muts: &Muts) -> bool {
    matches!(&e.node, TypedExprNode::Var(name) if muts.contains(name))
}

/// Does `param` bind a mutable variable — a borrowed `Mut(…)`
/// parameter, whose body's mentions of it read a mutable variable its caller
/// owns?
///
/// The declared type is read the way `infer::emit`'s `emit_lambda` reads it:
/// the annotation when there is one, and the binder's own slot otherwise
/// (`crate::ccl::lower::functions`, `lower_params`, stamps both).
pub fn is_mut_param(param: &TypedBinding) -> bool {
    let ty = param.annotation_ty().unwrap_or(&param.ty);
    ty.mut_value_type().is_some()
        || (param.parameter_mode == crate::ccl::place::ParameterMode::Borrow
            && matches!(
                ty,
                crate::ccl::Type::Hole
                    | crate::ccl::Type::Infer(_)
                    | crate::ccl::Type::Undetermined(_)
            ))
}

/// Every mutable variable `e` binds: each [`TypedExprNode::MutDecl`] binder, and each `Lambda`
/// parameter annotated `Mut(…)` ([`is_mut_param`]). Post-uniquify a name is bound once, so the
/// set answers "is this `Var` a mutable variable?" anywhere in `e`, without walking scopes.
pub fn bound_in(e: &Expr) -> Muts {
    fn go(e: &Expr, out: &mut Muts) {
        match &e.node {
            TypedExprNode::MutDecl {
                binding, storage, ..
            } => {
                out.vars.insert(binding.name.clone(), storage.is_cell());
            }
            TypedExprNode::Let { binding, .. }
                if binding.parameter_mode == crate::ccl::place::ParameterMode::Borrow
                    && is_mut_param(binding) =>
            {
                out.insert(binding)
            }
            TypedExprNode::Lambda { params, .. } => {
                for param in params.iter().filter(|p| is_mut_param(p)) {
                    out.insert(param);
                }
            }
            _ => {}
        }
        e.walk_children(|c| go(c, out));
    }
    let mut muts = Muts::new();
    go(e, &mut muts);
    muts
}

/// The mutable declaration's body has its variable in scope.
pub fn with_storage(muts: &Muts, binding: &TypedBinding, storage: StorageKind) -> Muts {
    let mut out = muts.clone();
    out.vars.insert(binding.name.clone(), storage.is_cell());
    out
}

/// A parameter scope: `muts` plus each borrowed mutable parameter, or `muts` itself when none is.
pub fn under_params<'a>(muts: &'a Muts, params: &[TypedBinding]) -> Cow<'a, Muts> {
    if params.iter().any(is_mut_param) {
        Cow::Owned(muts.with_bindings(params.iter().filter(|p| is_mut_param(p))))
    } else {
        Cow::Borrowed(muts)
    }
}

/// Before inference, an ordinary call or an indirect reference write or loan
/// may write captured cells. Primitive applications expose their operands and
/// do not call a captured writer.
pub fn may_write_captured(expr: &Expr) -> bool {
    if matches!(&expr.node, TypedExprNode::MutWrite { place, .. } | TypedExprNode::Borrow(place) if place.binding().is_none())
    {
        return true;
    }
    let TypedExprNode::Apply { function, .. } = &expr.node else {
        return false;
    };
    match &function.node {
        TypedExprNode::Builtin(_) | TypedExprNode::Proj(_) => false,
        TypedExprNode::TraitFn {
            trait_, function, ..
        } => trait_.function(function).is_none_or(|f| {
            use crate::ccl::capabilities::Repr;
            match f.signature.capabilities.repr() {
                Repr::Var(_) => true,
                Repr::Written(w) if w.open_causes => true,
                _ => !f.signature.capabilities.set().causes_nothing(),
            }
        }),
        _ => true,
    }
}

/// The `let`-bound functions of `e` whose calls write no mutable variable: a lambda whose body
/// writes, borrows, and runs a transaction nowhere, and calls only primitives, trait functions
/// that cause nothing ([`may_write_captured`]) and functions this set already holds.
///
/// Post-uniquify a name is bound once and CHL has no recursion, so a definition precedes every
/// call of it, and a walk in tree order meets a callee's definition before a body calling it. A
/// function another function returns, or a parameter called, is no `let`-bound name, and such a
/// call may write. A `DefGroup`'s functions are not added: its members may call one another.
pub fn functions_writing_nothing(e: &Expr) -> HashSet<Name> {
    fn writes_nothing(e: &Expr, silent: &HashSet<Name>) -> bool {
        let here = match &e.node {
            TypedExprNode::MutWrite { .. }
            | TypedExprNode::Borrow(_)
            | TypedExprNode::Begin { .. } => false,
            TypedExprNode::Apply { function, .. } => match &function.node {
                TypedExprNode::Var(callee) => silent.contains(callee),
                _ => !may_write_captured(e),
            },
            _ => true,
        };
        let mut all = here;
        if all {
            e.walk_children(|c| all = all && writes_nothing(c, silent));
        }
        all
    }
    fn go(e: &Expr, silent: &mut HashSet<Name>) {
        if let TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } = &e.node
            && let TypedExprNode::Lambda { body, .. } = &bound_expr.node
            && writes_nothing(body, silent)
        {
            silent.insert(binding.name.clone());
        }
        crate::util::ensure_sufficient_stack(|| e.walk_children(|c| go(c, silent)));
    }
    let mut silent = HashSet::new();
    go(e, &mut silent);
    silent
}
