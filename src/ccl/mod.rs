//! Cambra Core Language (CCL) abstract syntax tree.
//!
//! CCL is a λ-calculus–based intermediate representation. CHL source is
//! lowered into CCL, where it is type-checked and optimized, then compiled
//! to the dataflow operator graph for execution.
//!
//! See the design docs in `src/ccl/design/` for the full design rationale.

pub(crate) mod anf;
pub(crate) mod capabilities;
pub(crate) mod ccl_utils;
pub(crate) mod channelize;
pub(crate) mod chl_print;
pub(crate) mod comprehension;
pub(crate) mod constant;
pub(crate) mod content_hash;
pub(crate) mod context;
pub(crate) mod diff;
pub(crate) mod erase_refinements;
pub(crate) mod exceptions;
pub(crate) mod feed_nest;
pub(crate) mod free_names;
pub(crate) mod generalize;
#[cfg(feature = "test-helpers")]
pub mod scheme_oracle {
    use super::{PolyParam, Type, generalize};

    pub fn instantiate(scheme: &Type, input: &Type) -> Type {
        generalize::instantiate(scheme, input)
    }

    pub fn requantify(params: &[PolyParam], body: Type) -> Type {
        generalize::requantify(params, body)
    }
}
pub(crate) mod infer;
pub(crate) mod inline;
pub(crate) mod lambda_elim;
pub(crate) mod letrec;
pub(crate) mod load;
pub(crate) mod lower;
pub(crate) mod module_type;
pub(crate) mod mut_elim;
pub(crate) mod mut_read;
pub(crate) mod mut_scope;
pub(crate) mod names;
pub(crate) mod nominal;
pub(crate) mod observe_world;
pub(crate) mod opaque_output;
pub(crate) mod pairing;
pub(crate) mod panes;
pub(crate) mod place;
pub(crate) mod planning;
pub(crate) mod provenance;
pub(crate) mod scope;
pub(crate) mod simplify;
pub(crate) mod site;

pub(crate) mod subst;
pub(crate) mod symbolic;
#[cfg(test)]
pub(crate) mod test_corpus;
pub(crate) mod transact_phase;
pub(crate) mod uniquify;
#[cfg(debug_assertions)]
pub(crate) mod well_scoped;

// Core type definitions, split out of this crate-root module. Each submodule
// owns one cluster of the AST/type vocabulary; the re-exports below keep every
// item reachable at the historical `crate::ccl::X` path.
mod aggregate;
mod expr;
mod infer_var;
mod label;
mod ops;
mod ty;

pub(crate) use names::{Home, KeyArgument, Name, RunPath, SharedImport, TypeKeys};

// `pub` re-exports — every public item of each submodule reappears at
// `crate::ccl::`, the path the rest of the crate (and the interpreter, which
// re-exports `BaseType`) reaches them through.
pub(crate) use aggregate::*;
pub use expr::*;
pub use infer_var::*;
pub(crate) use label::Label;
pub use ops::*;
pub use ty::*;

// `pub(crate)` items are NOT carried by the globs above (a glob re-exports only
// `pub` items), so they are re-exported explicitly here to preserve their
// `crate::ccl::X` paths:
//   - `fresh_infer_var_id` is used by `solver`.
pub(crate) use infer_var::fresh_infer_var_id;

/// Convenience for the [`TypedExprNode::Error`] match arm in passes that run
/// only after the lowering-error check in
/// [`crate::ccl::context::compile_program`] — i.e. anywhere the placeholder
/// shouldn't be observable.
#[macro_export]
macro_rules! unexpected_error_node {
    () => {
        unreachable!("Unexpected <error>")
    };
}

mod source_definition;
pub(crate) use source_definition::{SourceDefinition, SourceType};
