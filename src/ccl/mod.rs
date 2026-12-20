//! Cambra Core Language (CCL) abstract syntax tree.
//!
//! CCL is a λ-calculus–based intermediate representation. CHL source is
//! lowered into CCL, where it is type-checked and optimized, then compiled
//! to the dataflow operator graph for execution.
//!
//! See the design docs in `src/ccl/design/` for the full design rationale.

pub mod anf;
pub mod capabilities;
pub mod ccl_utils;
pub mod channelize;
pub mod chl_print;
pub mod comprehension;
pub mod constant;
pub mod content_hash;
pub mod context;
pub mod diff;
pub mod erase_refinements;
pub mod exceptions;
pub mod feed_nest;
pub(crate) mod free_names;
pub(crate) mod generalize;
pub(crate) mod held_facts;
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
pub mod infer;
pub mod inline;
pub mod lambda_elim;
pub mod letrec;
pub mod load;
pub mod lower;
pub mod module_type;
pub mod mut_elim;
pub mod mut_read;
pub mod mut_scope;
pub mod names;
pub mod nominal;
pub mod observe_world;
pub mod opaque_output;
pub(crate) mod pairing;
pub mod panes;
pub mod place;
pub mod planning;
pub mod provenance;
pub(crate) mod read_points;
pub mod scope;
pub mod simplify;
pub mod site;

pub(crate) mod materialize;
pub mod subst;
pub mod symbolic;
#[cfg(test)]
pub(crate) mod test_corpus;
pub mod transact_phase;
pub(crate) mod typed;
pub mod uniquify;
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

pub use names::{Home, KeyArgument, Name, PiRef, RunPath, SharedImport, TypeKey, TypeKeys};

// `pub` re-exports — every public item of each submodule reappears at
// `crate::ccl::`, the path the rest of the crate (and the interpreter, which
// re-exports `BaseType`) reaches them through.
pub use aggregate::*;
pub use expr::*;
pub use infer_var::*;
pub use label::Label;
pub use ops::*;
pub use ty::*;

// `pub(crate)` items are NOT carried by the globs above (a glob re-exports only
// `pub` items), so they are re-exported explicitly here to preserve their
// `crate::ccl::X` paths:
//   - `fresh_infer_var_id` is used by `solver`.
pub(crate) use infer_var::fresh_infer_var_id;

/// Reset all IDs allocated by ccl module counters. Test-only convenience for
/// differential harnesses that re-run lowering + inference and need stable
/// IDs across the runs. Not safe to call concurrently.
#[cfg(test)]
pub fn reset_all_id_counters() {
    reset_infer_var_counter();
    reset_fun_kind_var_counter();
}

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
pub use source_definition::{SourceDefinition, SourceType};
