#![warn(unused_qualifications)]
#![warn(unreachable_pub)]
// The public surface is what the targets linking the library name (the re-exports below). Among
// them are `Type` and `TypedExprNode`, whose variants carry most of the compiler's types. Making
// every type a `pub` interface names `pub` as well would export that whole closure, and
// `dead_code` would no longer see it.
#![allow(private_interfaces)]

mod ccl;
mod cli;
mod constant_eval;
// The parser is its own crate; re-exported so `cambra::chl_parser` and
// `crate::chl_parser` name it.
pub use chl_parser;
mod control_port;
mod inspector_model;
mod inspector_server;
mod int;
mod interpreter;
mod live_program;
mod pretty_graph;
mod pretty_tree;
mod primitive;
mod scalar_ops;
mod util;
mod view;

pub use cli::main;

// The rest of the public surface is what the targets that link the compiled library name: the
// differential oracle (`tests/differential_oracle.rs`, with `tests/type_gen/mod.rs`) and the
// compiler-scaling driver (`tools/compiler-scaling/driver.rs`). The suite is the library's own
// test build and reaches every module directly. A re-export carries its item's `cfg`.
pub use ccl::capabilities::Capabilities;
pub use ccl::ccl_utils::{cast_target_refinement, make_cast, refine_with_bare, refined_data_fun};
pub use ccl::context::Phase;
#[cfg(any(test, feature = "compiler-scaling"))]
pub use ccl::context::compile_to;
#[cfg(feature = "test-helpers")]
pub use ccl::infer::solver::coalesce::coalesce_witness_kind;
pub use ccl::infer::solver::coalesce::{CoalesceError, coalesce_position};
pub use ccl::infer::solver::compact::{
    AtomKey, CompactType, CompactTypeKind, TupleWidth, compact_type,
};
#[cfg(feature = "test-helpers")]
pub use ccl::infer::solver::constrain::kind_comparison_type_for_oracle;
pub use ccl::infer::solver::constrain::{
    ConstrainCache, admits_resolved, constrain_subtype, contains_resolved,
};
pub use ccl::infer::solver::smt::NoScope;
pub use ccl::infer::solver::state::Solver;
pub use ccl::load::LoadedProgram;
pub use ccl::names::Name;
#[cfg(feature = "test-helpers")]
pub use ccl::scheme_oracle;
pub use ccl::subst::close_pi_binder;
pub use ccl::{
    BaseType, BinOpKind, CompareKind, Duplicate, Expr, FieldKey, FunBinder, FunKind, FunKindVar,
    Ids, InferVar, InferVarId, KindConnective, KindPin, Lit, Occurrence, Openness, PolyParam,
    PolyType, ProjKey, Refinement, Telescope, Type, TypeKind, TypeParam, TypedExpr, TypedExprNode,
    UnaryOpKind, Witness, WitnessId,
};

// `compile_to`'s error, re-exported in every build, `compile_to` in those that use it: a `pub`
// item that one build does not reach is what `unreachable_pub` reports.
pub use ccl::context::CompileError;

// The integration tests are part of this test build, not a crate linking the library
// (`tests/it/mod.rs`). They name the library as a consumer does, `cambra::`.
#[cfg(test)]
extern crate self as cambra;
#[cfg(test)]
#[path = "../tests/it/mod.rs"]
mod it;
