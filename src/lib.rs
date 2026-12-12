#![warn(unused_qualifications)]

pub mod ccl;
#[cfg(not(target_arch = "wasm32"))]
pub mod cli;
mod constant_eval;
// The parser is its own crate; re-exported so `cambra::chl_parser` and
// `crate::chl_parser` name it.
pub use chl_parser;
#[cfg(not(target_arch = "wasm32"))]
pub mod control_port;
pub mod embed;
pub mod inspector_model;
#[cfg(not(target_arch = "wasm32"))]
pub mod inspector_server;
pub mod int;
pub mod interpreter;
pub mod live_program;
pub mod pretty_graph;
pub mod pretty_tree;
pub mod primitive;
pub mod scalar_ops;
pub mod util;
pub mod view;
#[cfg(target_arch = "wasm32")]
pub mod wasm_api;

// The integration tests are part of this test build, not a crate linking the library
// (`tests/it/mod.rs`). They name the library as a consumer does, `cambra::`.
#[cfg(test)]
extern crate self as cambra;
#[cfg(test)]
#[path = "../tests/it/mod.rs"]
mod it;
