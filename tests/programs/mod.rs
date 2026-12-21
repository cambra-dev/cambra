//! Integration tests for the demo program gallery.
//!
//! Each subdirectory is one demo program: a `program.cambra` source plus a
//! `mod.rs` containing the program's `#[test]` function(s).  The tests run the
//! executable entry point through the helpers in `common/`, or drive a live
//! program in process for a loopback-only listener.
//!
//! To add a new program: create `tests/programs/<name>/` with a
//! `program.cambra` and a `mod.rs`, then add a `mod <name>;` line below.
//! Every `mod.rs`'s `#[test]` items are part of the library's test build, under
//! `it::programs::`. Use `cargo it programs::` to also build the executable they
//! can run (`.cargo/config.toml`).
//!
//! `compile_timing.rs` is the gallery's ignored compile-time driver rather than
//! a program: it discovers the `.cambra` files itself, so a new program needs
//! no line there.
//!
//! For the human-facing gallery, see `docs/demo-programs.md`.

pub(in crate::it) mod common;
mod compile_timing;
use crate::it::panic_message;
use crate::it::quiet_panics;
use crate::it::serving;

mod arithmetic;
mod defer_generators;
mod defer_lift;
mod discount_contract;
mod fanout;
mod filter_and_aggregate;
mod for_accumulator;
mod generator_pipeline;
mod groupby_filtered_rollup;
mod groupby_rollup;
mod hot_reload;
mod http_accumulator;
mod http_counter;
mod http_greeter;
mod indexed_storefront;
mod inner_join;
mod join_then_groupby;
mod ledger_balance;
mod list_comp;
mod list_min;
mod live_dashboard;
mod nonneg_inventory;
mod polymorphic;
mod prefix_lines;
mod reachability;
mod refinement;
mod shared_list;
mod shared_world;
mod skill_examples;
mod skill_habits;
mod source_accumulator;
mod source_shared;
mod source_two_runs;
mod storefront;
mod streaming_echo;
mod txn_kv;
mod txn_multi_read;
mod type_error;
mod udf_closure;
mod while_counter;
