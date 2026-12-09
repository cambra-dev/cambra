//! Crash recovery for one process.
//!
//! [`log::ObservationLog`] is the observation log (`docs/durability.md`, "The observation log").
//! Checkpoints, sources, sinks, and recovery catch-up are not implemented.

mod log;

pub use log::{Entry, LogError, Lsn, ObservationLog};
