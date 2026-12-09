//! The witness a wait for a store's durable record takes ([`OutsideOperations`]), and the one
//! function that constructs it.

use super::scope::Scope;
use super::{Dispatcher, WorkPackage};

/// What [`Store::wait_durable`] takes, so that a wait is reachable only from a package handler's
/// scope step ([`step`]). A wait inside an operation on a member of the store's group would keep
/// the group's copy deferred, and the wait would not end.
///
/// No operation is open when a package handler enters a scope step: the package loops call the
/// handlers, and an operation runs inside a breaker's or a root's call or inside a store borrow.
/// Within the step, each store borrow and each landing of pushes ends before the wait, and
/// `WriterPhase::publish_durable` keeps that order by the scope of its borrows. The type does not
/// reject a wait placed inside a borrow in the step's own frame. That ordering is checked at run
/// time instead, in a build with debug assertions (`Store::wait_durable`).
///
/// Only [`step`] constructs one, so no code that holds a store borrow, such as the
/// `CommitProducer` and `InductionStoreProducer` methods in the dispatcher's modules, can.
///
/// To make the ordering static, a store borrow would take `&mut OutsideOperations`, so the
/// witness could not be lent to a wait while a borrow holds it.
///
/// [`Store::wait_durable`]: crate::interpreter::tile_operators::Store::wait_durable
pub(crate) struct OutsideOperations(());

impl OutsideOperations {
    fn new() -> Self {
        Self(())
    }
}

/// Run `scope`'s step for `package` with a witness that no operation is open on entry: what both
/// package handlers call for a scope's step pipeline.
pub(super) fn step(scope: &Scope, dispatcher: &Dispatcher, package: WorkPackage) {
    scope.step(dispatcher, package, &OutsideOperations::new());
}
