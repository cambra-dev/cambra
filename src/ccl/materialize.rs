//! In-transaction materialized views (`@Materialize`), compiled by rewriting CCL into CCL.
//!
//! The design is `src/ccl/design/mutability.md`, "Maintaining an in-transaction view". After the
//! rewrite the program holds only cells, reads and writes, so no later pass, the commit store, or
//! an operator has code for views.
//!
//! # Three parts
//!
//! - **Changes** ([`derivative::Delta`]). How a value changes is fixed by its type: a collection
//!   by an entry, an `Int` additively, and a collection whose values change inside by a change at
//!   one position (`At`), as a group's aggregate does. An extreme keeps its members' changes.
//!   A dependent generator extends an outer entry change over its inner positions.
//!   An indexed lookup changes each position in a group. A missing rule yields a recompute
//!   that names the node.
//! - **The derivative** ([`derivative::Derive`]). One walk over the typed body computes a node's
//!   change from its children's. Builtins and aggregates take the rule of their class; a data
//!   lambda takes the rule for positions, with the support of `src/ccl/design/incremental.md`,
//!   "Support". A write reaches its own position, the groups its old and new keys name, or
//!   the matching positions of an index for a lookup or equi-join.
//! - **The selection and the hidden state** (`derive::Selection`). A part of the view's body
//!   whose change under every write of its sources is additive, or, for the
//!   result or an intermediate collection, an entry or a group's change, is kept in a
//!   hidden cell `𝑣'𝑖`, seeded with the
//!   part over the sources' initial values. A group's presence reads a count per key, a second
//!   hidden cell `𝑣'count` that holds the part with each group's aggregate counting members. A
//!   `max` or `min` of groups reads each group's members, `𝑣'members`, and a lookup reads an
//!   index of the looked-up positions, `𝑣'index`. Each of these is a view of the sources, a
//!   group-by that `crate::ccl::typed::groupby` builds, kept, seeded and maintained as any part
//!   is. The rest is the residual, which a call of the view computes from the hidden cells. A
//!   cell read that no kept part covers is refused, naming the node whose change is a recompute.
//!
//! The maintenance of a hidden cell is its change written as statements (`derive::follow`):
//! `ℎ := ℎ + 𝑑`, an entry write or removal, or at a group's position an addition to the entry, an
//! entry write into the group, the aggregate read back from the group's members, or the group's
//! removal. An entry write of the source is its removal followed by its insertion, so every
//! change the walk derives is an insertion or a removal.
//!
//! # Passes
//!
//! - The first inlining keeps each view's binding and its calls ([`Views::inlining`]).
//! - [`derive()`] runs after it, on the typed program. It declares the hidden cells and, for
//!   each source cell, binds `(put, whole, remove, put_after, remove_after, cell)` under
//!   [`Name::maintenance`](crate::ccl::Name), built through `crate::ccl::typed`. `put`, `whole`
//!   and `remove` run before an entry write, a whole write and a removal of `cell`; `put_after`
//!   and `remove_after` run after an entry write and a removal. A second inlining then inlines
//!   each view's residual.
//! - [`splice()`] runs after that, when a write through a helper is a literal write of the cell.
//!   It precedes each write of a source cell with the maintenance in scope and drops the bindings,
//!   before `transact_phase` puts the writes in the transaction's commit.
//!
//! The second inlining reads which cells each hidden cell is maintained from
//! ([`ViewInlining::after_derivation`]), so that it moves no read of a hidden cell across a write
//! the splice will maintain.
//!
//! # Refusals
//!
//! Every definition and write the rules do not cover is refused at its span with "materialization
//! does not support it yet": [`check_declaration`] and [`check_requires_transaction`] for the
//! declaration, `derive` for the body, and
//! `splice` for a write. No maintenance reads a stored collection whole.
//!
//! # Reload
//!
//! A hidden cell's site is a [`PlaceKind::View`](crate::chl_parser::places::PlaceKind) place in
//! the view's binding, spelled by the source cell. Its state identity adds the content hash of
//! its seed (`VarPath`), so a changed definition declares new cells. A reload that leaves the
//! view unchanged carries them, a version may drop them, and a new or changed view over a cell
//! holding state is refused (`src/ccl/design/mutability.md`, "Reloading a view").

mod derivative;
mod derive;
mod splice;
mod tidy;

use crate::ccl::lower::LoweringError;
use crate::ccl::provenance::NodeId;
use crate::chl_parser::ast::{self, Span};
use smol_str::SmolStr;

pub(crate) const CHANGES_PREFIX: &str = "$changes:";

/// The private binding of a declaration's transition batches. A frontend can
/// select it as an ordinary variable. No surface identifier contains `$`.
pub(crate) fn changes_name(view: &str) -> SmolStr {
    format!("{CHANGES_PREFIX}{view}").into()
}

/// A `def` that `@Materialize` decorates, as lowering found it.
#[derive(Debug, Clone)]
pub(crate) struct ViewDecl {
    /// The `let` binding the view's function.
    pub def: NodeId,
    /// The view's name as written.
    pub name: SmolStr,
    /// A deferred definition reads only the source mirror at its own installation site.
    pub deferred: bool,
}

pub(crate) fn not_at_top_level(span: Span) -> LoweringError {
    LoweringError::unsupported(
        span,
        "a materialized view is declared at a module's top level, not inside a block",
    )
}

/// Refuse a `@Materialize` declaration this slice does not compile: one with parameters, type parameters, no written result type, or a `causes` clause.
/// [`check_requires_transaction`] checks the `requires` clause once it is lowered.
pub(crate) fn check_declaration(
    materialize: &ast::Materialize,
    def: &ast::Stmt,
) -> Result<(), LoweringError> {
    let ast::Stmt::FunctionDef {
        name,
        type_params,
        params,
        output,
        causes,
        builtin,
        ..
    } = def
    else {
        unreachable!("`@Materialize` decorates a `def`")
    };
    for arg in &materialize.args {
        if !matches!(arg.name.node.as_str(), "realm" | "delay") {
            return Err(LoweringError::unsupported(
                arg.name.span,
                format!(
                    "`@Materialize` takes `realm=` and `delay=`, not `{}=`",
                    arg.name.node
                ),
            ));
        }
    }
    let refuse = |span: Span, why: &str| {
        Err(LoweringError::unsupported(
            span,
            format!("the materialized view `{}` {why}", name.node),
        ))
    };
    if let Some(span) = builtin {
        return refuse(*span, "is `@Builtin`: a view has a body the program writes");
    }
    if let Some(param) = type_params.first() {
        return refuse(
            param.name_span,
            "takes a type parameter; a view is one value, so it takes none",
        );
    }
    if let Some(param) = params.first() {
        return refuse(
            param.name_span,
            "takes a parameter; a view is one value, so it takes none",
        );
    }
    if output.is_none() {
        return refuse(
            name.span,
            "writes no result type; a view writes it, `def v() => T`",
        );
    }
    if let Some(span) = causes.span {
        return refuse(span, "has a `causes` clause; a view only reads");
    }
    Ok(())
}

/// Refuse the view `name` unless `annotation`, the lowered type its `def` states, requires a
/// transaction: a view reads cells, which a transaction pins.
pub(crate) fn check_requires_transaction(
    name: &ast::Spanned<SmolStr>,
    requires: &ast::Clause<ast::Requirement>,
    annotation: Option<&crate::ccl::Type>,
) -> Result<(), LoweringError> {
    let in_transaction = match annotation.map(crate::ccl::Type::peel_refinements) {
        Some(crate::ccl::Type::Fun { capabilities, .. }) => capabilities
            .stated_set()
            .is_some_and(|set| set.requires.iter().any(|r| r.transaction_realm().is_some())),
        _ => false,
    };
    if in_transaction {
        return Ok(());
    }
    Err(LoweringError::unsupported(
        requires.span.unwrap_or(name.span),
        format!(
            "the materialized view `{}` does not require `Transaction`; a view reads cells, so \
             it is `def v() => T requires Transaction`",
            name.node
        ),
    ))
}

pub(crate) use derive::{ViewBinder, Views, derive, map_value_parts};
pub(crate) use splice::splice;

/// A view the derivation refuses: the refusal at the subterm it names, and the view's
/// definition. The subterm can be a node of a library function's body inlined at the call,
/// such as the parameter's read that the argument replaced; the refusal is then placed at the
/// definition.
pub(crate) struct Refusal {
    pub(crate) error: crate::ccl::provenance::Located<String>,
    pub(crate) definition: NodeId,
}

/// What inlining needs to know about a program's materialized views. The inlining before the
/// derivation keeps each view's binding and its calls ([`Views::inlining`]). The inlining after
/// it moves no read of a hidden cell past a write of a cell the hidden cell is maintained from
/// ([`ViewInlining::after_derivation`]), because the splice puts the hidden cell's write there.
#[derive(Default)]
pub(crate) struct ViewInlining {
    kept: std::collections::HashSet<crate::ccl::Name>,
    maintained: std::collections::HashMap<crate::ccl::Name, Vec<crate::ccl::Name>>,
}

impl ViewInlining {
    /// The inlining of `expr`, which the derivation has run on: its maintenance bindings name
    /// each hidden cell's sources.
    pub(crate) fn after_derivation(expr: &crate::ccl::Expr) -> Self {
        ViewInlining {
            kept: Default::default(),
            maintained: splice::maintained_cells(expr),
        }
    }

    /// Whether `name` binds a materialized view the derivation has not run on yet.
    pub(crate) fn keeps(&self, name: &crate::ccl::Name) -> bool {
        self.kept.contains(name)
    }

    /// The cells `hidden` is maintained from: a write of one is a write of `hidden` once the
    /// splice has run.
    pub(crate) fn maintained_from(&self, hidden: &crate::ccl::Name) -> &[crate::ccl::Name] {
        self.maintained.get(hidden).map_or(&[], Vec::as_slice)
    }
}
