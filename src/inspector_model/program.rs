//! The [`InspectedProgram`] bundle — one compiled program's panes and indices,
//! assembled for the payload.
//!
//! [`InspectedProgram`] holds one [`PaneProjection`] per declared pane (that
//! pane's IR tree and its `SourceProjection`) and the pane-pair provenance
//! maps. [`build_payload`](InspectedProgram::build_payload) in `wire.rs` is its
//! consumer.
//!
//! There is no point-query layer: every static fact ships in the payload, and a
//! positional question ("which node is at this position") is answered by the
//! consumer over the shipped tables. See `src/inspector_model/design.md`, "The
//! usage model".
//!
//! No serde and no I/O: the wire types and their builders are `wire.rs`'s, the
//! shared IR walk is `walk.rs`'s, and the serialization is the
//! `inspector_server` module's.

use crate::ccl::Expr;
use crate::ccl::context::{CompiledProgram, Phase};
use crate::ccl::panes::{PANES, PaneKind};
use crate::ccl::provenance::{NodeId, ProvenanceMap, SourceProjection};
use crate::chl_parser::SourceMap;
use crate::interpreter::operator_graph::OperatorGraph;

/// The pane use→binder resolution runs over: the lowered, uniquified tree before
/// inference, where a source name occurs as often as it does in the program.
///
/// Must be one of [`PANES`]' names.
pub(super) const DEFINITIONS_PANE: &str = "pre-inference";

/// One pipeline pane's read-only projection: its IR tree and its
/// `SourceProjection`.
///
/// Each pane is self-contained: its nodes and their spans are resolved against
/// its own `(Expr, SourceProjection)` pair, never a sibling pane's projection.
/// The `id`/`label`/`kind` are the wire identifiers a [`PaneEntry`] emits.
///
/// [`PaneEntry`]: crate::inspector_model::wire::PaneEntry
pub(super) struct PaneProjection<'a> {
    /// Stable machine id — the pane's declared [`PaneSpec::name`](crate::ccl::panes::PaneSpec::name), e.g.
    /// `"pre-inference"`, `"post-inference"`, `"post-channelize"`.
    pub(super) id: &'static str,
    /// Human-readable label for the pane header, derived from `id`.
    pub(super) label: String,
    /// Discriminant for the pane kind: `"holes"` for a tree inference has not
    /// run on yet, `"typed"` for one it has, `"operators"` for the dataflow
    /// graph.
    pub(super) kind: &'static str,
    /// What this pane holds.
    pub(super) content: PaneContent<'a>,
    /// Node → attribution for this pane, materialized by folding this pane's
    /// rows.
    pub(super) projection: SourceProjection,
}

/// The read-only inspector model bundle: every pipeline pane plus the
/// source-level name index.
///
/// Built once via [`new`](Self::new) from a [`CompiledProgram`], and read by
/// [`build_payload`] alone. The bundle holds every pane so `build_payload`
/// needs only `&self` — no second borrow of the [`CompiledProgram`].
///
/// [`build_payload`]: Self::build_payload
pub(crate) struct InspectedProgram<'a> {
    /// Every file the program was compiled from. The root's text is the
    /// payload's `source.text`.
    sources: &'a SourceMap,
    /// The panes in order (upstream → downstream): pre-inference,
    /// post-inference, post-channelize, ….
    panes: Vec<PaneProjection<'a>>,
    /// The pane-pair provenance maps, aligned with `panes.windows(2)` — one per
    /// adjacent pane pair, folded from the rows the intervening phases wrote
    /// ([`CompiledProgram::materialize_panes`]). Drives the `paneLinks` payload
    /// (shipped dense, self-edges included). Empty for a single-pane model.
    pane_maps: Vec<ProvenanceMap<NodeId, NodeId>>,
    /// The names lowering resolved in types and module paths, which no pane's tree
    /// holds ([`CompiledProgram::resolved_names`]). Empty for a single-pane model.
    resolved_names: &'a [crate::ccl::lower::ResolvedName],
}

/// A pane's display label — its declared name, rendered for a pane header.
fn pane_label(pane: &str) -> String {
    format!("IR ({})", pane.to_uppercase())
}

/// Whether a pane's tree is typed: `"holes"` before inference has run, `"typed"`
/// at or after it. Read off the phases [`PANES`] declares rather than off a
/// pane's position, so inserting a pane cannot silently change another's kind.
///
/// Panics if `pane` is not a declared pane name, for the same reason
/// [`MaterializedPanes::projection`](crate::ccl::panes::MaterializedPanes::projection)
/// does: the names are compile-time literals, so a miss is a typo in a caller.
fn pane_kind(pane: &str) -> &'static str {
    let mut inference_has_run = false;
    for spec in PANES.iter() {
        inference_has_run |= spec.phases.contains(&Phase::Infer);
        if spec.name == pane {
            return match spec.content {
                PaneKind::Operators => "operators",
                PaneKind::Ir if inference_has_run => "typed",
                PaneKind::Ir => "holes",
            };
        }
    }
    panic!("no pane named {pane}");
}

/// What a pane holds, borrowed from the [`CompiledProgram`] that retained it.
///
/// The compiler's [`PaneKind`] says which a pane declares; this carries the value.
pub(super) enum PaneContent<'a> {
    /// An expression tree.
    Ir(&'a Expr),
    /// The dataflow operator graph.
    Operators(&'a OperatorGraph),
}

impl<'a> PaneContent<'a> {
    /// The expression tree, or `None` for an operator pane.
    pub(super) fn ir(&self) -> Option<&'a Expr> {
        match self {
            PaneContent::Ir(ir) => Some(ir),
            PaneContent::Operators(_) => None,
        }
    }
}

impl<'a> PaneProjection<'a> {
    /// Build a pane projection: keep the content borrow and take ownership of
    /// the materialized pane projection.
    fn build(
        id: &'static str,
        label: String,
        kind: &'static str,
        content: PaneContent<'a>,
        projection: SourceProjection,
    ) -> Self {
        PaneProjection {
            id,
            label,
            kind,
            content,
            projection,
        }
    }
}

impl<'a> InspectedProgram<'a> {
    /// Build the bundle from a compiled program: materialize one projection per
    /// pane and one map per adjacent pair
    /// ([`CompiledProgram::materialize_panes`]) and build the source-level name
    /// index.
    ///
    /// The pane list is **derived from [`PANES`]**, not spelled here: the pane
    /// id is the pane's declared name, the label is that name rendered for
    /// display, and the kind says whether inference has run at or before the
    /// pane. Adding a pane to `PANES` therefore adds a wire pane with no edit
    /// in this module — which is the whole reason the compiler declares the
    /// topology once.
    pub(crate) fn new(compiled: &'a CompiledProgram) -> Self {
        let materialized = compiled.materialize_panes();
        let mut trees = compiled.pane_trees().into_iter();
        // `PANES`, the pane contents and the materialized projections are the
        // same length by construction, so this zip drops nothing.
        let panes: Vec<_> = PANES
            .iter()
            .zip(materialized.projections)
            .map(|(spec, projection)| {
                let content = match spec.content {
                    PaneKind::Ir => PaneContent::Ir(
                        trees
                            .next()
                            .unwrap_or_else(|| unreachable!("one tree per declared IR pane")),
                    ),
                    PaneKind::Operators => PaneContent::Operators(&compiled.operator_graph),
                };
                PaneProjection::build(
                    spec.name,
                    pane_label(spec.name),
                    pane_kind(spec.name),
                    content,
                    projection,
                )
            })
            .collect();
        InspectedProgram {
            sources: compiled.sources(),
            panes,
            // Aligned with `panes.windows(2)` — `MaterializedPanes::pairs` is
            // already one shorter than its projections, in the same order.
            pane_maps: materialized.pairs.into_iter().map(|p| p.map).collect(),
            resolved_names: &compiled.resolved_names,
        }
    }

    /// Build from a single materialized pane, named by `pane`. Equivalent to
    /// [`new`](Self::new) for one pane: there is no adjacent pair, so
    /// [`build_payload`](Self::build_payload) ships a single pane with no pane
    /// links.
    ///
    /// `pane` must be one of [`PANES`]' names — a pane's wire id is the pane's
    /// declared name, so a model built over the post-channelize tree must say so.
    ///
    /// Test-only: it produces a second payload shape (one pane, no pane links),
    /// which is a shape to assert against and not one to serve. The entry
    /// surface is [`new`](Self::new) and
    /// [`build_payload`](Self::build_payload).
    #[cfg(test)]
    pub(super) fn from_parts(
        pane: &'static str,
        sources: &'a SourceMap,
        ir: &'a Expr,
        projection: SourceProjection,
    ) -> Self {
        let panes = vec![PaneProjection::build(
            pane,
            pane_label(pane),
            pane_kind(pane),
            PaneContent::Ir(ir),
            projection,
        )];
        InspectedProgram {
            sources,
            panes,
            pane_maps: Vec::new(),
            resolved_names: &[],
        }
    }

    /// The panes in order (for the payload's `panes` enumeration).
    pub(super) fn panes(&self) -> &[PaneProjection<'a>] {
        &self.panes
    }

    /// The pane-pair provenance maps, aligned with `panes.windows(2)` — for the
    /// payload's `paneLinks` (see [`build_payload`](Self::build_payload)).
    pub(super) fn pane_maps(&self) -> &[ProvenanceMap<NodeId, NodeId>] {
        &self.pane_maps
    }

    /// Every file the program was compiled from.
    pub(super) fn sources(&self) -> &SourceMap {
        self.sources
    }

    /// The root file's text (the payload's `source.text`).
    pub(super) fn source_text(&self) -> &str {
        self.sources.text(self.sources.root())
    }

    /// The source-level name index (for the payload's `definitions`).
    /// Every resolved use→binder pair, over the **pre-inference** pane: the tree
    /// where a source name occurs as often as it does in the program, before
    /// monomorphization copies a `def` body per specialization.
    ///
    /// The pane is named rather than positional, so inserting a pane ahead of it
    /// cannot silently change which tree resolves names. A model built over some
    /// other single pane (`from_parts`, a test constructor) has no pre-inference
    /// tree and resolves nothing.
    ///
    /// See [`definitions`](super::definitions) for why the IR answers this.
    pub(super) fn definitions(&self) -> Vec<super::definitions::Definition> {
        let Some(pane) = self.panes.iter().find(|p| p.id == DEFINITIONS_PANE) else {
            return Vec::new();
        };
        let ir = pane
            .content
            .ir()
            .unwrap_or_else(|| unreachable!("{DEFINITIONS_PANE} is an IR pane"));
        super::definitions::definitions(ir, &pane.projection, self.sources, self.resolved_names)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::TypedExprNode;
    use crate::ccl::context::Phase;
    use crate::ccl::context::{GlobalContext, compile_program};
    use crate::ccl::load::LoadedProgram;
    use crate::ccl::provenance::Nature;
    use crate::interpreter::Consumer;

    /// Compile a CHL program for inspection. Returns the whole
    /// [`CompiledProgram`] so a [`InspectedProgram`] can borrow all its projections.
    fn compile(code: &str) -> CompiledProgram {
        let mut ctx = GlobalContext::default();
        let consumer: Box<dyn Consumer> = Box::new(|| {});
        compile_program(&mut ctx, &LoadedProgram::test(code), consumer).expect("program compiles")
    }

    /// The specialization-wrapper `Let`s that `coalesce_generalized_let`
    /// synthesizes for a let-polymorphic definition used at multiple types
    /// carry an attribution (tagged `via: Infer, nature: Expansion`, blaming the
    /// generalized `let`'s source span) rather than empty origins. This is the
    /// precise post-inference provenance edge for the wrapper.
    #[test]
    fn generalized_let_wrappers_carry_mono_attribution() {
        use crate::ccl::names::{Name, SyntheticKind};

        // `dup` is generalized and applied at two distinct element types,
        // forcing monomorphization to synthesize a `__mono` wrapper `Let` per
        // use type.
        let code = indoc::indoc! {r#"
            dup = \x -> (x, x)
            a = dup(1)
            b = dup(2 == 2)
            a
            "#};
        let prog = compile(code);
        let panes = prog.materialize_panes();

        fn collect_mono_lets<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
            if let TypedExprNode::Let { binding, .. } = &e.node
                && matches!(
                    binding.name,
                    Name::Synthetic {
                        kind: SyntheticKind::Mono(_),
                        ..
                    }
                )
            {
                out.push(e);
            }
            for c in e.child_exprs() {
                collect_mono_lets(c, out);
            }
        }
        let mut wrappers = Vec::new();
        collect_mono_lets(&prog.post_inference_ir, &mut wrappers);

        assert!(
            !wrappers.is_empty(),
            "a let-polymorphic def used at two types must synthesize __mono wrapper Lets"
        );
        for w in wrappers {
            let attr = panes
                .projection("post-inference")
                .get(&w.node_id())
                .unwrap_or_else(|| panic!("wrapper Let {:?} has no attribution", w.node_id()));
            let tag = &attr.rewritten;
            assert_eq!(tag.via, Phase::Infer, "wrapper is rewritten via Infer");
            assert_eq!(
                tag.nature,
                Nature::Expansion,
                "a __mono wrapper is an Expansion (Derived), not Machinery",
            );
            assert!(
                !attr.spans.is_empty(),
                "wrapper attribution must blame the generalized let's source span(s)"
            );
        }
    }

    /// The post-channelize pane projection is *complete* for the post-channelize tree
    /// — every node resolves (the fully-folded Inline/Channelize rows leave no
    /// node absent). The "unresolved" category is structurally impossible in the
    /// post-channelize pane.
    #[test]
    fn post_channelize_projection_covers_every_post_channelize_node() {
        // A let-polymorphic def (so the post-channelize tree still holds the
        // pre-mono original `dup`, which the post-inference tree replaces with
        // specialization clones).
        let code = indoc::indoc! {r#"
            dup = \x -> (x, x)
            a = dup(1)
            b = dup(2 == 2)
            a
            "#};
        let prog = compile(code);
        let panes = prog.materialize_panes();

        fn check(e: &Expr, projection: &SourceProjection, missing: &mut Vec<u64>) {
            if !projection.contains_key(&e.node_id()) {
                missing.push(e.node_id().as_u64());
            }
            for c in e.child_exprs() {
                check(c, projection, missing);
            }
        }
        let mut missing = Vec::new();
        check(
            &prog.post_channelize_ir,
            panes.projection("post-channelize"),
            &mut missing,
        );
        assert!(
            missing.is_empty(),
            "post-channelize nodes left with no attribution (projection incomplete): {missing:?}"
        );
    }
}
