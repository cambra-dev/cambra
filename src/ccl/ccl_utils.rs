//! Miscellaneous utilities for working with CCL.

use crate::ccl::Label;
use crate::ccl::infer::solver::Closed;
use crate::ccl::infer::solver::Solver;
use crate::ccl::infer::solver::Vars;
use crate::ccl::{Occurrence, RecordEntry};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use crate::ccl::feed_nest::FeedValue;
use crate::ccl::subst::Subst;
use crate::ccl::{
    BaseType, BinOpKind, BindingTransparency, Branch, Builtin, Expr, F_ENTRY_ACCESSES, F_WRITES,
    FieldKey, HeldTerm, Lit, LogicKind, Name, PredicateId, ProjKey, Refinement, RefinementSet,
    Type, TypedBinding, TypedExprNode, UnaryOpKind, V_FIRED, V_IDLE,
};
use crate::ccl::{Duplicate, Ids};

/// Disjoin control-flow `paths` into one boolean gate: where a write or a feed fires, true
/// exactly where some path reaches it. Short-circuits a literal `true` path and skips a
/// literal `false`, so a spine write folds to `true` (not `true or true or …`). `empty` is
/// the value of an empty disjunction.
pub fn disjoin(paths: impl IntoIterator<Item = Expr>, empty: bool, bool_ty: &Type) -> Expr {
    let lit = |b: bool| Expr::new(TypedExprNode::Lit(Lit::Bool(b))).with_ty(bool_ty.clone());
    let mut acc: Option<Expr> = None;
    for p in paths {
        match &p.node {
            TypedExprNode::Lit(Lit::Bool(true)) => return lit(true),
            TypedExprNode::Lit(Lit::Bool(false)) => continue,
            _ => {}
        }
        acc = Some(match acc {
            None => p,
            Some(prev) => {
                Expr::binop(prev, BinOpKind::BoolLogic(LogicKind::Or), p).with_ty(bool_ty.clone())
            }
        });
    }
    acc.unwrap_or_else(|| lit(empty))
}

/// Whether `name` is spelled in the type of `expr` or of any node under it.
///
/// A type above `expr` can only have taken the name through `expr`'s own type,
/// so a name absent here is absent from every type in the tree.
///
/// The question a pass asks before dropping an opaque binder: a type lifted past
/// one keeps the binder rather than its definiens
/// ([`BindingTransparency`](crate::ccl::BindingTransparency)), so a binding some
/// type spells has a reader the term does not show.
pub(crate) fn spelled_in_a_type(expr: &Expr, name: &Name) -> bool {
    crate::ccl::subst::type_free_vars(&expr.ty).contains(name)
        || expr.any_child(|c| spelled_in_a_type(c, name))
}

/// A `Unit` literal stamped with `Base(Unit)` — the value of a mutable write, and
/// of the `true` arm a `match` without a `case _:` gains.
pub(crate) fn unit_expr() -> Expr {
    let mut u = Expr::new(TypedExprNode::Lit(Lit::Unit));
    u.ty = Type::Base(BaseType::Unit);
    u
}

/// Rewrite a tag-dispatching `Case` into the boolean-guard `Case` the writer walk
/// is built from ([`Builtin::VariantIs`](crate::ccl::Builtin::VariantIs)
/// for why the guard is a total test rather than a projection).
///
/// Each arm's `Pattern` becomes a `variant_is(tag)` guard over the scrutinee, and
/// the arm's `variant_project(tag)` is substituted for its payload binder, so the
/// arm reads as `if` does. A `match` without a `case _:` arm gains the trailing
/// `true → unit` carry every lowered guard-`Case` ends in — the position where
/// the accumulators keep their previous value. The arms partition the tags, so
/// the decision commits at every position where a guard-`Case` leaves the
/// changelog sparse.
///
/// The writer walk ([`crate::ccl::mut_elim`]'s `WriterWalk`) dispatches on a guard and
/// reads no `Pattern`. It merges a writer's arms into one decision, and it gives each
/// feed of a loop's step the guards of the path it fires on, by which `channelize`
/// restricts the loop's source. The rewrite runs in a phase rather than at lowering
/// because both builtins are minted after inference.
///
/// The scrutinee is substituted too, not bound. The writer hoists a sub-expression of
/// the arm into a `__to_<feed>` decision field, so a `let` inside the arm strands its
/// binder there, and a `let` around the `Case` puts its name in the write set, where it
/// escapes the writer lambda. A loop's `match` scrutinee is the iteration variable or a
/// projection of it, so the copies are reads.
pub(crate) fn tag_case_to_guard_case_in(vars: &mut dyn Vars, case: Expr) -> Expr {
    let case_ty = case.ty.clone();
    let TypedExprNode::Case {
        scrutinee,
        branches,
        refuted,
    } = case.node
    else {
        unreachable!("caller guarantees a Case")
    };
    let scrut = *scrutinee.expect("caller guarantees a tag-dispatching Case");
    let bool_ty = Type::Base(BaseType::Bool);
    let mut has_default = false;
    let mut out: Vec<Branch> = Vec::with_capacity(branches.len() + 1);
    for br in branches {
        let Some(pat) = br.pattern else {
            // A `case _:` arm is already the fallback the trailing `true` guard
            // names, and lowering has placed it last.
            has_default = true;
            out.push(Branch {
                pattern: None,
                guard: br.guard,
                body: br.body,
            });
            continue;
        };
        let guard = tag_test(&scrut, pat.tag());
        let payload_ty = pat.binding.ty.clone();
        let mut payload = Expr::apply(
            scrut.duplicate(),
            Expr::builtin(Builtin::VariantProject(FieldKey::Name(pat.tag())))
                .with_ty(Type::fun(scrut.ty.clone(), payload_ty.clone())),
        );
        payload.ty = payload_ty;
        // In place: the arm is the same arm, so its nodes keep their ids.
        let mut body = br.body;
        Subst::discharge_in_place_in(vars, &mut body, &pat.binding.name, &payload);
        out.push(Branch {
            pattern: None,
            guard,
            body,
        });
    }
    if !has_default {
        let mut t = Expr::new(TypedExprNode::Lit(Lit::Bool(true)));
        t.ty = bool_ty;
        out.push(Branch {
            pattern: None,
            guard: t,
            body: unit_expr(),
        });
    }
    let mut rebuilt = Expr::new(TypedExprNode::Case {
        scrutinee: None,
        branches: out,
        refuted,
    });
    rebuilt.ty = case_ty;
    rebuilt
}

/// [`tag_case_to_guard_case_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub(crate) fn tag_case_to_guard_case(case: Expr) -> Expr {
    tag_case_to_guard_case_in(&mut Closed::default(), case)
}

/// [`tag_case_to_guard_case`] for a `match` that selects a value. Its tags are exhaustive, so
/// the last arm needs no test, and it becomes the trailing `true` arm in place of the `unit`
/// arm a statement's `match` falls through to.
pub(crate) fn value_tag_case_to_guard_case(case: Expr) -> Expr {
    let has_default = matches!(&case.node, TypedExprNode::Case { branches, .. }
        if branches.last().is_some_and(|b| b.pattern.is_none()));
    let mut guarded = tag_case_to_guard_case(case);
    if !has_default {
        let TypedExprNode::Case { branches, .. } = &mut guarded.node else {
            unreachable!("tag_case_to_guard_case builds a Case")
        };
        let fallthrough = branches
            .pop()
            .expect("tag_case_to_guard_case appends the fall-through arm");
        branches.last_mut().expect("a match has an arm").guard = fallthrough.guard;
    }
    guarded
}
/// `scrut ▷ variant_is(tag)`: the guard a tag-dispatching arm reads as.
pub(crate) fn tag_test(scrut: &Expr, tag: Label) -> Expr {
    let bool_ty = Type::Base(BaseType::Bool);
    let mut test = Expr::apply(
        scrut.duplicate(),
        Expr::builtin(Builtin::VariantIs(FieldKey::Name(tag)))
            .with_ty(Type::fun(scrut.ty.clone(), bool_ty.clone())),
    );
    test.ty = bool_ty;
    test
}

/// Assemble a writer **decision**: the record `{writes: {𝑘: …}, __to_<feed>: …, …}` — the
/// single encoding shared by the transaction writer ([`crate::ccl::transact_phase`]) and the
/// induction writer ([`crate::ccl::mut_elim`]). Both feed it to the interpreter through the
/// same `body_decision_at` decoder, so the shape is built in exactly one place.
///
/// `writes` are `(key, value, fire, declared)` in write-set order, each written at its variable's
/// declared type. `feeds` are `(field, value, fire)` in tap order, each fed at its
/// [`FeedValue`]'s row type `𝑉`. Each entry holds `` {`fired{𝑉} | `idle} ``
/// ([`V_FIRED`](crate::ccl::V_FIRED)): the value at the positions its `fire` path admits, and
/// `` `idle `` elsewhere, so a write holds a value only where the decision writes it and a reply
/// only where it is sent. A decision that fires
/// nothing writes nothing: a transaction that denies, or an induction position that carries
/// every accumulator. An empty write set is the empty product, `unit`.
///
/// The tag rather than a companion `Bool` is what lets a value be domain-restricted. A gate
/// beside a same-position value obliges the value to answer wherever the record exists, and
/// an arm's `variant_project` answers only on its own arm's positions; under the tag, the
/// non-firing positions are `` `idle `` and the value is asked for nowhere else.
pub(crate) fn writer_decision(
    writes: &[(Label, Expr, Expr, Type)],
    feeds: &[(Label, FeedValue, Expr)],
    entry_accesses: Option<Expr>,
) -> Expr {
    let written: Vec<(Label, Expr)> = writes
        .iter()
        .map(|(key, value, fire, declared)| {
            (
                key.clone(),
                tap_gated(fire.duplicate(), value.duplicate(), declared.clone()),
            )
        })
        .collect();
    let fed: Vec<(Label, Expr)> = feeds
        .iter()
        .map(|(field, value, fire)| {
            (
                field.clone(),
                tap_gated(fire.duplicate(), value.value.duplicate(), value.row.clone()),
            )
        })
        .collect();
    let record = |fields: Vec<(Label, Expr)>| {
        if fields.is_empty() {
            return unit_expr();
        }
        let ty = Type::record(
            fields
                .iter()
                .map(|(k, v)| (k.clone(), v.ty.clone()))
                .collect(),
        );
        Expr::new(TypedExprNode::Record(RecordEntry::minted(fields))).with_ty(ty)
    };
    let mut fields = vec![(F_WRITES, record(written))];
    if let Some(entries) = entry_accesses {
        fields.push((F_ENTRY_ACCESSES, entries));
    }
    fields.extend(fed);
    record(fields)
}

/// Whether `label` names a tap of a [`writer_decision`]: any field but the two it builds from
/// the writer's own operands, `writes` and `entry_accesses`.
pub(crate) fn is_decision_tap(label: &Label) -> bool {
    label != F_WRITES && label != F_ENTRY_ACCESSES
}

/// The type of field `field` of a writer decision's record type `decision_ty`, peeling its
/// refinements ([`writer_decision`]).
pub fn decision_field_ty(decision_ty: &Type, field: &Label) -> Type {
    match decision_ty.peel_refinements() {
        Type::Record(fields) => fields
            .iter()
            .find(|(k, _)| k == field)
            .unwrap_or_else(|| panic!("a writer decision lacks field `{field}`: {decision_ty}"))
            .1
            .clone(),
        other => panic!("expected a writer decision record, got {other}"),
    }
}

/// The steps of a view of key `key`'s writes out of a decision history:
/// ``.writes ≫ .𝑘 ≫ variant_project(`fired)``, which holds the value at the positions that
/// write the key and drops the rest ([`writer_decision`]).
pub fn write_view_steps(decision_ty: &Type, key: &Label, value_ty: &Type) -> Vec<Expr> {
    let writes_ty = decision_field_ty(decision_ty, &F_WRITES);
    let tap_ty = tap_variant_ty(value_ty.clone());
    vec![
        Expr::proj_field(F_WRITES).with_ty(Type::fun(decision_ty.clone(), writes_ty.clone())),
        Expr::proj_field(key.clone()).with_ty(Type::fun(writes_ty, tap_ty)),
        fired_project(value_ty.clone()),
    ]
}

/// The tap variant type `` {`fired{𝑉} | `idle} `` over a fed value type `𝑉`.
///
/// Tag order is `fired`=0, `idle`=1 — the positions [`tap_fired`]/[`tap_idle`]
/// inject and `body_decision_at` decodes.
pub fn tap_variant_ty(value_ty: Type) -> Type {
    Type::variant(vec![
        (FieldKey::Name(V_FIRED), value_ty),
        (FieldKey::Name(V_IDLE), Type::Base(BaseType::Unit)),
    ])
}

/// `` `fired(value) `` — a tap carrying its fed value at `value_ty`, which `value` inhabits: a
/// write states its variable's declared type and a feed its row type, either of which may be
/// wider than the value's own type, refined by the values it was computed from.
pub fn tap_fired(value: Expr, value_ty: Type) -> Expr {
    let ty = tap_variant_ty(value_ty.clone());
    let wrap = Expr::builtin(Builtin::VariantWrap(FieldKey::Name(V_FIRED)))
        .with_ty(Type::fun(value_ty, ty.clone()));
    Expr::apply(value, wrap).with_ty(ty)
}

/// `` `idle `` — a tap that did not fire, at the fed value type `𝑉` the firing
/// positions carry.
pub fn tap_idle(value_ty: Type) -> Expr {
    let ty = tap_variant_ty(value_ty);
    let wrap = Expr::builtin(Builtin::VariantWrap(FieldKey::Name(V_IDLE)))
        .with_ty(Type::fun(Type::Base(BaseType::Unit), ty.clone()));
    Expr::apply(unit_expr(), wrap).with_ty(ty)
}

/// A value at `value_ty` under a `fire` path: `` { fire → `fired(value); true → `idle } ``, or
/// `` `fired(value) `` where `fire` is the literal `true` and `` `idle `` where it is `false`.
///
/// A two-arm value-`Case`, the shape a conditional write already takes, so
/// `lambda_elim`'s C-form compiles it with no new machinery — and the `` `idle ``
/// arm is what re-totals the tap over the positions `value` does not answer at.
pub(crate) fn tap_gated(fire: Expr, value: Expr, value_ty: Type) -> Expr {
    match fire.node {
        TypedExprNode::Lit(Lit::Bool(true)) => return tap_fired(value, value_ty),
        TypedExprNode::Lit(Lit::Bool(false)) => return tap_idle(value_ty),
        _ => {}
    }
    let fired = tap_fired(value, value_ty.clone());
    let ty = fired.ty.clone();
    let mut t = Expr::new(TypedExprNode::Lit(Lit::Bool(true)));
    t.ty = Type::Base(BaseType::Bool);
    let mut case = Expr::new(TypedExprNode::Case {
        scrutinee: None,
        branches: vec![
            Branch {
                pattern: None,
                guard: fire,
                body: fired,
            },
            Branch {
                pattern: None,
                guard: t,
                body: tap_idle(value_ty),
            },
        ],
        refuted: Default::default(),
    });
    case.ty = ty;
    case
}

/// `value` kept at the positions where `condition` holds, over an unrefined domain:
/// `` source ≫ (λ binder → {condition → `fired(value); true → `idle} ▷ variant_project(`fired)) ``,
/// or `` step ≫ variant_project(`fired) `` where there is no `source`. `around` wraps the tap in
/// what the step binds ahead of it, such as the `let`s ahead of a feed, and `fun_kind` is the
/// step's kind. The projection stays inside the step, so loop extraction can bind the source's
/// position around a step whose input type depends on it.
///
/// The form a condition takes where a refinement of the domain would state it in a type that
/// cannot: a site in a branch, whose condition reads the bindings around it
/// (`transact_phase`'s `gated_source`), and a feed whose condition reads a value a recursive
/// group computes (`channelize`'s `gated_contribution`; `src/ccl/design/mutability.md`, "A
/// condition the channel's type cannot state").
pub(crate) fn gate_values_in(
    vars: &mut dyn Vars,
    source: Option<Expr>,
    binder: &TypedBinding,
    fun_kind: crate::ccl::ty::FunKind,
    condition: Expr,
    value: Expr,
    around: impl FnOnce(Expr) -> Expr,
) -> Expr {
    let value_ty = value.ty.clone();
    assert!(
        !crate::ccl::subst::type_free_vars(&value_ty).contains(&binder.name),
        "a gated value's type reads the gate's binder `{}`; value gating currently requires \
         a uniform payload type: {value_ty}",
        binder.name
    );
    let body = around(tap_gated(condition, value, value_ty.clone()));
    let body = if source.is_some() {
        Expr::apply(body, fired_project(value_ty.clone())).with_ty(value_ty.clone())
    } else {
        body
    };
    let ty = Type::fun_over_in(
        vars,
        binder.name.clone(),
        binder.ty.clone(),
        body.ty.clone(),
        fun_kind,
    );
    let step = Expr::lambda(
        &binder.name,
        binder.occurrence.duplicate(),
        binder.ty.clone(),
        body,
    )
    .with_ty(ty);
    match source {
        Some(source) => compose_typed_or_hole_in(vars, vec![source, step]),
        // The source-less data lambda lifts one total row. Projection then filters that
        // collection, rather than making its row's value partial.
        None => compose_typed_or_hole_in(vars, vec![step, fired_project(value_ty)]),
    }
}

/// [`gate_values_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub(crate) fn gate_values(
    source: Option<Expr>,
    binder: &TypedBinding,
    fun_kind: crate::ccl::ty::FunKind,
    condition: Expr,
    value: Expr,
    around: impl FnOnce(Expr) -> Expr,
) -> Expr {
    gate_values_in(
        &mut Closed::default(),
        source,
        binder,
        fun_kind,
        condition,
        value,
        around,
    )
}

/// The type of a **history**: the total function `𝐷 ⤇ 𝑉` a mutable variable, a feed
/// channel, or a commit log denotes over its sequencing domain (`mutability.md`,
/// "The model: histories and causal recursion").
///
/// A collection, and so [`crate::ccl::ty::FunKind::Data`]: the engine stores one value per
/// position of the domain — an induction store's changelog, a commit log — and every read is
/// a read at a position (`get_prev_seq`, `get_prev_txn`, `final_or_default`, `final_read`).
/// A view of a history is a history too, but it is built by *carrying* the head's kind
/// through the compose ([`Type::fun_like`]) rather than by restating this.
///
/// One history has several spellings — the binding, the record field holding it, the
/// tuple slot a causal accessor reads it from — and they have to agree, so they all say
/// this rather than each reaching for [`Type::fun`].
pub fn history_ty(domain_ty: &Type, value_ty: &Type) -> Type {
    Type::data_fun(domain_ty.clone(), value_ty.clone())
}

/// Rewrite every tag-dispatching `Case` in `expr` into the guard-`Case` its
/// consumers read ([`tag_case_to_guard_case`]).
///
/// Applied to a whole body when that body has more than one consumer, rather than
/// at each consumption point: the writer walk converts as it walks
/// ([`crate::ccl::mut_elim`]'s `WriterWalk`), for a recurrence's writer and a feed-only
/// loop's step alike, but a transaction block goes to both a footprint scan and a
/// decision walk, and a consumer left un-taught reads a `Pattern` it has no arm for.
///
/// **Statement position only**, which the `Unit` type identifies: an arm in
/// statement position is a chain of effects ending in `unit`, and a `match`
/// without a `case _:` gains a `true → unit` arm in the rewrite, which types only
/// against arms that are themselves `unit`. A value-position `match` keeps the
/// projection fan-out `lambda_elim` compiles it to.
pub(crate) fn statement_tag_cases_to_guards(vars: &mut dyn Vars, expr: Expr) -> Expr {
    let mut expr = expr;
    expr.map_children(|x| statement_tag_cases_to_guards(vars, x));
    if matches!(
        &expr.node,
        TypedExprNode::Case {
            scrutinee: Some(_),
            ..
        }
    ) && matches!(expr.ty, Type::Base(BaseType::Unit))
    {
        return tag_case_to_guard_case_in(vars, expr);
    }
    expr
}

/// The point-free one-arm eliminator ``variant_project(`fired) : {`fired{𝑉} |
/// `idle} ⇒ 𝑉`` reading a tap's fed value — appended after a `.__to_<defer>`
/// read so the channel carries the positions the tap fired at.
///
/// The restriction is the point: a channel assembled from a tap holds what the
/// program fed and nothing at the positions it fed nothing, which is the same
/// domain a fanned-out conditional feed produces
/// ([`crate::ccl::channelize`]). `` `idle `` positions drop out of the eliminated
/// collection, so the `` `fired `` payload need answer nowhere else.
pub fn fired_project(value_ty: Type) -> Expr {
    let tap_ty = tap_variant_ty(value_ty.clone());
    Expr::builtin(Builtin::VariantProject(FieldKey::Name(V_FIRED)))
        .with_ty(Type::fun(tap_ty, value_ty))
}

/// Returns `true` if `expr` directly references the given built-in primitive.
pub(crate) fn is_builtin(expr: &Expr, b: Builtin) -> bool {
    matches!(&expr.node, TypedExprNode::Builtin(x) if *x == b)
}

/// Whether `e` is a chain-head **iteration-source marker** `iterate(pred)` —
/// `Apply(pred, Builtin::Iterate)`. Planning inserts these into the *term tree*
/// ([`crate::ccl::planning::insert_iterate_markers`]) to mark an extent as an
/// iteration site; `iterate ≫ src` denotes exactly `src` (the marker is
/// denotation-neutral).
pub(crate) fn is_iterate_marker(e: &Expr) -> bool {
    matches!(&e.node, TypedExprNode::Apply { function, .. } if is_builtin(function, Builtin::Iterate))
}

/// Strip chain-head `iterate` source markers from a term, flattening the
/// `Compose` chains they head (`iterate ≫ src` ⟹ `src`).
///
/// Used when a term value is substituted **into a type** (a refinement
/// predicate — e.g. the §6.2 move-site discharge of a `let`-bound collection
/// into a refined domain like a join predicate `{d | __elem ▷ (.0 ≫ a) …}`). A
/// refinement predicate is a *denotational* term; the `iterate` marker is a
/// term-tree planning artifact with no meaning there, and leaving it in makes
/// the predicate churn under `simplify` (nested-`Compose` vs `flatten_compose`)
/// and diverge from inference's (pre-marker) copy at the post-planning
/// typecheck. Since `iterate` is denotation-neutral, dropping it recovers the
/// collection's value unchanged.
///
/// A `restrict`/`filter_values` marker is deliberately **not** stripped — it is
/// a real filter and part of the denotation; a filtered source reaching a
/// predicate is an unsupported case caught loudly by
/// [`debug_assert_no_iteration_markers_in_type`] rather than silently mis-stripped.
///
/// The copies it makes keep or freshen ids as `ids` says: it runs on a predicate a substitution
/// just rewrote, and copies as that substitution does.
pub(crate) fn strip_iterate_markers(e: &Expr, ids: Ids) -> Expr {
    let mut out = e.copied(ids);
    out.map_children(|c| strip_iterate_markers(&c, ids));
    if let TypedExprNode::Compose(elts) = &out.node {
        let mut flat: Vec<Expr> = Vec::new();
        for elt in elts {
            if is_iterate_marker(elt) {
                continue; // drop the neutral source marker
            }
            match &elt.node {
                // Splice a nested compose the substitution created (e.g.
                // `(a ≫ f)[a ↦ iterate ≫ xs]` = `(iterate ≫ xs) ≫ f`).
                TypedExprNode::Compose(inner) => flat.extend(inner.iter().map(|e| e.copied(ids))),
                _ => flat.push(elt.copied(ids)),
            }
        }
        return match flat.len() {
            0 => out,
            // A one-element chain is its element, which carries its own type and
            // annotation. The compose node's slots are dropped, so a chain whose kind
            // stamp says something its surviving element does not would lose it here;
            // no chain that collapses to one element carries a stamp, because the
            // stamped chains lowering mints have no `iterate` marker to strip.
            1 => {
                debug_assert!(
                    out.user_annotation.is_none(),
                    "a `Compose` collapsing to one element carries a stamp the element \
                     does not: {:?}",
                    out.user_annotation,
                );
                flat.into_iter().next().expect("len == 1")
            }
            // The node's own slots survive, so the elements are replaced in place rather
            // than rebuilt around them. `user_annotation` is the kind stamp lowering puts
            // on a chain it mints — `present_key_domain`'s `c ≫ key` is one, and it lives
            // inside a refinement predicate, so this is the only rewrite it passes
            // through. Without the stamp it reaches inference as a `Compose` with no kind
            // (`src/ccl/design/type-inference.md`, "4.6 Data vs compute functions").
            _ => {
                out.node = TypedExprNode::Compose(flat);
                out
            }
        };
    }
    out
}

/// Whether `e` binds a transparent `let` anywhere in its term tree.
///
/// The guard on [`discharge_transparent_lets`], so a predicate already in that
/// form keeps its `Rc` rather than being rebuilt into an equal copy.
fn binds_a_transparent_let(e: &Expr) -> bool {
    matches!(
        &e.node,
        TypedExprNode::Let { binding, .. } if binding.transparency == BindingTransparency::Transparent
    ) || e.any_child(binds_a_transparent_let)
}

/// Substitute away a predicate's transparent `let` bindings
/// (`let x = e in b` ⟹ `b[x ↦ e]`).
///
/// A refinement predicate is a *denotational* term, and a `let` there names a
/// sub-term rather than saying which values the refinement admits, so one
/// predicate reaches a comparison under two spellings. A-normalization
/// (`src/ccl/anf.rs`) names every compound operand, so a definiens
/// [`crate::ccl::inline`] substitutes into a predicate carries those names, while
/// the copy whose single occurrence inlining's read-once rule already moved into
/// place does not. The deficit rule in `src/ccl/infer/solver/constrain.rs`
/// compares predicates structurally ([`Refinement`]'s `PartialEq`), so the two
/// spellings read as a refinement the subtype lacks. Discharging the bindings
/// puts both in one form. It also keeps the predicate inside the SMT encoder's
/// fragment, which has no `Let` arm and reports one as unencodable
/// (`src/ccl/infer/solver/smt.rs`).
///
/// **Transparent bindings only.** An opaque binder withholds its definiens
/// because the definiens does not determine the value — a mutable-variable read
/// is the case (`src/ccl/mut_read.rs`) — so substituting one back names a
/// variable holding no single value in a position that must denote one.
pub(crate) fn discharge_transparent_lets_in(vars: &mut dyn Vars, r: &Refinement) -> Refinement {
    if !binds_a_transparent_let(&r.predicate) {
        return r.clone();
    }
    // The rewrite copies the definiens into each occurrence it fills, so it runs
    // under a recording naming the source predicate's own root — as
    // `Subst::force_refinement`'s does for the transport this normalizes after.
    let _g = crate::ccl::provenance::enter(
        r.predicate.node_id(),
        "predicate.discharge_transparent_lets",
        crate::ccl::provenance::Nature::Machinery,
    );
    Refinement::born(Rc::new(discharge_transparent_lets_in_term(
        vars,
        &r.predicate,
    )))
}

/// [`discharge_transparent_lets_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub(crate) fn discharge_transparent_lets(r: &Refinement) -> Refinement {
    discharge_transparent_lets_in(&mut Closed::default(), r)
}

/// `term` in the spelling a predicate states it in, its transparent `let`s discharged
/// ([`discharge_transparent_lets`]): the form for a term a substitution puts into a type, a
/// `let`'s definition or an application's argument, so the predicate that results needs no
/// normalizing before it is compared.
pub(crate) fn predicate_term(vars: &mut dyn Vars, term: &Expr) -> Expr {
    // A call's argument list is read as the value it passes ([`Expr::erase_argument_lists`]).
    let mut out = if !binds_a_transparent_let(term) {
        term.clone_preserving_ids()
    } else {
        let _g = crate::ccl::provenance::enter(
            term.node_id(),
            "predicate.discharge_transparent_lets",
            crate::ccl::provenance::Nature::Machinery,
        );
        discharge_transparent_lets_in_term(vars, term)
    };
    out.erase_argument_lists();
    out
}

/// The normal form of a predicate term, the form refinements are compared and hashed in
/// (`src/ccl/design/type-inference.md`, "Predicates are compared by normal form").
///
/// Passes rewrite the terms a predicate holds: A-normalization names operands, and lambda
/// elimination spells a definition point-free while a type's copy of it keeps the lambdas. Each
/// spelling denotes one value, and the normal form is the spelling they share:
///
/// - a transparent `let` is discharged, and `𝑎 ▷ (λ 𝑥 → 𝑏)` reduces to `𝑏[𝑥 ↦ 𝑎]`;
/// - an applied `cast` reads its value: `𝑎 ▷ cast(𝑣)` is `𝑎 ▷ 𝑣`, since a cast re-views a
///   collection's domain and leaves what it holds at a key;
/// - every eliminated combinator applied to an argument reads back to the term it stands for:
///   `id`, `const`, a `zip` pairing, `apply`, a binary or unary operator, a chain, `curry`
///   (`𝑥 ▷ (𝑓 ▷ curry)` is `λ 𝑦 → (𝑥, 𝑦) ▷ 𝑓`) and `uncurry`;
/// - a value `Case` eliminated over its input, `𝑥 ▷ (⊔ᵢ (π̂ᵢ ▷ filter_values ≫ 𝑒ᵢ))`, reads back
///   as `{ 𝑔ᵢ → 𝑥 ▷ 𝑒ᵢ }`, each guard its leg's first-match gate with the earlier guards peeled
///   off ([`read_fan_out`]);
/// - a value `Case` compiled to one position per arm, `(⊎ᵢ (𝑒ᵢ ▷ const)) ▷ final_or_default`,
///   reads back as `{ 𝑔ᵢ → 𝑒ᵢ }`, each guard read from its arm's domain
///   ([`read_value_case_cform`]);
/// - a form planning stages reads as what it stages, since an application only reaches keys in
///   its function's domain: `curry_over` as `curry` of its morphism; `𝑥 ▷ (𝑚 ▷ filter_values)`,
///   `𝑥 ▷ (𝑝 ▷ iterate)`, `𝑥 ▷ (𝑐 ▷ map_domain)`, `𝑥 ▷ (𝑢 ▷ (𝑝 ▷ restrict))` and
///   `𝑥 ▷ (𝑘 ▷ (𝑓 ▷ converse))` as `𝑥`; a chain `iterate ≫ 𝑓` as `𝑓`, and one headed by a
///   narrowed source, `(𝑢 ▷ (𝑝 ▷ restrict)) ≫ 𝑓`, as well;
///   `𝑎 ▷ (𝑓 ▷ strength_over)` as `λ 𝑘 → (𝑎, 𝑘 ▷ (𝑎 ▷ 𝑓))`; `𝑥 ▷ (𝑐 ▷ map(𝑔))` as `(𝑥 ▷ 𝑐) ▷ 𝑔`;
///   a group-by's chain `(𝑐 ≫ key) ▷ converse ≫ 𝑐 ▷ map` as `(.1 ≫ 𝑐) ▷ curry`, unapplied as
///   well ([`groupby_as_curry`]); and a `Realize` as the conditional it stages;
/// - a projection out of a tuple or record former reads the component;
/// - a `match` over a constructor's value reads the arm it selects ([`known_constructor`]); a
///   variant projection reads as the one-arm `match` it compiles ([`projection_as_match`]), and
///   `𝑥 ▷ variant_wrap(𝑡)` as the constructor `` `𝑡(𝑥) ``.
///
/// The result is compared without type slots. Read-back keeps a collection's domain filter as
/// a cast, since its keys are part of its value; other type slots ride along as metadata.
/// It mints no node identity, so an equality can run it. A reduction that shifts a term whose
/// type slots hold a variable records the shifted variable's suspension in `vars`' run.
pub(crate) fn normal_form_in(vars: &mut dyn Vars, term: &Expr) -> Expr {
    try_normal_form_in(vars, term).unwrap_or_else(|| {
        panic!(
            "normalizing a predicate took more than {NORMAL_FORM_STEPS} reduction steps: \
             either a reduction rule loops or the predicate outgrew the bound"
        )
    })
}

/// [`normal_form_in`], or `None` where the reduction takes more than [`NORMAL_FORM_STEPS`] steps.
/// For a reader of an expression of the program, whose size the program sets: a check that reads
/// a term as its value reads nothing of an expression this large
/// (`src/ccl/design/type-inference.md`, "A check reads a term as its value").
pub(crate) fn try_normal_form_in(vars: &mut dyn Vars, term: &Expr) -> Option<Expr> {
    // One step more than the bound, so `fuel` is zero only where the reduction exceeded it.
    let mut fuel = NORMAL_FORM_STEPS + 1;
    let normal = normalize(vars, term.clone_preserving_ids(), &mut fuel);
    (fuel > 0).then_some(normal)
}

/// [`normal_form_in`] outside every typing run, with whether the result is the same in every run.
/// It reduces `term` as its run closes it ([`crate::ccl::infer::close_term`]), each variable it
/// holds read as the run leaves it, through [`Closed`](crate::ccl::infer::solver::Closed). Comparisons read the result
/// without its type slots, so it serves them in any run; a reader of the type slots takes it
/// only where `term` held no variable, and otherwise reduces in its run
/// ([`normal_refinement_in`]).
pub(crate) fn normal_form_detached(term: &Expr) -> (Expr, bool) {
    let mut closed = term.clone_preserving_ids();
    let held_variables = crate::ccl::infer::close_term(&mut closed);
    (
        normal_form_in(&mut Closed::default(), &closed),
        !held_variables,
    )
}

/// [`normal_form_detached`]'s normal form.
pub(crate) fn normal_form(term: &Expr) -> Expr {
    normal_form_detached(term).0
}

/// The reduction steps [`normal_form`] takes before it gives up. A typed predicate's reduction
/// terminates, so running out means a reduction rule that loops or a predicate larger than any
/// a program here builds. An expression of the program can be larger, and its reader takes
/// [`try_normal_form_in`].
const NORMAL_FORM_STEPS: usize = 100_000;

/// `e` reduced while `fuel` lasts. At zero the reduction stops and `e` is returned as it stands,
/// which is no normal form: the entry point reads the zero and answers for it.
fn normalize(vars: &mut dyn Vars, mut e: Expr, fuel: &mut usize) -> Expr {
    *fuel = fuel.saturating_sub(1);
    if *fuel == 0 {
        return e;
    }
    // A realized conditional reads as the conditional it stages. Its gated legs are a change of
    // representation, not a respelling, so they are not read back.
    if let TypedExprNode::Realized { staged, .. } = &e.node {
        return normalize(vars, staged.clone_preserving_ids(), fuel);
    }
    e.map_children(|c| normalize(vars, c, fuel));
    reduce_head(vars, e, fuel)
}

/// A node whose children are normal, reduced at its head.
fn reduce_head(vars: &mut dyn Vars, e: Expr, fuel: &mut usize) -> Expr {
    if *fuel == 0 {
        return e;
    }
    match &e.node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            body,
        } if binding.transparency == BindingTransparency::Transparent => {
            let substituted = substitute_term(
                vars,
                body.as_ref().clone_preserving_ids(),
                &binding.name,
                bound_expr,
            );
            // A handle's target holds only a name, so a discharge leaves a feed's target naming
            // the binder. The let is then a handle's declaration rather than a definition, and
            // discharging it is no equivalence: it stays. Type slots are not read, as the
            // comparison the normal form serves does not read them.
            if is_free_in_value(&binding.name, &substituted) {
                return e;
            }
            normalize(vars, substituted, fuel)
        }
        TypedExprNode::Apply { argument, function } => {
            reduce_application(vars, argument, function, &e.ty, fuel).unwrap_or(e)
        }
        TypedExprNode::Aggregate { input, kind } => {
            normal_aggregate(vars, input, *kind, &e.ty, fuel).unwrap_or(e)
        }
        TypedExprNode::Case {
            scrutinee: Some(_), ..
        } => {
            let e = match_by_tags(e);
            known_constructor(vars, &e, fuel).unwrap_or(e)
        }
        // A chain headed by planning's `iterate`, or by an iteration source narrowed by a
        // filter, is the rest of the chain: each maps every key of its domain to itself, as it
        // does applied.
        TypedExprNode::Compose(steps) if steps.len() > 1 && is_staged_identity(&steps[0]) => {
            let rest: Vec<Expr> = steps[1..].iter().map(Expr::clone_preserving_ids).collect();
            match <[Expr; 1]>::try_from(rest) {
                Ok([only]) => only,
                Err(rest) => Expr::throwaway(TypedExprNode::Compose(rest)).with_ty(e.ty.clone()),
            }
        }
        TypedExprNode::Compose(steps) => groupby_as_curry(steps, &e.ty).unwrap_or(e),
        _ => e,
    }
}

/// The chain `steps` with each group-by planning built read as the family it rewrites
/// (`planning::groupby`): the adjacent steps `(𝑐 ≫ key) ▷ converse` and `𝑐 ▷ map` read as
/// `(.1 ≫ 𝑐) ▷ curry`, the collection `𝑐` read at the element half of each `(key, element)`
/// pair, curried into one collection per key. `None` where the chain holds no such pair.
fn groupby_as_curry(steps: &[Expr], ty: &Type) -> Option<Expr> {
    let mut read = Vec::with_capacity(steps.len());
    let mut i = 0;
    while i < steps.len() {
        match steps
            .get(i + 1)
            .and_then(|next| group_as_curry(&steps[i], next))
        {
            Some(family) => {
                read.push(family);
                i += 2;
            }
            None => {
                read.push(steps[i].clone_preserving_ids());
                i += 1;
            }
        }
    }
    if read.len() == steps.len() {
        return None;
    }
    Some(match <[Expr; 1]>::try_from(read) {
        Ok([only]) => only,
        Err(read) => Expr::throwaway(TypedExprNode::Compose(read)).with_ty(ty.clone()),
    })
}

/// `(.1 ≫ 𝑐) ▷ curry` for the steps `grouped`, `(𝑐 ≫ key) ▷ converse`, and `mapped`, `𝑐 ▷ map`
/// ([`groupby_as_curry`]). The family is typed as the chain is, its groups holding `mapped`'s
/// values, so a read of it at a key casts to the group's refined index set as the family the
/// rewrite matched does.
fn group_as_curry(grouped: &Expr, mapped: &Expr) -> Option<Expr> {
    let (
        TypedExprNode::Apply {
            argument: keys,
            function: converse,
        },
        TypedExprNode::Apply {
            argument: values,
            function: map,
        },
    ) = (&grouped.node, &mapped.node)
    else {
        return None;
    };
    if !matches!(converse.node, TypedExprNode::Builtin(Builtin::Converse))
        || !matches!(map.node, TypedExprNode::Builtin(Builtin::Map))
    {
        return None;
    }
    let chain = |e: &Expr| -> Vec<Expr> {
        match &e.node {
            TypedExprNode::Compose(steps) => steps.iter().map(Expr::clone_preserving_ids).collect(),
            _ => vec![e.clone_preserving_ids()],
        }
    };
    let (keys, values) = (chain(keys), chain(values));
    // The key stream is the values read through the key function.
    if keys.len() <= values.len()
        || !keys
            .iter()
            .zip(&values)
            .all(|(k, v)| crate::ccl::eq_term_modulo_ty_slots(k, v))
    {
        return None;
    }
    let element = Expr::throwaway(TypedExprNode::Proj(ProjKey::Index(1))).with_ty(Type::Hole);
    let pairs = Expr::throwaway(TypedExprNode::Compose(
        std::iter::once(element).chain(values).collect(),
    ))
    .with_ty(Type::Hole);
    let curry = Expr::throwaway(TypedExprNode::Builtin(Builtin::Curry)).with_ty(Type::Hole);
    // `grouped` is `(𝑘 : 𝐾) ⤇ (𝐺 ⤇ 𝐺)` over the group `𝐺`, and `mapped` maps a group to
    // `𝐺 ⤇ 𝑉`: the family is `(𝑘 : 𝐾) ⤇ (𝐺 ⤇ 𝑉)`.
    let mut family_ty = grouped.ty.clone();
    if let Type::Fun { codomain, .. } = &mut family_ty
        && let Type::Fun {
            codomain: group_values,
            ..
        } = codomain.as_mut()
        && let Some(Type::Fun {
            codomain: value, ..
        }) = mapped.ty.codomain()
    {
        *group_values = value;
    }
    debug_assert!(
        family_ty.codomain().is_some(),
        "planning's group-by chain is a family of groups: {family_ty}"
    );
    Some(
        Expr::throwaway(TypedExprNode::Apply {
            argument: Box::new(pairs),
            function: Box::new(curry),
        })
        .with_ty(family_ty),
    )
}

/// Whether `e` is planning's `iterate`, bare or over its predicate (`𝑝 ▷ iterate`).
fn is_iterate(e: &Expr) -> bool {
    match &e.node {
        TypedExprNode::Builtin(Builtin::Iterate) => true,
        TypedExprNode::Apply { function, .. } => {
            matches!(function.node, TypedExprNode::Builtin(Builtin::Iterate))
        }
        _ => false,
    }
}

/// Whether `e` maps every key of its domain to itself as planning stages it: `iterate`, bare or
/// over its predicate, or an iteration source narrowed by a filter, `𝑢 ▷ (𝑝 ▷ restrict)`.
fn is_staged_identity(e: &Expr) -> bool {
    is_iterate(e)
        || matches!(&e.node, TypedExprNode::Apply { function, .. }
            if matches!(&function.node, TypedExprNode::Apply { function: restrict, .. }
                if matches!(restrict.node, TypedExprNode::Builtin(Builtin::Restrict))))
}

/// A `match` over a value its constructor builds where it stands, `match C(𝑥) { C(𝑝) → body }`,
/// read as the arm that constructor selects: `body` with `𝑝` bound to `𝑥`. `None` where the
/// scrutinee is no constructor's value or no arm is known to select it.
fn known_constructor(vars: &mut dyn Vars, e: &Expr, fuel: &mut usize) -> Option<Expr> {
    let TypedExprNode::Case {
        scrutinee: Some(scrutinee),
        branches,
        ..
    } = &e.node
    else {
        return None;
    };
    let (tag, payload) = match &scrutinee.node {
        TypedExprNode::NominalCtor {
            decl,
            ctor,
            payload,
            ..
        } => (decl.tag(ctor), payload),
        TypedExprNode::VariantCtor { tag, payload, .. } => (tag.clone(), payload),
        _ => return None,
    };
    // The first arm that matches, which needs a guard known to hold.
    for branch in branches {
        if !matches!(branch.guard.node, TypedExprNode::Lit(Lit::Bool(true))) {
            return None;
        }
        match &branch.pattern {
            Some(pattern) if pattern.tag() == tag => {
                let selected = substitute_term(
                    vars,
                    branch.body.clone_preserving_ids(),
                    &pattern.binding.name,
                    payload,
                );
                return Some(normalize(vars, selected, fuel));
            }
            Some(_) => continue,
            None => return Some(branch.body.clone_preserving_ids()),
        }
    }
    None
}

/// `argument ▷ function` built without an identity, then reduced.
fn applied(
    vars: &mut dyn Vars,
    argument: Expr,
    function: Expr,
    ty: Type,
    fuel: &mut usize,
) -> Expr {
    let node = TypedExprNode::Apply {
        argument: Box::new(argument),
        function: Box::new(function),
    };
    reduce_head(vars, Expr::throwaway(node).with_ty(ty), fuel)
}

/// `argument ▷ (inner ▷ combinator)` reduced at its head, for [`reduce_application`]. A
/// separate function because the reduction recurses through it: in a debug build every arm's
/// temporaries share one frame, and the combinators' arms would otherwise ride on every level
/// of a deep reduction.
fn reduce_combinator_application(
    vars: &mut dyn Vars,
    argument: &Expr,
    function: &Expr,
    inner: &Expr,
    combinator: &Expr,
    ty: &Type,
    fuel: &mut usize,
) -> Option<Expr> {
    let a = || argument.clone_preserving_ids();
    let codomain = |f: &Expr| f.ty.codomain().unwrap_or(Type::Hole);
    let pair = |e: &Expr| match &e.node {
        TypedExprNode::Tuple(parts) if parts.len() == 2 => Some((
            parts[0].clone_preserving_ids(),
            parts[1].clone_preserving_ids(),
        )),
        _ => None,
    };
    match &combinator.node {
        TypedExprNode::Builtin(Builtin::Const) => Some(inner.clone_preserving_ids()),
        TypedExprNode::Builtin(Builtin::Converse) => {
            let position = Name::fresh("__fiber_position");
            let read = Expr::throwaway(TypedExprNode::Var(position.clone())).with_ty(Type::Hole);
            let element = Expr::throwaway(TypedExprNode::Var(Name::elem())).with_ty(Type::Hole);
            let (key_function, at_key) = (
                crate::ccl::subst::shift_elems(vars, inner, 1, Ids::Kept),
                crate::ccl::subst::shift_elems(vars, argument, 1, Ids::Kept),
            );
            let key = applied(vars, element, key_function, Type::Hole, fuel);
            let predicate = Expr::throwaway(TypedExprNode::BinOp {
                left: Box::new(key),
                op: BinOpKind::Compare(crate::ccl::CompareKind::Equals),
                right: Box::new(at_key),
                obligation: crate::ccl::expr::CallObligation::default(),
            })
            .with_ty(Type::Base(BaseType::Bool));
            let domain = Type::refined_one(
                inner.ty.domain().unwrap_or(Type::Hole),
                Refinement::born(Rc::new(predicate)),
            );
            let lambda = normal_lambda(position, read, ty);
            Some(normal_cast_collection(lambda, domain, ty))
        }
        TypedExprNode::Builtin(Builtin::Map) => {
            let position = Name::fresh("__mapped_position");
            let read = Expr::throwaway(TypedExprNode::Var(position.clone())).with_ty(Type::Hole);
            let value = applied(vars, read, a(), Type::Hole, fuel);
            let body = applied(vars, value, inner.clone_preserving_ids(), Type::Hole, fuel);
            let mapped = normal_function_value(vars, function, argument, ty, position, body);
            Some(if let TypedExprNode::Cast { target, .. } = &argument.node {
                let lambda = match mapped.node {
                    TypedExprNode::Cast { value, .. } => *value,
                    _ => mapped,
                };
                normal_cast_collection(lambda, target.domain().unwrap_or(Type::Hole), ty)
            } else {
                mapped
            })
        }
        // `zip` fans its input out to each component, of a tuple or of a record.
        TypedExprNode::Builtin(Builtin::Zip) => {
            let mut at = |f: &Expr| applied(vars, a(), f.clone_preserving_ids(), codomain(f), fuel);
            let node = match &inner.node {
                TypedExprNode::Tuple(parts) => {
                    TypedExprNode::Tuple(parts.iter().map(&mut at).collect())
                }
                TypedExprNode::Record(fields) => TypedExprNode::Record(
                    fields
                        .iter()
                        .map(|entry| {
                            RecordEntry::new(
                                entry.label.clone(),
                                Occurrence::PLACEHOLDER,
                                at(&entry.value),
                            )
                        })
                        .collect(),
                ),
                _ => return None,
            };
            Some(Expr::throwaway(node).with_ty(ty.clone()))
        }
        // A staged form reads as what it stages
        // (`src/ccl/design/type-inference.md`, "Predicates are compared by normal form").
        // `𝑚 ▷ filter_values` is the identity on the elements `𝑚` keeps. Its stamped type
        // is the unrefined `𝐷 ⤇ 𝐷`, so the reading holds where the enclosing refinement
        // keeps the argument among them.
        TypedExprNode::Builtin(Builtin::FilterValues) => Some(a()),
        // `iterate` and `map_domain` map each key of their domain to itself.
        TypedExprNode::Builtin(Builtin::Iterate | Builtin::MapDomain) => Some(a()),
        // `𝑢 ▷ (𝑝 ▷ restrict)` maps each key it keeps to itself, as its upstream does, and
        // `𝑘 ▷ (𝑓 ▷ converse)` maps each key of `𝑘`'s fiber under `𝑓` to itself. Each one's
        // type states the domain it is the identity on.
        TypedExprNode::Apply {
            function: transformer,
            ..
        } if matches!(
            transformer.node,
            TypedExprNode::Builtin(Builtin::Restrict | Builtin::Converse)
        ) =>
        {
            Some(a())
        }
        TypedExprNode::Builtin(Builtin::StrengthOver) => {
            let k = Name::fresh("__strength_key");
            let k_var = Expr::throwaway(TypedExprNode::Var(k.clone())).with_ty(Type::Hole);
            // A strength with a part pairs each value with what its second operand takes of the
            // input, and reads the collection through its first.
            let (source, paired) = match pair(inner) {
                Some((source, part)) => (source, applied(vars, a(), part, Type::Hole, fuel)),
                None => (inner.clone_preserving_ids(), a()),
            };
            let collection = applied(vars, a(), source, Type::Hole, fuel);
            let element = applied(vars, k_var, collection, Type::Hole, fuel);
            let body =
                Expr::throwaway(TypedExprNode::Tuple(vec![paired, element])).with_ty(Type::Hole);
            let param = TypedBinding {
                parameter_mode: Default::default(),
                name: k,
                occurrence: Occurrence::PLACEHOLDER,
                ty: Type::Hole,
                user_annotation: None,
                transparency: BindingTransparency::Transparent,
                site: None,
            };
            Some(
                Expr::throwaway(TypedExprNode::Lambda {
                    params: vec![param],
                    body: Box::new(body),
                })
                .with_ty(ty.clone()),
            )
        }
        // `map(𝑔)` keeps a collection's keys and maps its values by `𝑔`.
        TypedExprNode::Apply {
            argument: g,
            function: map,
        } if matches!(map.node, TypedExprNode::Builtin(Builtin::Map)) => {
            let at = applied(vars, a(), inner.clone_preserving_ids(), Type::Hole, fuel);
            Some(applied(
                vars,
                at,
                g.as_ref().clone_preserving_ids(),
                ty.clone(),
                fuel,
            ))
        }
        TypedExprNode::Builtin(Builtin::Curry | Builtin::CurryOver) => {
            let inner = match &combinator.node {
                TypedExprNode::Builtin(Builtin::CurryOver) => pair(inner)?.1,
                _ => inner.clone_preserving_ids(),
            };
            let y = Name::fresh("__curried");
            let y_var = Expr::throwaway(TypedExprNode::Var(y.clone())).with_ty(Type::Hole);
            let both = Expr::throwaway(TypedExprNode::Tuple(vec![a(), y_var])).with_ty(Type::Hole);
            let body = applied(vars, both, inner, Type::Hole, fuel);
            Some(normal_function_value(vars, function, argument, ty, y, body))
        }
        // At a tuple `(𝑘₁, …, 𝑘ₙ)`, `uncurry(𝑛)` of `𝑔` reads `𝑘ₙ ▷ (… ▷ (𝑘₁ ▷ 𝑔))`.
        TypedExprNode::Builtin(Builtin::Uncurry(n)) => {
            let project = |k: usize| {
                Expr::throwaway(TypedExprNode::Proj(ProjKey::Index(k))).with_ty(Type::Hole)
            };
            let mut level = inner.clone_preserving_ids();
            for k in 0..*n {
                let key = applied(vars, a(), project(k), Type::Hole, fuel);
                let at = if k + 1 == *n { ty.clone() } else { Type::Hole };
                level = applied(vars, key, level, at, fuel);
            }
            Some(level)
        }
        // At a key `𝑘`, `drop_unit_level` of `𝑔` reads `𝑘 ▷ (() ▷ 𝑔)`.
        TypedExprNode::Builtin(Builtin::DropUnitLevel) => {
            let unit =
                Expr::throwaway(TypedExprNode::Lit(Lit::Unit)).with_ty(Type::Base(BaseType::Unit));
            let level = applied(vars, unit, inner.clone_preserving_ids(), Type::Hole, fuel);
            Some(applied(vars, a(), level, ty.clone(), fuel))
        }
        _ => None,
    }
}

/// `argument ▷ function` reduced at its head, for normal `argument` and `function`; `None`
/// where it is already normal.
fn reduce_application(
    vars: &mut dyn Vars,
    argument: &Expr,
    function: &Expr,
    ty: &Type,
    fuel: &mut usize,
) -> Option<Expr> {
    let a = || argument.clone_preserving_ids();
    let codomain = |f: &Expr| f.ty.codomain().unwrap_or(Type::Hole);
    let pair = |e: &Expr| match &e.node {
        TypedExprNode::Tuple(parts) if parts.len() == 2 => Some((
            parts[0].clone_preserving_ids(),
            parts[1].clone_preserving_ids(),
        )),
        _ => None,
    };
    match &function.node {
        // Several parameters take the components of a tuple; a tuple named rather than built
        // has none to take, and stays applied.
        TypedExprNode::Lambda { params, body } => {
            let parts: Vec<&Expr> = match (params.as_slice(), &argument.node) {
                ([_], _) => vec![argument],
                (params, TypedExprNode::Tuple(parts)) if parts.len() == params.len() => {
                    parts.iter().collect()
                }
                _ => return None,
            };
            let body = params.iter().zip(parts).fold(
                body.as_ref().clone_preserving_ids(),
                |body, (param, part)| substitute_term(vars, body, &param.name, part),
            );
            Some(normalize(vars, body, fuel))
        }
        TypedExprNode::Cast { value, .. } => Some(applied(
            vars,
            a(),
            value.as_ref().clone_preserving_ids(),
            ty.clone(),
            fuel,
        )),
        // `unbox` is the identity on the map: it re-types a sum's keys by its projected domain
        // and changes no key or value.
        TypedExprNode::Builtin(Builtin::Id | Builtin::Unbox) => Some(a()),
        TypedExprNode::Builtin(Builtin::Box) => {
            let collection = normal_collection(vars, argument, collection_domain(argument)?, fuel)?;
            Some(
                Expr::throwaway(TypedExprNode::Apply {
                    argument: Box::new(collection),
                    function: Box::new(function.clone_preserving_ids()),
                })
                .with_ty(ty.clone()),
            )
        }
        TypedExprNode::Builtin(b) if let Some(kind) = b.as_aggregate() => {
            normal_aggregate(vars, argument, kind, ty, fuel)
        }
        TypedExprNode::Compose(steps) => Some(steps.iter().fold(a(), |acc, step| {
            applied(vars, acc, step.clone_preserving_ids(), codomain(step), fuel)
        })),
        TypedExprNode::Apply {
            argument: inner,
            function: combinator,
        } => reduce_combinator_application(vars, argument, function, inner, combinator, ty, fuel),
        TypedExprNode::Builtin(Builtin::Apply) => {
            let (x, f) = pair(argument)?;
            Some(applied(vars, x, f, ty.clone(), fuel))
        }
        TypedExprNode::Builtin(Builtin::NotFn) => Some(unary(UnaryOpKind::Not, a(), ty)),
        TypedExprNode::Builtin(Builtin::Neg) => Some(unary(UnaryOpKind::Neg, a(), ty)),
        TypedExprNode::DisjointJoin(legs) => read_fan_out(vars, argument, legs, ty, fuel)
            .or_else(|| read_projected_fan_out(vars, argument, legs, ty, fuel)),
        TypedExprNode::Builtin(Builtin::FinalOrDefault) => {
            read_eliminated_match(vars, argument, ty, fuel)
                .or_else(|| read_value_case_cform(vars, argument, ty, fuel))
                .map(|m| reduce_head(vars, m, fuel))
        }
        TypedExprNode::Builtin(Builtin::VariantProject(FieldKey::Name(tag))) => {
            Some(reduce_head(vars, projection_as_match(a(), tag, ty), fuel))
        }
        TypedExprNode::Builtin(Builtin::VariantWrap(FieldKey::Name(tag))) => Some(
            Expr::throwaway(TypedExprNode::VariantCtor {
                tag: tag.clone(),
                tag_occurrence: Occurrence::PLACEHOLDER,
                payload: Box::new(a()),
            })
            .with_ty(ty.clone()),
        ),
        TypedExprNode::Builtin(Builtin::BinOp(op)) => {
            // A binary operation's argument is a pair, so one that is not a pair former
            // reads as its two components (tuple η).
            let (left, right) = pair(argument).unwrap_or_else(|| {
                let component = |k: usize| {
                    Expr::throwaway(TypedExprNode::Apply {
                        argument: Box::new(a()),
                        function: Box::new(
                            Expr::throwaway(TypedExprNode::Proj(ProjKey::Index(k)))
                                .with_ty(Type::Hole),
                        ),
                    })
                    .with_ty(Type::Hole)
                };
                (component(0), component(1))
            });
            Some(
                Expr::throwaway(TypedExprNode::BinOp {
                    left: Box::new(left),
                    op: *op,
                    right: Box::new(right),
                    obligation: crate::ccl::expr::CallObligation::default(),
                })
                .with_ty(ty.clone()),
            )
        }
        TypedExprNode::Proj(ProjKey::Index(k)) => match &argument.node {
            TypedExprNode::Tuple(parts) => parts.get(*k).map(Expr::clone_preserving_ids),
            _ => None,
        },
        TypedExprNode::Proj(ProjKey::Field(field)) => match &argument.node {
            TypedExprNode::Record(fields) => fields
                .iter()
                .find(|entry| entry.label == *field)
                .map(|entry| entry.value.clone_preserving_ids()),
            _ => None,
        },
        _ => None,
    }
}

/// A function-valued application read as a lambda. A collection's filtered domain is data,
/// so its normal form keeps that filter as a cast rather than dropping it with type slots.
fn normal_function_value(
    vars: &mut dyn Vars,
    function: &Expr,
    argument: &Expr,
    ty: &Type,
    name: Name,
    body: Expr,
) -> Expr {
    let lambda = normal_lambda(name, body, ty);
    // The codomain is the function's own, read here, so opening it keeps the ids it copies.
    let (binder, mut result_ty) = match function.ty.peel_refinements() {
        Type::Fun {
            binder: binder @ crate::ccl::FunBinder::Whole(b),
            domain,
            codomain,
            ..
        } => (
            Some(b.clone()),
            crate::ccl::subst::open_at_binder_in(vars, binder, domain, codomain, Ids::Kept),
        ),
        Type::Fun { codomain, .. } => (None, (**codomain).clone()),
        _ => (None, ty.clone()),
    };
    if result_ty
        .fun_kind()
        .is_some_and(|k| k.resolved_in(vars).is_data())
        && cast_target_refinement(&result_ty).is_some()
    {
        // Normalization creates untyped intermediate terms. Only the domain's predicates
        // denote data here; transport their values without traversing inference metadata.
        if let Some(binder) = binder
            && let Type::Fun { domain, .. } = &mut result_ty
            && let Type::Refinement(_, refinements) = domain.as_mut()
        {
            let mut substitution = Substitution {
                vars,
                x: &binder,
                replacement: argument,
                free: None,
                elem_depth: 0,
                rewritten: HashMap::new(),
            };
            refinements.rewrite_each(|_, r| *r = substitution.refinement(r));
        }
        Expr::throwaway(TypedExprNode::Cast {
            value: Box::new(lambda),
            target: result_ty,
        })
        .with_ty(ty.clone())
    } else {
        lambda
    }
}

fn normal_lambda(name: Name, body: Expr, ty: &Type) -> Expr {
    let param = TypedBinding {
        parameter_mode: Default::default(),
        name,
        occurrence: Occurrence::PLACEHOLDER,
        ty: Type::Hole,
        user_annotation: None,
        transparency: BindingTransparency::Transparent,
        site: None,
    };
    Expr::throwaway(TypedExprNode::Lambda {
        params: vec![param],
        body: Box::new(body),
    })
    .with_ty(ty.clone())
}

/// Both spellings of an aggregate must retain the keys they count. Recover the
/// builtin only when the input has a collection form we can compare.
fn normal_aggregate(
    vars: &mut dyn Vars,
    input: &Expr,
    kind: crate::ccl::AggregateKind,
    ty: &Type,
    fuel: &mut usize,
) -> Option<Expr> {
    // A witness projection names the row supplying the keys. Membership compares
    // its type outside the surrounding term's binder pairing, so two copies of
    // the same row can look different after renaming.
    let domain = collection_domain(input)?;
    if domain.holds_type(&|ty| matches!(ty, Type::WitnessProjection(_) | Type::WitnessRef(_))) {
        return None;
    }
    let collection = normal_collection(vars, input, domain, fuel)?;
    Some(
        Expr::throwaway(TypedExprNode::Aggregate {
            input: Box::new(collection),
            kind,
        })
        .with_ty(ty.clone()),
    )
}

fn collection_domain(argument: &Expr) -> Option<Type> {
    match &argument.node {
        TypedExprNode::Cast { target, .. } => target.domain(),
        TypedExprNode::Lambda { .. } | TypedExprNode::Compose(_) => argument.ty.domain(),
        _ => None,
    }
}

/// Boxing and aggregation observe the keys as well as the value at each key.
/// A cast's predicates survive comparison, but its base type does not. A
/// membership predicate keeps equal bodies on different ranges apart.
fn normal_collection(
    vars: &mut dyn Vars,
    argument: &Expr,
    domain: Type,
    fuel: &mut usize,
) -> Option<Expr> {
    // Separate instantiations can give the same collection different inference
    // variables. A membership test would compare their identities as data.
    if domain.holds_type(&Type::is_unresolved) {
        return None;
    }
    let value = match &argument.node {
        TypedExprNode::Cast { value, .. } => value.as_ref().clone_preserving_ids(),
        TypedExprNode::Lambda { .. } => argument.clone_preserving_ids(),
        TypedExprNode::Compose(_) => {
            let key = Name::fresh("__key");
            let read = Expr::throwaway(TypedExprNode::Var(key.clone())).with_ty(Type::Hole);
            let body = applied(
                vars,
                read,
                argument.clone_preserving_ids(),
                Type::Hole,
                fuel,
            );
            if *fuel == 0 {
                return None;
            }
            normal_lambda(key, body, &argument.ty)
        }
        _ => return None,
    };
    let member = Expr::throwaway(TypedExprNode::Member {
        key: Box::new(Expr::throwaway(TypedExprNode::Var(Name::elem())).with_ty(Type::Hole)),
        domain: domain.peel_refinements().clone(),
        source: None,
        collection: None,
    })
    .with_ty(Type::Base(BaseType::Bool));
    let keys = Type::refined_one(domain, Refinement::born(Rc::new(member)));
    Some(normal_cast_collection(value, keys, &argument.ty))
}

fn normal_cast_collection(value: Expr, domain: Type, ty: &Type) -> Expr {
    Expr::throwaway(TypedExprNode::Cast {
        value: Box::new(value),
        target: Type::data_fun(domain, Type::Hole),
    })
    .with_ty(ty.clone())
}

/// `op operand`, built without an identity.
fn unary(op: UnaryOpKind, operand: Expr, ty: &Type) -> Expr {
    Expr::throwaway(TypedExprNode::UnaryOp(
        op,
        Box::new(operand),
        crate::ccl::expr::CallObligation::default(),
    ))
    .with_ty(ty.clone())
}

/// A `match` with each arm's head spelled by its tag, the one [`read_eliminated_match`] reads
/// back: a constructor's pattern and its tag match the same rows.
fn match_by_tags(mut e: Expr) -> Expr {
    if let TypedExprNode::Case { branches, .. } = &mut e.node {
        for pattern in branches.iter_mut().filter_map(|b| b.pattern.as_mut()) {
            pattern.head = crate::ccl::PatternHead::Tag(pattern.tag());
        }
    }
    e
}

/// A `match` lambda elimination compiled over its scrutinee's one-element stream, read back as
/// the `match` it was, with each arm's head spelled by its tag ([`match_by_tags`]); `None` for
/// any other `final_or_default` argument.
///
/// Each arm is `𝑥 ▷ const ≫ variant_project(𝑇ᵢ) ≫ 𝑓ᵢ`, several under a `Copair`, and a
/// `case _:` arm is the default of the tupled form `(arms, 𝑑) ▷ final_or_default`
/// (`lambda_elim`'s scrutinee `Case`). Arm `𝑖` reads back as `𝑇ᵢ(𝑝) → 𝑝 ▷ 𝑓ᵢ`, its payload bound
/// fresh: a payload binder compares by its position in the term, not its spelling.
fn read_eliminated_match(
    vars: &mut dyn Vars,
    argument: &Expr,
    ty: &Type,
    fuel: &mut usize,
) -> Option<Expr> {
    let (stream, default) = match &argument.node {
        TypedExprNode::Tuple(parts) if parts.len() == 2 => (&parts[0], Some(&parts[1])),
        _ => (argument, None),
    };
    let arms = match &stream.node {
        TypedExprNode::Copair(arms) => arms.as_slice(),
        _ => std::slice::from_ref(stream),
    };
    let mut scrutinee: Option<&Expr> = None;
    let mut branches: Vec<Branch> = Vec::with_capacity(arms.len() + 1);
    let truth =
        || Expr::throwaway(TypedExprNode::Lit(Lit::Bool(true))).with_ty(Type::Base(BaseType::Bool));
    for arm in arms {
        let TypedExprNode::Compose(steps) = &arm.node else {
            return None;
        };
        let [driver, project, rest @ ..] = steps.as_slice() else {
            return None;
        };
        let TypedExprNode::Apply {
            argument: x,
            function: konst,
        } = &driver.node
        else {
            return None;
        };
        let TypedExprNode::Builtin(Builtin::VariantProject(FieldKey::Name(tag))) = &project.node
        else {
            return None;
        };
        if !matches!(konst.node, TypedExprNode::Builtin(Builtin::Const))
            || scrutinee.is_some_and(|s| !crate::ccl::eq_term_modulo_ty_slots(s, x))
        {
            return None;
        }
        scrutinee = Some(x);
        let payload = Name::fresh("__match_payload");
        let read = Expr::throwaway(TypedExprNode::Var(payload.clone())).with_ty(Type::Hole);
        let body = rest.iter().fold(read, |acc, step| {
            applied(vars, acc, step.clone_preserving_ids(), Type::Hole, fuel)
        });
        branches.push(Branch {
            pattern: Some(crate::ccl::Pattern {
                head: crate::ccl::PatternHead::Tag(tag.clone()),
                head_occurrence: Occurrence::PLACEHOLDER,
                binding: TypedBinding {
                    parameter_mode: Default::default(),
                    name: payload,
                    occurrence: Occurrence::PLACEHOLDER,
                    ty: Type::Hole,
                    user_annotation: None,
                    transparency: BindingTransparency::Transparent,
                    site: None,
                },
                empty_payload: false,
            }),
            guard: truth(),
            body,
        });
    }
    if let Some(d) = default {
        branches.push(Branch {
            pattern: None,
            guard: truth(),
            body: d.clone_preserving_ids(),
        });
    }
    Some(
        Expr::throwaway(TypedExprNode::Case {
            scrutinee: Some(Box::new(scrutinee?.clone_preserving_ids())),
            branches,
            refuted: Default::default(),
        })
        .with_ty(ty.clone()),
    )
}

/// Why the legs of a [`TypedExprNode::DisjointJoin`] are not disjoint by how they were built,
/// or `None` where they are. A flat union keeps no record of which leg delivered a key, so a
/// key two legs deliver in different pulls is lost: its release reaches every leg
/// (`UnionOperator`). Each construction of one leaves its legs disjoint by a shape this reads.
///
/// - **Gated legs.** A value `Case`'s fan-out filters one input (`π̂ᵢ ▷ filter_values ≫ 𝑒ᵢ`),
///   and a realized conditional restricts one collection (`𝑥 ▷ (π̂ᵢ ▷ restrict) ≫ 𝑒ᵢ`), by
///   first-match gates `π̂ᵢ = 𝑔ᵢ ∧ ¬𝑔₀ ∧ … ∧ ¬𝑔ᵢ₋₁` ([`synthesize_arm_predicate`]), or by a
///   conjunction of one such gate per conditional for a realized product. Two legs are
///   disjoint where one gate has a conjunct the other negates. A leg whose gate folded to
///   `true` has none, and one whose gate folded to `false` holds no row. A gate of one value
///   for the whole collection (`𝑔 ▷ const`) keeps every row or none, so such legs may restrict
///   different collections.
/// - **Projected legs.** A scrutinee-`Case`'s fan-out projects a distinct tag of one scrutinee
///   in each leg ([`ProjectedTag`]). A leg that projects a tag the scrutinee's closed type does
///   not carry holds no row, and the legs beside it need no tag of their own.
pub(crate) fn disjoint_join_gap(vars: &mut dyn Vars, legs: &[Expr]) -> Option<String> {
    let projections: Vec<Vec<ProjectedTag<'_>>> =
        legs.iter().map(|x| projected_tags(vars, x)).collect();
    let live: Vec<usize> = (0..legs.len())
        .filter(|&i| !projections[i].iter().any(|p| p.absent))
        .collect();
    if live.len() <= 1 {
        return None;
    }
    let projected = live.iter().all(|&i| !projections[i].is_empty());
    let projection_gap = projected
        .then(|| projection_gap(&projections, &live))
        .flatten();
    if projected && projection_gap.is_none() {
        return None;
    }
    // Legs that gate by first-match are disjoint by their gates, whatever they also project.
    let gate_gap = gate_gap(vars, legs, &live)?;
    Some(projection_gap.unwrap_or(gate_gap))
}

/// Why the live legs, each of which projects some tag, project no distinct tags of one
/// scrutinee: `None` when a projection of the first live leg has a projection of its scrutinee
/// in every other live leg, each of a tag no leg before it projects.
fn projection_gap(projections: &[Vec<ProjectedTag<'_>>], live: &[usize]) -> Option<String> {
    let same_scrutinee = |a: &ProjectedTag<'_>, b: &ProjectedTag<'_>| {
        a.scrutinee.len() == b.scrutinee.len()
            && a.scrutinee
                .iter()
                .zip(&b.scrutinee)
                .all(|(a, b)| crate::ccl::eq_term_modulo_ty_slots(a, b))
    };
    let gap_at = |first: &ProjectedTag<'_>| -> Option<String> {
        let mut tags: Vec<&FieldKey> = vec![first.tag];
        for &i in &live[1..] {
            let mut of_scrutinee = projections[i]
                .iter()
                .filter(|p| same_scrutinee(p, first))
                .peekable();
            if of_scrutinee.peek().is_none() {
                return Some(format!(
                    "legs {} and {i} project tags of different scrutinees",
                    live[0]
                ));
            }
            let Some(fresh) = of_scrutinee.find(|p| !tags.contains(&p.tag)) else {
                return Some(format!("two legs project the tag {:?}", first.tag));
            };
            tags.push(fresh.tag);
        }
        None
    };
    let mut gaps = projections[live[0]].iter().map(gap_at);
    let first_gap = gaps.next().expect("every live leg projects")?;
    gaps.all(|gap| gap.is_some()).then_some(first_gap)
}

/// Why the gates of the live legs do not each exclude the others.
fn gate_gap(vars: &mut dyn Vars, legs: &[Expr], live: &[usize]) -> Option<String> {
    let mut collection: Option<&Expr> = None;
    let mut kinds = (false, false);
    let mut fuel = usize::MAX;
    let element = Expr::var("disjoint_join_element").with_ty(Type::Hole);
    let mut gated: Vec<(usize, Vec<Expr>)> = Vec::with_capacity(live.len());
    for &i in live {
        let gate = match gate_of(&legs[i]) {
            Gate::None => None,
            Gate::Filter(gate) => {
                kinds.0 = true;
                Some(gate)
            }
            Gate::Restrict {
                collection: of,
                gate,
            } => {
                kinds.1 = true;
                let by_value = matches!(&gate.node, TypedExprNode::Apply { function, .. }
                    if matches!(function.node, TypedExprNode::Builtin(Builtin::Const)));
                if !by_value {
                    match collection {
                        Some(earlier) if !crate::ccl::eq_term_modulo_ty_slots(earlier, of) => {
                            return Some(format!(
                                "leg {i} restricts another collection than a leg before it"
                            ));
                        }
                        _ => collection = Some(of),
                    }
                }
                Some(gate)
            }
        };
        let guard = match gate {
            None => Expr::throwaway(TypedExprNode::Lit(Lit::Bool(true)))
                .with_ty(Type::Base(BaseType::Bool)),
            Some(gate) => {
                let at = applied(
                    vars,
                    element.clone_preserving_ids(),
                    gate.clone_preserving_ids(),
                    Type::Base(BaseType::Bool),
                    &mut fuel,
                );
                normalize(vars, at, &mut fuel)
            }
        };
        if matches!(guard.node, TypedExprNode::Lit(Lit::Bool(false))) {
            continue;
        }
        let mut conjuncts = Vec::new();
        conjuncts_of(guard, &mut conjuncts);
        gated.push((i, conjuncts));
    }
    if kinds.0 && kinds.1 {
        return Some("the legs mix `filter_values` and `restrict` gates".to_owned());
    }
    for (at, (i, left)) in gated.iter().enumerate() {
        for (j, right) in &gated[at + 1..] {
            if !excludes(left, right) && !excludes(right, left) {
                return Some(format!(
                    "the gates of legs {i} and {j} hold no conjunct one negates of the other"
                ));
            }
        }
    }
    None
}

/// The conjuncts of `guard`, its `and`s flattened. A `true` conjunct holds everywhere, so it is
/// no conjunct: the trailing arm of `{𝑐 → 𝑎; true → 𝑏}` is `true ∧ ¬𝑐`, which `¬𝑐` alone states.
fn conjuncts_of(guard: Expr, into: &mut Vec<Expr>) {
    match guard.node {
        TypedExprNode::BinOp {
            left,
            op: BinOpKind::BoolLogic(LogicKind::And),
            right,
            ..
        } => {
            conjuncts_of(*left, into);
            conjuncts_of(*right, into);
        }
        TypedExprNode::Lit(Lit::Bool(true)) => {}
        _ => into.push(guard),
    }
}

/// Whether some conjunct of `negating` negates a conjunction of conjuncts of `negated`: then
/// `negated` implies what `negating` denies. An `elif` chain's earlier guard can itself be a
/// conjunction, so the negation names several conjuncts at once.
fn excludes(negating: &[Expr], negated: &[Expr]) -> bool {
    negating.iter().any(|conjunct| {
        let TypedExprNode::UnaryOp(UnaryOpKind::Not, inner, _) = &conjunct.node else {
            return false;
        };
        let mut denied = Vec::new();
        conjuncts_of(inner.as_ref().clone_preserving_ids(), &mut denied);
        denied.iter().all(|denied| {
            negated
                .iter()
                .any(|other| crate::ccl::eq_term_modulo_ty_slots(denied, other))
        })
    })
}

/// A tag a leg of a scrutinee-`Case`'s fan-out projects, the steps that compute its
/// scrutinee, and whether the scrutinee's closed type carries no such tag.
struct ProjectedTag<'e> {
    scrutinee: Vec<&'e Expr>,
    tag: &'e FieldKey,
    absent: bool,
}

/// Every [`ProjectedTag`] of `leg`, outermost first; empty for a leg that projects no tag.
///
/// Each projection narrows the whole leg, from a step of its composition or from a component of
/// a `zip` that is one, since a `zip` inner-joins its components on their keys: the arm that
/// reads the outer binder, `⟨id, 𝑠 ≫ variant_project(𝑐)⟩ ≫ 𝑒`, keeps only the keys tagged `𝑐`.
/// The steps before such a `zip` are part of the scrutinee, since the component reads what they
/// computed. A leg holds the projections of every `match` it is nested in: `o!` inside the
/// `some` arm of `match o` projects `o ≫ variant_project(some)` both as the outer arm's `zip`
/// component and as the inner `match`'s scrutinee, which reads `o` again after that `zip`.
/// Planning's `iterate` only narrows the keys and changes no value, so it does not change which
/// tag a key carries, and it is no part of one.
fn projected_tags<'a>(vars: &mut dyn Vars, leg: &'a Expr) -> Vec<ProjectedTag<'a>> {
    let steps = composed(leg);
    let prefix = |at: usize| -> Vec<&Expr> {
        steps[..at]
            .iter()
            .filter(|step| !is_iterate(step))
            .collect()
    };
    let mut found = Vec::new();
    for (at, step) in steps.iter().enumerate() {
        match &step.node {
            TypedExprNode::Builtin(Builtin::VariantProject(tag)) => {
                let absent =
                    step.ty.domain().is_some_and(|scrutinee| {
                        match strip_refinements_in(vars, &scrutinee)
                            .structure_in(vars)
                            .as_ref()
                        {
                            Type::Variant(arms, crate::ccl::Openness::Closed) => {
                                arms.iter().all(|(arm, _)| arm != tag)
                            }
                            _ => false,
                        }
                    });
                found.push(ProjectedTag {
                    scrutinee: prefix(at),
                    tag,
                    absent,
                });
            }
            TypedExprNode::Apply { argument, function }
                if matches!(function.node, TypedExprNode::Builtin(Builtin::Zip)) =>
            {
                let TypedExprNode::Tuple(parts) = &argument.node else {
                    continue;
                };
                for part in parts {
                    for mut inner in projected_tags(vars, part) {
                        inner.scrutinee.splice(0..0, prefix(at));
                        found.push(inner);
                    }
                }
            }
            _ => {}
        }
    }
    found
}

/// The steps of `e`: its own where it is a composition, and `e` alone otherwise.
fn composed(e: &Expr) -> &[Expr] {
    match &e.node {
        TypedExprNode::Compose(steps) => steps,
        _ => std::slice::from_ref(e),
    }
}

/// How a leg of a disjoint join gates the rows it keeps: by `filter_values` on the input, by
/// `restrict` on a collection, or not at all.
enum Gate<'e> {
    Filter(&'e Expr),
    Restrict {
        collection: &'e Expr,
        gate: &'e Expr,
    },
    None,
}

fn gate_of(leg: &Expr) -> Gate<'_> {
    let Some(head) = composed(leg).first() else {
        return Gate::None;
    };
    let TypedExprNode::Apply { argument, function } = &head.node else {
        return Gate::None;
    };
    match &function.node {
        TypedExprNode::Builtin(Builtin::FilterValues) => Gate::Filter(argument),
        TypedExprNode::Apply {
            argument: gate,
            function: restrict,
        } if matches!(restrict.node, TypedExprNode::Builtin(Builtin::Restrict)) => Gate::Restrict {
            collection: argument,
            gate,
        },
        _ => Gate::None,
    }
}

/// `𝑥 ▷ variant_project(𝑡)` read back as the one-arm `match 𝑥 { 𝑡(𝑝) → 𝑝 }` lambda elimination
/// compiles to it, the arm's head spelled by its tag ([`match_by_tags`]): a `match` over a
/// one-constructor type, a `std` collection's representation read out of its constructor.
fn projection_as_match(scrutinee: Expr, tag: &Label, ty: &Type) -> Expr {
    let payload = Name::fresh("__match_payload");
    let read = Expr::throwaway(TypedExprNode::Var(payload.clone())).with_ty(ty.clone());
    Expr::throwaway(TypedExprNode::Case {
        scrutinee: Some(Box::new(scrutinee)),
        branches: vec![Branch {
            pattern: Some(crate::ccl::Pattern {
                head: crate::ccl::PatternHead::Tag(tag.clone()),
                head_occurrence: Occurrence::PLACEHOLDER,
                binding: TypedBinding::new_unannotated(payload, Occurrence::PLACEHOLDER),
                empty_payload: false,
            }),
            guard: Expr::throwaway(TypedExprNode::Lit(Lit::Bool(true)))
                .with_ty(Type::Base(BaseType::Bool)),
            body: read,
        }],
        // A one-constructor type has no other constructor to refute.
        refuted: Default::default(),
    })
    .with_ty(ty.clone())
}

/// A leg's first-match predicate `π̂ᵢ = 𝑔ᵢ ∧ ¬𝑔₀ ∧ … ∧ ¬𝑔ᵢ₋₁` ([`synthesize_arm_predicate`])
/// with the guards of the legs read before it, `earlier`, peeled off, the last one outermost:
/// its own guard `𝑔ᵢ`. `None` where it does not peel to them.
fn peel_first_match(mut guard: Expr, earlier: &[Branch]) -> Option<Expr> {
    for (i, earlier) in earlier.iter().enumerate().rev() {
        // A leg guarded by the literal `true` has `true ∧ ¬𝑔₀` innermost, which constant
        // folding reduces to `¬𝑔₀` (`planning::const_fold`), so the bare negation of the
        // first guard reads back as the guard `true`.
        if i == 0
            && let TypedExprNode::UnaryOp(UnaryOpKind::Not, negated, _) = &guard.node
            && crate::ccl::eq_term_modulo_ty_slots(negated, &earlier.guard)
        {
            return Some(
                Expr::throwaway(TypedExprNode::Lit(Lit::Bool(true)))
                    .with_ty(Type::Base(BaseType::Bool)),
            );
        }
        let TypedExprNode::BinOp {
            left,
            op: BinOpKind::BoolLogic(LogicKind::And),
            right,
            ..
        } = &guard.node
        else {
            return None;
        };
        match &right.node {
            TypedExprNode::UnaryOp(UnaryOpKind::Not, negated, _)
                if crate::ccl::eq_term_modulo_ty_slots(negated, &earlier.guard) => {}
            _ => return None,
        }
        guard = left.as_ref().clone_preserving_ids();
    }
    Some(guard)
}

/// A value `Case` lambda elimination compiled to its C-form,
/// `(⊎ᵢ (𝑒ᵢ ▷ const) : {0..1 | π̂ᵢ} ⤇ 𝑉) ▷ final_or_default` (`lambda_elim`'s
/// `build_value_case_cform`), read back as the `Case` it was, `{ 𝑔ᵢ → 𝑒ᵢ }`; `None` for any
/// other `final_or_default` argument.
///
/// Arm `𝑖`'s first-match gate `π̂ᵢ` is in its type alone: the refinement `__elem ▷ (π̂ᵢ ▷ const)`
/// of its one-position domain, which a trivially true gate leaves unrefined. Its guard `𝑔ᵢ` is
/// `π̂ᵢ` with the earlier arms' guards peeled off, as [`read_fan_out`] reads a leg's.
fn read_value_case_cform(
    vars: &mut dyn Vars,
    argument: &Expr,
    ty: &Type,
    fuel: &mut usize,
) -> Option<Expr> {
    let TypedExprNode::Copair(arms) = &argument.node else {
        return None;
    };
    let mut branches: Vec<Branch> = Vec::with_capacity(arms.len());
    for arm in arms {
        let TypedExprNode::Apply {
            argument: value,
            function: konst,
        } = &arm.node
        else {
            return None;
        };
        if !matches!(konst.node, TypedExprNode::Builtin(Builtin::Const)) {
            return None;
        }
        let gate = match arm.ty.read_view().domain()? {
            Type::Refinement(_, refinements) => {
                let [refinement] = refinements.as_slice() else {
                    return None;
                };
                let TypedExprNode::Apply {
                    argument: element,
                    function: lifted,
                } = &refinement.predicate.node
                else {
                    return None;
                };
                let TypedExprNode::Apply {
                    argument: gate,
                    function: konst,
                } = &lifted.node
                else {
                    return None;
                };
                if !matches!(&element.node, TypedExprNode::Var(n) if n.is_elem())
                    || !matches!(konst.node, TypedExprNode::Builtin(Builtin::Const))
                {
                    return None;
                }
                normalize(vars, gate.as_ref().clone_preserving_ids(), fuel)
            }
            _ => Expr::throwaway(TypedExprNode::Lit(Lit::Bool(true)))
                .with_ty(Type::Base(BaseType::Bool)),
        };
        let guard = peel_first_match(gate, &branches)?;
        branches.push(Branch {
            pattern: None,
            guard,
            body: value.as_ref().clone_preserving_ids(),
        });
    }
    Some(
        Expr::throwaway(TypedExprNode::Case {
            scrutinee: None,
            branches,
            refuted: Default::default(),
        })
        .with_ty(ty.clone()),
    )
}

/// `argument ▷ (⊔ᵢ (π̂ᵢ ▷ filter_values ≫ 𝑒ᵢ))` read back as the value `Case` lambda elimination
/// built it from, `{ 𝑔ᵢ → argument ▷ 𝑒ᵢ }`; `None` for any other disjoint join.
///
/// Leg `𝑖` filters by the first-match predicate `π̂ᵢ = 𝑔ᵢ ∧ ¬𝑔₀ ∧ … ∧ ¬𝑔ᵢ₋₁`
/// ([`synthesize_arm_predicate`]), so its guard `𝑔ᵢ` is `π̂ᵢ` with the earlier legs' guards
/// peeled off, the last one outermost. A guard `true`, which constant folding drops from the
/// conjunction, is read back where only the first guard's negation remains. A predicate that
/// does not peel to the earlier guards is not this shape. An `elif` chain's trailing `Case` is eliminated inside its own leg, so it
/// reads back nested, as it was written.
fn read_fan_out(
    vars: &mut dyn Vars,
    argument: &Expr,
    legs: &[Expr],
    ty: &Type,
    fuel: &mut usize,
) -> Option<Expr> {
    let mut branches: Vec<Branch> = Vec::with_capacity(legs.len());
    for leg in legs {
        let TypedExprNode::Compose(steps) = &leg.node else {
            return None;
        };
        let (filter, values) = steps.split_first()?;
        let TypedExprNode::Apply {
            argument: gate,
            function,
        } = &filter.node
        else {
            return None;
        };
        if !matches!(function.node, TypedExprNode::Builtin(Builtin::FilterValues)) {
            return None;
        }
        let bool_ty = Type::Base(BaseType::Bool);
        let gate = applied(
            vars,
            argument.clone_preserving_ids(),
            gate.as_ref().clone_preserving_ids(),
            bool_ty,
            fuel,
        );
        let guard = peel_first_match(gate, &branches)?;
        let body = values
            .iter()
            .fold(argument.clone_preserving_ids(), |acc, step| {
                let codomain = step.ty.codomain().unwrap_or(Type::Hole);
                applied(vars, acc, step.clone_preserving_ids(), codomain, fuel)
            });
        branches.push(Branch {
            pattern: None,
            guard,
            body,
        });
    }
    Some(
        Expr::throwaway(TypedExprNode::Case {
            scrutinee: None,
            branches,
            refuted: Default::default(),
        })
        .with_ty(ty.clone()),
    )
}

/// `argument ▷ (⊔ᵢ legᵢ)` read back as the scrutinee `Case` lambda elimination built it from,
/// `match argument ▷ 𝑠 { 𝑐ᵢ(𝑝) → … }`, with each arm's head spelled by its tag
/// ([`match_by_tags`]); `None` for any other disjoint join.
///
/// Leg `𝑖` projects tag `𝑐ᵢ` of one scrutinee `𝑠` in one of the two forms the scrutinee `Case`
/// rule builds (`lambda_elim`, `elim_lambda_kinded`):
///
/// - an arm reading only its payload is `𝑠 ≫ variant_project(𝑐ᵢ) ≫ 𝑓ᵢ`, its body `𝑝 ▷ 𝑓ᵢ`;
/// - an arm reading the element as well is `⟨id, 𝑠 ≫ variant_project(𝑐ᵢ)⟩ ≫ 𝑓ᵢ`, its body
///   `(argument, 𝑝) ▷ 𝑓ᵢ`.
///
/// `𝑠` is absent where the scrutinee is the element itself. Every leg reads one scrutinee, so
/// legs whose scrutinees read back differently are not this shape. A payload binder is minted
/// fresh, as [`read_eliminated_match`]'s is.
fn read_projected_fan_out(
    vars: &mut dyn Vars,
    argument: &Expr,
    legs: &[Expr],
    ty: &Type,
    fuel: &mut usize,
) -> Option<Expr> {
    fn projected(steps: &[Expr]) -> Option<(&[Expr], &Label, &[Expr])> {
        steps
            .iter()
            .enumerate()
            .find_map(|(i, step)| match &step.node {
                TypedExprNode::Builtin(Builtin::VariantProject(FieldKey::Name(tag))) => {
                    Some((&steps[..i], tag, &steps[i + 1..]))
                }
                _ => None,
            })
    }
    let mut scrutinee: Option<Expr> = None;
    let mut branches: Vec<Branch> = Vec::with_capacity(legs.len());
    for leg in legs {
        let steps = composed(leg);
        // The outer-binder form pairs the element with the payload.
        let paired = match steps.first().map(|first| &first.node) {
            Some(TypedExprNode::Apply {
                argument: pair,
                function: zip,
            }) if matches!(zip.node, TypedExprNode::Builtin(Builtin::Zip)) => match &pair.node {
                TypedExprNode::Tuple(parts)
                    if parts.len() == 2
                        && matches!(parts[0].node, TypedExprNode::Builtin(Builtin::Id)) =>
                {
                    Some(&parts[1])
                }
                _ => return None,
            },
            _ => None,
        };
        let (before, tag, after) = match paired {
            Some(payload) => {
                let (before, tag, rest) = projected(composed(payload))?;
                if !rest.is_empty() {
                    return None;
                }
                (before, tag, &steps[1..])
            }
            None => projected(steps)?,
        };
        if branches
            .iter()
            .any(|b| b.pattern.as_ref().is_some_and(|p| p.tag() == *tag))
        {
            return None;
        }
        let read = before
            .iter()
            .fold(argument.clone_preserving_ids(), |acc, step| {
                let codomain = step.ty.codomain().unwrap_or(Type::Hole);
                applied(vars, acc, step.clone_preserving_ids(), codomain, fuel)
            });
        match &scrutinee {
            Some(s) if !crate::ccl::eq_term_modulo_ty_slots(s, &read) => return None,
            Some(_) => {}
            None => scrutinee = Some(read),
        }
        let payload = Name::fresh("__match_payload");
        let mut input = Expr::throwaway(TypedExprNode::Var(payload.clone())).with_ty(Type::Hole);
        if paired.is_some() {
            input = Expr::throwaway(TypedExprNode::Tuple(vec![
                argument.clone_preserving_ids(),
                input,
            ]))
            .with_ty(Type::Hole);
        }
        let body = after.iter().fold(input, |acc, step| {
            let codomain = step.ty.codomain().unwrap_or(Type::Hole);
            applied(vars, acc, step.clone_preserving_ids(), codomain, fuel)
        });
        branches.push(Branch {
            pattern: Some(crate::ccl::Pattern {
                head: crate::ccl::PatternHead::Tag(tag.clone()),
                head_occurrence: Occurrence::PLACEHOLDER,
                binding: TypedBinding::new_unannotated(payload, Occurrence::PLACEHOLDER),
                empty_payload: false,
            }),
            guard: Expr::throwaway(TypedExprNode::Lit(Lit::Bool(true)))
                .with_ty(Type::Base(BaseType::Bool)),
            body,
        });
    }
    let read = Expr::throwaway(TypedExprNode::Case {
        scrutinee: Some(Box::new(scrutinee?)),
        branches,
        refuted: Default::default(),
    })
    .with_ty(ty.clone());
    Some(reduce_head(vars, read, fuel))
}

/// `body` with `replacement` for each free `x`, in terms and in the predicates of the cast
/// targets they hold: a cast target's domain refinement is compared ([`normal_form`]'s
/// equality reads it, where every other type slot is skipped), so a predicate there that still
/// named a discharged binder would let two different filters compare equal. Mints no node
/// identity.
///
/// A `let` or a lambda binding `x` shadows it as it scopes; any other binder of `x` stops the
/// substitution beneath it, which keeps two spellings apart and never merges two predicates. A
/// binder that would capture a free name of `replacement` panics: names are unique, so one is a
/// broken invariant, as in [`crate::ccl::subst::Subst`]'s capture check.
fn substitute_term(vars: &mut dyn Vars, body: Expr, x: &Name, replacement: &Expr) -> Expr {
    Substitution {
        vars,
        x,
        replacement,
        free: None,
        elem_depth: 0,
        rewritten: HashMap::new(),
    }
    .term(body)
}

/// One [`substitute_term`] call.
struct Substitution<'a> {
    /// The variables the replacement's types hold, where shifting them may record a suspension.
    vars: &'a mut dyn Vars,
    x: &'a Name,
    replacement: &'a Expr,
    /// The names `replacement` reads, which no binder the walk enters may bind; computed when
    /// the walk first meets a binder.
    free: Option<BTreeSet<Name>>,
    /// Refinements crossed since the replacement was read.
    elem_depth: u32,
    /// The cast-target predicates rewritten so far, by allocation, so a predicate shared
    /// across occurrences is rewritten once and stays shared. Each entry holds its origin,
    /// so the address it is keyed by is not reused while the walk lasts.
    rewritten: HashMap<(PredicateId, u32), (Rc<Expr>, Refinement)>,
}

impl Substitution<'_> {
    fn term(&mut self, mut body: Expr) -> Expr {
        let x = self.x;
        match &mut body.node {
            TypedExprNode::Var(n) if n == x => {
                return crate::ccl::subst::shift_elems(
                    self.vars,
                    self.replacement,
                    self.elem_depth,
                    Ids::Kept,
                );
            }
            // A `let` binding `x` shadows it in its body only.
            TypedExprNode::Let {
                binding,
                bound_expr,
                ..
            } if &binding.name == x => {
                let bound = std::mem::replace(
                    bound_expr.as_mut(),
                    Expr::throwaway(TypedExprNode::Lit(Lit::Unit)),
                );
                **bound_expr = self.term(bound);
                return body;
            }
            _ => {}
        }
        let mut binders = Vec::new();
        body.walk_bound_names(|name| binders.push(name.clone()));
        if binders.contains(x) {
            return body;
        }
        if !binders.is_empty()
            && let replacement = self.replacement
            && let Some(name) = binders.into_iter().find(|b| {
                self.free
                    .get_or_insert_with(|| free_names(replacement))
                    .contains(b)
            })
            && count_free(x, &body) > 0
        {
            panic!(
                "Barendregt violation: substituting for `{x}` under a binder of `{name}`, which \
                 the replacement reads"
            );
        }
        body.map_children(|c| self.term(c));
        if let TypedExprNode::Cast { target, .. } = &mut body.node
            && let Type::Fun { domain, .. } = target
            && let Type::Refinement(_, refinements) = domain.as_mut()
        {
            refinements.rewrite_each(|_, r| *r = self.refinement(r));
        }
        body
    }

    /// `r` with the substitution applied to its predicate, the same allocation where the
    /// predicate does not read `x`.
    fn refinement(&mut self, r: &Refinement) -> Refinement {
        let key = (Rc::as_ptr(&r.predicate), self.elem_depth);
        if let Some((_, done)) = self.rewritten.get(&key) {
            return done.clone();
        }
        let done = if count_free(self.x, &r.predicate) > 0 {
            self.elem_depth += 1;
            let term = self.term(r.predicate.clone_preserving_ids());
            self.elem_depth -= 1;
            Refinement::born(Rc::new(term))
        } else {
            r.clone()
        };
        self.rewritten
            .insert(key, (Rc::clone(&r.predicate), done.clone()));
        done
    }
}

/// `r` over its normal form ([`normal_form`]), for a consumer that reads the predicate as a term
/// rather than comparing it: the SMT encoder's fragment has no `let`, eliminated combinator,
/// or unreduced application.
pub(crate) fn normal_refinement_in(solver: &mut Solver, r: &Refinement) -> Refinement {
    Refinement::born(
        r.normal_in_every_run()
            .unwrap_or_else(|| Rc::new(normal_form_in(solver, &r.predicate))),
    )
}

/// `input ▷ f` as a term, the combinator shapes elimination writes read back to the term they
/// came from:
///
/// - `input ▷ id` reads `input`, and `input ▷ (𝑐 ▷ const)` reads `𝑐`;
/// - `input ▷ (⟨𝑔, ℎ⟩ ▷ zip)` reads the pair `(input ▷ 𝑔, input ▷ ℎ)`;
/// - `(𝑥, 𝑦) ▷ apply` reads `𝑥 ▷ 𝑦`, and `(𝑥, 𝑦) ▷ op`, for a binary operator, `𝑥 op 𝑦`;
/// - `input ▷ (𝑓₁ ≫ … ≫ 𝑓ₙ)` reads each step in turn.
///
/// A type stating `input ▷ f` then spells the value as the program did before elimination,
/// which is the spelling its other copies keep: types compare predicates structurally.
pub(crate) fn read_at(vars: &mut dyn Vars, input: &Expr, f: &Expr) -> Expr {
    let cod = match f.ty.peel_refinements() {
        Type::Fun {
            binder, codomain, ..
        } => crate::ccl::subst::discharge_at_binder_in(vars, binder, input, codomain),
        _ => f.ty.codomain().unwrap_or(Type::Hole),
    };
    read_back_application(vars, input, f, &cod)
        .unwrap_or_else(|| Expr::apply(input.duplicate(), f.duplicate()).with_ty(cod))
}

/// [`read_at`]'s reading of `input ▷ f`, typed `ty`, or `None` where `f` is no shape it reads.
fn read_back_application(vars: &mut dyn Vars, input: &Expr, f: &Expr, ty: &Type) -> Option<Expr> {
    let zipped = |e: &Expr| match &e.node {
        TypedExprNode::Apply { argument, function }
            if matches!(function.node, TypedExprNode::Builtin(Builtin::Zip)) =>
        {
            match &argument.node {
                TypedExprNode::Tuple(parts) if parts.len() == 2 => {
                    Some((parts[0].duplicate(), parts[1].duplicate()))
                }
                _ => None,
            }
        }
        _ => None,
    };
    match &f.node {
        TypedExprNode::Builtin(Builtin::Id) => Some(input.duplicate()),
        TypedExprNode::Apply { argument, function }
            if matches!(function.node, TypedExprNode::Builtin(Builtin::Const)) =>
        {
            Some(argument.as_ref().duplicate())
        }
        TypedExprNode::Builtin(Builtin::BinOp(op)) => match &input.node {
            TypedExprNode::Tuple(parts) if parts.len() == 2 => Some(
                Expr::new(TypedExprNode::BinOp {
                    left: Box::new(parts[0].duplicate()),
                    op: *op,
                    right: Box::new(parts[1].duplicate()),
                    obligation: crate::ccl::expr::CallObligation::default(),
                })
                .with_ty(ty.clone()),
            ),
            _ => None,
        },
        TypedExprNode::Builtin(Builtin::Apply) => match &input.node {
            TypedExprNode::Tuple(parts) if parts.len() == 2 => Some(
                read_back_application(vars, &parts[0], &parts[1], ty).unwrap_or_else(|| {
                    Expr::apply(parts[0].duplicate(), parts[1].duplicate()).with_ty(ty.clone())
                }),
            ),
            _ => None,
        },
        // A chain reads one step at a time, each step's reading the next one's input.
        TypedExprNode::Compose(elts) => {
            let mut read = input.duplicate();
            for step in elts {
                read = read_at(vars, &read, step);
            }
            (read.ty != Type::Hole).then_some(read)
        }
        _ => {
            let (g, h) = zipped(f)?;
            let (g, h) = (read_at(vars, input, &g), read_at(vars, input, &h));
            let pair_ty = Type::Tuple(vec![g.ty.clone(), h.ty.clone()]);
            Some(Expr::new(TypedExprNode::Tuple(vec![g, h])).with_ty(pair_ty))
        }
    }
}

/// [`discharge_transparent_lets`] on a bare term, bottom-up so a chain of
/// bindings collapses in one pass.
fn discharge_transparent_lets_in_term(vars: &mut dyn Vars, e: &Expr) -> Expr {
    let mut out = e.duplicate();
    out.map_children(|c| discharge_transparent_lets_in_term(vars, &c));
    if let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &out.node
        && binding.transparency == BindingTransparency::Transparent
    {
        let mut body = body.as_ref().duplicate();
        Subst::discharge_in_place_in(vars, &mut body, &binding.name, bound_expr);
        return body;
    }
    out
}

/// The type of `let binding = bound_expr in body`, from `body_ty`: the body's type lifted out
/// of the binder's scope by discharging `[binding ↦ bound_expr]`
/// (`src/ccl/design/type-inference.md`, "`let` binders and scope exit"). An opaque binder
/// carries no definiens to discharge, so its name stays in the lifted type.
///
/// The post-pass check reconstructs a `let`'s type with this, and [`Expr::let_in`] and
/// [`Expr::let_in_preserving`] stamp it, so a `let` a pass builds through them carries the type
/// the check expects.
pub(crate) fn closed_let_type(
    vars: &mut dyn Vars,
    binding: &TypedBinding,
    bound_expr: &Expr,
    body_ty: Type,
) -> Type {
    if binding.transparency == BindingTransparency::Opaque
        || !crate::ccl::subst::type_free_vars(&body_ty).contains(&binding.name)
    {
        return body_ty;
    }
    // A type-level discharge. The template keeps its ids because a template is not a tree
    // node — it is cloned again at every read, and that read is where the sibling is minted.
    Subst::discharge(&binding.name, predicate_term(vars, bound_expr)).apply_type_in(vars, &body_ty)
}

/// Rename `binding` to a fresh binder of its kind ([`Name::refreshed`]) and rewrite the reads
/// of it in `body`, the scope it binds, in terms and in type slots alike. A rewrite that moves
/// a `let` binder into a scope another copy of it may already bind takes this step
/// (`src/ccl/design/ir.md`, "Structured names and α-uniquification (Barendregt convention)").
pub(crate) fn refresh_let_binder_in(
    vars: &mut dyn Vars,
    binding: &mut TypedBinding,
    mut body: Expr,
) -> Expr {
    let fresh = binding.name.refreshed();
    let old = std::mem::replace(&mut binding.name, fresh.clone());
    let read = Expr::var(fresh).with_ty(binding.ty.clone());
    Subst::discharge_in_place_in(vars, &mut body, &old, &read);
    body
}

/// [`refresh_let_binder_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub(crate) fn refresh_let_binder(binding: &mut TypedBinding, body: Expr) -> Expr {
    refresh_let_binder_in(&mut Closed::default(), binding, body)
}

/// Debug-only invariant: no refinement predicate embedded in `ty` contains an
/// `iterate` or `restrict` planning marker. Predicates are denotational; markers
/// are term-tree artifacts. Upheld by [`strip_iterate_markers`] at the term→type
/// substitution boundary. Planning plans a predicate only where it lifts one into a term,
/// and leaves the refinement as compiled.
///
/// A predicate may still hold a term that would need iterating if it ran, a union or a
/// realized conditional: it states a value, and a copy that runs is planned where it is
/// lifted (`src/ccl/design/optimization.md`, "Planning a lifted term").
#[cfg(debug_assertions)]
pub(crate) fn debug_assert_no_iteration_markers_in_type(ty: &Type) {
    fn expr_has_marker(e: &Expr) -> bool {
        is_iterate_marker(e)
            || is_builtin_applied(e, Builtin::Restrict)
            || e.fold_children(false, |acc, c| acc || expr_has_marker(c))
    }
    fn go(ty: &Type) {
        if let Type::Refinement(_, refinements) = ty {
            for r in refinements {
                debug_assert!(
                    !expr_has_marker(&r.predicate),
                    "iteration/restrict marker leaked into a refinement predicate: {}",
                    crate::ccl::symbolic::symbolic(&r.predicate)
                );
            }
        }
        ty.walk_children(go);
    }
    go(ty);
}

/// Whether `e` applies `b` as its function (`Apply { function: Builtin(b) }`).
#[cfg(debug_assertions)]
fn is_builtin_applied(e: &Expr, b: Builtin) -> bool {
    matches!(&e.node, TypedExprNode::Apply { function, .. } if is_builtin(function, b))
}

/// Debug-only invariant walk over a whole expression tree: every type slot a node
/// carries ([`Expr::walk_type_slots`]) is checked marker-free by
/// [`debug_assert_no_iteration_markers_in_type`]. Called at the planning→
/// op-conversion boundary to catch a marker that leaked into a predicate.
#[cfg(debug_assertions)]
pub(crate) fn debug_assert_no_iteration_markers(expr: &Expr) {
    expr.walk_type_slots(debug_assert_no_iteration_markers_in_type);
    expr.walk_children(debug_assert_no_iteration_markers);
}

/// Builds an application of a primitive combinator, setting the types based on
/// the input expression's type and the provided output type.
pub fn apply_primitive(expr: Expr, primitive: Builtin, output_ty: Type) -> Expr {
    apply_function(expr, Expr::builtin(primitive), output_ty)
}

/// Builds an application of a function, setting the types based on the input
/// expression's type and the provided output type.
pub fn apply_function(expr: Expr, function: Expr, output_ty: Type) -> Expr {
    let expr_ty = expr.ty.clone();
    Expr::apply(
        expr,
        function.with_ty(Type::fun(expr_ty, output_ty.clone())),
    )
    .with_ty(output_ty)
}

/// Build arm `i`'s effective **first-match** predicate `gᵢ ∧ ¬g₀ ∧ … ∧ ¬gᵢ₋₁`,
/// encoding a `Case`'s "first matching guard wins" semantics: arm `i` fires only
/// where its own guard holds and no earlier arm's did. `prior` holds `g₀ … gᵢ₋₁`
/// in order; `guard` is `gᵢ`. Every guard is a `Bool`-typed expression over the
/// same element, so the synthesized conjunction is `Bool` too — typed here
/// because the callers (post-inference channelize, lambda elimination, the
/// transaction path walk) must be type-preserving.
///
/// Shared by [`crate::ccl::channelize`] (feed fan-out), [`crate::ccl::lambda_elim`]
/// (value-`Case` compilation), and the transaction path walk — every conditional
/// fan-out in the pipeline partitions its domain with the same encoding.
pub fn synthesize_arm_predicate(guard: &Expr, prior: &[Expr]) -> Expr {
    let bool_ty = Type::Base(BaseType::Bool);
    let mut pred = guard.duplicate();
    for g in prior {
        let mut neg = Expr::unary(UnaryOpKind::Not, g.duplicate());
        neg.ty = bool_ty.clone();
        let mut conj = Expr::binop(pred, BinOpKind::BoolLogic(LogicKind::And), neg);
        conj.ty = bool_ty.clone();
        pred = conj;
    }
    pred
}

/// Returns `true` if `b` is a trailing `true → Case{…}` arm whose body is itself
/// a guard-only value `Case` — the shape an `elif` chain lowers to
/// (`a if p else b if q else c`; the `else` binds the nested conditional).
fn is_trailing_nested_case(b: &Branch) -> bool {
    b.pattern.is_none()
        && matches!(&b.guard.node, TypedExprNode::Lit(Lit::Bool(true)))
        && matches!(
            &b.body.node,
            TypedExprNode::Case { scrutinee: None, branches, .. }
                if branches.iter().all(|ib| ib.pattern.is_none())
        )
}

/// Flatten `elif` chains: a trailing `true → Case{…}` arm splices its inner
/// branches into the outer list, so a value-`Case` fan-out sees one flat
/// partition `[g₀ → e₀; g₁ → e₁; …; true → eₙ]` rather than a nest of `Case`s.
/// The first-match encoding ([`synthesize_arm_predicate`]) composes the guards
/// correctly across the flattened arms. Used by the C-form value-`Case` compilation
/// ([`crate::ccl::lambda_elim`]) and conditional realization ([`crate::ccl::planning`]).
pub fn flatten_trailing_value_case(mut branches: Vec<Branch>) -> Vec<Branch> {
    while branches.last().is_some_and(is_trailing_nested_case) {
        let last = branches.pop().expect("checked non-empty via last()");
        if let TypedExprNode::Case {
            branches: inner, ..
        } = last.body.node
        {
            branches.extend(inner);
        }
    }
    branches
}

/// Builds a composition of expressions typed by [`chain_type`].
///
/// The chain's **kind** is the head morphism's, matching the inference rule
/// (`emit_compose`): a chain's domain is the head's domain, so the chain denotes
/// a collection exactly when the head does. Mapping a function over a collection
/// (`xs ≫ f`) leaves a collection; a chain of compute functions stays a compute function.
pub fn typed_compose_in(vars: &mut dyn Vars, elts: Vec<Expr>) -> Expr {
    let fun_kind = match &elts[0].ty {
        Type::Fun { fun_kind, .. } => fun_kind.clone(),
        _ => crate::ccl::ty::FunKind::Compute,
    };
    let ty = chain_type_in(vars, &elts, fun_kind);
    Expr::compose(elts).with_ty(ty)
}

/// [`typed_compose_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub fn typed_compose(elts: Vec<Expr>) -> Expr {
    typed_compose_in(&mut Closed::default(), elts)
}

/// The type of the chain `elts` at `fun_kind`, after inference, where every element's type is
/// resolved: the head's domain, and the last morphism's codomain read at each position
/// ([`chain_type_of`]).
pub(crate) fn chain_type_in(
    vars: &mut dyn Vars,
    elts: &[Expr],
    fun_kind: crate::ccl::ty::FunKind,
) -> Type {
    let head_domain = elts[0].ty.domain().expect("a chain's head is a function");
    // Each morphism is read at what the one before it hands it: a generalized type is instantiated
    // there (`src/ccl/design/type-parameters.md`, "Generalized types").
    let mut reaching = head_domain.clone();
    let mut instances = Vec::with_capacity(elts.len());
    for e in elts {
        let instance = crate::ccl::generalize::instantiate(&e.ty, &reaching);
        // Handed on by name: a dependent morphism's codomain reads its binder by index, which
        // under the next morphism would read that one instead. The name is the position
        // [`chain_type_at`] reads at the chain's input.
        let morphism = crate::ccl::generalize::opened(&instance);
        let codomain = morphism
            .codomain()
            .expect("a chain's element is a function");
        reaching = crate::ccl::subst::open_codomain_in(vars, morphism, &codomain);
        instances.push(instance);
    }
    let last_codomain = reaching;
    chain_type_at(
        vars,
        elts,
        &instances,
        Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind,
            domain: Box::new(head_domain),
            codomain: Box::new(last_codomain),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        },
    )
}

/// [`chain_type_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub(crate) fn chain_type(elts: &[Expr], fun_kind: crate::ccl::ty::FunKind) -> Type {
    chain_type_in(&mut Closed::default(), elts, fun_kind)
}

/// `λ 𝑟 → 𝑟 ▷ head ▷ 𝑠₁ ▷ … ▷ 𝑠ₙ`: the value `head` holds at each position with `steps`
/// applied, a collection over `head`'s domain at `head`'s kind. A view is written with its
/// position bound, so a step whose type reads the position, as a history's does where the
/// value it records depends on it, reads the lambda's binder
/// (`src/ccl/design/ir.md`, "Every stored type is well-scoped"). The steps' types read the
/// position by the name `head`'s type gives it. [`pointwise_view_parts`] reads one back.
pub(crate) fn pointwise_view(vars: &mut dyn Vars, head: Expr, steps: Vec<Expr>) -> Expr {
    let Type::Fun {
        binder,
        fun_kind,
        domain,
        codomain,
        capabilities,
    } = head.ty.peel_refinements().clone()
    else {
        panic!("a view reads a collection, got {}", head.ty)
    };
    let name = binder.whole().cloned();
    let position = name
        .as_ref()
        .map_or_else(|| Name::fresh("__pos"), Name::refreshed);
    let at_position = |vars: &mut dyn Vars, ty: &Type| match &name {
        Some(b) => Subst::rename(b.clone(), position.clone()).apply_type_in(vars, ty),
        None => ty.clone(),
    };
    let named = Type::Fun {
        binder: crate::ccl::FunBinder::Whole(position.clone()),
        fun_kind: fun_kind.clone(),
        domain: domain.clone(),
        codomain: codomain.clone(),
        capabilities: capabilities.clone(),
    };
    let value = crate::ccl::subst::open_codomain_in(vars, &named, &codomain);
    let mut body =
        Expr::apply(Expr::var(&position).with_ty((*domain).clone()), head).with_ty(value);
    for mut step in steps {
        step.ty = at_position(vars, &step.ty);
        let out = step
            .ty
            .codomain()
            .unwrap_or_else(|| panic!("a view's step is a function, got {}", step.ty));
        body = Expr::apply(body, step).with_ty(out);
    }
    // Typed under the name `head`'s type gives the position, so the view and the collection it
    // reads state a value that depends on the position alike.
    let ty = if crate::ccl::subst::type_free_vars(&body.ty).contains(&position) {
        let b = name.clone().unwrap_or_else(|| position.clone());
        let value = Subst::rename(position.clone(), b.clone()).apply_type_in(vars, &body.ty);
        Type::pi_kinded_in(vars, b, (*domain).clone(), value, fun_kind)
    } else {
        Type::Fun {
            binder: crate::ccl::FunBinder::None,
            fun_kind,
            domain: domain.clone(),
            codomain: Box::new(body.ty.clone()),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        }
    };
    Expr::lambda(position, Occurrence::mint(), *domain, body).with_ty(ty)
}

/// The collection a [`pointwise_view`] reads and the steps it applies, in order; `None` where
/// `e` is not one.
pub(crate) fn pointwise_view_parts(e: &Expr) -> Option<(&Expr, Vec<&Expr>)> {
    let TypedExprNode::Lambda { params, body } = &e.node else {
        return None;
    };
    let [param] = params.as_slice() else {
        return None;
    };
    let mut steps = Vec::new();
    let mut at: &Expr = body;
    loop {
        let TypedExprNode::Apply { argument, function } = &at.node else {
            return None;
        };
        if matches!(&argument.node, TypedExprNode::Var(n) if *n == param.name) {
            steps.reverse();
            return Some((function, steps));
        }
        steps.push(&**function);
        at = argument;
    }
}

/// A loop over a collection, `λ 𝑟 → (𝑟 ▷ source) ▷ (λ 𝑥 → body)`: the collection over
/// `source`'s positions of what `body` makes of the element at each, the form a `for` loop and
/// a comprehension's generator take (`crate::ccl::comprehension`).
pub(crate) struct LoopParts<'a> {
    /// The collection the loop runs over.
    pub(crate) source: &'a Expr,
    /// The element `𝑥`.
    pub(crate) element: &'a TypedBinding,
    /// What the loop makes of each element.
    pub(crate) body: &'a Expr,
}

/// The parts of the loop `e` is ([`LoopParts`]); `None` where it is not one.
pub(crate) fn loop_parts(e: &Expr) -> Option<LoopParts<'_>> {
    let TypedExprNode::Lambda {
        params: positions,
        body: step_at,
    } = &e.node
    else {
        return None;
    };
    let [position] = positions.as_slice() else {
        return None;
    };
    let TypedExprNode::Apply {
        argument: read,
        function: step,
    } = &step_at.node
    else {
        return None;
    };
    let TypedExprNode::Lambda {
        params: elements,
        body,
    } = &step.node
    else {
        return None;
    };
    let [element] = elements.as_slice() else {
        return None;
    };
    let TypedExprNode::Apply {
        argument: at,
        function: source,
    } = &read.node
    else {
        return None;
    };
    if !matches!(&at.node, TypedExprNode::Var(n) if *n == position.name) {
        return None;
    }
    Some(LoopParts {
        source,
        element,
        body,
    })
}

/// The loop `λ 𝑟 → (𝑟 ▷ source) ▷ step` over `source`'s positions ([`LoopParts`]), typed from
/// `source` and `step`: a collection over `source`'s domain at `source`'s kind, its position
/// named `position` or freshly and typed at that domain, and dependent where the value `step`
/// makes reads it.
pub(crate) fn indexed_loop_in(
    vars: &mut dyn Vars,
    position: Option<Name>,
    source: Expr,
    step: Expr,
) -> Expr {
    // A channel is read through its read view, the collection it assembles to.
    let Type::Fun {
        fun_kind,
        domain,
        codomain,
        ..
    } = source.ty.read_view().peel_refinements().clone()
    else {
        panic!("a loop runs over a collection, got {}", source.ty)
    };
    let position = TypedBinding {
        parameter_mode: Default::default(),
        name: position.unwrap_or_else(Name::iter_record),
        occurrence: Occurrence::mint(),
        ty: (*domain).clone(),
        user_annotation: None,
        transparency: BindingTransparency::Transparent,
        site: None,
    };
    let named = Type::Fun {
        binder: crate::ccl::FunBinder::Whole(position.name.clone()),
        fun_kind: fun_kind.clone(),
        domain: domain.clone(),
        codomain: codomain.clone(),
        capabilities: crate::ccl::capabilities::Capabilities::none(),
    };
    let item = crate::ccl::subst::open_codomain_in(vars, &named, &codomain);
    let read = Expr::apply(
        Expr::var(&position.name).with_ty(position.ty.clone()),
        source,
    )
    .with_ty(item);
    let value = applied_type_in(vars, &step.ty, &read);
    let ty = Type::fun_over_in(
        vars,
        position.name.clone(),
        *domain,
        value.clone(),
        fun_kind,
    );
    let body = Expr::apply(read, step).with_ty(value);
    let TypedExprNode::Lambda { mut params, body } =
        Expr::lambda(position.name, position.occurrence, Type::Hole, body).node
    else {
        unreachable!("Expr::lambda builds a Lambda")
    };
    params[0].ty = position.ty;
    Expr::new(TypedExprNode::Lambda { params, body }).with_ty(ty)
}

/// The result of a function at `argument`, including its dependent codomain.
pub(crate) fn applied_type(function: &Type, argument: &Expr) -> Type {
    applied_type_in(&mut Closed::default(), function, argument)
}

/// [`applied_type`], reading the variables the function's type holds through `vars`.
pub(crate) fn applied_type_in(vars: &mut dyn Vars, function: &Type, argument: &Expr) -> Type {
    match function.read_view().peel_refinements() {
        Type::Fun {
            binder, codomain, ..
        } => crate::ccl::subst::discharge_at_binder_in(vars, binder, argument, codomain),
        other => panic!("an applied value is a function, got {other}"),
    }
}

/// [`indexed_loop_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub(crate) fn indexed_loop(position: Option<Name>, source: Expr, step: Expr) -> Expr {
    indexed_loop_in(&mut Closed::default(), position, source, step)
}
/// The loop `e` ([`loop_parts`]) taken apart: its position binder, its source and its step,
/// with `e`'s own node otherwise dropped. `Err(e)` where `e` is not a loop.
pub(crate) fn into_loop(e: Expr) -> Result<(TypedBinding, Expr, Expr), Box<Expr>> {
    if loop_parts(&e).is_none() {
        return Err(Box::new(e));
    }
    let TypedExprNode::Lambda { params, body } = e.node else {
        unreachable!("loop_parts matched a Lambda")
    };
    let [param] = <[TypedBinding; 1]>::try_from(params).expect("loop_parts matched one position");
    let TypedExprNode::Apply { argument, function } = body.node else {
        unreachable!("loop_parts matched an Apply")
    };
    let TypedExprNode::Apply {
        function: source, ..
    } = argument.node
    else {
        unreachable!("loop_parts matched a read")
    };
    Ok((param, *source, *function))
}

/// The chain `elts` typed `ty`, where `ty` is the type a site states for it
/// ([`chain_type_of`]).
pub(crate) fn chain_typed_in(vars: &mut dyn Vars, elts: Vec<Expr>, ty: Type) -> Expr {
    let ty = chain_type_of(vars, &elts, ty);
    Expr::compose(elts).with_ty(ty)
}

/// [`chain_typed_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub(crate) fn chain_typed(elts: Vec<Expr>, ty: Type) -> Expr {
    chain_typed_in(&mut Closed::default(), elts, ty)
}

/// `stated`, the type a site gives the chain `elts` from its ends, unless the last morphism is
/// dependent, which ends alone cannot type.
///
/// A last morphism `𝑓 : (𝑥 : 𝑋) ⇒ 𝐶` whose codomain reads `𝑥` after a prefix `𝑠` gives, at
/// position `𝑘`, `𝐶[𝑥 ↦ 𝑘 ▷ 𝑠]`, so the chain is `(𝑘 : 𝐷) ⇒ 𝐶[𝑥 ↦ 𝑘 ▷ 𝑠]` over `stated`'s domain
/// and kind: the rule inference's `emit_compose` types a chain by
/// (`src/ccl/design/type-inference.md`, "A history's value may depend on its position").
/// Leading steps that map each position to itself drop out of the read; where every step of
/// the prefix does, the chain keeps `𝑓`'s binder and codomain. Every other chain is typed by
/// its ends, so `stated` stands.
pub(crate) fn chain_type_of(vars: &mut dyn Vars, elts: &[Expr], stated: Type) -> Type {
    let types: Vec<Type> = elts
        .iter()
        .map(|e| crate::ccl::generalize::opened(&e.ty).clone())
        .collect();
    chain_type_at(vars, elts, &types, stated)
}

/// The chain's type with its last morphism stated at `last_type`. A contribution's
/// fed value and row share the prefix but can state different codomains.
pub(crate) fn chain_type_with_last(elts: &[Expr], last_type: &Type, stated: Type) -> Type {
    let mut types: Vec<Type> = elts
        .iter()
        .map(|e| crate::ccl::generalize::opened(&e.ty).clone())
        .collect();
    if let Some(last) = types.last_mut() {
        *last = crate::ccl::generalize::opened(last_type).clone();
    }
    chain_type_at(&mut Closed::default(), elts, &types, stated)
}

/// [`chain_type_of`] with each morphism read at `types`, one per element: what it is where the
/// chain applies it, a generalized type instantiated at what the morphism before it hands it.
fn chain_type_at(vars: &mut dyn Vars, elts: &[Expr], types: &[Type], stated: Type) -> Type {
    let (Some(last), Some(last_ty)) = (elts.last(), types.last()) else {
        return stated;
    };
    let last_ty = crate::ccl::generalize::opened(last_ty);
    let (
        Type::Fun {
            binder: stated_name,
            fun_kind,
            domain,
            ..
        },
        Some(last_cod),
    ) = (stated.peel_refinements(), last_ty.codomain())
    else {
        return stated;
    };
    let named: Vec<Option<(Name, Type)>> = types
        .iter()
        .map(|t| match crate::ccl::generalize::opened(t) {
            Type::Fun {
                binder: crate::ccl::FunBinder::Whole(b),
                domain,
                ..
            } => Some((b.clone(), (**domain).clone())),
            _ => None,
        })
        .collect();
    let opened = crate::ccl::subst::open_codomain_in(vars, last_ty, &last_cod);
    let reads_a_position = named
        .iter()
        .flatten()
        .any(|(b, _)| crate::ccl::subst::type_free_vars(&opened).contains(b));
    if !reads_a_position {
        return without_unread_binder(stated, elts, types);
    }
    let position = chain_input_binder(elts, stated_name.whole(), &named);
    // The reads are minted for the last morphism, whose codomain they restate.
    let _g = crate::ccl::provenance::enter(
        last.node_id(),
        "ccl_utils.chain_type",
        crate::ccl::provenance::Nature::Machinery,
    );
    let cod = over_input(vars, elts, &named, &position, domain, opened);
    without_unread_binder(
        Type::pi_kinded_in(vars, position, (**domain).clone(), cod, fun_kind.clone()),
        elts,
        types,
    )
}

/// The name a chain's type binds its input under: the chain's own binder, so the types
/// written over it stay bound; else its head's, which names the same position; else, where
/// every morphism before the last maps each position to itself, the last's, the spelling the
/// group-by shape and an iteration site are recorded in; else a fresh one
/// (`src/ccl/design/type-inference.md`, "A chain names each position").
pub(crate) fn chain_input_binder(
    elts: &[Expr],
    chain_binder: Option<&Name>,
    binders: &[Option<(Name, Type)>],
) -> Name {
    if let Some(k) = chain_binder {
        return k.clone();
    }
    if let Some((head, _)) = &binders[0] {
        return head.clone();
    }
    let maps_through = elts[..elts.len() - 1]
        .iter()
        .all(maps_each_position_to_itself);
    match binders.last() {
        Some(Some((last, _))) if maps_through => last.clone(),
        _ => Name::fresh("__iter_record"),
    }
}

/// `stated` without its binder where nothing reads it: not its codomain, which reads it by
/// index, and not the chain's morphisms, typed under it by name where the head does not bind
/// that name itself. A binder no type reads is no part of the chain's type.
fn without_unread_binder(stated: Type, elts: &[Expr], types: &[Type]) -> Type {
    let Type::Fun {
        binder: crate::ccl::FunBinder::Whole(k),
        fun_kind,
        domain,
        codomain,
        capabilities,
    } = &stated
    else {
        return stated;
    };
    let head_binds = types.first().is_some_and(
        |head| matches!(crate::ccl::generalize::opened(head), Type::Fun { binder: crate::ccl::FunBinder::Whole(h), .. } if h == k),
    );
    if crate::ccl::subst::references_enclosing_function(codomain)
        || (!head_binds && elts.iter().any(|e| is_free(k, e)))
    {
        return stated;
    }
    Type::Fun {
        binder: crate::ccl::FunBinder::None,
        fun_kind: fun_kind.clone(),
        domain: domain.clone(),
        codomain: codomain.clone(),
        capabilities: capabilities.clone(),
    }
}

/// `cod`, opened at the positions a chain names (`binders`, one per morphism), written over
/// the chain's input `position : first_dom`: each position `𝑥ᵢ` discharged to
/// `position ▷ elts[..i]` ([`read_at_position`]), the head's renamed to `position`
/// (`src/ccl/design/type-inference.md`, "A chain names each position"). A codomain not
/// resolved yet reads them inside a variable, and the discharge suspends on it.
pub(crate) fn over_input(
    vars: &mut dyn Vars,
    elts: &[Expr],
    binders: &[Option<(Name, Type)>],
    position: &Name,
    first_dom: &Type,
    cod: Type,
) -> Type {
    let mut cod = cod;
    for (i, binder) in binders.iter().enumerate().rev() {
        let Some((b, dom)) = binder else {
            continue;
        };
        if b == position {
            continue;
        }
        // In the spelling a term a substitution puts into a type takes ([`predicate_term`]).
        let at = {
            let read = read_at_position(vars, &elts[..i], position, first_dom, dom);
            predicate_term(vars, &read)
        };
        cod = Subst::discharge(b.clone(), at).apply_type_in(vars, &cod);
    }
    cod
}

/// The input of the morphism after `prefix` in a chain over `position : first_dom`:
/// `position ▷ prefix`, typed `item` (`src/ccl/design/type-inference.md`, "A chain names
/// each position"). Leading steps that map each position to itself drop out
/// ([`maps_each_position_to_itself`]); where every step does, the input is `position`.
pub(crate) fn read_at_position(
    vars: &mut dyn Vars,
    prefix: &[Expr],
    position: &Name,
    first_dom: &Type,
    item: &Type,
) -> Expr {
    let reading = prefix
        .iter()
        .position(|e| !maps_each_position_to_itself(e))
        .unwrap_or(prefix.len());
    let at = Expr::var(position).with_ty(first_dom.clone());
    let source = match &prefix[reading..] {
        [] => return at,
        [one] => one.clone_preserving_ids(),
        many => {
            let head_domain = many[0].ty.domain().unwrap_or_else(|| first_dom.clone());
            // The composite binds its input afresh. `item` reads the chain's positions by name,
            // and [`over_input`] discharges each to a read at `position`; under the first
            // morphism's own binder, the head's when the prefix starts at it, that read would be
            // captured. Closing `item` over the binder leaves the name a spelling, so a fresh
            // one keeps the type it states.
            let stated = match Type::fun_like_in(vars, &many[0].ty, head_domain, item.clone()) {
                Type::Fun {
                    binder: crate::ccl::FunBinder::Whole(b),
                    fun_kind,
                    domain,
                    codomain,
                    capabilities,
                } => Type::Fun {
                    binder: crate::ccl::FunBinder::Whole(b.refreshed()),
                    fun_kind,
                    domain,
                    codomain,
                    capabilities,
                },
                other => other,
            };
            Expr::compose(many.iter().map(Expr::clone_preserving_ids).collect()).with_ty(stated)
        }
    };
    Expr::apply(at, source).with_ty(item.clone())
}

/// Whether `e` maps each position to itself: `id`, an iteration source (`iterate`, a
/// `restrict` applied to one), whose codomain is the keys it ranges over, or a
/// `filter_values` gate, which passes each value it keeps unchanged.
pub(crate) fn maps_each_position_to_itself(e: &Expr) -> bool {
    match &e.node {
        TypedExprNode::Builtin(Builtin::Id | Builtin::Iterate) => true,
        TypedExprNode::Apply { function, .. } => match &function.node {
            TypedExprNode::Builtin(Builtin::Iterate | Builtin::FilterValues) => true,
            TypedExprNode::Apply { function, .. } => {
                matches!(function.node, TypedExprNode::Builtin(Builtin::Restrict))
            }
            _ => false,
        },
        _ => false,
    }
}

/// Build a [`TypedExprNode::Compose`] typed `Fun(first-domain, last-codomain)`, reading each
/// end through its read view ([`Type::read_view`]), so a chain headed by a feed place types as
/// the collection the place reads as. A `Hole` here means a genuinely untyped input (the
/// untyped-mode pipeline); `channelize`'s debug residue assert and the strict wall backstop the
/// typed mode.
pub(crate) fn compose_typed_or_hole_in(vars: &mut dyn Vars, elts: Vec<Expr>) -> Expr {
    let d = elts.first().and_then(|e| e.ty.read_view().domain());
    let c = elts.last().and_then(|e| e.ty.read_view().codomain());
    // `fun_like`, not `Type::fun`: the chain is the head read through the rest, so it is a
    // collection exactly when the head is. The head is routinely a feed place that
    // `channelize` has not yet turned into a `Type::Fun`, which `fun_like` reads as the read
    // view it states.
    match (d, c) {
        (Some(d), Some(c)) => {
            let stated = Type::fun_like_in(vars, &elts[0].ty, d, c);
            chain_typed_in(vars, elts, stated)
        }
        _ => Expr::compose(elts).with_ty(Type::Hole),
    }
}

/// [`compose_typed_or_hole_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub(crate) fn compose_typed_or_hole(elts: Vec<Expr>) -> Expr {
    compose_typed_or_hole_in(&mut Closed::default(), elts)
}

/// Construct the trivially-true predicate `λ _ → true` over the given domain,
/// represented in point-free form as `true ▷ const`.
///
/// Returned expression has type `domain ⇒ Bool`.  Used by [`crate::ccl::planning`]
/// when emitting `iterate(pred)` at an unrefined iteration site, and matched by
/// op-conversion via [`is_trivially_true_predicate`] to skip the predicate's filter.
pub fn trivially_true_predicate(domain: Type) -> Expr {
    let bool_ty = Type::Base(BaseType::Bool);
    let true_lit = Expr::lit(Lit::Bool(true)).with_ty(bool_ty.clone());
    apply_primitive(true_lit, Builtin::Const, Type::fun(domain, bool_ty))
}

/// Returns `true` if `expr` is the trivially-true predicate `true ▷ const`
/// (the canonical predicate emitted at unrefined iteration sites by
/// [`crate::ccl::planning`]).
pub fn is_trivially_true_predicate(expr: &Expr) -> bool {
    let TypedExprNode::Apply { argument, function } = &expr.node else {
        return false;
    };
    matches!(&function.node, TypedExprNode::Builtin(Builtin::Const))
        && matches!(&argument.node, TypedExprNode::Lit(Lit::Bool(true)))
}

/// Construct `Apply(predicate, Iterate)`, the chain-head iteration-source
/// marker emitted by [`crate::ccl::planning`] at every iteration site.
/// `predicate` must have type `D ⇒ Bool` (a point-free combinator chain
/// after lambda elimination).
///
/// The result has type `{D | p} ⤇ {D | p}` — `iterate(p)` is the identity
/// on the predicate's refined domain.  As a special case, when `predicate`
/// is the trivially-true predicate (recognised by
/// [`is_trivially_true_predicate`]), the output type degenerates to
/// `D ⤇ D` with no refinement wrapper: the refinement would carry no
/// information, and skipping it keeps program dumps and golden tests
/// free of `{D | true ▷ const}` noise.  The refinement gets a freshly
/// built predicate term — safe because refinements match by structural
/// predicate equality, while walkers key DAG dedup on the [`PredicateId`].
///
/// Op-conversion compiles `Apply(p, Iterate)` to an `IterateExtent` tile
/// (plus a `Restrict` filter when the predicate is non-trivial).  The
/// Iterate arm requires `input=None` — mid-chain filtering is handled by
/// the separate [`make_restrict`] form.  Refinements are transparent
/// under [`crate::ccl::infer::typecheck`], so the symmetric
/// `{D | p} ⤇ {D | p}` shape composes cleanly against either a refined
/// or unrefined adjacent edge.
pub fn make_iterate(predicate: Expr) -> Expr {
    let domain = predicate
        .ty
        .domain()
        .expect("iterate predicate must have a function type")
        .clone();
    let refined = refine_with(domain, &predicate);
    // A **data** function, because it denotes a collection: `iterate(p)` is the
    // identity on the extent, so the extent is its data. This is what makes the
    // kind decide whether iterating is
    // acceptable at all — every chain led by an iteration source inherits `Data`
    // from here (`typed_compose`), so a site whose value-producer is a mere
    // compute function is a kind error rather than something a later stamp papers over.
    apply_primitive(
        predicate,
        Builtin::Iterate,
        Type::data_fun(refined.clone(), refined),
    )
}

/// Construct the mid-chain filter `restrict(p)` **applied to its
/// `upstream` value-producer** — the term `Apply(upstream, Apply(p,
/// Restrict))`.
///
/// `restrict` is a *codomain-parametric function transformer*: given a
/// predicate `p : D ⤇ Bool` it narrows the domain of an upstream
/// `D ⤇ T`, passing the values `T` through unchanged.  So the transformer
/// `Apply(p, Restrict)` has type `(D ⤇ T) ⇒ ({d : D | p(d)} ⤇ T)`, and
/// applying it to `upstream : D ⤇ T` yields `{d : D | p(d)} ⤇ T` — the
/// refinement on the **domain**, the value `T` preserved on the codomain.
///
/// This is application, not composition: `restrict`'s domain is a
/// *function* type, so it cannot sit as a morphism in a CCC `Compose`
/// chain (its honest type makes that ill-typed, and [`typecheck`] now
/// rejects it).  Modelling it as an applied higher-order function is what
/// keeps the emitted term well-typed — see [`crate::ccl::planning`].
///
/// `predicate` must have type `D ⤇ Bool` and `upstream` type `D ⤇ T`
/// (matching domains).  Emitted by [`crate::ccl::planning`] for every
/// filter step downstream of an iteration source — `JoinPlan::Loop` /
/// `JoinPlan::Hash` residual predicates and the outer layers of
/// nested-refinement iteration sites.  Op-conversion compiles it via the
/// generic applied-combinator arm: `upstream` is converted with
/// `input=None`, then the `Restrict` arm consumes it as `input=Some(_)`,
/// compiles the predicate against it, and wraps it in a `Restrict` tile.
/// Chain-head iteration is the separate [`make_iterate`] form.
///
/// [`typecheck`]: crate::ccl::infer::typecheck
pub fn make_restrict_in(vars: &mut dyn Vars, predicate: Expr, upstream: Expr) -> Expr {
    make_restrict_stating(vars, predicate.duplicate(), predicate, upstream)
}

/// [`make_restrict_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub fn make_restrict(predicate: Expr, upstream: Expr) -> Expr {
    make_restrict_in(&mut Closed::default(), predicate, upstream)
}

/// [`make_restrict`] applying `predicate` while the refinement states `stated`.
///
/// Planning applies a predicate it has planned and states it as compiled
/// (`src/ccl/design/optimization.md`, "Planning a lifted term"). The two denote one function,
/// so `stated` also supplies the domain.
pub fn make_restrict_stating(
    vars: &mut dyn Vars,
    stated: Expr,
    predicate: Expr,
    upstream: Expr,
) -> Expr {
    let domain = stated
        .ty
        .domain()
        .expect("restrict predicate must have a function type")
        .clone();
    let upstream_ty = upstream.ty.clone();
    let value_ty = upstream_ty
        .codomain()
        .expect("restrict upstream must have a function type D ⤇ T")
        .clone();
    let upstream_dom = upstream_ty
        .domain()
        .expect("restrict upstream must have a function type D ⤇ T");
    debug_assert!(
        {
            // A binder name is a spelling, as a dependent tuple's component names are, so two
            // domains spelled under different binders are one domain.
            let (u, d) = (
                strip_refinements_in(vars, &upstream_dom),
                strip_refinements_in(vars, &domain),
            );
            u.without_pi_names() == d.without_pi_names()
                || (matches!(u, Type::WitnessRef(_)) && matches!(d, Type::WitnessRef(_)))
        },
        "restrict upstream domain {upstream_dom} must match predicate domain {domain}",
    );
    // `{d : D | p(d)} ⤇ T` — refinement on the domain, value preserved.
    // Narrowing an extent leaves it an extent, so the kind rides through from
    // `upstream` rather than being declared here: every restrict chain is led by an
    // iteration source, which `make_iterate` declares `Data`.
    //
    // The refinement is built **without** `refine_with`'s trivially-true
    // degeneracy: the caller emits one `restrict` per refinement the site declared,
    // so dropping one here would leave the source producing a bare extent while the
    // site — and the body's `cast` — still demand the refined one. A vacuous
    // refinement is the site's business, not this constructor's.
    //
    let refined_dom = Type::refined_one(
        domain.clone(),
        Refinement::born(Rc::new(bare_predicate_of_fn(&domain, stated))),
    );
    let refined_collection = Type::fun_like_in(vars, &upstream_ty, refined_dom, value_ty);
    // The transformer node `restrict(p) : (D ⤇ T) ⇒ ({d : D | p(d)} ⤇ T)`.
    let restrict = apply_primitive(
        predicate,
        Builtin::Restrict,
        Type::fun(upstream_ty, refined_collection.clone()),
    );
    apply_function(upstream, restrict, refined_collection)
}

/// Refine a join morphism's **extent** — both sides — with `predicate`, taking
/// `D ⇒ C` to `{D | predicate} ⇒ {C | predicate}`.
///
/// A hash join consumes its equi-join conditions structurally, into the key-lookup
/// shape with no residual `Restrict`, so nothing in the term says which rows it
/// yields. What it yields is nonetheless exactly the join-satisfying extent, and
/// that is what the type must say: a data function's domain *is* its data, so the
/// domain of this morphism is the refined extent, not the full product. Refining
/// only the codomain would leave the domain claiming rows the join never produces
/// — readable as a supertype under the contravariant reading of a function, but
/// wrong for a collection, and it puts every enclosing type at odds with the site.
///
/// The symmetric `{D | p} ⇒ {D | p}` shape is the same one [`make_iterate`] gives
/// an iteration source, for the same reason: both denote the extent they sweep.
///
/// A thin wrapper over [`set_extent`] that refines the existing types in place
/// rather than replacing them; see there for how the rewrite is threaded down the
/// combinator's function spine so the post-planning `typecheck` reconstructs it.
/// No runtime node is added (the combinators are type-level).
pub fn refine_extent(vars: &mut dyn Vars, morphism: Expr, bare_predicate: &Expr) -> Expr {
    let Type::Fun {
        domain, codomain, ..
    } = &morphism.ty
    else {
        panic!("join morphism must be a function type, got {}", morphism.ty);
    };
    // `bare_predicate` is already the bare `Bool`-over-`__elem` form (the extent's
    // membership condition, the same predicate the body's `cast` demands), so it
    // is stored directly — *not* via `refine_with`, which wraps a predicate
    // *function*. Storing the identical bare term keeps the producer structurally
    // equal to the cast demand.
    let (d, c) = (
        refine_with_bare((**domain).clone(), bare_predicate),
        refine_with_bare((**codomain).clone(), bare_predicate),
    );
    set_extent(vars, morphism, d, c)
}

/// Re-stamp a morphism `D ⇒ _`'s codomain to `new_codomain`, yielding
/// `D ⇒ new_codomain`. Used by join planning to surface the refined extent a
/// producer yields (see [`refine_extent`], and `wrap_with_iterate`'s
/// iteration source, whose codomain is its own refined domain).
///
/// The morphism's result type is the trailing codomain of *every* node on its
/// function spine — `apply_function` records `fun(arg.ty, result)` on the
/// combinator node, and a combinator built by application (`make_restrict` →
/// `Apply(pred, Restrict)`) nests that one level deeper. The Check pass
/// rebuilds an `Apply`'s result from the leaf combinator's recorded type, so
/// the new result must be threaded all the way down the spine, not just onto
/// the outermost node — otherwise the post-planning `typecheck` sees an
/// internally-inconsistent node it cannot reconstruct.
pub fn set_codomain(vars: &mut dyn Vars, morphism: Expr, new_codomain: Type) -> Expr {
    let domain = morphism
        .ty
        .domain()
        .expect("morphism must be a function type")
        .clone();
    set_extent(vars, morphism, domain, new_codomain)
}

/// Re-stamp a morphism's whole extent — domain and codomain — threading the new
/// type down the combinator's function spine. See [`set_codomain`], which fixes
/// the domain, and [`refine_extent`], which refines both.
pub fn set_extent(
    vars: &mut dyn Vars,
    mut morphism: Expr,
    domain: Type,
    new_codomain: Type,
) -> Expr {
    // `fun_like`: a codomain-only rewrite must not flip the kind or drop
    // its Pi binder — restamping an iteration source's codomain leaves it the
    // same collection.
    let new_ty = Type::fun_like_in(vars, &morphism.ty, domain, new_codomain);
    // Construction-time contract, not a user error: a non-`Apply` morphism
    // has no spine to restamp, and silently restamping only the outer type
    // would hand the post-planning typecheck an internally-inconsistent node
    // (see the doc comment). Panic in all builds, matching `make_cast`.
    let TypedExprNode::Apply { function, .. } = &mut morphism.node else {
        unreachable!("set_codomain: morphism must be an applied combinator");
    };
    restamp_spine_result(vars, function, new_ty.clone());
    morphism.ty = new_ty;
    morphism
}

/// Re-stamp a combinator-node's recorded type so its codomain becomes
/// `new_result` (the rewritten morphism type), recursing down the function
/// spine of an applied combinator so the leaf builtin — which the Check pass
/// rebuilds from — agrees. See [`set_codomain`].
fn restamp_spine_result(vars: &mut dyn Vars, node: &mut Expr, new_result: Type) {
    let domain = node
        .ty
        .domain()
        .expect("combinator node must be a function type")
        .clone();
    let new_ty = Type::fun_like_in(vars, &node.ty, domain, new_result);
    if let TypedExprNode::Apply { function, .. } = &mut node.node {
        restamp_spine_result(vars, function, new_ty.clone());
    }
    node.ty = new_ty;
}

/// Construct a [`TypedExprNode::Cast`], a pure type-level assertion that
/// re-views `value` under `target_ty`.
///
/// [`crate::ccl::infer`]'s `emit_cast` types a cast constructively: it rebuilds
/// `value_ty` as a function with `target_ty`'s domain refinements and function
/// kind, and emits no `value_ty <: target_ty` edge. See `src/ccl/design/ir.md`,
/// "`Cast` — explicit refinement acquisition".
///
/// Op-conversion treats `cast` as a no-op — see [`TypedExprNode::Cast`] — so
/// this is purely a type-level coercion with no runtime cost.
///
/// **Temporary shape contract:** `target_ty` must be
/// `Fun(Refinement(_, _), _)` — a refinement on a function domain.  `emit_cast`
/// reads only the domain refinements and the function kind off a target, and
/// this is the only shape lowering produces today and
/// the one [`crate::ccl::lambda_elim`]'s groupby reconstruction reads a refinement
/// off of, so this asserts the lowering contract: a non-conforming target is
/// a construction-time bug, not a user error, so it panics rather than
/// emitting a cast `lambda_elim` would mishandle.  See [`TypedExprNode::Cast`]
/// for the migration plan toward a general `𝑈 ⇒ 𝑇` cast.
/// TODO remove this constraint once we get rid of the special-casing correlated
/// refinement code in lambda_elim.
pub fn make_cast(value: Expr, target_ty: Type) -> Expr {
    // Through [`Type::domain`], not by matching `Type::Fun` here: a collection indexed by a
    // witness spells the function inside a `Σ` binder, and `Type::fun_like` — which is what
    // builds these targets — re-closes that binder. Matching the outer constructor rejects
    // the shape the paired constructor just produced.
    assert!(
        matches!(target_ty.domain(), Some(Type::Refinement(..))),
        "make_cast target_ty must denote a function with a refined domain, got {target_ty}"
    );
    Expr::cast(value, target_ty)
}

/// Read the domain refinement off a cast target type — the refinement a
/// [`make_cast`] target carries on its `Fun(Refinement(_, r), _)` shape.
///
/// [`crate::ccl::lambda_elim`]'s cast-wrapped-lambda arm calls this on a
/// [`TypedExprNode::Cast`]'s `target` to reattach the refinement to the
/// reconstructed `groupby` lambda. Inference's `emit_cast` instead decomposes the
/// value's function type and rebuilds it with the target's domain refinements;
/// it does not emit a `value_ty <: target` edge. The returned refinements share
/// their predicates' `Rc<Expr>`s with `target`.
///
/// The whole [`RefinementSet`] is returned rather than a single refinement: a target
/// is *built* carrying one predicate ([`refined_data_fun`]), but the domain it
/// unifies against may contribute more, and a caller reattaching "the cast's
/// refinement" wants all of what the target demands.
pub fn cast_target_refinement(target: &Type) -> Option<RefinementSet> {
    // [`Type::domain`] for the same reason [`make_cast`] uses it: the target may be a
    // witness-indexed collection, whose function sits under a `Σ` binder. This has to agree
    // with `make_cast` on which targets carry a refinement, since one asserts what the
    // other reads.
    let Type::Refinement(_, refinements) = target.domain()? else {
        return None;
    };
    Some(refinements)
}

/// Build a function type whose domain is `base_domain` wrapped in a fresh
/// `Type::Refinement` carrying `predicate`, and whose codomain is `codomain`.
///
/// Used by lowering to build the target type for a [`make_cast`] that
/// imposes a refinement on a function's domain (the canonical shape produced
/// by list-comp filters, for-loop `if`-guards, and `groupby`). `predicate` is
/// a **bare** boolean expression in which [`crate::ccl::REFINEMENT_BINDER`] is free (the
/// element being filtered) — not a lambda.
///
/// `base_domain` and `codomain` are typically `Type::Hole` at lowering time;
/// inference fills them in by unifying against the value being cast.
pub fn refined_data_fun(
    base_domain: Type,
    predicate: Expr,
    codomain: Type,
    fun_kind: crate::ccl::ty::FunKind,
) -> Type {
    // A kind **variable**, not a concrete `Data(None)`: the value being re-viewed may be a
    // sum (a filtered conditional collection), and the cast target must relate to a plain
    // collection and a sum alike (`src/ccl/design/type-inference.md`, "Consuming a sum:
    // pinning the consumer's kind").
    //
    // The caller supplies it so that a re-view can share the kind of the thing it re-views.
    // Minting one here instead left a filtered comprehension's target unrelated to its own
    // source, so nothing ever told it whether it was a sum and materialization decided from
    // the domain.
    Type::Fun {
        binder: crate::ccl::FunBinder::None,
        fun_kind,
        domain: Box::new(Type::refined_one(
            base_domain,
            Refinement::born(Rc::new(predicate)),
        )),
        codomain: Box::new(codomain),
        capabilities: crate::ccl::capabilities::Capabilities::none(),
    }
}

/// A structural copy of `ty` with every [`Type::Refinement`] layer removed,
/// at any depth (inside tuples / records / function types).  Used to compare
/// domains up to refinements (which are transparent to structural shape) —
/// the two sides may carry the same predicate at different compilation stages
/// (bare `__elem ▷ p` before vs after planning normalizes `p` to point-free),
/// so refinements must not participate in the comparison at any depth.
///
/// **Only meaningful on a resolved type.** This is a *syntactic* peel: it removes the
/// `Type::Refinement` layers it can see and returns a [`Type::Infer`] untouched. During
/// constraint emission, where most types are still inference variables, it therefore
/// silently does nothing for every operand that is not a literal — while looking like
/// it works, which is the trap. It cannot express a *relation* between two types that
/// are still variables, because at the moment it runs there is nothing to peel.
///
/// So: fine for **comparing** two already-resolved types, and fine in any pass after
/// inference. There is no call for it in `emit`, and the two things a rule reaches for
/// it wanting are elsewhere:
///
/// - "these are related on their base, not on their refinements" during inference:
///   a trait obligation over them, which defers the same question until the operands
///   resolve and reads the base off each as it arrives
///   ([`solver::traits`](crate::ccl::infer::solver::traits)).
/// - "look *past* the outer layers" — what a shape test wants, since a refinement is
///   not part of the shape: [`Type::peel_refinements`](crate::ccl::Type::peel_refinements),
///   which borrows rather than dropping.
pub(crate) fn strip_refinements_in(vars: &mut dyn Vars, ty: &Type) -> Type {
    match ty {
        // Annotation-position only, and structural: keep the wrapper and strip
        // inside it, so a bounded annotation's bound is stripped like any other.
        Type::BoundedHole(t) => Type::BoundedHole(Box::new(strip_refinements_in(vars, t))),
        Type::Refinement(base, _) => strip_refinements_in(vars, base),
        // The **witnesses' type kinds are left alone** (they ride the `kind` `fun_like`
        // copies).
        // A sum's candidates are domains, and the Σ rules match them by value, so two
        // sums differing only in a candidate's refinement are different types —
        // `Σ (σ : [{[0,2] | 𝑝}]). …` is the filtered arm and `Σ (σ : [[0,2]]). …` is not.
        // Erasing there would make them compare equal, which is the opposite of what a
        // comparison up to refinements is for: it drops a distinction rather than an
        // incidental spelling.
        Type::Fun {
            domain, codomain, ..
        } => {
            let domain = strip_refinements_in(vars, domain);
            let codomain = strip_refinements_in(vars, codomain);
            Type::fun_like_in(vars, ty, domain, codomain)
        }
        Type::Tuple(ts) => Type::Tuple(ts.iter().map(|x| strip_refinements_in(vars, x)).collect()),
        Type::OpenTuple(ts) => {
            Type::OpenTuple(ts.iter().map(|x| strip_refinements_in(vars, x)).collect())
        }
        // Stripping may remove every reference back, and the constructor then gives
        // the plain tuple.
        Type::DepTuple(cs) => {
            let components = cs
                .iter()
                .map(|(n, t)| (n.clone(), strip_refinements_in(vars, t)))
                .collect();
            Type::dep_tuple_in(vars, components)
        }
        Type::Family { binders, body } => Type::Family {
            binders: binders
                .iter()
                .map(|(n, t)| (n.clone(), strip_refinements_in(vars, t)))
                .collect(),
            body: Box::new(strip_refinements_in(vars, body)),
        },
        Type::Record(fs) => Type::Record(
            fs.iter()
                .map(|(n, t)| (n.clone(), strip_refinements_in(vars, t)))
                .collect(),
        ),
        Type::Variant(tags, openness) => Type::Variant(
            tags.iter()
                .map(|(k, t)| (k.clone(), strip_refinements_in(vars, t)))
                .collect(),
            *openness,
        ),
        Type::History {
            function,
            history_kind,
        } => Type::history_over(strip_refinements_in(vars, function), *history_kind),
        Type::Base(_)
        | Type::UIntRange(_)
        | Type::Hole
        | Type::SharedHole(_)
        | Type::BarrierHole(_)
        | Type::Infer(_)
        | Type::DataSource(_)
        | Type::Undetermined(_)
        | Type::ChanDom(..)
        | Type::WitnessRef(_)
        | Type::WitnessProjection(_)
        | Type::Param(_)
        | Type::FamilyApp(_)
        | Type::Txn(_) => ty.clone(),
        Type::Poly(poly) => Type::Poly(Rc::new(poly.map_types(|x| strip_refinements_in(vars, x)))),
        Type::Nominal(decl, args) => Type::Nominal(
            decl.clone(),
            args.iter().map(|x| strip_refinements_in(vars, x)).collect(),
        ),
        // Stripped, the two sides may agree, and then they are one argument.
        Type::Split { input, output } => crate::ccl::nominal::split(
            strip_refinements_in(vars, input),
            strip_refinements_in(vars, output),
        ),
    }
}

/// [`strip_refinements_in`] outside every typing run, through
/// [`Closed`](crate::ccl::infer::solver::Closed).
pub(crate) fn strip_refinements(ty: &Type) -> Type {
    strip_refinements_in(&mut Closed::default(), ty)
}

/// The **bare** boolean form of a point-free predicate function `p : D ⇒ Bool`:
/// the application `__elem ▷ p` (`= p(__elem)`), in which the implicit
/// [`crate::ccl::REFINEMENT_BINDER`] (typed at the element type `base`) stands for the
/// element. This is the one shape a [`Refinement`] ever stores — a function `p`
/// lives only in a *term* (an `Apply(p, Iterate/Restrict)` argument), never in a
/// refinement type. `planning::fn_of_bare_predicate` is the inverse.
pub fn bare_predicate_of_fn(base: &Type, predicate: Expr) -> Expr {
    let elem = Expr::var(Name::elem()).with_ty(base.clone());
    Expr::apply(elem, predicate).with_ty(Type::Base(BaseType::Bool))
}

/// Restore every [`TypedExprNode::Cast`]'s canonical type split after a
/// rebuild pass: the `target` keeps its **born** refinements on the rebuilt view's
/// shape and bases; the node type carries the value's domain refinements ∪ born
/// ([`canonical_cast_ty`] — the same rule coalesce applies). Bottom-up, so a
/// cast value that is itself a cast presents its canonical type to its parent.
///
/// A pass that rebuilds node types wholesale (lambda elimination's composition
/// typing, `simplify`'s rule rewrites, planning's point-free compilation)
/// re-derives `expr.ty` from surrounding term structure — and where inference
/// left route-dependent types in eq-blind slots (a lambda param annotation,
/// say), that re-derivation is route-dependent too. Installing the rebuilt
/// view wholesale into `target` (the previous behaviour) therefore made a
/// cast's *refinements* route-dependent — the defect the coalesce-time
/// canonicalization retired — while dropping the view's refinements from `expr.ty`
/// left the recorded type disagreeing with the post-pass typecheck's
/// reconstruction (value-refinements ∪ target-refinements). Deriving both slots from
/// the term repairs both at once.
pub fn canonicalize_cast_types(vars: &mut dyn Vars, expr: &mut Expr) {
    expr.walk_children_mut(|x| canonicalize_cast_types(vars, x));
    match &expr.node {
        TypedExprNode::Cast { .. } => {
            let view = expr.ty.clone();
            if let TypedExprNode::Cast { value, target } = &mut expr.node {
                let (born, result) = canonical_cast_types(vars, target, &value.ty, view);
                *target = born;
                expr.ty = result;
            }
        }
        // A chain's type is derived from its ends (`emit_compose`): the domain
        // comes from the head, the codomain from the tail. A head cast whose
        // domain was just canonicalized owes the chain its domain — the
        // post-pass typecheck's reconcile is exact on domain refinements (a
        // recorded domain may be neither wider nor narrower than the derived
        // one, by contravariance meeting the covariant reconcile), so the
        // recorded chain type must follow.
        //
        // Follow only where the difference is *refinements on the same base* — the
        // one thing cast canonicalization moves — and only on the domain. A
        // structurally different recorded end, or a codomain refined beyond
        // the tail's (a conditional leg's realization pin, planning's
        // `refine_codomain`), is a deliberate statement this pass has no
        // license to rewrite; overwriting one miscompiles (observed: a
        // comprehension over a conditional summing the unfiltered extent).
        // The kind and Pi name stay recorded for the same reason (`Data`
        // pins, dependent binders).
        TypedExprNode::Compose(elts) => {
            if let Some(head) = elts.first()
                && matches!(head.node, TypedExprNode::Cast { .. })
                && let Some(head_dom) = head.ty.domain()
                && let Type::Fun { domain, .. } = &mut expr.ty
                && **domain != head_dom
                && domain.peel_refinements() == head_dom.peel_refinements()
            {
                **domain = head_dom;
            }
        }
        _ => {}
    }
}

/// A cast's target and result at `view`'s shape, with the target's own filter and the
/// value's preceding restrictions retained in their respective slots.
pub(crate) fn canonical_cast_types(
    vars: &mut dyn Vars,
    born: &Type,
    value: &Type,
    view: Type,
) -> (Type, Type) {
    (
        canonical_cast_ty(vars, born, None, view.clone()),
        canonical_cast_ty(vars, born, Some(value), view),
    )
}

/// The canonical type of a `Cast` node: the `view`'s shape and bases (the
/// coalesced view at inference time; the rebuilt type after a rebuild pass),
/// carrying the refinements the **term** determines — the value's own domain refinements
/// plus the `born` target's refinement set. Inference and the rebuild passes
/// resolve a cast's bases; they do not decide its refinements.
///
/// A cast is an *assertion*: `cast(value, {𝐷 | 𝑝} ⇒ 𝑉)` asserts exactly `𝑝` on
/// top of whatever its value already established, and both parts are fixed by
/// the term — the born refinements when the cast was written (lowering's filter, a
/// group-by's key equation), the value's refinements by the value's own type, which
/// is already canonical by induction (callers walk bottom-up). The graph
/// view of the same position accumulates the same union on the ordinary route
/// — `emit_cast` rebuilds the value's own domain, which is how the value's
/// refinements flow in — but
/// *which* refinements an occurrence's variable accumulates depends on the route
/// bounds took through the graph: an embedded copy of a cast (a comprehension
/// source cloned into a filter predicate) has its own variable, and under an
/// adversarial bound order it coalesces bare, or decorated with a sibling
/// layer's filter. Installing the view wholesale (the previous behaviour)
/// therefore made a cast's *identity* route-dependent — which refinement
/// equality, deliberately cast-target-aware, then refused to dedup. Deriving
/// the refinements from the term instead is route-independent and agrees with the
/// view on every deterministic route.
///
/// When the view's refinements already equal the term-derived set, the view is
/// installed wholesale — preserving the predicate-`Rc` sharing between the
/// target and the node type that planning's compile-once relies on.
/// `value_ty: None` computes the canonical *target* (born refinements alone);
/// `Some` computes the canonical node *type* (value's domain refinements ∪ born).
///
/// A cast re-views its value **at the target**, so the data-vs-compute answer comes from
/// `born` — `emit_cast` reads it there, and a view rebuilt from a neighbour's type states
/// whatever that neighbour was. Only that answer travels: the binder slot is named at each
/// type's own domain position
/// (`src/ccl/design/type-inference.md`, "4.6 Data vs compute functions"), so a view keeps
/// the slot it has.
pub(crate) fn canonical_cast_ty(
    vars: &mut dyn Vars,
    born: &Type,
    value_ty: Option<&Type>,
    view: Type,
) -> Type {
    let at_born_answer = |vars: &dyn Vars, mut t: Type| {
        if let (Some(b), Type::Fun { fun_kind, .. }) = (born.fun_kind(), &mut t)
            && b.resolved_in(vars).is_data() != fun_kind.resolved_in(vars).is_data()
        {
            *fun_kind = if b.resolved_in(vars).is_data() {
                crate::ccl::ty::FunKind::Data(None)
            } else {
                crate::ccl::ty::FunKind::Compute
            };
        }
        t
    };
    let born_refinements = match born.domain() {
        Some(d) => d.refinements().to_vec(),
        None => return at_born_answer(vars, view),
    };
    let Some(view_dom) = view.domain() else {
        return at_born_answer(vars, view);
    };
    // The term-determined refinement set: value's domain refinements (type position
    // only) ∪ born refinements.
    let mut canon_refinements: RefinementSet = value_ty
        .and_then(|t| t.domain())
        .map(|d| d.refinements().to_vec())
        .unwrap_or_default()
        .into_iter()
        .collect();
    canon_refinements.extend(born_refinements);
    let view_refinements = view_dom.refinements();
    let same = canon_refinements.len() == view_refinements.len()
        && view_refinements
            .iter()
            .all(|r| canon_refinements.contains(r));
    if same {
        return at_born_answer(vars, view);
    }
    let cod = view
        .codomain()
        .expect("a type with a domain has a codomain");
    let rebuilt = Type::fun_like_in(
        vars,
        &view,
        Type::refined(view_dom.peel_refinements().clone(), canon_refinements),
        cod,
    );
    at_born_answer(vars, rebuilt)
}

/// Wrap `base` in a fresh `Type::Refinement` whose bare predicate filters the
/// element by the point-free function `predicate : base ⇒ Bool` (stored as
/// `__elem ▷ predicate`, see [`bare_predicate_of_fn`]). Returns `base` unchanged
/// when the predicate is trivially true.
pub(crate) fn refine_with(base: Type, predicate: &Expr) -> Type {
    if is_trivially_true_predicate(predicate) {
        return base;
    }
    let bare = bare_predicate_of_fn(&base, predicate.duplicate());
    Type::refined_one(base, Refinement::born(Rc::new(bare)))
}

/// Is `bare` the trivially-true predicate in **bare** form, `__elem ▷ (true ▷ const)`?
///
/// [`is_trivially_true_predicate`] recognises the predicate *function*; a
/// refinement stores it applied to the element binder, so it needs peeling first.
pub fn is_trivially_true_bare_predicate(bare: &Expr) -> bool {
    matches!(&bare.node, TypedExprNode::Apply { argument, function }
        if matches!(&argument.node, TypedExprNode::Var(n) if n.is_elem())
            && is_trivially_true_predicate(function))
}

/// Is `bare` constant in the element, `__elem ▷ (𝑔 ▷ const)`? A domain refined by one keeps
/// every element or none, which is how a branch condition restricts its collection.
pub fn is_element_constant_bare_predicate(bare: &Expr) -> bool {
    let TypedExprNode::Apply { argument, function } = &bare.node else {
        return false;
    };
    matches!(&argument.node, TypedExprNode::Var(n) if n.is_elem())
        && matches!(&function.node, TypedExprNode::Apply { function, .. }
            if matches!(&function.node, TypedExprNode::Builtin(Builtin::Const)))
}

/// Refine `base` by an already-**bare** predicate (`__elem ▷ p`), degenerating to
/// `base` when the predicate is trivially true.
///
/// The degeneracy is the same one [`refine_with`] applies to a predicate
/// *function*, and it is not cosmetic: `{D | true}` and `D` describe the same
/// extent, but they are distinct types, and a data domain is invariant — so a
/// producer carrying the bare form cannot meet a consumer carrying the refined
/// one. [`is_trivially_true_predicate`] only recognises the function `true ▷ const`;
/// wrapped as `__elem ▷ (true ▷ const)` it needs peeling first.
pub fn refine_with_bare(base: Type, bare_predicate: &Expr) -> Type {
    if is_trivially_true_bare_predicate(bare_predicate) {
        return base;
    }
    Type::refined_one(base, Refinement::born(Rc::new(bare_predicate.duplicate())))
}

/// Count free occurrences of `name` in `expr`, including occurrences in
/// any refinement predicates carried by the expression's type.
///
/// A variable is *free* at a use site when no binder inside `expr` shadows the
/// name on the path to that use, and no binder of a type it stands in; the count is the
/// number of such free uses ([`crate::ccl::free_names`], which states the binding rules
/// once). [`TypedExprNode::Feed`] / [`TypedExprNode::Define`] /
/// [`TypedExprNode::MutWrite`] target names count as occurrences (they are *uses* of the
/// feed place / mutable variable), while a [`TypedExprNode::Transact`] mutable variable key does
/// not (it is a field label). A predicate shared by `Rc` across slots counts once.
///
/// Several passes skip work when [`is_free`] says no (`inline_in_type_predicates`' early
/// return, `subst`'s inert-subtree and vacuous-predicate checks), so a type slot the walk
/// did not read would be one those passes silently decline to rewrite: it reads every slot
/// [`Expr::walk_type_slots`] does.
pub fn count_free(name: &Name, expr: &Expr) -> usize {
    crate::ccl::free_names::count(name, expr, crate::ccl::free_names::EVERY_READ)
}

/// Returns `true` if `name` appears free anywhere in `expr` — either in
/// the AST itself or inside a refinement predicate on its type.
///
/// Thin wrapper around [`count_free`]; see that function for the exact
/// shadowing rules.
pub fn is_free(name: &Name, expr: &Expr) -> bool {
    count_free(name, expr) > 0
}

/// Which witnesses `expr`'s type slots name — the witness analog of [`is_free`], for the
/// whole subtree in one traversal.
///
/// Every occurrence is free: a witness is bound by a Σ, which is a type, so nothing in a
/// *term* binds one. A type slot that carries its own Σ is handled inside
/// [`crate::ccl::ty::free_witness_refs`], which excludes what that Σ binds.
pub fn free_witnesses(expr: &Expr) -> BTreeSet<crate::ccl::ty::WitnessId> {
    fn go(e: &Expr, out: &mut BTreeSet<crate::ccl::ty::WitnessId>) {
        e.walk_type_slots(|ty| out.extend(crate::ccl::ty::free_witness_refs(ty, &[])));
        e.walk_children(|c| go(c, out));
    }
    let mut out = BTreeSet::new();
    go(expr, &mut out);
    out
}

/// Type every read of the refinement binder **from the base**, at the path it reads.
///
/// `__elem` ranges over the base, so a read of it at path `p` has the type the base has at
/// `p` and carries no information of its own. Coalesce resolves the predicate's slots against
/// a graph that does not contain the `Σ` the refinement rides, so it answers them from the
/// names its own route carried — a second answer to a question the base has already
/// answered. This installs the base's, which is the only one that can be right.
///
/// **A projection's own function type is `base(p) ⇒ base(p ++ [k])`**, so it is rebuilt from
/// the same two ends rather than left holding the spelling the read no longer has.
///
/// **The base's shape, the slot's refinements.** The binder's slot is deliberately bare where
/// the base carries refinements, and what a read has narrowing it is its own business — a
/// nested filter's inner predicate sees the outer refinement and the base does not carry it
/// yet. So only the part that says *which index* is taken from the base.
pub(crate) fn type_element_reads_from_base(pred: &mut Expr, base: &Type) {
    /// `expr`'s own path if it reads the element, retyping every read at or below it.
    fn go(expr: &mut Expr, base: &Type) -> Option<Vec<ProjKey>> {
        match &mut expr.node {
            TypedExprNode::Var(n) if n.is_elem() => {
                if let Some(t) = base_at(base, &[]) {
                    take_index_from(&mut expr.ty, t);
                }
                return Some(Vec::new());
            }
            TypedExprNode::Apply { function, argument }
                if matches!(&function.node, TypedExprNode::Proj(_)) =>
            {
                let mut path = go(argument, base)?;
                let TypedExprNode::Proj(key) = &function.node else {
                    unreachable!("guarded by the match arm")
                };
                let from = base_at(base, &path).cloned();
                path.push(key.clone());
                let to = base_at(base, &path).cloned();
                // Both ends or neither: a path the base does not have is a read of something
                // the base is not, and half-retyping it would leave the node disagreeing
                // with its own function slot.
                if let (Some(from), Some(to)) = (from, to) {
                    take_index_from(&mut expr.ty, &to);
                    let mut fn_from = argument.ty.clone();
                    take_index_from(&mut fn_from, &from);
                    function.ty = Type::fun(fn_from, expr.ty.clone());
                }
                return Some(path);
            }
            _ => {}
        }
        // The `&mut` walk yields a scope and then the run of children it covers, so this
        // pairs them: a binder of the same name makes the occurrences below it a different
        // variable, and its whole run is skipped. Local to this frame, so a nested read
        // keeps its own answer.
        let mut shadowed = false;
        crate::ccl::scope::for_each_scoped_item_mut(expr, &mut |item| match item {
            crate::ccl::scope::ScopedItemMut::Scope(names) => {
                shadowed = names.iter().any(|n| n.is_elem());
            }
            crate::ccl::scope::ScopedItemMut::Child(child) if !shadowed => {
                go(child, base);
            }
            _ => {}
        });
        None
    }
    go(pred, base);
}

/// Re-base `slot` on `from`'s shape, keeping `slot`'s own refinements.
fn take_index_from(slot: &mut Type, from: &Type) {
    let refinements = slot.refinements().iter().cloned().collect();
    *slot = Type::refined(from.peel_refinements().clone(), refinements);
}

/// The base at a projection path — the type a read of the element at that path has.
///
/// Through refinements: a projection reads a *position*, and a restriction on the product
/// says nothing about which index that position names.
fn base_at<'a>(base: &'a Type, path: &[ProjKey]) -> Option<&'a Type> {
    let mut ty = base;
    for key in path {
        ty = match (ty.peel_refinements(), key) {
            (Type::Tuple(ts), ProjKey::Index(i)) => ts.get(*i)?,
            (Type::Record(fs), ProjKey::Field(n)) => &fs.iter().find(|(k, _)| k == n)?.1,
            _ => return None,
        };
    }
    Some(ty)
}

/// Which of `candidates` occur free in `expr`, in **one** traversal
/// ([`crate::ccl::free_names::among`]).
///
/// [`is_free`] per candidate walks `expr` once *per name*. Callers that select a live subset
/// of a wide environment want this: the per-name form makes the selection cost
/// `|candidates| × |expr|`, worth 10–22% of whole-program compile time at the widths the
/// mutability phases reach and growing with block length (see
/// [`crate::ccl::subst::Subst::discharge_env_in_place`]).
pub fn free_among<'a>(
    candidates: impl IntoIterator<Item = &'a Name>,
    expr: &Expr,
) -> BTreeSet<Name> {
    crate::ccl::free_names::among(candidates, expr, crate::ccl::free_names::EVERY_READ)
}

/// Like [`is_free`] but considers only the **value** (the node tree), ignoring
/// type slots — whether `name` occurs free in `expr`'s term structure, *not* in
/// any refinement predicate riding its types.
///
/// Lambda elimination uses this to distinguish a binder used in the value (which
/// needs real point-free elimination) from one free only in a refinement on the
/// body's type. The latter is the **Pi-const** case: the value is a `const` and
/// the binder rides the type as a Pi binder (a dependent refinement), e.g. after
/// pairing rewrites a partition predicate onto a pair domain.
pub fn is_free_in_value(name: &Name, expr: &Expr) -> bool {
    count_free_in_value(name, expr) > 0
}

/// Every name free in `expr`'s **value** — the set counterpart of
/// [`is_free_in_value`], for when the question is *which* names escaped rather than
/// whether a particular one did.
///
/// A pass that only rearranges a tree can check itself against this: its output's free
/// names must be a subset of its input's, since rearranging binds no new outside name.
/// That is a post-condition a pass which moves statements between scopes cannot
/// establish by construction, and one whose violation is otherwise found much later —
/// a reference that escaped its binder survives every typecheck and surfaces as an
/// unrecognised variable in op-conversion.
pub fn free_names_in_value(expr: &Expr) -> BTreeSet<Name> {
    crate::ccl::free_names::names(expr, crate::ccl::free_names::VALUE_READS)
}

/// Whether a refinement on `ty` reads a name besides an element it refines, `__elem` or an outer
/// one's `__elem^𝑛`: a domain that a binding outside it narrows, as a group's keys read the
/// group's key, or a filter over a let-bound list reads the list.
pub fn refinement_reads_its_scope(ty: &Type) -> bool {
    ty.refinements().iter().any(|r| {
        free_names(&r.predicate)
            .iter()
            .any(|name| name.elem_index().is_none())
    })
}

/// Every name free in `expr`, in its term structure **and** inside the
/// refinement predicates riding its type slots — the set counterpart of
/// [`is_free`], as [`free_names_in_value`] is of [`is_free_in_value`].
///
/// Answers "which bindings does this term read?" for a caller that must decide
/// something for all of them at once and would otherwise walk the term once per
/// candidate name. Predicates count because a term can depend on a binding
/// through one: a refinement is a term in a type position, and a domain
/// restriction built from it reaches the operator graph. A predicate stands
/// where its type slot does, so a name it reads is free only where no binder
/// enclosing that slot within `expr` binds it, and no binder of the type itself: a Pi
/// binder over its codomain, a dependent tuple's component over the ones after it
/// ([`crate::ccl::subst::type_free_vars`], the type walk [`count_free`] follows too).
///
/// A predicate's element references are read as from outside its refinement, as
/// [`count_free`] counts them: its own element is bound, and `__elem^𝑛` for `𝑛 > 0` is
/// `__elem^(𝑛-1)` there.
pub fn free_names(expr: &Expr) -> BTreeSet<Name> {
    crate::ccl::free_names::names(expr, crate::ccl::free_names::EVERY_READ)
}

/// [`free_names`] without the names a `Feed`, `Define` or `MutWrite` writes: the variables
/// `expr` reads. A projected write reads its root to retain the parts it does not replace;
/// a whole write names its target without reading it.
pub fn free_reads(expr: &Expr) -> BTreeSet<Name> {
    crate::ccl::free_names::names(
        expr,
        crate::ccl::free_names::Reads {
            writes: false,
            ..crate::ccl::free_names::EVERY_READ
        },
    )
}

/// Value-only worker for [`is_free_in_value`]: the same fold over
/// [`crate::ccl::scope::for_each_scoped_item`] as [`count_free`], minus the type
/// slots (so a refinement on a `Lambda` param — which lives in the type — is
/// ignored).
pub(crate) fn count_free_in_value(name: &Name, expr: &Expr) -> usize {
    crate::ccl::free_names::count(name, expr, crate::ccl::free_names::VALUE_READS)
}

/// Returns `true` if `name` appears free inside a refinement predicate
/// reachable from `ty` (walking every [`Type::Refinement`] layer, including
/// nested ones in `Fun`/`Tuple`/`Record`/`Variant` positions).
///
/// This is the *type-position* counterpart to [`is_free`]: it ignores the
/// term spine entirely and only inspects predicates carried by the type. Use
/// it to detect when a term substitution would need to reach into a
/// type-carried predicate (e.g. a `cast`-introduced domain refinement that
/// closes over the substituted variable).
///
/// An element reference is read as from where `ty` stands: inside a refinement in
/// `ty`, `name = __elem^𝑛` is `__elem^(𝑛+1)`, so a predicate's own `__elem` is never
/// free in `ty` and a nested `__elem^1` reads `__elem` free.
pub fn is_free_in_type(name: &Name, ty: &Type) -> bool {
    crate::ccl::free_names::count_in_type(name, ty) > 0
}

/// Walk every [`Type::Refinement`] reachable from `ty` and invoke `f`
/// on its predicate expression by *shared* reference.  Each predicate
/// is visited at most once per call (keyed by [`PredicateId`] in
/// `visited`) — a predicate term may be shared by `Rc` across several
/// occurrences (a refinement's predicate has type slots that surface the
/// same refinement), so this dedups the DAG. (Immutable predicates cannot
/// form a cycle, so this is dedup, not cycle-breaking.)
///
/// The callback receives `visited` so it can recurse back into
/// [`walk_refined_predicates`] when the predicate's own subexpressions
/// carry types that contain further refinements.
///
/// This helper is the single source of truth for the
/// type-walk + visited-set pattern used by [`crate::ccl::infer::check_fully_typed`]
/// and [`crate::ccl::lambda_elim`]'s post-pass type-refinement walk. It binds
/// nothing, so a walk that must respect a type's binders ([`crate::ccl::free_names`])
/// walks the type itself.
/// See [`walk_refined_predicates_mut`] for the rebuilding variant used by
/// [`crate::ccl::inline`].
pub fn walk_refined_predicates<F>(ty: &Type, visited: &mut HashSet<PredicateId>, f: &mut F)
where
    F: FnMut(&Expr, &mut HashSet<PredicateId>),
{
    if let Type::Refinement(_, refinements) = ty {
        for refinement in refinements {
            if visited.insert(refinement.predicate_id()) {
                f(&refinement.predicate, visited);
            }
        }
    }
    ty.walk_children(|child| walk_refined_predicates(child, visited, f));
}

/// Pass-scoped predicate rebuild memo keyed by original allocation and context.
///
/// Reuse one handle, or its clones, across the whole traversal. Entries keep the
/// origin allocation alive so its address cannot be reused as another key.
/// Equal contexts must imply that reusing the result is valid. Omitting a relevant
/// distinction can reuse a wrong result; distinguishing unnecessary cases loses sharing.
///
/// See `src/ccl/design/type-inference.md`, "Predicate memo contexts" and
/// "Predicate rebuild completion". Default rebuilds freshen IDs; replacing mode
/// has the stronger traversal obligation specified by [`Self::replacing`].
pub struct PredMemo<C = ()>(Rc<RefCell<MemoStore<C>>>);

impl<C> Clone for PredMemo<C> {
    /// Another handle on the *same* memo — not a copy of it.
    fn clone(&self) -> Self {
        PredMemo(Rc::clone(&self.0))
    }
}

impl<C> Default for PredMemo<C> {
    fn default() -> Self {
        PredMemo(Rc::new(RefCell::new(MemoStore {
            entries: HashMap::new(),
            revision: 0,
            replacing: false,
        })))
    }
}

impl<C> PredMemo<C> {
    /// Rebuild keeping the ids of the predicates it copies ([`Ids::Kept`]).
    ///
    /// The traversal must replace every occurrence of each rebuilt predicate.
    /// Otherwise old and new terms can coexist with the same IDs, which debug builds report at
    /// the next pipeline boundary (`assert_unique_node_ids`). `uniquify` also checks ID
    /// preservation itself. The default mode derives each copy from its origin instead; see
    /// `src/ccl/design/provenance.md`, "Walking the ids".
    pub fn replacing() -> Self {
        let m = Self::default();
        m.0.borrow_mut().replacing = true;
        m
    }

    /// The memo for a rewrite whose copies of predicates follow `ids`: replacing for
    /// [`Ids::Kept`], deriving for [`Ids::Fresh`].
    pub(crate) fn copying(ids: Ids) -> Self {
        match ids {
            Ids::Kept => Self::replacing(),
            Ids::Fresh => Self::default(),
        }
    }

    fn is_replacing(&self) -> bool {
        self.0.borrow().replacing
    }
}

/// Share rebuilt predicate allocations without skipping per-occurrence work.
///
/// Every callback runs. Later occurrences of an origin use its first installed
/// result, discarding their local rebuilt term after the callback. Callers must
/// permit this allocation sharing while retaining each callback's effects.
/// Constraint emission uses it for per-occurrence obligations; see
/// `src/ccl/design/type-inference.md`, "Predicate memo contexts".
#[derive(Clone, Default)]
pub struct TermMemo(PredMemo<()>);

/// The memo's actual storage, reached only through a handle.
struct MemoStore<C> {
    /// Results for each origin under different contexts. Matching uses PartialEq,
    /// so the context need not implement Hash.
    entries: HashMap<PredicateId, Vec<Entry<C>>>,
    /// Changes when point_at redirects a slot to a different allocation, including
    /// during recursive callbacks. Rebuild uses it alongside the callback's flag.
    revision: u64,
    /// See [`PredMemo::replacing`]: the owning walk reaches every occurrence, so
    /// a rebuild is a replacement and keeps the original's ids.
    replacing: bool,
}

struct Entry<C> {
    /// Keep the address key allocated for the memo's lifetime.
    #[allow(dead_code)]
    keepalive: Rc<Expr>,
    rebuilt: Rc<Expr>,
    context: C,
}

impl<C> MemoStore<C> {
    /// Point `held` at `to`, counting it when the `Rc` actually changes.
    fn point_at(&mut self, held: &mut (impl HeldTerm + ?Sized), to: Rc<Expr>) {
        if !Rc::ptr_eq(held.held(), &to) {
            self.revision += 1;
        }
        held.replace_held(to);
    }
}

impl<C: PartialEq + Clone> PredMemo<C> {
    pub fn new() -> Self {
        Self::default()
    }

    /// Reuse a matching origin/context entry, or clone and transform the predicate.
    ///
    /// No store borrow is held while `f` runs, so it may re-enter the memo.
    /// On a miss, keep the rebuilt copy if `f` reports change or a nested operation
    /// changes the store revision; otherwise retain the original allocation.
    ///
    /// A cache hit redirects the slot if necessary and returns false. On a miss,
    /// the return value is that combined change signal, not a universal report
    /// that the caller's slot changed allocation.
    ///
    /// TODO(discarded-copy): a no-change miss still clones before calling `f`.
    /// In deriving mode those copied nodes can leave unused provenance rows.
    /// See `src/ccl/design/type-inference.md`, "Predicate rebuild completion".
    pub fn rebuild(
        &self,
        refinement: &mut (impl HeldTerm + ?Sized),
        context: &C,
        f: impl FnOnce(&mut Expr) -> bool,
    ) -> bool {
        let (keepalive, before) = {
            let mut store = self.0.borrow_mut();
            let hit = store
                .entries
                .get(&Rc::as_ptr(refinement.held()))
                .and_then(|es| es.iter().find(|e| e.context == *context))
                .map(|e| Rc::clone(&e.rebuilt));
            match hit {
                Some(rebuilt) => {
                    store.point_at(refinement, rebuilt);
                    return false;
                }
                None => {
                    let keepalive = Rc::clone(refinement.held());
                    let rev = store.revision;
                    (keepalive, rev)
                }
            }
        };
        // Replacing mode copies the predicate at its own ids and carries the full-traversal
        // obligation; deriving mode records the copy against the origin.
        let (pred, reported) = if self.is_replacing() {
            let mut pred = keepalive.clone_preserving_ids();
            let reported = f(&mut pred);
            (pred, reported)
        } else {
            let _g = crate::ccl::provenance::enter(
                keepalive.node_id(),
                "predicate.rebuild",
                crate::ccl::provenance::Nature::Machinery,
            );
            let mut pred = (*keepalive).duplicate();
            let reported = f(&mut pred);
            (pred, reported)
        };
        let mut store = self.0.borrow_mut();
        let changed = reported || store.revision != before;
        let installed = if changed {
            Rc::new(pred)
        } else {
            Rc::clone(&keepalive)
        };
        store.point_at(refinement, Rc::clone(&installed));
        store
            .entries
            .entry(Rc::as_ptr(&keepalive))
            .or_default()
            .push(Entry {
                keepalive,
                rebuilt: installed,
                context: context.clone(),
            });
        changed
    }
}

impl TermMemo {
    pub fn new() -> Self {
        Self::default()
    }

    /// Always run `f` on a copy, then install the first result for this origin.
    ///
    /// Ordinary callback return completes installation; unwinding does not.
    /// Later copies are discarded after their callbacks, retaining per-occurrence
    /// effects without splitting the shared allocation.
    pub fn rebuild_always(&self, refinement: &mut impl HeldTerm, f: impl FnOnce(&mut Expr)) {
        let keepalive = Rc::clone(refinement.held());
        // Copy and rewrite under the memo's declared intent; see `rebuild`.
        let pred = if self.0.is_replacing() {
            let mut pred = keepalive.clone_preserving_ids();
            f(&mut pred);
            pred
        } else {
            let _g = crate::ccl::provenance::enter(
                keepalive.node_id(),
                "predicate.rebuild",
                crate::ccl::provenance::Nature::Machinery,
            );
            let mut pred = (*keepalive).duplicate();
            f(&mut pred);
            pred
        };
        let mut store = self.0.0.borrow_mut();
        let shared = store
            .entries
            .get(&Rc::as_ptr(&keepalive))
            .and_then(|es| es.first())
            .map(|e| Rc::clone(&e.rebuilt));
        match shared {
            Some(term) => store.point_at(refinement, term),
            None => {
                let installed = Rc::new(pred);
                store.point_at(refinement, Rc::clone(&installed));
                store
                    .entries
                    .entry(Rc::as_ptr(&keepalive))
                    .or_default()
                    .push(Entry {
                        keepalive,
                        rebuilt: installed,
                        context: (),
                    });
            }
        }
    }
}

/// The predicate each predicate an inference run derived was derived from: a transport's
/// copy ([`Subst::force_refinement`]) and a coalesce rebuild each record one
/// (`src/ccl/design/type-inference.md`, "Copies of one predicate share after coalesce").
/// Keyed by the derived predicate's allocation; each entry keeps both terms alive, so neither
/// address is reused while the run lasts.
pub(crate) type Derivations = HashMap<PredicateId, (Rc<Expr>, Rc<Expr>)>;

/// Record in `solver`'s run that `to` was derived from `from`.
pub(crate) fn record_derivation(vars: &mut dyn Vars, from: &Rc<Expr>, to: &Rc<Expr>) {
    if Rc::ptr_eq(from, to) {
        return;
    }
    // Only a run reads derivations ([`derivation_origin`]); closed types belong to none.
    if let Some(solver) = vars.run_mut() {
        solver
            .derivations
            .entry(Rc::as_ptr(to))
            .or_insert_with(|| (Rc::clone(to), Rc::clone(from)));
    }
}

/// The predicate `predicate` was derived from, through every derivation `solver`'s run
/// recorded: itself where none is recorded.
pub(crate) fn derivation_origin(solver: &Solver, predicate: &Rc<Expr>) -> Rc<Expr> {
    let mut at = Rc::clone(predicate);
    while let Some((_, from)) = solver.derivations.get(&Rc::as_ptr(&at)) {
        at = Rc::clone(from);
    }
    at
}

/// Reachable refinements in walk order, deduplicated by predicate allocation.
/// Visits all expression type slots and recursively visits predicate terms.
/// Structural equality is not used for deduplication; distinct allocations can
/// represent equal refinements. See `tests/it/predicate_sharing.rs`.
pub fn reachable_refinements(expr: &Expr) -> Vec<Refinement> {
    fn in_type(ty: &Type, out: &mut Vec<Refinement>, seen: &mut HashSet<PredicateId>) {
        if let Type::Refinement(_, refinements) = ty {
            for r in refinements {
                if seen.insert(r.predicate_id()) {
                    out.push(r.clone());
                    // A predicate's own subexpressions carry further refinements.
                    in_expr(&r.predicate, out, seen);
                }
            }
        }
        ty.walk_children(|c| in_type(c, out, seen));
    }
    fn in_expr(e: &Expr, out: &mut Vec<Refinement>, seen: &mut HashSet<PredicateId>) {
        e.walk_type_slots(|ty| in_type(ty, out, seen));
        e.walk_children(|c| in_expr(c, out, seen));
    }
    let mut out = Vec::new();
    in_expr(expr, &mut out, &mut HashSet::new());
    out
}

/// Count reachable predicate allocations through [`reachable_refinements`].
///
/// A sharing-preserving pass that introduces no predicates should not increase
/// this count. The check is necessary, not sufficient: a split can be offset
/// by a collapse elsewhere. Structural-equality tests check distinct allocations
/// separately; see `src/ccl/design/type-inference.md`,
/// "Sharing is an invariant, not an optimization detail".
pub fn distinct_predicate_rcs(expr: &Expr) -> usize {
    reachable_refinements(expr).len()
}

/// Rebuild reachable predicates with one pass-scoped memo and context.
/// The callback receives the memo for recursive predicate work. Equal origin/context
/// pairs reuse results; use a context that includes all relevant rebuild conditions.
///
/// Returns the combined rebuild change signals for fixpoint callers, subject to
/// [`PredMemo::rebuild`]'s cache-hit behavior. Do not create a fresh memo per slot.
pub fn walk_refined_predicates_mut<C, F>(
    ty: &mut Type,
    memo: &PredMemo<C>,
    context: &C,
    f: &mut F,
) -> bool
where
    C: PartialEq + Clone,
    F: FnMut(&mut Expr, &PredMemo<C>) -> bool,
{
    let mut changed = false;
    if let Type::Refinement(_, refinements) = ty {
        refinements.rewrite_each(|_, refinement| {
            changed |= memo.rebuild(refinement, context, |pred| f(pred, memo));
        });
    }
    ty.walk_children_mut(|child| changed |= walk_refined_predicates_mut(child, memo, context, f));
    changed
}

/// [`walk_refined_predicates_mut`] over every term `ty` holds: each refinement's predicate
/// and each witness projection's sum ([`Type::walk_held_terms`]).
///
/// For a rewrite that keeps a term's type, which a projection's term owes as a predicate
/// does: substituting a binder's definition, simplifying, eliminating lambdas. A rewrite that
/// changes a sum's type (erasing a determined `box`) takes the refinement-only walk and
/// replaces the projection whole.
pub fn walk_held_terms_mut<C, F>(ty: &mut Type, memo: &PredMemo<C>, context: &C, f: &mut F) -> bool
where
    C: PartialEq + Clone,
    F: FnMut(&mut Expr, &PredMemo<C>) -> bool,
{
    let mut changed = false;
    match ty {
        Type::Refinement(_, refinements) => refinements.rewrite_each(|_, refinement| {
            changed |= memo.rebuild(refinement, context, |pred| f(pred, memo));
        }),
        _ => {
            for held in ty.held_terms_mut() {
                changed |= memo.rebuild(held, context, |term| f(term, memo));
            }
        }
    }
    ty.walk_children_mut(|child| changed |= walk_held_terms_mut(child, memo, context, f));
    changed
}

/// Inlining can erase the last reference to an earlier tuple component.
/// A closed tuple then has the ordinary tuple type ([`Type::closed_dep_tuple`]).
pub(crate) fn plain_tuples_where_independent(ty: &mut Type) {
    ty.walk_children_mut(plain_tuples_where_independent);
    if let Type::DepTuple(components) = ty {
        let components = std::mem::take(components);
        *ty = Type::closed_dep_tuple(&mut Closed::default(), components, Ids::Kept);
    }
}

/// Apply `f` to `e`, to every node below it and to every node of a term held there, each node
/// after everything below it. A held term is one a type slot holds ([`walk_held_terms_mut`]) or a
/// `Realized` node's staged form, the terms [`crate::ccl::TypedExpr::walk_held_terms`] reaches.
/// Each is rebuilt through `memo`, so a term several slots share is rebuilt once. A node
/// `enters` refuses is left as it is, and nothing below it is visited. Whether `f` changed
/// anything.
pub(crate) fn walk_nodes_mut(
    e: &mut Expr,
    memo: &PredMemo,
    enters: &impl Fn(&Expr) -> bool,
    f: &mut impl FnMut(&mut Expr) -> bool,
) -> bool {
    if !enters(e) {
        return false;
    }
    let mut changed = false;
    e.walk_children_mut(|child| changed |= walk_nodes_mut(child, memo, enters, &mut *f));
    e.walk_type_slots_mut(|ty| {
        changed |= walk_held_terms_mut(ty, memo, &(), &mut |term, memo| {
            walk_nodes_mut(term, memo, enters, &mut *f)
        });
    });
    if let TypedExprNode::Realized { staged, .. } = &mut e.node {
        changed |= memo.rebuild(&mut Staged(staged), &(), |term| {
            walk_nodes_mut(term, memo, enters, &mut *f)
        });
    }
    let here = f(e);
    changed || here
}

/// A `Realized` node's staged form, as a held term [`PredMemo`] rebuilds.
struct Staged<'a>(&'a mut Rc<Expr>);

impl HeldTerm for Staged<'_> {
    fn held(&self) -> &Rc<Expr> {
        self.0
    }
    fn replace_held(&mut self, to: Rc<Expr>) {
        *self.0 = to;
    }
}

/// `e` as the element it projects, when it projects one out of a tuple of values written
/// where it stands, `(f, x) ▷ .0`: what inlining a call of several arguments leaves for
/// each argument it passes on, a function among them. Otherwise `e`.
pub(crate) fn projected_element(e: Expr) -> Expr {
    let Some(i) = projected_index(&e) else {
        return e;
    };
    let TypedExprNode::Apply { argument, .. } = e.node else {
        unreachable!("`projected_index` answers only for an application")
    };
    let TypedExprNode::Tuple(mut elements) = argument.node else {
        unreachable!("`projected_index` answers only for a tuple")
    };
    projected_element(elements.swap_remove(i))
}

/// [`projected_element`] of a borrowed `e`.
pub(crate) fn projected_element_ref(e: &Expr) -> &Expr {
    let Some(i) = projected_index(e) else {
        return e;
    };
    let TypedExprNode::Apply { argument, .. } = &e.node else {
        unreachable!("`projected_index` answers only for an application")
    };
    let TypedExprNode::Tuple(elements) = &argument.node else {
        unreachable!("`projected_index` answers only for a tuple")
    };
    projected_element_ref(&elements[i])
}

/// The index `e` projects, where it projects an element out of a tuple of values written
/// where it stands ([`projected_element`]).
fn projected_index(e: &Expr) -> Option<usize> {
    let TypedExprNode::Apply { argument, function } = &e.node else {
        return None;
    };
    let (TypedExprNode::Tuple(elements), TypedExprNode::Proj(ProjKey::Index(i))) =
        (&argument.node, &function.node)
    else {
        return None;
    };
    let values = elements.iter().all(|element| {
        matches!(
            element.node,
            TypedExprNode::Var(_) | TypedExprNode::Lit(_) | TypedExprNode::Lambda { .. }
        )
    });
    (values && *i < elements.len()).then_some(*i)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::ty::TypeKind;
    use crate::ccl::{AggregateKind, CompareKind};

    #[test]
    fn a_recovered_sum_preserves_the_keys_it_counts() {
        let counted = |base, limit, builtin| {
            let int = Type::Base(BaseType::Int);
            let filter = Expr::binop(
                Expr::var(Name::elem()).with_ty(int.clone()),
                BinOpKind::Compare(CompareKind::Greater),
                Expr::lit(Lit::int(limit)).with_ty(int.clone()),
            )
            .with_ty(Type::Base(BaseType::Bool));
            let domain = Type::refined_one(base, Refinement::born(Rc::new(filter)));
            let one = Expr::lit(Lit::int(1)).with_ty(int.clone());
            let rows = Expr::lambda("i", Occurrence::mint(), domain.clone(), one)
                .with_ty(Type::data_fun(domain, int.clone()));
            let sum = if builtin {
                Expr::apply(rows, Expr::builtin(Builtin::Sum))
            } else {
                Expr::aggregate(rows, AggregateKind::Sum)
            };
            normal_form(&sum.with_ty(int))
        };
        let same = |base, limit| {
            crate::ccl::eq_term_modulo_ty_slots(
                &counted(Type::UIntRange(3), 0, false),
                &counted(base, limit, true),
            )
        };
        assert!(same(Type::UIntRange(3), 0));
        assert!(!same(Type::UIntRange(4), 0));
        assert!(!same(Type::UIntRange(3), 1));
        assert!(!same(Type::Hole, 0));
        let row_keys = |row: &str| {
            Type::WitnessProjection(crate::ccl::ty::WitnessProjection::new(
                Rc::new(Expr::var(row)),
                0,
            ))
        };
        assert!(!crate::ccl::eq_term_modulo_ty_slots(
            &counted(row_keys("xs"), 0, false),
            &counted(row_keys("ys"), 0, true),
        ));
        assert!(!crate::ccl::eq_term_modulo_ty_slots(
            &counted(Type::Hole, 0, false),
            &counted(Type::Hole, 0, true),
        ));
    }

    #[test]
    fn a_boxed_chain_uses_the_callers_reduction_budget() {
        let domain = Type::UIntRange(3);
        let ty = Type::data_fun(domain.clone(), domain.clone());
        let identity = Expr::lambda("i", Occurrence::mint(), domain, Expr::var("i"));
        let chain = Expr::compose(vec![identity, Expr::builtin(Builtin::Id)]).with_ty(ty);
        let read = |fuel: &mut usize| {
            reduce_application(
                &mut Closed::default(),
                &chain,
                &Expr::builtin(Builtin::Box),
                &Type::Hole,
                fuel,
            )
        };
        let mut fuel = 1;
        assert!(read(&mut fuel).is_none());
        assert_eq!(fuel, 0);
        let mut fuel = NORMAL_FORM_STEPS;
        assert!(read(&mut fuel).is_some());
    }

    #[test]
    fn boxed_collections_keep_their_filter_and_the_key_they_read() {
        let boxed = |len, limit, key| {
            let int = Type::Base(BaseType::Int);
            let filter = Expr::binop(
                Expr::var(Name::elem()).with_ty(int.clone()),
                BinOpKind::Compare(CompareKind::Greater),
                Expr::lit(Lit::int(limit)).with_ty(int.clone()),
            )
            .with_ty(Type::Base(BaseType::Bool));
            let domain = Type::refined_one(Type::UIntRange(len), Refinement::born(Rc::new(filter)));
            let source = Expr::var("xs").with_ty(Type::data_fun(Type::UIntRange(3), int.clone()));
            let read = Expr::apply(Expr::lit(Lit::int(key)).with_ty(int.clone()), source)
                .with_ty(int.clone());
            let collection = Expr::lambda("i", Occurrence::mint(), domain.clone(), read)
                .with_ty(Type::data_fun(domain, int));
            normal_form(&Expr::apply(collection, Expr::builtin(Builtin::Box)))
        };
        let a = boxed(3, 0, 1);
        assert!(crate::ccl::eq_term_modulo_ty_slots(&a, &boxed(3, 0, 1)));
        assert!(!crate::ccl::eq_term_modulo_ty_slots(&a, &boxed(4, 0, 1)));
        assert!(!crate::ccl::eq_term_modulo_ty_slots(&a, &boxed(3, 1, 1)));
        assert!(!crate::ccl::eq_term_modulo_ty_slots(&a, &boxed(3, 0, 2)));
    }

    #[test]
    fn normalization_keeps_an_outer_element_outside_a_nested_filter() {
        let index = Type::Base(BaseType::Int);
        let limit = Name::fresh("limit");
        let predicate = Expr::binop(
            Expr::var(Name::elem()).with_ty(index.clone()),
            BinOpKind::Compare(CompareKind::Greater),
            Expr::var(&limit).with_ty(index.clone()),
        )
        .with_ty(Type::Base(BaseType::Bool));
        let target = Type::data_fun(
            Type::refined_one(Type::UIntRange(3), Refinement::born(Rc::new(predicate))),
            index.clone(),
        );
        let identity = Expr::lambda(
            "i",
            Occurrence::mint(),
            Type::UIntRange(3),
            Expr::var("i").with_ty(index.clone()),
        )
        .with_ty(Type::data_fun(Type::UIntRange(3), index.clone()));
        let body = Expr::cast(identity, target.clone());
        let function = Expr::lambda(&limit, Occurrence::mint(), index.clone(), body)
            .with_ty(Type::pi(&limit, index.clone(), target));
        let normalized = normal_form(&Expr::apply(
            Expr::var(Name::elem()).with_ty(index),
            function,
        ));
        let TypedExprNode::Cast { target, .. } = &normalized.node else {
            panic!("the filtered collection keeps its cast");
        };
        let refinements = cast_target_refinement(target).expect("the domain is filtered");
        assert_eq!(
            crate::ccl::subst::free_elem_indices(&refinements.as_slice()[0].predicate),
            [0, 1].into_iter().collect(),
        );
    }

    /// A cast target's predicate reading a `let` is compared at the `let`'s definition, so two
    /// refinements filtering one collection by different bounds stay apart.
    #[test]
    fn a_cast_target_reading_a_let_keeps_its_definition() {
        let range = Type::UIntRange(3);
        let int = || Type::Base(BaseType::Int);
        let filtered_sum = |bound: i64| {
            let t = Name::from("t");
            let target_pred = Expr::binop(
                Expr::var(Name::elem()).with_ty(range.clone()),
                BinOpKind::Compare(CompareKind::Greater),
                Expr::var(t.clone()).with_ty(int()),
            )
            .with_ty(Type::Base(BaseType::Bool));
            let target = Type::data_fun(
                Type::refined_one(range.clone(), Refinement::born(Rc::new(target_pred))),
                int(),
            );
            let xs = Expr::var(Name::from("xs")).with_ty(Type::data_fun(range.clone(), int()));
            let filtered = Expr::let_bind(
                t,
                Occurrence::mint(),
                Expr::lit(Lit::int(bound)).with_ty(int()),
                make_cast(xs, target),
            );
            let sum = Expr::aggregate(filtered, AggregateKind::Sum).with_ty(int());
            Refinement::born(Rc::new(
                Expr::binop(
                    Expr::var(Name::elem()).with_ty(int()),
                    BinOpKind::Compare(CompareKind::Equals),
                    sum,
                )
                .with_ty(Type::Base(BaseType::Bool)),
            ))
        };
        assert_ne!(filtered_sum(1), filtered_sum(2));
    }

    /// A union of two collections: a term op-conversion can only compile by iterating it.
    #[cfg(debug_assertions)]
    fn a_union() -> Expr {
        let arm = |n| {
            Expr::new(TypedExprNode::Var(Name::from("xs"))).with_ty(Type::data_fun(
                Type::UIntRange(n),
                Type::Base(BaseType::Int),
            ))
        };
        Expr::new(TypedExprNode::Copair(vec![arm(2), arm(3)])).with_ty(Type::data_fun(
            Type::UIntRange(2),
            Type::Base(BaseType::Int),
        ))
    }

    /// A predicate in a type states a value, so it may hold a term that would need iterating
    /// if it ran; a copy that runs is planned where it is lifted.
    #[test]
    #[cfg(debug_assertions)]
    fn a_predicate_may_state_a_term_needing_iteration() {
        let ty = Type::refined_one(Type::UIntRange(2), Refinement::born(Rc::new(a_union())));
        debug_assert_no_iteration_markers_in_type(&ty);
    }

    /// `{0..3 | __elem}` — a refined range. The predicate's content is irrelevant
    /// here; only that the two sides carry *different* ones.
    fn refined(base: Type, tag: &str) -> Type {
        Type::refined_one(base, Refinement::born(Rc::new(Expr::var(Name::from(tag)))))
    }

    /// A Σ's candidates are **domains**, matched by value, so two sums differing only
    /// in a candidate's refinement are different types — one is the filtered arm and
    /// the other is not. Erasing there would collapse that distinction, which is a
    /// stronger claim than "these two spellings of one predicate are the same".
    #[test]
    fn strip_refinements_keeps_a_sum_s_candidates_distinct() {
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let filtered = Type::sum_over(
            TypeKind::Enumerated(vec![refined(Type::UIntRange(3), "p")]),
            None,
            int.clone(),
        );
        let bare = Type::sum_over(TypeKind::Enumerated(vec![Type::UIntRange(3)]), None, int);
        assert_ne!(
            strip_refinements_in(solver, &filtered),
            strip_refinements_in(solver, &bare)
        );
        assert_eq!(strip_refinements_in(solver, &filtered), filtered);
    }

    /// A composition's fun kind comes from the element whose domain it inherits — the first.
    /// Composing an element map onto a collection does not stop it being one, and
    /// `Type::fun`'s hardcoded `Compute` was discarding the fun kind at every point-free
    /// rebuild, which is exactly what [`Type::fun_like`] exists to prevent.
    #[test]
    fn typed_compose_keeps_the_chain_s_kind() {
        let solver = &mut Solver::new();
        let int = Type::Base(BaseType::Int);
        let coll =
            Expr::var(Name::from("xs")).with_ty(Type::data_fun(Type::UIntRange(2), int.clone()));
        let map = Expr::var(Name::from("f")).with_ty(Type::fun(int.clone(), int.clone()));
        let composed = typed_compose_in(solver, vec![coll, map]);
        assert!(
            matches!(
                &composed.ty,
                Type::Fun {
                    fun_kind: crate::ccl::ty::FunKind::Data(..),
                    ..
                }
            ),
            "a collection composed with an element map is still a collection, got {}",
            composed.ty
        );
    }

    /// Two spellings of one predicate, an A-normalization binding and the collapsed form
    /// inlining leaves behind, are one refinement, and discharging the binding gives the
    /// collapsed term.
    #[test]
    fn a_transparent_binding_is_discharged_into_the_predicate() {
        let solver = &mut Solver::new();
        let elem = || Expr::var(Name::elem()).with_ty(Type::Base(BaseType::Int));
        let sum = || {
            Expr::aggregate(
                Expr::var(Name::from("xs")).with_ty(Type::data_fun(
                    Type::UIntRange(2),
                    Type::Base(BaseType::Int),
                )),
                AggregateKind::Sum,
            )
            .with_ty(Type::Base(BaseType::Int))
        };
        let eq = |rhs: Expr| {
            Expr::binop(elem(), BinOpKind::Compare(CompareKind::Equals), rhs)
                .with_ty(Type::Base(BaseType::Bool))
        };
        let named = Refinement::born(Rc::new(eq(Expr::let_bind(
            Name::from("__anf"),
            Occurrence::mint(),
            sum(),
            Expr::var(Name::from("__anf")).with_ty(Type::Base(BaseType::Int)),
        ))));
        let collapsed = Refinement::born(Rc::new(eq(sum())));

        // A `let` names a sub-term, so the two spellings are one refinement: equality compares
        // normal forms ([`normal_form`]).
        assert_eq!(named, collapsed);
        assert_eq!(
            discharge_transparent_lets_in(solver, &named).predicate,
            collapsed.predicate
        );
    }

    /// An opaque binding stays: it withholds its definiens because the definiens
    /// does not determine the value, so substituting it back would name a
    /// mutable variable in a position that must denote one.
    #[test]
    fn an_opaque_binding_is_left_standing() {
        let solver = &mut Solver::new();
        let read = Expr::let_bind_with(
            Name::from("__read"),
            Occurrence::mint(),
            Expr::var(Name::from("x")).with_ty(Type::Base(BaseType::Int)),
            Expr::var(Name::from("__read")).with_ty(Type::Base(BaseType::Int)),
            BindingTransparency::Opaque,
        );
        let pred = Expr::binop(
            Expr::var(Name::elem()).with_ty(Type::Base(BaseType::Int)),
            BinOpKind::Compare(CompareKind::Equals),
            read,
        )
        .with_ty(Type::Base(BaseType::Bool));
        let r = Refinement::born(Rc::new(pred));
        assert_eq!(discharge_transparent_lets_in(solver, &r), r);
    }

    /// `x ▷ (gate₀ ▷ filter_values ≫ 10 ▷ const ⊔ gate₁ ▷ filter_values ≫ 20 ▷ const)`, the
    /// fan-out lambda elimination writes for `{ x > 1 → 10; true → 20 }` over `x`, with
    /// `second_gate` in place of the second leg's first-match predicate.
    fn fan_out(second_gate: Expr) -> Expr {
        let int = |n: i64| Expr::lit(Lit::int(n));
        let constant = |e: Expr| Expr::apply(e, Expr::builtin(Builtin::Const));
        let greater = Expr::builtin(Builtin::BinOp(BinOpKind::Compare(CompareKind::Greater)));
        let first_gate = Expr::compose(vec![
            Expr::apply(
                Expr::tuple(vec![Expr::builtin(Builtin::Id), constant(int(1))]),
                Expr::builtin(Builtin::Zip),
            ),
            greater,
        ]);
        let leg = |gate: Expr, value: i64| {
            Expr::compose(vec![
                Expr::apply(gate, Expr::builtin(Builtin::FilterValues)),
                constant(int(value)),
            ])
        };
        let second_gate = match second_gate.node {
            TypedExprNode::Lit(Lit::Unit) => Expr::compose(vec![
                Expr::apply(
                    Expr::tuple(vec![
                        constant(Expr::lit(Lit::Bool(true))),
                        Expr::compose(vec![first_gate.duplicate(), Expr::builtin(Builtin::NotFn)]),
                    ]),
                    Expr::builtin(Builtin::Zip),
                ),
                Expr::builtin(Builtin::BinOp(BinOpKind::BoolLogic(LogicKind::And))),
            ]),
            _ => second_gate,
        };
        Expr::apply(
            Expr::var("x"),
            Expr::disjoint_join(vec![leg(first_gate, 10), leg(second_gate, 20)]),
        )
    }

    /// `{ x > 1 → 10; true → 20 }`, as the program wrote it.
    fn per_row_case() -> Expr {
        let branch = |guard: Expr, value: i64| Branch {
            pattern: None,
            guard,
            body: Expr::lit(Lit::int(value)),
        };
        let greater = Expr::binop(
            Expr::var("x"),
            BinOpKind::Compare(CompareKind::Greater),
            Expr::lit(Lit::int(1)),
        );
        Expr::new(TypedExprNode::Case {
            scrutinee: None,
            branches: vec![branch(greater, 10), branch(Expr::lit(Lit::Bool(true)), 20)],
            refuted: Default::default(),
        })
    }

    /// A value `Case` lambda elimination fanned out over its input reads back as the `Case`,
    /// its first-match predicates peeled to the guards the program wrote.
    #[test]
    fn a_fanned_out_case_reads_back_as_the_case() {
        let fanned = normal_form(&fan_out(Expr::lit(Lit::Unit)));
        assert!(
            crate::ccl::eq_term_modulo_ty_slots(&fanned, &normal_form(&per_row_case())),
            "{}",
            crate::ccl::symbolic::symbolic(&fanned)
        );
    }

    /// A disjoint join whose second leg's predicate is not the first-match conjunction over the
    /// first leg's guard is not a `Case`'s fan-out, and stays as it is.
    #[test]
    fn a_disjoint_join_of_unrelated_filters_is_not_a_case() {
        let fanned = normal_form(&fan_out(Expr::apply(
            Expr::lit(Lit::Bool(true)),
            Expr::builtin(Builtin::Const),
        )));
        assert!(
            matches!(&fanned.node, TypedExprNode::Apply { function, .. }
                if matches!(function.node, TypedExprNode::DisjointJoin(_))),
            "{}",
            crate::ccl::symbolic::symbolic(&fanned)
        );
    }

    /// The legs of a disjoint join, as `fan_out` builds it.
    fn legs_of(join: &Expr) -> &[Expr] {
        match &join.node {
            TypedExprNode::Apply { function, .. } => match &function.node {
                TypedExprNode::DisjointJoin(legs) => legs,
                other => panic!("a disjoint join, got {other:?}"),
            },
            other => panic!("an application of a disjoint join, got {other:?}"),
        }
    }

    /// A value `Case`'s fan-out gates its legs first-match, so they are disjoint by
    /// construction.
    #[test]
    fn a_case_fan_out_is_disjoint_by_construction() {
        let solver = &mut Solver::new();
        let join = fan_out(Expr::lit(Lit::Unit));
        assert_eq!(disjoint_join_gap(solver, legs_of(&join)), None);
    }

    /// Two filters whose second gate is not the first-match conjunction over the first are not
    /// disjoint by construction, whatever rows they keep.
    #[test]
    fn unrelated_filters_are_not_disjoint_by_construction() {
        let solver = &mut Solver::new();
        let join = fan_out(Expr::apply(
            Expr::lit(Lit::Bool(true)),
            Expr::builtin(Builtin::Const),
        ));
        let gap = disjoint_join_gap(solver, legs_of(&join));
        assert!(
            gap.as_deref()
                .is_some_and(|gap| gap.contains("no conjunct one negates")),
            "{gap:?}"
        );
    }

    /// Legs that project distinct tags of one scrutinee are disjoint by construction; two that
    /// project one tag, or tags of different scrutinees, are not.
    #[test]
    fn legs_projecting_tags_of_one_scrutinee_are_disjoint_by_distinct_tags() {
        let solver = &mut Solver::new();
        let leg = |scrutinee: &str, tag: &str| {
            Expr::compose(vec![
                Expr::var(scrutinee),
                Expr::builtin(Builtin::VariantProject(FieldKey::Name(tag.into()))),
            ])
        };
        assert_eq!(
            disjoint_join_gap(solver, &[leg("s", "some"), leg("s", "none")]),
            None
        );
        assert!(
            disjoint_join_gap(solver, &[leg("s", "some"), leg("s", "some")])
                .is_some_and(|gap| gap.starts_with("two legs project the tag"))
        );
        assert!(
            disjoint_join_gap(solver, &[leg("s", "some"), leg("t", "none")])
                .is_some_and(|gap| gap.contains("different scrutinees"))
        );
    }

    #[test]
    fn a_projected_match_requires_distinct_tags_on_one_scrutinee() {
        let leg = |scrutinee: &str, tag: &str| {
            Expr::compose(vec![
                Expr::var(scrutinee),
                Expr::builtin(Builtin::VariantProject(FieldKey::Name(tag.into()))),
            ])
        };
        let reads_as_match = |second| {
            let applied = Expr::apply(
                Expr::var("x"),
                Expr::disjoint_join(vec![leg("s", "some"), second]),
            );
            matches!(normal_form(&applied).node, TypedExprNode::Case { .. })
        };
        assert!(reads_as_match(leg("s", "none")));
        assert!(!reads_as_match(leg("t", "none")));
        assert!(!reads_as_match(leg("s", "some")));
    }

    /// A realized conditional's legs restrict by one value each, first-match, so they may
    /// restrict different collections. A leg whose gate folded to `false` holds no row and
    /// joins any other. A per-row gate over another collection does not.
    #[test]
    fn restricted_legs_are_disjoint_by_their_values() {
        let solver = &mut Solver::new();
        let by_value = |value: Expr| Expr::apply(value, Expr::builtin(Builtin::Const));
        let leg = |collection: &str, gate: Expr| {
            Expr::compose(vec![
                Expr::apply(
                    Expr::var(collection),
                    Expr::apply(gate, Expr::builtin(Builtin::Restrict)),
                ),
                Expr::builtin(Builtin::Id),
            ])
        };
        let c = || Expr::var("c");
        let not_c = Expr::apply(c(), Expr::builtin(Builtin::NotFn));
        assert_eq!(
            disjoint_join_gap(
                solver,
                &[leg("xs", by_value(c())), leg("ys", by_value(not_c))]
            ),
            None
        );
        let never = by_value(Expr::lit(Lit::Bool(false)));
        assert_eq!(
            disjoint_join_gap(solver, &[leg("xs", by_value(c())), leg("xs", never)]),
            None
        );
        // A realized product of two conditionals: one first-match choice of each per leg.
        let and = |a: Expr, b: Expr| {
            Expr::apply(
                Expr::tuple(vec![a, b]),
                Expr::builtin(Builtin::BinOp(BinOpKind::BoolLogic(LogicKind::And))),
            )
        };
        let not = |e: Expr| Expr::apply(e, Expr::builtin(Builtin::NotFn));
        let (a, b) = (|| Expr::var("a"), || Expr::var("b"));
        let product = [
            and(a(), b()),
            and(a(), not(b())),
            and(not(a()), b()),
            and(not(a()), not(b())),
        ]
        .map(|gate| leg("xs", by_value(gate)));
        assert_eq!(disjoint_join_gap(solver, &product), None);
        let per_row = Expr::builtin(Builtin::Id);
        assert!(
            disjoint_join_gap(
                solver,
                &[leg("xs", per_row.duplicate()), leg("ys", per_row)]
            )
            .is_some_and(|gap| gap.contains("restricts another collection"))
        );
    }

    /// A projection inside a `zip` narrows its leg, with the steps before the `zip` part of its
    /// scrutinee: legs over different steps project tags of different scrutinees.
    #[test]
    fn a_projection_in_a_zip_reads_the_steps_before_it() {
        let solver = &mut Solver::new();
        let leg = |before: &str, tag: &str| {
            Expr::compose(vec![
                Expr::var(before),
                Expr::apply(
                    Expr::tuple(vec![
                        Expr::builtin(Builtin::Id),
                        Expr::compose(vec![
                            Expr::proj_field("d"),
                            Expr::builtin(Builtin::VariantProject(FieldKey::Name(tag.into()))),
                        ]),
                    ]),
                    Expr::builtin(Builtin::Zip),
                ),
            ])
        };
        assert_eq!(
            disjoint_join_gap(solver, &[leg("p", "a"), leg("p", "b")]),
            None
        );
        assert!(
            disjoint_join_gap(solver, &[leg("p", "a"), leg("q", "b")])
                .is_some_and(|gap| gap.contains("different scrutinees"))
        );
    }

    /// A chain headed by planning's `iterate` is the rest of the chain.
    #[test]
    fn an_iterate_led_chain_reads_as_its_tail() {
        let collection = || Expr::var("xs");
        for head in [
            Expr::builtin(Builtin::Iterate),
            Expr::apply(Expr::lit(Lit::Bool(true)), Expr::builtin(Builtin::Iterate)),
        ] {
            let chain = Expr::compose(vec![head, collection()]);
            assert!(crate::ccl::eq_term_modulo_ty_slots(
                &normal_form(&chain),
                &normal_form(&collection())
            ));
        }
    }

    /// A unary operator morphism applied reads as the operator.
    #[test]
    fn a_unary_operator_morphism_reads_as_the_operator() {
        for (builtin, op) in [
            (Builtin::NotFn, UnaryOpKind::Not),
            (Builtin::Neg, UnaryOpKind::Neg),
        ] {
            let applied = Expr::apply(Expr::var("x"), Expr::builtin(builtin));
            assert!(crate::ccl::eq_term_modulo_ty_slots(
                &normal_form(&applied),
                &Expr::unary(op, Expr::var("x"))
            ));
        }
    }

    /// `free_names` is the set counterpart of `is_free`: a name one reports free, the other
    /// contains. A type reading the enclosing element as `__elem^1` reads `__elem` free.
    #[test]
    fn free_names_agrees_with_is_free_on_an_element_read_through_a_type() {
        let int = || Type::Base(BaseType::Int);
        let pred = Expr::binop(
            Expr::var(Name::elem()).with_ty(int()),
            BinOpKind::Compare(CompareKind::Equals),
            Expr::var(Name::elem_at(1)).with_ty(int()),
        )
        .with_ty(Type::Base(BaseType::Bool));
        let g = Expr::var(Name::from("g"))
            .with_ty(Type::refined_one(int(), Refinement::born(Rc::new(pred))));
        assert!(is_free(&Name::elem(), &g));
        assert!(free_names(&g).contains(&Name::elem()));
    }

    /// A chain of `let`s, each defined from the one before it, takes a number of reduction steps
    /// quadratic in its length, since discharging a `let` reduces its body again.
    /// [`try_normal_form_in`] answers the normal form of a short chain, and `None` for a chain
    /// whose reduction outgrows [`NORMAL_FORM_STEPS`].
    #[test]
    fn a_reduction_past_the_step_bound_has_no_normal_form() {
        let name = |i: usize| Name::from(format!("a{i}"));
        let chain = |len: usize| {
            (0..=len).rev().fold(Expr::var(name(len)), |body, i| {
                let definition = match i.checked_sub(1) {
                    None => Expr::lit(Lit::int(1)),
                    Some(before) => Expr::binop(
                        Expr::var(name(before)),
                        BinOpKind::Arithmetic(crate::ccl::ArithmeticKind::Add),
                        Expr::lit(Lit::int(1)),
                    ),
                };
                Expr::let_bind(name(i), Occurrence::mint(), definition, body)
            })
        };
        let vars = &mut Closed::default();
        assert!(try_normal_form_in(vars, &chain(10)).is_some());
        assert!(try_normal_form_in(vars, &chain(400)).is_none());
    }
}
