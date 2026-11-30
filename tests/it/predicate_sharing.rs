//! Regression tests for refinement-predicate allocation sharing through inference.
//!
//! After inference, two equal predicates of one origin at different `Rc` allocations expose a
//! split during rewriting; equal predicates written in two places have different origins and stay
//! apart. The assertion checks that shape instead of a fixed allocation-count threshold.
//!
//! These tests cover comprehensions, not predicate-bearing generic instantiation,
//! and measure neither downstream compilation cost nor global interning.
//! For the sharing contract and its instantiation exception, see
//! `src/ccl/design/type-inference.md`,
//! "Sharing is an invariant, not an optimization detail".

use cambra::ccl::Occurrence;
use cambra::ccl::ccl_utils::{distinct_predicate_rcs, reachable_refinements};
use cambra::ccl::comprehension;
use cambra::ccl::context::{GlobalContext, compile_program};
use cambra::ccl::infer::{TypeInferenceContext, infer};
use cambra::ccl::load::LoadedProgram;
use cambra::ccl::lower::{LoweringContext, lower_stmts};
use cambra::ccl::opaque_output;
use cambra::ccl::symbolic::symbolic;
use cambra::ccl::uniquify;
use cambra::ccl::{BaseType, Expr, Lit, Refinement, Type, TypedExprNode};
use cambra::chl_parser;
use cambra::chl_parser::FileId;
use indoc::indoc;

/// Parse → lower → uniquify → comprehension → opaque output `code` (the pipeline prefix up to
/// type inference; comprehensions over literals need no source registration).
fn lower_source(code: &str) -> Expr {
    let module = chl_parser::parse_module(FileId::ROOT, code)
        .value
        .expect("parse should succeed");
    let mut lctx = LoweringContext::default();
    let expr = lower_stmts(&module, &mut lctx)
        .value
        .expect("lowering should succeed");
    opaque_output::run(comprehension::run(uniquify::run(expr), lctx.shared_holes()))
}

/// [`lower_source`], then infer the result.
fn infer_source(code: &str) -> Expr {
    let mut expr = lower_source(code);
    let mut ictx = TypeInferenceContext::new();
    infer(&mut expr, &mut ictx).expect("inference should succeed");
    expr
}

/// A run that fails leaves no node's capabilities a variable, a predicate's nodes included: the
/// passes after a failed inference still read the tree (`src/ccl/design/type-inference.md`,
/// "Capabilities on every expression").
#[test]
fn a_failed_run_leaves_no_capability_variable() {
    use cambra::ccl::capabilities::Repr;
    fn unsettled(e: &Expr, seen: &mut std::collections::HashSet<*const Expr>) -> usize {
        let here = [&e.capabilities, &e.own_capabilities]
            .iter()
            .filter(|c| matches!(c.repr(), Repr::Var(_)))
            .count();
        let mut below = 0;
        e.walk_held_terms(&mut |term| {
            if seen.insert(std::ptr::from_ref(term)) {
                below += unsettled(term, seen);
            }
        });
        e.walk_children(|c| below += unsettled(c, seen));
        here + below
    }
    let mut expr = lower_source(indoc! {r#"
        ys = [a for a in [1, 2, 3, 4] if a < 3]
        z = 1 + "a"
        ys
    "#});
    assert!(
        infer(&mut expr, &mut TypeInferenceContext::new()).is_err(),
        "`1 + \"a\"` is refused"
    );
    assert_eq!(unsettled(&expr, &mut std::collections::HashSet::new()), 0);
}

/// Group `expr`'s `Rc`-distinct refinements by origin ([`cambra::ccl::HeldOrigin`]) and by
/// `Refinement`'s own (structural, type-blind) equality, and report every group with more than
/// one member: each surplus member is one refinement that entered inference as a single `Rc` and
/// left it as several — which is exactly what defeats planning's `Rc`-keyed compile memo. Equal
/// predicates written in two places have different origins, so they are never counted.
fn splits(expr: &Expr) -> (usize, String) {
    let mut groups: Vec<(Refinement, usize)> = Vec::new();
    for r in reachable_refinements(expr) {
        match groups
            .iter_mut()
            .find(|(q, _)| q.predicate.origin() == r.predicate.origin() && *q == r)
        {
            Some(g) => g.1 += 1,
            None => groups.push((r, 1)),
        }
    }
    let surplus = groups.iter().map(|(_, n)| n - 1).sum();
    let detail = groups
        .iter()
        .filter(|(_, n)| *n > 1)
        .map(|(r, n)| format!("\n  {n}x  {}", symbolic(&r.predicate)))
        .collect();
    (surplus, detail)
}

/// Assert every structurally-distinct predicate in `code` survives inference as
/// exactly one `Rc`.
fn assert_no_split(code: &str) {
    let expr = infer_source(code);
    let (surplus, detail) = splits(&expr);
    assert_eq!(
        surplus,
        0,
        "inference left {surplus} redundant predicate `Rc`(s) of {} distinct: a structural \
         predicate was rebuilt per-occurrence instead of staying shared, which makes planning \
         recompile it once per occurrence.{detail}",
        distinct_predicate_rcs(&expr),
    );
}

/// The motivating case. Two levels of nesting are required: in a *singly*-nested
/// comprehension every predicate also rides some node's `ty`, so a pass that
/// misses the binder slots and cast targets happens to cost nothing. At two
/// levels, a filter predicate reachable only through a `Cast.target` appears —
/// and that is the slot `lambda_elim` and operator conversion read it from.
/// **A cast's `target` carries only the cast's own refinements.** The value's
/// refinements belong on the node's *type*, which the post-inference check
/// recomputes as value-refinements ∪ target-refinements — so a `target` that also
/// carried the value's would double-book each one.
///
/// The minimal exhibit is a nested filter, the two filters different predicates: refinements
/// compare by normal form, so the same condition twice would be one refinement on both sides.
/// `coalesce_node` used to overwrite a
/// `Cast`'s `target` with the occurrence's coalesced view, which carries the
/// value's filter alongside the cast's own, and three rebuild passes then did the
/// same from route-dependent types; the inner cast came out with two refinements
/// where one is its own. Measured over the corpus, the overwrite differed from the
/// term-determined set at 14 cast sites in either physical refinement order.
///
/// A duplicate is currently absorbed rather than observed, because the two copies
/// of the value's refinement are `eq` and a `RefinementSet` deduplicates them. It
/// stops being absorbed as soon as they are not — `eq_term_modulo_ty_slots`
/// compares a cast's target predicate, so two vintages of one refinement do not
/// dedup, and the recomputation then disagrees with the recorded type while
/// printing the same. This asserts the disjointness rather than that surface,
/// because the disjointness is what the passes can break and what no fuzz reaches.
#[test]
fn a_cast_target_does_not_carry_its_value_s_refinements() {
    let mut ctx = GlobalContext::default();
    let consumer: Box<dyn cambra::interpreter::Consumer> = Box::new(|| {});
    let compiled = compile_program(
        &mut ctx,
        &LoadedProgram::test("[a for a in [b for b in [1, 2, 3, 4] if b < 3] if a < 2]"),
        consumer,
    )
    .expect("the nested filter compiles");

    let mut casts = 0;
    let mut doubled = Vec::new();
    fn walk(e: &Expr, casts: &mut usize, doubled: &mut Vec<String>) {
        if let TypedExprNode::Cast { target, value } = &e.node {
            *casts += 1;
            let refs_of = |t: &Type| -> Vec<Refinement> {
                t.domain()
                    .map(|d| d.standalone_refinements())
                    .unwrap_or_default()
            };
            let (target_refs, value_refs) = (refs_of(target), refs_of(&value.ty));
            for r in &target_refs {
                if value_refs.contains(r) {
                    doubled.push(symbolic(&r.predicate));
                }
            }
        }
        e.walk_children(&mut |c| walk(c, casts, doubled));
    }
    walk(&compiled.ast, &mut casts, &mut doubled);

    assert!(
        casts >= 2,
        "the exhibit needs the nested cast pair; found {casts} cast(s)"
    );
    assert!(
        doubled.is_empty(),
        "{} cast target(s) carry a refinement the value already establishes: {doubled:?}",
        doubled.len()
    );
}

/// A comprehension nested in another's source keeps each distinct filter
/// predicate as one `Rc`, at both depths.
#[test]
fn nested_comprehension_shares_predicate_rcs() {
    assert_no_split(indoc::indoc! {r#"
            [a + b
                        for a in [c + d for c in ['a'] for d in ['b', 'c'] if c < d]
                        for b in [e + f for e in ['d', 'e'] for f in ['f'] if e < f]
                    if a != b]"#});
}

/// A filtered collection read under a binder keeps its filter predicate as one `Rc`, whether
/// it stands there or is bound outside it: its type's variables stand under that binder, so
/// each substitution crossing it copies the predicate, and the copies must share again.
#[test]
fn a_filtered_source_read_under_a_binder_shares_predicate_rcs() {
    for code in [
        "[[a + b for b in [e for e in ['d', 'e'] if e < 'f']] for a in ['x']]",
        indoc! {"
            ys = [e for e in ['d', 'e'] if e < 'f']
            [b for b in ys]
        "},
        indoc! {"
            ys = [e for e in ['d', 'e'] if e < 'f']
            [[a + b for b in ys] for a in ['x']]
        "},
    ] {
        assert_no_split(code);
    }
}

/// Sharing must survive at every nesting depth, not just the one depth a fixture
/// happens to pin: the regression that made planning superlinear grew with depth.
/// Each `for … if a_i == a_{i+1}` binder contributes one distinct filter
/// predicate, and it must stay one `Rc`.
#[test]
fn filtered_join_nesting_stays_shared() {
    for n in 2..=6 {
        let binders: Vec<String> = (0..n).map(|i| format!("a{i}")).collect();
        let sum = binders.join(" + ");
        let fors: String = binders
            .iter()
            .map(|b| format!("for {b} in [1, 2, 3]"))
            .collect::<Vec<_>>()
            .join(" ");
        let conds: String = binders
            .windows(2)
            .map(|w| format!("if {} == {}", w[0], w[1]))
            .collect::<Vec<_>>()
            .join(" ");
        assert_no_split(&format!("[{sum} {fors} {conds}]"));
    }
}

/// One filter written in two places is two predicates of two origins, each kept as one `Rc`
/// however many slots carry it.
#[test]
fn a_filter_written_twice_is_two_shared_predicates() {
    assert_no_split(indoc! {"
        xs = [1, 2, 3]
        [[a + b for b in xs if b > 1] for a in [x for x in xs if x > 1]]
    "});
}

/// A filtered definition used twice keeps its filter as one `Rc`: instantiation copies the
/// predicate for each use, and the copies keep its origin. Coalesce leaves two equal copies of
/// `keep`'s filter apart (`src/ccl/design/type-inference.md`, "One known exception, scoped and
/// unfixed: generic instantiation").
#[test]
#[ignore = "generic instantiation leaves two equal copies of one filter apart"]
fn an_instantiated_filter_shares_predicate_rcs() {
    assert_no_split(indoc! {"
        def keep(ys):
            [y for y in ys if y > 1]
        (keep([1, 2, 3]), keep([4, 5]))
    "});
}

// ---------------------------------------------------------------------------
// Coverage of the metric itself.
//
// The assertions above are only as good as the traversal behind them: a metric
// blind to a type slot cannot observe a split there, and `Expr::walk_children`
// deliberately descends into *neither* binder-declared types nor a `Cast`'s
// `target` — the slot a comprehension filter's predicate actually lives in. A
// count-based guard with that blind spot stays green while the predicates it
// was written to protect are split. These pin each slot on a hand-built node,
// so they cannot go vacuous the way a program fixture can: once sharing is
// preserved, a cast's `target` and its `ty` hold the *same* `Rc` and a
// `ty`-only walk reaches everything.
// ---------------------------------------------------------------------------

/// `{Int | true}` over a fresh predicate `Rc`.
fn refined_int() -> Type {
    Type::refined_one(
        Type::Base(BaseType::Int),
        Refinement::born(cambra::ccl::HeldTerm::new(Expr::lit(Lit::Bool(true)))),
    )
}

/// A predicate riding only a `Cast`'s `target`. `Expr::walk_children` visits a
/// cast's `value` but not its `target`, and downstream (`lambda_elim`, operator
/// conversion) reads the predicate from `target`.
#[test]
fn metric_counts_predicate_on_cast_target() {
    let expr = Expr::cast(Expr::lit(Lit::Int(1)), refined_int());
    assert_eq!(distinct_predicate_rcs(&expr), 1);
}

/// A predicate riding only a `Lambda`'s `param.ty`. `Expr::lambda` also stamps
/// the refinement onto the node's own `ty` (as the `Fun` domain), which *is*
/// traversed — so the node type is cleared to isolate the binder slot.
#[test]
fn metric_counts_predicate_on_lambda_param_slot() {
    let expr =
        Expr::lambda("x", Occurrence::mint(), refined_int(), Expr::var("x")).with_ty(Type::Hole);
    assert_eq!(distinct_predicate_rcs(&expr), 1);
}

/// A predicate riding only a `Let`'s `binding.ty`. `Expr::let_bind` copies
/// `bound_expr.ty` into `binding.ty`, so the bound expression's own type slot is
/// cleared to isolate the binder slot.
#[test]
fn metric_counts_predicate_on_let_binding_slot() {
    let mut expr = Expr::let_bind(
        "x",
        Occurrence::mint(),
        Expr::lit(Lit::Int(1)).with_ty(refined_int()),
        Expr::var("x"),
    );
    if let TypedExprNode::Let { bound_expr, .. } = &mut expr.node {
        bound_expr.ty = Type::Hole;
    }
    assert_eq!(distinct_predicate_rcs(&expr), 1);
}
