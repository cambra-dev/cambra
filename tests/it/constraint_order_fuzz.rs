//! Fuzz the solver for constraint arrival-order independence.
//!
//! Constraint arrival-order independence is an intended solver property
//! (`src/ccl/design/type-inference.md`, "Constraint-order checks"). These generated
//! cases test that property across sampled permutations; they do not prove it
//! for every constraint set or ordering.
//!
//! This applies the same constraint **set** in permuted orders, coalesces every
//! variable, and asserts the outcomes agree. A violation is typing that depends
//! on constraint arrival order — the same defect class as a non-transitive
//! subtype relation, one level up.
//!
//! Seeded and dependency-free, so a failure replays: `CAMBRA_FUZZ_SEED` picks
//! the seed and `CAMBRA_FUZZ_N` the number of constraint sets.

use crate::ccl::infer::solver::Solver;
use crate::it::type_gen;

use std::rc::Rc;

use cambra::ccl::infer::solver::{
    ConstrainCache, coalesce_compact, compact_type, constrain_subtype, simplify_type,
};
use cambra::ccl::{BaseType, FunKind, FunKindVar, InferVar, Name, Telescope, Type};
use type_gen::{Fragment, KindVarPool, Rng, env_or, gen_ty, maybe_kind_var_from};

/// One constraint in a generated set, phrased over variable *indices* so the
/// same set can be replayed against freshly-minted variables per run.
#[derive(Clone, Debug)]
enum Spec {
    /// `𝑇 <: vᵢ` — a lower bound arrives.
    Low(usize, Type),
    /// `vᵢ <: 𝑇` — an upper bound arrives.
    Up(usize, Type),
    /// `vᵢ <: vⱼ` — a var-var edge, where propagation is one-sided.
    VarVar(usize, usize),
}

/// Replay `specs` in `order` against fresh variables, and render the outcome.
///
/// The outcome is **acceptance** — no constraint rejected, every variable
/// coalesces — plus, when accepted, the per-variable coalesced types. *Which*
/// constraint trips the rejection of an unsatisfiable set is intrinsically
/// order-relative under record-then-sweep (the last edge to arrive meets the
/// already-recorded bounds), and emission order is fixed by the AST walk in the
/// real pipeline, so error identity is deliberately not part of the outcome. A
/// set flipping between accepted and rejected across orders is a violation.
///
/// Every constraint gets a fresh cache, as real emission does.
fn run(solver: &mut Solver, nvars: usize, specs: &[Spec], order: &[usize]) -> String {
    // The generator's predicates reference its two Pi binder names, and it emits
    // a dependent refinement independently of whether an enclosing function
    // binds one. The variables therefore stand in a context holding both, which
    // is what their telescope records; minting them scope-free would make the
    // record-time closure check reject the generator's own output.
    let scope = Telescope::empty()
        .extended(Name::raw("x"))
        .extended(Name::raw("y"));
    let vars: Vec<Type> = (0..nvars)
        .map(|_| Type::Infer(InferVar::fresh_in(solver, 0, &scope)))
        .collect();
    let mut rejected = false;
    for &i in order {
        let result = match &specs[i] {
            Spec::Low(v, t) => constrain_subtype(solver, t, &vars[*v], &mut ConstrainCache::new()),
            Spec::Up(v, t) => constrain_subtype(solver, &vars[*v], t, &mut ConstrainCache::new()),
            Spec::VarVar(a, b) => {
                constrain_subtype(solver, &vars[*a], &vars[*b], &mut ConstrainCache::new())
            }
        };
        rejected |= result.is_err();
    }
    let mut coalesced = Vec::with_capacity(nvars);
    for v in &vars {
        let res = {
            let compacted = compact_type(solver, v);
            coalesce_compact(solver, &simplify_type(compacted))
        };
        match res {
            Ok(t) => coalesced.push(format!("{t}")),
            Err(_) => rejected = true,
        }
    }
    if rejected {
        "rejected".to_string()
    } else {
        canonicalize(&format!("{coalesced:?}"))
    }
}

/// Rename `?N` (inference variables) and `κN` (kind variables) in
/// first-occurrence order, so globally-fresh uids across runs compare equal.
fn canonicalize(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut seen: Vec<String> = Vec::new();
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        if c != '?' && c != 'κ' {
            out.push(c);
            continue;
        }
        let mut num = String::new();
        while let Some(d) = chars.peek() {
            if !d.is_ascii_digit() {
                break;
            }
            num.push(*d);
            chars.next();
        }
        if num.is_empty() {
            out.push(c);
            continue;
        }
        let key = format!("{c}{num}");
        let idx = seen.iter().position(|k| *k == key).unwrap_or_else(|| {
            seen.push(key);
            seen.len() - 1
        });
        out.push(c);
        out.push_str(&format!("#{idx}"));
    }
    out
}

fn gen_specs(rng: &mut Rng, solver: &mut Solver, nvars: usize) -> Vec<Spec> {
    let count = 2 + rng.below(5) as usize;
    let mut specs = Vec::with_capacity(count);
    // One pool per set, so two constraints can carry the same kind variable and a
    // pin recorded by one is read through the other.
    let mut kinds = KindVarPool::new();
    for _ in 0..count {
        let v = rng.below(nvars as u64) as usize;
        let concrete = |rng: &mut Rng, kinds: &mut KindVarPool, solver: &mut Solver| {
            let t = gen_ty(rng, 2, Fragment::WithSums);
            maybe_kind_var_from(rng, kinds, solver, t)
        };
        match rng.below(4) {
            0 => specs.push(Spec::Low(v, concrete(rng, &mut kinds, solver))),
            1 => specs.push(Spec::Up(v, concrete(rng, &mut kinds, solver))),
            2 if nvars > 1 => {
                let mut w = rng.below(nvars as u64) as usize;
                if w == v {
                    w = (v + 1) % nvars;
                }
                specs.push(Spec::VarVar(v, w));
            }
            _ => {
                // Correlated bounds — the same type arriving on both sides
                // is where joins actually meet.
                let t = concrete(rng, &mut kinds, solver);
                specs.push(if rng.chance(1, 2) {
                    Spec::Low(v, t)
                } else {
                    Spec::Up(v, t)
                });
            }
        }
    }
    specs
}

fn shuffle(rng: &mut Rng, n: usize) -> Vec<usize> {
    let mut order: Vec<usize> = (0..n).collect();
    for i in (1..n).rev() {
        let j = rng.below((i + 1) as u64) as usize;
        order.swap(i, j);
    }
    order
}

/// The one shape the generated sets reach only by luck, stated directly: a kind
/// variable shared between two inference variables, where the pin arrives after
/// the edge that relates it.
///
/// Every permutation of these four constraints has to coalesce both variables the
/// same way. `constrain_fun_kind` relates two kind variables and `FunKindVar::pin`
/// joins over the relation at the read, so the answer is a function of the set;
/// resolving at the edge instead answers from the pins that had arrived, and `v1`
/// renders `⇒` in the orders where the edge precedes the pin and `⤇` in the rest.
///
/// A generated set reaches this only when it draws two *distinct* kind variables
/// onto opposite bounds of one variable, a third bound pinning one of them, and a
/// second variable giving the other a rendered position — so it is written out
/// rather than left to the sampler.
#[test]
fn a_shared_kind_var_resolves_the_same_way_in_every_order() {
    let solver = &mut Solver::new();
    let fun_over = |fun_kind: FunKind| Type::Fun {
        binder: cambra::ccl::FunBinder::None,
        fun_kind,
        domain: Box::new(Type::UIntRange(3)),
        codomain: Box::new(Type::Base(BaseType::Int)),
        capabilities: cambra::ccl::capabilities::Capabilities::none(),
    };
    // `k1` and `k2` meet on opposite bounds of `v0`, which is the var-var kind
    // edge; `Data` reaches `k1` only; `k2` also sits in a positive position of
    // `v1`, which is what makes its resolution show up in a coalesced type.
    let mut build = |order: &[usize]| -> String {
        let scope = Telescope::empty();
        let v0 = Type::Infer(InferVar::fresh_in(solver, 0, &scope));
        let v1 = Type::Infer(InferVar::fresh_in(solver, 0, &scope));
        let (k1, k2) = (
            FunKindVar::fresh(solver, 0, &Telescope::empty()),
            FunKindVar::fresh(solver, 0, &Telescope::empty()),
        );
        let mut rejected = false;
        for &i in order {
            let r = match i {
                0 => constrain_subtype(
                    solver,
                    &fun_over(FunKind::Var(Rc::clone(&k1))),
                    &v0,
                    &mut ConstrainCache::new(),
                ),
                1 => constrain_subtype(
                    solver,
                    &v0,
                    &fun_over(FunKind::Var(Rc::clone(&k2))),
                    &mut ConstrainCache::new(),
                ),
                2 => constrain_subtype(
                    solver,
                    &fun_over(FunKind::Var(Rc::clone(&k2))),
                    &v1,
                    &mut ConstrainCache::new(),
                ),
                _ => constrain_subtype(
                    solver,
                    &v0,
                    &fun_over(FunKind::Data(None)),
                    &mut ConstrainCache::new(),
                ),
            };
            rejected |= r.is_err();
        }
        let mut out = Vec::new();
        for v in [&v0, &v1] {
            let res = {
                let compacted = compact_type(solver, v);
                coalesce_compact(solver, &simplify_type(compacted))
            };
            match res {
                Ok(t) => out.push(format!("{t}")),
                Err(_) => {
                    rejected = true;
                    out.push("rejected".to_string())
                }
            }
        }
        format!(
            "{}{}",
            if rejected { "rejected " } else { "" },
            out.join(", ")
        )
    };

    let baseline = build(&[0, 1, 2, 3]);
    let mut divergent = Vec::new();
    for order in permutations(4) {
        let got = build(&order);
        if got != baseline {
            divergent.push(format!("  order {order:?} -> {got}"));
        }
    }
    assert!(
        divergent.is_empty(),
        "a shared kind variable resolves differently by arrival order\n  \
         baseline [0, 1, 2, 3] -> {baseline}\n{}",
        divergent.join("\n")
    );
}

/// `__elem` compared with the literal `k`.
fn elem_compare(kind: cambra::ccl::CompareKind, k: i64) -> cambra::ccl::TypedExpr {
    use cambra::ccl::{BinOpKind, Lit, TypedExpr};
    TypedExpr::binop(
        TypedExpr::var(Name::elem()),
        BinOpKind::Compare(kind),
        TypedExpr::lit(Lit::int(k)),
    )
}

/// `lhs` and `rhs` joined by `and` or `or`.
fn logic(
    lhs: cambra::ccl::TypedExpr,
    kind: cambra::ccl::LogicKind,
    rhs: cambra::ccl::TypedExpr,
) -> cambra::ccl::TypedExpr {
    cambra::ccl::TypedExpr::binop(lhs, cambra::ccl::BinOpKind::BoolLogic(kind), rhs)
}

fn predicate(term: cambra::ccl::TypedExpr) -> cambra::ccl::Refinement {
    cambra::ccl::Refinement::born(Rc::new(term))
}

fn refined(base: Type, members: &[&cambra::ccl::Refinement]) -> Type {
    Type::Refinement(
        Box::new(base),
        members.iter().map(|r| (*r).clone()).collect(),
    )
}

/// Checks that each case's bounds, as lower bounds of one variable arriving in every order,
/// coalesce to the case's expected type.
fn assert_joins(cases: Vec<(&str, Vec<Type>, &str)>) {
    let solver = &mut Solver::new();
    let mut wrong = Vec::new();
    for (name, bounds, expected) in cases {
        let specs: Vec<Spec> = bounds.into_iter().map(|t| Spec::Low(0, t)).collect();
        for order in permutations(specs.len()) {
            let got = run(solver, 1, &specs, &order);
            if got != format!("[\"{expected}\"]") {
                wrong.push(format!("  {name}, order {order:?}: {got}"));
            }
        }
    }
    assert!(
        wrong.is_empty(),
        "joins differing from the expected type:\n{}",
        wrong.join("\n")
    );
}

/// A join of refinements is one function of its bounds, whichever order they arrive in: each
/// case's three lower bounds coalesce to its expected type in all six orders. Each case reaches
/// the join by a path that an order-by-order merge reads differently
/// (`src/ccl/design/type-inference.md`, "A positive merge joins refinements by disjunction"):
///
/// - `shared`: two bounds share `x`, which the third lacks.
/// - `range_order`: the `0..3` bound implies the `0..4` one only through `__elem < 3`.
/// - `range_beside_shared`: `__elem >= 0` is a member of one bound and a range's bound of the
///   others.
/// - `widened_join`: the two ranges meet before or after the `Int`.
/// - `absorbed_bound`: the third bound implies the first, and holds `u` only inside an `and`.
/// - `or_alone`: `u` reaches the join alone and beside `y`.
#[test]
fn a_join_of_refinements_is_the_same_in_every_order() {
    use cambra::ccl::{CompareKind, LogicKind};
    let unequal = |k| predicate(elem_compare(CompareKind::NotEquals, k));
    let int = || Type::Base(BaseType::Int);
    let (x, y, z, p, q, c) = (
        unequal(10),
        unequal(11),
        unequal(12),
        unequal(13),
        unequal(14),
        unequal(15),
    );
    let nonnegative = predicate(elem_compare(CompareKind::GreaterOrEq, 0));
    let either = || {
        logic(
            elem_compare(CompareKind::Equals, 1),
            LogicKind::Or,
            elem_compare(CompareKind::Equals, 2),
        )
    };
    let u = predicate(either());
    let u_x_z = predicate(logic(
        logic(
            either(),
            LogicKind::And,
            elem_compare(CompareKind::NotEquals, 10),
        ),
        LogicKind::And,
        elem_compare(CompareKind::NotEquals, 12),
    ));
    assert_joins(vec![
        (
            "shared",
            vec![
                refined(int(), &[&x, &y]),
                refined(int(), &[&x, &z]),
                refined(int(), &[&y]),
            ],
            "{Int | __elem != 10 and __elem != 12 or __elem != 11}",
        ),
        (
            "range_order",
            vec![
                refined(Type::UIntRange(4), &[&p]),
                refined(Type::UIntRange(3), &[&p, &q]),
                refined(int(), &[&z]),
            ],
            "{Int | __elem != 12 or __elem != 13 and __elem < 4 and __elem >= 0}",
        ),
        (
            "range_beside_shared",
            vec![
                Type::UIntRange(3),
                refined(Type::UIntRange(4), &[&p]),
                refined(int(), &[&nonnegative, &q]),
            ],
            "{Int | __elem != 13 and __elem < 4 or __elem != 14 or __elem < 3, __elem >= 0}",
        ),
        (
            "widened_join",
            vec![
                refined(int(), &[&q]),
                Type::UIntRange(3),
                refined(Type::UIntRange(4), &[&p]),
            ],
            "{Int | __elem != 13 and __elem < 4 and __elem >= 0 or __elem != 14 \
             or __elem < 3 and __elem >= 0}",
        ),
        (
            "absorbed_bound",
            vec![
                refined(int(), &[&c, &u, &x]),
                refined(int(), &[&c, &u, &y]),
                refined(int(), &[&c, &u_x_z]),
            ],
            "{Int | __elem != 10 or __elem != 11, __elem != 15, __elem == 1 or __elem == 2}",
        ),
        (
            "or_alone",
            vec![
                refined(int(), &[&u]),
                refined(int(), &[&x]),
                refined(int(), &[&u, &y]),
            ],
            "{Int | __elem == 1 or __elem == 2 or __elem != 10}",
        ),
    ]);
}

/// A join reads each bound's `or`s as alternatives and drops an alternative that requires
/// `__elem` to equal two different literals: `pinned_apart` keeps only `__elem == 2` of the first
/// bound's four, and in `every_disjunct_pinned_apart` no alternative of either bound survives
/// beside the shared `__elem == 3`.
#[test]
fn a_join_drops_alternatives_pinning_two_literals() {
    use cambra::ccl::{CompareKind, LogicKind};
    let int = || Type::Base(BaseType::Int);
    let equal = |k| elem_compare(CompareKind::Equals, k);
    let either = |a, b| predicate(logic(equal(a), LogicKind::Or, equal(b)));
    assert_joins(vec![
        (
            "pinned_apart",
            vec![
                refined(int(), &[&either(1, 2), &either(2, 3)]),
                refined(int(), &[&predicate(equal(5))]),
            ],
            "{Int | __elem == 2 or __elem == 5}",
        ),
        (
            "every_disjunct_pinned_apart",
            vec![
                refined(int(), &[&predicate(equal(3)), &either(1, 2)]),
                refined(int(), &[&predicate(equal(3)), &predicate(equal(4))]),
            ],
            "{Int | __elem == 3, false}",
        ),
    ]);
}

/// Every permutation of `0..n`, in lexicographic order.
fn permutations(n: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut cur: Vec<usize> = (0..n).collect();
    loop {
        out.push(cur.clone());
        // Next lexicographic permutation.
        let Some(i) = (0..n.saturating_sub(1))
            .rev()
            .find(|&i| cur[i] < cur[i + 1])
        else {
            return out;
        };
        let j = (i + 1..n)
            .rev()
            .find(|&j| cur[j] > cur[i])
            .expect("a larger successor exists");
        cur.swap(i, j);
        cur[i + 1..].reverse();
    }
}

#[test]
fn solving_is_independent_of_constraint_arrival_order() {
    let solver = &mut Solver::new();
    let seed: u64 = env_or("CAMBRA_FUZZ_SEED", 0xD1CE);
    let n: usize = env_or("CAMBRA_FUZZ_N", 2000);

    let mut rng = Rng::new(seed);
    let mut mismatches = Vec::new();
    for case in 0..n {
        // Specs are regenerated from the same sub-seed per permutation run: a
        // kind variable carries its pin in an `Rc<RefCell<_>>`, so a cloned spec
        // would leak one run's pins into the next.
        let case_seed = rng.next();
        let build = |solver: &mut Solver| {
            let mut r = Rng::new(case_seed);
            let nvars = 1 + r.below(3) as usize;
            let specs = gen_specs(&mut r, solver, nvars);
            (nvars, specs)
        };
        let (nvars, specs) = build(solver);
        let baseline = run(solver, nvars, &specs, &(0..specs.len()).collect::<Vec<_>>());
        for _ in 0..8 {
            let (nvars, specs) = build(solver);
            let order = shuffle(&mut rng, specs.len());
            let outcome = run(solver, nvars, &specs, &order);
            if outcome != baseline {
                mismatches.push(format!(
                    "case {case}: order {order:?} diverges\n  specs = {specs:?}\n  \
                     baseline = {baseline}\n  permuted = {outcome}"
                ));
                break;
            }
        }
    }
    eprintln!(
        "constraint order fuzz: {n} constraint sets (seed {seed}), 8 permutations each, \
         {} order-dependent",
        mismatches.len()
    );
    assert!(
        mismatches.is_empty(),
        "{} order-dependent outcomes (first 3):\n{}",
        mismatches.len(),
        mismatches[..mismatches.len().min(3)].join("\n\n")
    );
}
