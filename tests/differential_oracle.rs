//! Differential tests for five solver operations against the Lean model.
//!
//! Operation tags, execution and replay are specified in `formal/README.md`,
//! "The differential oracles" and "Running it". Encoder exclusions are specified in
//! `formal/design.md`, "The differential oracles".
//!
//! Each driver compares generated cases and checks the returned verdict count.
//! [`oracle_or_skip`] permits a missing binary locally but rejects it under CI.
//! All five drivers reject unexpected encoding gaps rather than omitting cases or steps.

use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};
use std::rc::Rc;

mod type_gen;

use cambra::ccl::infer::solver::coalesce::coalesce_position;
use cambra::ccl::infer::solver::compact::{
    AtomKey, CompactType, CompactTypeKind, KindPin, TupleWidth, compact_type,
};
use cambra::ccl::infer::solver::constrain::{AskedBinder, EntailmentAsked, admits_resolved};
use cambra::ccl::infer::solver::smt::NoScope;
use cambra::ccl::infer::solver::{
    Closed, CoalesceError, ConstrainCache, Solver, constrain_subtype,
};
use cambra::ccl::subst::weaken_pi_binders_to_compare;
use cambra::ccl::{
    ArithmeticKind, BaseType, BinOpKind, CompareKind, FieldKey, FunKind, Lit, LogicKind, Name,
    Openness, ProjKey, Refinement, Type, TypeKind, TypedExpr, TypedExprNode, UnaryOpKind,
    ccl_utils,
};
use type_gen::{Fragment, Rng, edit, env_or, gen_leaf, gen_pred, gen_ty, maybe_kind_var};

/// `__elem == <name>` — the dependent-refinement predicate shape, aimed at
/// a specific Pi binder.
fn dep_pred(name: &str) -> Rc<TypedExpr> {
    Rc::new(TypedExpr::binop(
        TypedExpr::var(Name::elem()),
        BinOpKind::Compare(CompareKind::Equals),
        TypedExpr::var(Name::raw(name)),
    ))
}

/// A predicate the SMT solver decides: comparisons of the element, or of the element plus a small
/// literal, with a small literal, under `not`, `and` and `or`. The solver proves almost no
/// entailment between `gen_pred`'s predicates, so these supply the proofs `formal/Main.lean` checks
/// against the theory of evaluation.
fn int_pred(rng: &mut Rng, depth: u32) -> TypedExpr {
    let lit = |rng: &mut Rng| TypedExpr::lit(Lit::int(rng.below(6) as i64 - 1));
    if depth == 0 || rng.chance(1, 2) {
        let compare = [
            CompareKind::Equals,
            CompareKind::NotEquals,
            CompareKind::Less,
            CompareKind::LessOrEq,
            CompareKind::Greater,
            CompareKind::GreaterOrEq,
        ][rng.below(6) as usize];
        let elem = TypedExpr::var(Name::elem());
        let left = if rng.chance(1, 4) {
            TypedExpr::binop(elem, BinOpKind::Arithmetic(ArithmeticKind::Add), lit(rng))
        } else {
            elem
        };
        return TypedExpr::binop(left, BinOpKind::Compare(compare), lit(rng));
    }
    match rng.below(3) {
        0 => TypedExpr::unary(UnaryOpKind::Not, int_pred(rng, depth - 1)),
        n => TypedExpr::binop(
            int_pred(rng, depth - 1),
            BinOpKind::BoolLogic(if n == 1 {
                LogicKind::And
            } else {
                LogicKind::Or
            }),
            int_pred(rng, depth - 1),
        ),
    }
}

/// An integer base pair for [`int_pred`]. `Int` or a range above a narrower range puts the
/// narrower range's bound on the pair as a demand.
fn int_base_pair(rng: &mut Rng) -> (Type, Type) {
    let range = |rng: &mut Rng| Type::UIntRange(1 + rng.below(4));
    let int = Type::Base(BaseType::Int);
    match rng.below(4) {
        0 => (int.clone(), int),
        1 => (int, range(rng)),
        2 => (range(rng), int),
        _ => (range(rng), range(rng)),
    }
}

/// Generate a **correlated** pair: both sides are built together, usually
/// emitting identical nodes and occasionally diverging in exactly one aspect
/// (a leaf, a kind, a binder name, a predicate, a width). Deep near-misses
/// are where subtle rule divergence hides — top-level edits never reach a
/// nested Pi correspondence or a refinement two constructors down.
fn gen_pair(rng: &mut Rng, depth: u32) -> (Type, Type) {
    if rng.chance(1, 8) {
        return (
            gen_ty(rng, depth, Fragment::Modelled),
            gen_ty(rng, depth, Fragment::Modelled),
        );
    }
    if depth == 0 || rng.chance(1, 3) {
        let l = gen_leaf(rng);
        let r = if rng.chance(1, 4) {
            gen_leaf(rng)
        } else {
            l.clone()
        };
        return (l, r);
    }
    match rng.below(5) {
        0 => {
            let kl = if rng.chance(1, 2) {
                FunKind::Data(None)
            } else {
                FunKind::Compute
            };
            let kr = if rng.chance(1, 6) {
                match kl {
                    FunKind::Data(..) => FunKind::Compute,
                    _ => FunKind::Data(None),
                }
            } else {
                kl.clone()
            };
            let (dl, dr) = gen_pair(rng, depth - 1);
            let binder = |rng: &mut Rng| match rng.below(3) {
                0 => None,
                1 => Some("x"),
                _ => Some("y"),
            };
            let nl = binder(rng);
            let nr = if rng.chance(1, 4) { binder(rng) } else { nl };
            let (mut cl, mut cr) = gen_pair(rng, depth - 1);
            // Dependent refinements referencing each side's *own* binder:
            // structurally α-equivalent, so they must match through the
            // rename correspondence — unless we deliberately misaim one.
            if rng.chance(1, 2) {
                if let Some(bl) = nl {
                    cl = Type::refined_one(cl, Refinement::born(dep_pred(bl)));
                }
                if let Some(br) = nr {
                    let target = if rng.chance(1, 5) { "z" } else { br };
                    cr = Type::refined_one(cr, Refinement::born(dep_pred(target)));
                }
            }
            let fun = |n: Option<&str>, k: FunKind, d: Type, c: Type| Type::Fun {
                binder: n.map(Name::raw).into(),
                fun_kind: k,
                domain: Box::new(d),
                codomain: Box::new(c),
                capabilities: cambra::ccl::capabilities::Capabilities::none(),
            };
            (fun(nl, kl, dl, cl), fun(nr, kr, dr, cr))
        }
        1 => {
            let len_l = rng.below(3) as usize;
            let len_r = if rng.chance(1, 4) {
                rng.below(3) as usize
            } else {
                len_l
            };
            let mut ls = Vec::new();
            let mut rs = Vec::new();
            for i in 0..len_l.max(len_r) {
                let (l, r) = gen_pair(rng, depth - 1);
                if i < len_l {
                    ls.push(l);
                }
                if i < len_r {
                    rs.push(r);
                }
            }
            // Either side may be open, so every tuple arm of `constrain_go` is reached: two
            // closed widths, a closed tuple under an open one, two open ones, and an open one
            // under a closed one, which no width admits.
            let wrap = |rng: &mut Rng, ts: Vec<Type>| {
                if !ts.is_empty() && rng.chance(1, 3) {
                    Type::OpenTuple(ts)
                } else {
                    Type::Tuple(ts)
                }
            };
            (wrap(rng, ls), wrap(rng, rs))
        }
        2 => {
            let mut ls = Vec::new();
            let mut rs = Vec::new();
            for key in ["a", "b", "c"] {
                let in_l = rng.chance(1, 2);
                let in_r = if rng.chance(1, 6) { !in_l } else { in_l };
                let (l, r) = gen_pair(rng, depth - 1);
                if in_l {
                    ls.push((key.into(), l));
                }
                if in_r {
                    rs.push((key.into(), r));
                }
            }
            (Type::Record(ls), Type::Record(rs))
        }
        3 => {
            let mut ls = Vec::new();
            let mut rs = Vec::new();
            for key in ["t0", "t1"] {
                let in_l = rng.chance(1, 2);
                let in_r = if rng.chance(1, 6) { !in_l } else { in_l };
                let (l, r) = gen_pair(rng, depth - 1);
                if in_l {
                    ls.push((FieldKey::Name(key.into()), l));
                }
                if in_r {
                    rs.push((FieldKey::Name(key.into()), r));
                }
            }
            (
                Type::Variant(ls, Openness::Closed),
                Type::Variant(rs, Openness::Closed),
            )
        }
        _ if rng.chance(1, 2) => {
            let (mut l, mut r) = int_base_pair(rng);
            let pl = Rc::new(int_pred(rng, 2));
            let pr = if rng.chance(1, 3) {
                Rc::clone(&pl)
            } else {
                Rc::new(int_pred(rng, 2))
            };
            if rng.chance(3, 4) {
                l = Type::refined_one(l, Refinement::born(pl));
            }
            if rng.chance(3, 4) {
                r = Type::refined_one(r, Refinement::born(pr));
            }
            if rng.chance(1, 4) {
                l = Type::refined_one(l, Refinement::born(Rc::new(int_pred(rng, 1))));
            }
            (l, r)
        }
        _ => {
            let (bl, br) = gen_pair(rng, depth - 1);
            let pl = gen_pred(rng);
            let pr = if rng.chance(1, 4) {
                gen_pred(rng)
            } else {
                Rc::clone(&pl)
            };
            let mut l = Type::refined_one(bl, Refinement::born(pl));
            let mut r = Type::refined_one(br, Refinement::born(pr));
            // Occasionally give one side an extra layer — width on the
            // refinement *set*.
            if rng.chance(1, 4) {
                l = Type::refined_one(l, Refinement::born(gen_pred(rng)));
            }
            if rng.chance(1, 6) {
                r = Type::refined_one(r, Refinement::born(gen_pred(rng)));
            }
            (l, r)
        }
    }
}

/// A product of tuples and records, at most `depth` deep, whose leaves are mostly `Int`: the
/// shape a refinement reads through `.𝑘` and field names.
fn gen_product(rng: &mut Rng, depth: u32) -> Type {
    let part = |rng: &mut Rng| {
        if depth > 1 && rng.chance(1, 3) {
            gen_product(rng, depth - 1)
        } else if rng.chance(3, 4) {
            Type::Base(BaseType::Int)
        } else {
            gen_leaf(rng)
        }
    };
    if rng.chance(1, 2) {
        Type::Tuple((0..1 + rng.below(3)).map(|_| part(rng)).collect())
    } else {
        let mut fields = Vec::new();
        for key in ["a", "b", "c"] {
            if fields.is_empty() || rng.chance(1, 2) {
                fields.push((key.into(), part(rng)));
            }
        }
        Type::Record(fields)
    }
}

/// The paths from `t`'s root to each of its leaves, through tuple positions and record fields.
fn leaf_paths(t: &Type, prefix: &mut Vec<ProjKey>, out: &mut Vec<Vec<ProjKey>>) {
    match t {
        Type::Tuple(ts) => {
            for (i, t) in ts.iter().enumerate() {
                prefix.push(ProjKey::Index(i));
                leaf_paths(t, prefix, out);
                prefix.pop();
            }
        }
        Type::Record(fs) => {
            for (name, t) in fs {
                prefix.push(ProjKey::Field(name.clone()));
                leaf_paths(t, prefix, out);
                prefix.pop();
            }
        }
        _ => out.push(prefix.clone()),
    }
}

/// `t` with `f` applied to the part at `path`.
fn at_path(t: &Type, path: &[ProjKey], f: &dyn Fn(&Type) -> Type) -> Type {
    let Some((key, rest)) = path.split_first() else {
        return f(t);
    };
    match (t, key) {
        (Type::Tuple(ts), ProjKey::Index(i)) => Type::Tuple(
            ts.iter()
                .enumerate()
                .map(|(j, c)| {
                    if j == *i {
                        at_path(c, rest, f)
                    } else {
                        c.clone()
                    }
                })
                .collect(),
        ),
        (Type::Record(fs), ProjKey::Field(name)) => Type::Record(
            fs.iter()
                .map(|(n, c)| {
                    let c = if n == name {
                        at_path(c, rest, f)
                    } else {
                        c.clone()
                    };
                    (n.clone(), c)
                })
                .collect(),
        ),
        _ => unreachable!("a path `leaf_paths` produced"),
    }
}

/// `__elem` read through `path`: `__elem ▷ .𝑘₀ ▷ .𝑘₁ …`.
fn elem_at(path: &[ProjKey]) -> TypedExpr {
    path.iter().fold(TypedExpr::var(Name::elem()), |e, key| {
        let proj = match key {
            ProjKey::Index(i) => TypedExpr::proj_index(*i),
            ProjKey::Field(name) => TypedExpr::proj_field(name.clone()),
        };
        TypedExpr::apply(e, proj)
    })
}

/// A comparison of `subject` with a literal or a free binder, chosen by `shape`.
fn compare_subject(subject: TypedExpr, shape: (u64, i64)) -> Rc<TypedExpr> {
    let (kind, rhs) = match shape.0 {
        0 => (CompareKind::Equals, TypedExpr::lit(Lit::int(shape.1))),
        1 => (CompareKind::Less, TypedExpr::lit(Lit::int(shape.1))),
        2 => (CompareKind::GreaterOrEq, TypedExpr::lit(Lit::int(shape.1))),
        _ => (CompareKind::Equals, TypedExpr::var(Name::raw("x"))),
    };
    Rc::new(TypedExpr::binop(subject, BinOpKind::Compare(kind), rhs))
}

/// A pair of one product refined in two places that read the same values: a predicate written
/// at one part of the product, and the same predicate written at another part on the path to it,
/// reading through the rest of the path. A refinement of a product reads its positions and
/// fields, so the two are one type unless the pair is a near miss. The other form is a range
/// leaf against an `Int` leaf whose bounds the product's root states.
fn gen_path_pair(rng: &mut Rng) -> (Type, Type) {
    let skeleton = gen_product(rng, 3);
    let mut paths = Vec::new();
    leaf_paths(&skeleton, &mut Vec::new(), &mut paths);
    let path = paths[rng.below(paths.len() as u64) as usize].clone();
    // Inference admits a comparison of the leaf at `path` with an integer only where the leaf is
    // an `Int` or a range, so any other leaf there becomes `Int` (`formal/design.md`, "The
    // differential oracles").
    let skeleton = at_path(&skeleton, &path, &|t| match t {
        Type::UIntRange(_) => t.clone(),
        _ => Type::Base(BaseType::Int),
    });
    let (a, b) = if rng.chance(2, 3) {
        // Where along the path each side writes the predicate: `k` keys in, reading the rest.
        let ka = rng.below(path.len() as u64 + 1) as usize;
        let kb = rng.below(path.len() as u64 + 1) as usize;
        let shape = (rng.below(4), rng.below(3) as i64);
        let near_miss = rng.chance(1, 4);
        let written = |k: usize, shape: (u64, i64)| {
            let p = compare_subject(elem_at(&path[k..]), shape);
            at_path(&skeleton, &path[..k], &|t| {
                Type::refined_one(t.clone(), Refinement::born(Rc::clone(&p)))
            })
        };
        let other = if near_miss {
            (shape.0, shape.1 + 1)
        } else {
            shape
        };
        (written(ka, shape), written(kb, other))
    } else {
        let n = 2 + rng.below(3);
        let ranged = at_path(&skeleton, &path, &|_| Type::UIntRange(n));
        let bounded = Type::Refinement(
            Box::new(at_path(&skeleton, &path, &|_| Type::Base(BaseType::Int))),
            [
                Refinement::born(compare_subject(elem_at(&path), (2, 0))),
                Refinement::born(compare_subject(elem_at(&path), (1, n as i64))),
            ]
            .into_iter()
            .collect(),
        );
        (ranged, bounded)
    };
    if rng.chance(1, 2) { (a, b) } else { (b, a) }
}

/// The ways a pair's side states one relation between a tuple's positions.
#[derive(Clone, Copy)]
enum Stated {
    /// A dependent tuple: the later component compares itself with the earlier one by name.
    Component,
    /// A plain tuple refined at its root, comparing the two positions through `.𝑘`.
    Root,
    /// The plain tuple, unrefined.
    Neither,
}

/// A pair of tuples that state a relation between two positions in one of three ways
/// ([`Stated`]). A dependent tuple's component reads the earlier positions as the tuple's root
/// does, so the two stated forms are one type unless the pair is a near miss. The later position
/// is sometimes itself a pair whose second position carries the relation, and some pairs sit in a
/// function's codomain, where the relation may read the function's binder `x` instead.
fn gen_dep_pair(rng: &mut Rng) -> (Type, Type) {
    let width = 2 + rng.below(2) as usize;
    let names = ["a", "b", "c"];
    let leaf = |rng: &mut Rng| {
        if rng.chance(1, 4) {
            Type::UIntRange(2 + rng.below(2))
        } else {
            Type::Base(BaseType::Int)
        }
    };
    let bases: Vec<Type> = (0..width).map(|_| leaf(rng)).collect();
    let later = 1 + rng.below(width as u64 - 1) as usize;
    let earlier = rng.below(later as u64) as usize;
    let nested = rng.chance(1, 4);
    let in_codomain = rng.chance(1, 4);
    let reads_binder = in_codomain && rng.chance(1, 3);
    let kinds = [
        CompareKind::Equals,
        CompareKind::Less,
        CompareKind::GreaterOrEq,
    ];
    let i = rng.below(3) as usize;
    let kind = kinds[i];
    let missed = kinds[(i + 1 + rng.below(2) as usize) % 3];
    let side = |stated: Stated, kind: CompareKind| -> Type {
        let compared = |subject: TypedExpr, other: TypedExpr| {
            Refinement::born(Rc::new(TypedExpr::binop(
                subject,
                BinOpKind::Compare(kind),
                other,
            )))
        };
        let at_later = |t: Type| {
            if nested {
                Type::Tuple(vec![Type::Base(BaseType::Int), t])
            } else {
                t
            }
        };
        let plain = |later_part: Type| -> Vec<Type> {
            let mut parts = bases.clone();
            parts[later] = at_later(later_part);
            parts
        };
        match stated {
            Stated::Component => {
                let other =
                    TypedExpr::var(Name::raw(if reads_binder { "x" } else { names[earlier] }));
                let refined = Type::refined_one(
                    bases[later].clone(),
                    compared(TypedExpr::var(Name::elem()), other),
                );
                Type::dep_tuple(
                    plain(refined)
                        .into_iter()
                        .enumerate()
                        .map(|(k, t)| (Some(Name::raw(names[k])), t))
                        .collect(),
                )
            }
            Stated::Root => {
                let mut path = vec![ProjKey::Index(later)];
                if nested {
                    path.push(ProjKey::Index(1));
                }
                let other = if reads_binder {
                    TypedExpr::var(Name::raw("x"))
                } else {
                    elem_at(&[ProjKey::Index(earlier)])
                };
                Type::refined_one(
                    Type::Tuple(plain(bases[later].clone())),
                    compared(elem_at(&path), other),
                )
            }
            Stated::Neither => Type::Tuple(plain(bases[later].clone())),
        }
    };
    let stated = |rng: &mut Rng| match rng.below(5) {
        0 | 1 => Stated::Component,
        2 | 3 => Stated::Root,
        _ => Stated::Neither,
    };
    let lhs = side(stated(rng), kind);
    let rhs = side(stated(rng), if rng.chance(1, 4) { missed } else { kind });
    let wrap = |codomain: Type| {
        if in_codomain {
            Type::Fun {
                binder: Some(Name::raw("x")).into(),
                fun_kind: FunKind::Compute,
                domain: Box::new(Type::Base(BaseType::Int)),
                codomain: Box::new(codomain),
                capabilities: cambra::ccl::capabilities::Capabilities::none(),
            }
        } else {
            codomain
        }
    };
    (wrap(lhs), wrap(rhs))
}

/// Where a recorded question's predicate or type is read: under its context, innermost first, and
/// `depth` binders of the type being serialized ([`asked_json`]).
///
/// The Rust numbers a binder reference by the function binders between it and its binder. A plain
/// tuple's positions read the binders around the tuple as the tuple does, and so do a dependent
/// tuple's components once opened at names (`components_at_names`). The model also counts each
/// earlier position of a tuple an alias crosses (`formal/design.md`, "Binder contexts"), and a
/// root crosses none. A dependent tuple's component read by name is read at its alias's index.
#[derive(Clone, Copy)]
struct Reading<'c> {
    context: &'c [AskedBinder],
    depth: u32,
}

impl<'c> Reading<'c> {
    /// Outside every context: each reference keeps its index.
    const TOP: Reading<'static> = Reading {
        context: &[],
        depth: 0,
    };

    fn in_context(context: &'c [AskedBinder]) -> Self {
        Reading { context, depth: 0 }
    }

    /// Read `by` binders further in.
    fn under(self, by: u32) -> Self {
        Reading {
            depth: self.depth + by,
            ..self
        }
    }

    /// The model's index for the Rust's `PiBound(r)`.
    fn index(self, r: u32) -> u32 {
        let Some(mut left) = r.checked_sub(self.depth) else {
            return r;
        };
        let mut index = self.depth;
        for entry in self.context {
            match entry {
                AskedBinder::Dom(..) if left == 0 => return index,
                AskedBinder::Dom(..) => {
                    left -= 1;
                    index += 1;
                }
                AskedBinder::Alias(..) => index += 1,
                AskedBinder::Root(_) => {}
            }
        }
        index + left
    }

    /// The model's index for a name a context entry binds.
    fn named(self, name: &Name) -> Option<u32> {
        let mut index = self.depth;
        for entry in self.context {
            match entry {
                AskedBinder::Alias(_, Some(n)) if n == name => return Some(index),
                AskedBinder::Dom(..) | AskedBinder::Alias(..) => index += 1,
                AskedBinder::Root(_) => {}
            }
        }
        None
    }
}

/// Serialize a predicate into the model's `Predicate` wire schema. `None` means
/// "outside the modeled vocabulary" — the case is refused rather than
/// serialized wrongly (the generator never produces such a predicate, so a
/// `None` here is a harness bug).
/// A free reference's wire spelling, carrying exactly what `Name`'s equality
/// carries: the `uid` for a `Unique` or a `Synthetic`, the string for a `Raw`,
/// the canonical spelling for a `Reserved` one. The model compares these
/// strings structurally, so anything the spelling drops is a distinction the
/// comparison loses — `field_key` and `Display` both keep only the display
/// spelling, which conflates two independently-uniquified binders that render
/// alike. The `base` and the stem ride along for a readable failure message and
/// carry no identity; both are source-shaped, so neither can break the JSON
/// string this lands in.
fn name_identity(n: &Name) -> String {
    match n {
        Name::Unique { base, uid, .. } => format!("u{uid:?}:{base}"),
        Name::Synthetic { kind, uid } => format!("s{uid:?}:{}", kind.stem()),
        _ => n.field_key().to_string(),
    }
}

/// Serialize a refinement predicate into the model's `Predicate` schema.
///
/// `scope` holds the binders the predicate has introduced, innermost last. A
/// reference resolving into it becomes a `boundVar` index; anything else is a
/// reference to a binder *outside* the predicate and keeps its identity. That
/// split is `eq_term_modulo_ty_slots`'s rule — an interior binder compares by
/// position, an exterior one by identity — moved from comparison time to encode
/// time, which is what lets the model's structural `Predicate` equality mean the same
/// relation. Innermost-first lookup mirrors the `rposition` that makes shadowing
/// right there.
///
/// A free reference is spelled by `name_identity`, which carries what `Name`'s
/// own equality carries.
fn pred_json(e: &TypedExpr, scope: &mut Vec<Name>) -> Option<String> {
    pred_json_in(e, scope, Reading::TOP)
}

/// [`pred_json`] read at `at`: each binder reference outside the predicate is numbered as the
/// model numbers it there ([`Reading`]).
fn pred_json_in(e: &TypedExpr, scope: &mut Vec<Name>, at: Reading) -> Option<String> {
    match &e.node {
        TypedExprNode::Var(n) if *n == Name::elem() => Some(r#"{"k":"elem"}"#.to_string()),
        // The index alone: the reference's spelling hint is display metadata the
        // oracle must not see, since identity ignores it (`PiRef`). The model's binders take
        // one parameter, so a read of a parameter list's parameter is outside it.
        TypedExprNode::Var(Name::PiBound(r)) if r.component.is_none() => {
            Some(format!(r#"{{"k":"piBound","i":{}}}"#, at.index(r.index)))
        }
        TypedExprNode::Var(Name::PiBound(_)) => None,
        TypedExprNode::Var(n) => Some(match scope.iter().rposition(|b| b == n) {
            Some(i) => format!(r#"{{"k":"boundVar","i":{}}}"#, scope.len() - 1 - i),
            None => match at.named(n) {
                Some(i) => format!(r#"{{"k":"piBound","i":{i}}}"#),
                None => format!(r#"{{"k":"var","x":"{}"}}"#, name_identity(n)),
            },
        }),
        // A cast's target contributes only its domain's refinement *predicates*
        // (`cast_target_refinement`), which is all `eq_term_modulo_ty_slots`
        // reads of it — the target's base types are skipped there and absent
        // from the model. The set is emitted in a canonical order because
        // `Predicate`'s structural equality compares the list positionally while the
        // Rust compares a `RefinementSet`; sorting by the encoded form is what
        // makes the two agree, and it is the same move `ccl::application_order`
        // makes for the same reason. Encoded under the enclosing `scope`, since
        // a target predicate may reference a binder the outer predicate
        // introduced.
        TypedExprNode::Cast { value, target } => {
            let mut refs: Vec<String> = match ccl_utils::cast_target_refinement(target) {
                Some(set) => set
                    .iter()
                    .map(|r| pred_json_in(&r.predicate, scope, at))
                    .collect::<Option<Vec<_>>>()?,
                None => Vec::new(),
            };
            refs.sort();
            Some(format!(
                r#"{{"k":"cast","v":{},"refs":[{}]}}"#,
                pred_json_in(value, scope, at)?,
                refs.join(",")
            ))
        }
        // The model's lambda binds one parameter.
        TypedExprNode::Lambda { params, body } => {
            let [param] = params.as_slice() else {
                return None;
            };
            scope.push(param.name.clone());
            let body = pred_json_in(body, scope, at);
            scope.pop();
            Some(format!(r#"{{"k":"lam","body":{}}}"#, body?))
        }
        TypedExprNode::Lit(Lit::Int(n)) => Some(format!(r#"{{"k":"litInt","n":{n}}}"#)),
        TypedExprNode::Lit(Lit::Bool(b)) => Some(format!(r#"{{"k":"litBool","b":{b}}}"#)),
        TypedExprNode::Lit(Lit::String(s)) => Some(format!(r#"{{"k":"litStr","s":"{s}"}}"#)),
        TypedExprNode::Lit(Lit::Unit) => Some(r#"{"k":"litUnit"}"#.to_string()),
        // `and` and `or` are the two connectives the model reads (`Predicate.holds`); they are
        // the two the join's structural entailment reads (`clauses_of`). Every other operation
        // is an atom on both sides, compared by its spelling. The operations the model evaluates
        // (`Predicate.evalIn`) are spelled as it spells them, and every other one by its `Debug`
        // form, which keeps each `^` sibling an atom of its own. Of these, `lt`, `ge` and `gt` are
        // the comparisons the model reads at an integer (`Predicate.boundAt`) and builds a widened
        // range's bound from (`rangeBound`, mirroring `range_bound`), and `eq` is the one the
        // model reads `__elem == 𝑙` from (`Predicate.elemEquals`, mirroring `elem_equals`).
        TypedExprNode::BinOp {
            left, op, right, ..
        } => {
            let op = match op {
                BinOpKind::BoolLogic(LogicKind::And) => "and".to_string(),
                BinOpKind::BoolLogic(LogicKind::Or) => "or".to_string(),
                BinOpKind::Compare(CompareKind::Equals) => "eq".to_string(),
                BinOpKind::Compare(CompareKind::NotEquals) => "ne".to_string(),
                BinOpKind::Compare(CompareKind::Less) => "lt".to_string(),
                BinOpKind::Compare(CompareKind::LessOrEq) => "le".to_string(),
                BinOpKind::Compare(CompareKind::Greater) => "gt".to_string(),
                BinOpKind::Compare(CompareKind::GreaterOrEq) => "ge".to_string(),
                BinOpKind::Arithmetic(ArithmeticKind::Add) => "add".to_string(),
                BinOpKind::Arithmetic(ArithmeticKind::Sub) => "sub".to_string(),
                BinOpKind::Arithmetic(ArithmeticKind::Mul) => "mul".to_string(),
                op => format!("{op:?}"),
            };
            Some(format!(
                r#"{{"k":"binop","op":"{op}","a":{},"b":{}}}"#,
                pred_json_in(left, scope, at)?,
                pred_json_in(right, scope, at)?
            ))
        }
        // `not` and `neg` are spelled as the model spells the operations it reads
        // (`Predicate.holds`, `Predicate.evalRead`); every other operation is an atom compared by
        // its spelling.
        TypedExprNode::UnaryOp(op, inner, _) => {
            let op = match op {
                UnaryOpKind::Not => "not".to_string(),
                UnaryOpKind::Neg => "neg".to_string(),
                op => format!("{op:?}"),
            };
            Some(format!(
                r#"{{"k":"unop","op":"{op}","a":{}}}"#,
                pred_json_in(inner, scope, at)?
            ))
        }
        // Field and index access is an `Apply` of a `Proj` morphism, and the
        // model carries it as one node (`Predicate.proj`); a general `Apply` is
        // `Predicate.app`. Splitting on the function's shape is what keeps the two
        // apart, so the wire form matches the constructor the model compares.
        TypedExprNode::Apply { function, argument } => match &function.node {
            TypedExprNode::Proj(key) => Some(format!(
                r#"{{"k":"proj","a":{},"key":{}}}"#,
                pred_json_in(argument, scope, at)?,
                key_json(&proj_field_key(key))
            )),
            _ => Some(format!(
                r#"{{"k":"app","f":{},"a":{}}}"#,
                pred_json_in(function, scope, at)?,
                pred_json_in(argument, scope, at)?
            )),
        },
        _ => None,
    }
}

/// A projection key as the `FieldKey` the model's `Predicate.proj` carries — one
/// wire form for keys, so `key_json` stays the single encoder.
fn proj_field_key(k: &ProjKey) -> FieldKey {
    match k {
        ProjKey::Field(f) => FieldKey::Name(f.clone()),
        ProjKey::Index(i) => FieldKey::Index(*i),
    }
}

fn base_json(b: &BaseType) -> &'static str {
    b.keyword()
}

fn key_json(k: &FieldKey) -> String {
    match k {
        FieldKey::Index(n) => format!(r#"{{"k":"idx","n":{n}}}"#),
        FieldKey::Name(s) => format!(r#"{{"k":"name","s":"{s}"}}"#),
    }
}

/// Close every function of a generated type bottom-up: each named binder's
/// free references in its codomain become indices, which is the concrete
/// (closed) fragment the model states `Subtyping` over — a constructed `Type::Fun`
/// never carries a free name for its own binder. The generators build
/// name-based dependent shapes (the solver's mid-solve form) because that is
/// the natural way to write them; this normalizes each case into the form
/// both the solver's construction sites and the model's grammar mean.
fn close_all(solver: &mut Solver, ty: &Type) -> Type {
    use cambra::ccl::subst::close_pi_binder;
    match ty {
        Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            capabilities,
        } => {
            let domain = close_all(solver, domain);
            let codomain = close_all(solver, codomain);
            let codomain = match binder.whole() {
                Some(b) => close_pi_binder(solver, b, &codomain, cambra::ccl::Ids::Fresh),
                None => codomain,
            };
            Type::Fun {
                binder: binder.clone(),
                fun_kind: fun_kind.clone(),
                domain: Box::new(domain),
                codomain: Box::new(codomain),
                capabilities: capabilities.clone(),
            }
        }
        Type::Refinement(base, r) => Type::Refinement(Box::new(close_all(solver, base)), r.clone()),
        Type::Tuple(ts) => Type::Tuple(ts.iter().map(|t| close_all(solver, t)).collect()),
        Type::OpenTuple(ts) => Type::OpenTuple(ts.iter().map(|t| close_all(solver, t)).collect()),
        Type::DepTuple(cs) => Type::DepTuple(
            cs.iter()
                .map(|(n, t)| (n.clone(), close_all(solver, t)))
                .collect(),
        ),
        Type::Record(fs) => Type::Record(
            fs.iter()
                .map(|(n, t)| (n.clone(), close_all(solver, t)))
                .collect(),
        ),
        Type::Variant(tags, openness) => Type::Variant(
            tags.iter()
                .map(|(k, t)| (k.clone(), close_all(solver, t)))
                .collect(),
            *openness,
        ),
        other => other.clone(),
    }
}

/// Serialize a `Type` into the model's `Ty` wire schema; `None` for anything
/// outside the concrete fragment.
fn ty_json(t: &Type) -> Option<String> {
    ty_json_in(t, Reading::TOP)
}

/// [`ty_json`] read at `at` ([`Reading`]).
fn ty_json_in(t: &Type, at: Reading) -> Option<String> {
    Some(match t {
        Type::Base(b) => format!(r#"{{"k":"base","base":"{}"}}"#, base_json(b)),
        Type::UIntRange(n) => format!(r#"{{"k":"uintRange","n":{n}}}"#),
        Type::DataSource(s) => format!(r#"{{"k":"dataSource","name":"{s}"}}"#),
        // The model's one commit domain is the default realm's.
        Type::Txn(realm) if realm.is_default_realm() => r#"{"k":"txn"}"#.to_string(),
        Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            capabilities: _,
        } => {
            // The model has no components binder.
            let binder = match binder {
                cambra::ccl::FunBinder::None => "null".to_string(),
                cambra::ccl::FunBinder::Whole(Name::Raw(s)) => format!(r#""{s}""#),
                _ => return None,
            };
            let kind = match fun_kind {
                FunKind::Compute => "compute",
                FunKind::Data(None) => "data",
                // A slot carrying binders is a dependent sum, and the model's `Ty` has no
                // sum — so it is outside the concrete fragment, like a kind variable.
                FunKind::Data(Some(_)) | FunKind::Var(_) => return None,
            };
            format!(
                r#"{{"k":"fn","binder":{binder},"kind":"{kind}","dom":{},"cod":{}}}"#,
                ty_json_in(domain, at)?,
                ty_json_in(codomain, at.under(1))?
            )
        }
        Type::Tuple(_) | Type::OpenTuple(_) | Type::DepTuple(_)
            if cast_reads_earlier_position(t, 0) =>
        {
            return None;
        }
        // The model numbers every tuple's positions as a dependent tuple's components: position
        // `𝑘` sits under the `𝑘` positions before it (`Loc.telescope`). A plain tuple's positions
        // read the binders around the tuple where the tuple is, so each is raised past the
        // positions before it.
        Type::Tuple(ts) => format!(
            r#"{{"k":"tuple","ts":[{}]}}"#,
            raised_positions_json(ts, at)?
        ),
        Type::OpenTuple(ts) => {
            format!(
                r#"{{"k":"openTuple","ts":[{}]}}"#,
                raised_positions_json(ts, at)?
            )
        }
        // A dependent tuple's components already sit under the components before them.
        Type::DepTuple(cs) => {
            let ts: Option<Vec<_>> = cs
                .iter()
                .enumerate()
                .map(|(k, (_, t))| {
                    let k = u32::try_from(k).expect("a tuple's width fits u32");
                    ty_json_in(t, at.under(k))
                })
                .collect();
            format!(r#"{{"k":"tuple","ts":[{}]}}"#, ts?.join(","))
        }
        Type::Record(fields) => {
            let fs: Option<Vec<_>> = fields
                .iter()
                .map(|(n, t)| Some(format!(r#"["{n}",{}]"#, ty_json_in(t, at)?)))
                .collect();
            format!(r#"{{"k":"record","fields":[{}]}}"#, fs?.join(","))
        }
        // Closed only: the model's `variant` node is an arm set with no
        // openness, so an open arm set is outside the fragment and falls
        // through to `None`.
        Type::Variant(tags, Openness::Closed) => {
            let ts: Option<Vec<_>> = tags
                .iter()
                .map(|(k, t)| Some(format!(r#"[{},{}]"#, key_json(k), ty_json_in(t, at)?)))
                .collect();
            format!(r#"{{"k":"variant","tags":[{}]}}"#, ts?.join(","))
        }
        // The model's `refined` node carries a whole refinement set, exactly like
        // `RefinementSet`.
        Type::Refinement(base, refinements) => {
            let preds: Option<Vec<String>> = refinements
                .iter()
                .map(|r| pred_json_in(&r.predicate, &mut Vec::new(), at))
                .collect();
            format!(
                r#"{{"k":"refined","base":{},"refinements":[{}]}}"#,
                ty_json_in(base, at)?,
                preds?.join(",")
            )
        }
        _ => return None,
    })
}

/// A plain tuple's positions in the model's numbering, each raised past the positions before it
/// and read under them.
fn raised_positions_json(ts: &[Type], at: Reading) -> Option<String> {
    let ts: Option<Vec<_>> = ts
        .iter()
        .enumerate()
        .map(|(k, t)| {
            let by = u32::try_from(k).expect("a tuple's width fits u32");
            ty_json_in(
                &weaken_pi_binders_to_compare(&mut Closed::default(), t, by),
                at.under(by),
            )
        })
        .collect();
    Some(ts?.join(","))
}

/// Whether a cast's target, in a refinement the model reads at the root of `t`'s frame, reads a
/// tuple position before the one it sits in. `earlier` counts the positions in scope, nearest
/// first. The model reads such a position at a path of the root, which a cast's target has no
/// spelling for (`formal/design.md`, "Binder contexts"), so the encoder refuses the type.
fn cast_reads_earlier_position(t: &Type, earlier: u32) -> bool {
    match t {
        Type::Refinement(base, rs) => {
            rs.iter()
                .any(|r| cast_target_reads_within(&r.predicate, earlier, false))
                || cast_reads_earlier_position(base, earlier)
        }
        // A plain tuple's positions read no position of their own tuple.
        Type::Tuple(ts) | Type::OpenTuple(ts) => {
            ts.iter().any(|t| cast_reads_earlier_position(t, earlier))
        }
        Type::DepTuple(cs) => cs.iter().enumerate().any(|(k, (_, t))| {
            let k = u32::try_from(k).expect("a tuple's width fits u32");
            cast_reads_earlier_position(t, earlier + k)
        }),
        Type::Record(fs) => fs
            .iter()
            .any(|(_, t)| cast_reads_earlier_position(t, earlier)),
        // A function's parts and a variant's payloads are frames, read at their own roots.
        _ => false,
    }
}

/// Whether `e` reads one of the `within` binders nearest it from inside a cast's target, or
/// anywhere where `in_target` says `e` is inside one.
fn cast_target_reads_within(e: &TypedExpr, within: u32, in_target: bool) -> bool {
    match &e.node {
        TypedExprNode::Var(Name::PiBound(r)) => in_target && r.index < within,
        TypedExprNode::Cast { value, target } => {
            cast_target_reads_within(value, within, in_target)
                || ccl_utils::cast_target_refinement(target).is_some_and(|set| {
                    set.iter()
                        .any(|r| cast_target_reads_within(&r.predicate, within, true))
                })
        }
        TypedExprNode::Lambda { body, .. } => cast_target_reads_within(body, within, in_target),
        TypedExprNode::BinOp { left, right, .. } => {
            cast_target_reads_within(left, within, in_target)
                || cast_target_reads_within(right, within, in_target)
        }
        TypedExprNode::UnaryOp(_, inner, _) => cast_target_reads_within(inner, within, in_target),
        TypedExprNode::Apply { function, argument } => {
            cast_target_reads_within(function, within, in_target)
                || cast_target_reads_within(argument, within, in_target)
        }
        _ => false,
    }
}

/// The oracle binary, or `None` when it is not built (`cd formal && lake build`) —
/// the harnesses skip themselves loudly rather than fail on a machine with no Lean
/// toolchain.
fn oracle_path() -> Option<&'static str> {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/formal/.lake/build/bin/subverdict"
    );
    std::path::Path::new(path).exists().then_some(path)
}

/// The oracle binary, or a skip — except under CI, where a skipped differential
/// is a gate that reports a pass without comparing anything. `ci.sh`'s
/// `ci_formal` applies that rule to a missing *toolchain*; this applies it to a
/// missing *binary*, which is the state a renamed `lean_exe` or a partial build
/// leaves behind, and the one a green `lake build` does not rule out.
fn oracle_or_skip(test: &str) -> Option<&'static str> {
    match oracle_path() {
        Some(path) => Some(path),
        None if std::env::var_os("CI").is_some() => {
            panic!("{test}: Lean oracle not built under CI — this gate would be a no-op");
        }
        None => {
            eprintln!("SKIPPED {test}: Lean oracle not built (cd formal && lake build)");
            None
        }
    }
}

/// Stream one case per line through the oracle and collect its verdict lines.
fn ask_oracle(oracle: &str, cases: &[String]) -> Vec<String> {
    let mut child = Command::new(oracle)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn the oracle");
    let mut stdin = child.stdin.take().unwrap();
    let input: String = cases.iter().map(|line| format!("{line}\n")).collect();
    let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
    let verdicts: Vec<String> = BufReader::new(child.stdout.take().unwrap())
        .lines()
        .take(cases.len())
        .map(|l| l.expect("read an oracle verdict"))
        .collect();
    writer.join().unwrap().expect("write cases to the oracle");
    let _ = child.wait();
    verdicts
}

fn dump_case(path: &std::path::Path, case: &str) {
    let mut file = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .unwrap_or_else(|err| panic!("cannot open CAMBRA_DIFF_DUMP {}: {err}", path.display()));
    write_dump_case(&mut file, path, case);
}

fn write_dump_case(writer: &mut impl Write, path: &std::path::Path, case: &str) {
    writeln!(writer, "{case}")
        .unwrap_or_else(|err| panic!("cannot write CAMBRA_DIFF_DUMP {}: {err}", path.display()));
}

/// Serialize the entailment questions a driver's Rust run asked the SMT solver
/// ([`EntailmentAsked`]), with the answers, for the model's `ask` (`formal/Main.lean`). The model
/// asks its theory where the Rust asks the solver, so the table is the theory the two runs
/// share: each question the model asks is looked up here, by its context, its base with
/// refinements erased and its two sets read as sets. The context and the question are written in
/// the model's numbering ([`Reading`]).
///
/// A question the solver left undecided, with no encoding or an `unknown`, is refused, which is
/// how the edge reads it. A script the solver rejects panics in the query (`Entailment::of` in
/// `smt.rs`), so no question reads as refused because an earlier exchange failed.
fn asked_json(asked: &[EntailmentAsked]) -> String {
    let set = |refinements: &[Refinement], at: Reading| {
        refinements
            .iter()
            .map(|r| {
                pred_json_in(&r.predicate, &mut Vec::new(), at).unwrap_or_else(|| {
                    panic!("an asked refinement outside the predicate wire schema: {r:?}")
                })
            })
            .collect::<Vec<_>>()
            .join(",")
    };
    let ty = |t: &Type, at: Reading| {
        ty_json_in(t, at)
            .unwrap_or_else(|| panic!("an asked type outside the concrete wire schema: {t:?}"))
    };
    let entries: Vec<String> = asked
        .iter()
        .map(|a| {
            let proven = a.answer.proven();
            // The model lists a context innermost first, and reads each entry's type in the
            // entries outside it.
            let context: Vec<AskedBinder> = a.context.iter().rev().cloned().collect();
            let entries: Vec<String> = context
                .iter()
                .enumerate()
                .map(|(i, entry)| {
                    let outside = Reading::in_context(&context[i + 1..]);
                    match entry {
                        AskedBinder::Dom(d) => {
                            format!(r#"{{"k":"dom","ty":{}}}"#, ty(d, outside))
                        }
                        AskedBinder::Root(x) => {
                            format!(r#"{{"k":"root","ty":{}}}"#, ty(x, outside))
                        }
                        AskedBinder::Alias(path, _) => {
                            let keys: Vec<String> = path.iter().map(key_json).collect();
                            format!(r#"{{"k":"alias","path":[{}]}}"#, keys.join(","))
                        }
                    }
                })
                .collect();
            let at = Reading::in_context(&context);
            format!(
                r#"{{"ctx":[{}],"base":{},"held":[{}],"demanded":[{}],"proven":{}}}"#,
                entries.join(","),
                ty(&a.base, at),
                set(&a.held, at),
                set(&a.demanded, at),
                proven
            )
        })
        .collect();
    format!("[{}]", entries.join(","))
}

/// Serialize an atom into the merge model's `Atom` schema. `None` for
/// `ChanDom`, which the model excludes for the same reason `Ty` excludes the
/// pipeline transients, and for the other atoms the model has no form for.
fn atom_json(a: &AtomKey) -> Option<String> {
    Some(match a {
        AtomKey::Prim(b) => format!(r#"{{"k":"prim","base":"{}"}}"#, base_json(b)),
        AtomKey::UIntRange(n) => format!(r#"{{"k":"uintRange","n":{n}}}"#),
        AtomKey::Source(s) => format!(r#"{{"k":"source","s":"{s}"}}"#),
        AtomKey::Txn(atom)
            if atom
                .ty()
                .transaction_realm()
                .is_some_and(Type::is_default_realm) =>
        {
            r#"{"k":"txn"}"#.to_string()
        }
        // A witness reference is a name for whichever domain a Σ picked, and the model
        // has no witness — outside the fragment for the same reason `ChanDom` is. Nor
        // does it have type parameters, which exist only inside a polymorphic
        // definition's body. A witness projection and a family's application name a
        // type through a term, which the model has neither of.
        // The model's one commit domain is the default realm's, so another realm's is outside.
        AtomKey::ChanDom(..)
        | AtomKey::Txn(..)
        | AtomKey::Witness(..)
        | AtomKey::Param(..)
        | AtomKey::Projection(..)
        | AtomKey::Family(..) => return None,
    })
}

/// Serialize a `CompactType` into the merge model's `CompactTy` schema
/// (`formal/CclFormal/Json.lean`). The model's abstractions are applied here, so
/// the wire carries what it can express and no comparison is made against a slot
/// the model does not model:
///
/// - `vars` has no field: the model's algebra does not read variable identity.
/// - A conflicted slot's alternatives are dropped: coalesce prints them without
///   reading them, and `widest` breaks an equal-length tie by arrival order, which
///   the model does not mirror.
/// - `Openness` has no field. Nothing is hidden inside the generated fragment:
///   every generated arm set is closed and `meet_openness` keeps it closed.
///
/// `None` for a contribution outside the fragment — a history slot, a `ChanDom` atom, or a
/// predicate outside the modeled `Predicate` vocabulary. A tuple's positions, plain or dependent,
/// sit in `rec` under the positions before them, as the model's do, so they go on the wire as
/// they are.
fn cty_json(ct: &CompactType) -> Option<String> {
    if ct.history_slot.is_some() {
        return None;
    }
    let atoms: Option<Vec<String>> = ct.atoms.iter().map(atom_json).collect();
    let map = |m: &std::collections::BTreeMap<FieldKey, CompactType>| -> Option<String> {
        let entries: Option<Vec<String>> = m
            .iter()
            .map(|(k, v)| Some(format!("[{},{}]", key_json(k), cty_json(v)?)))
            .collect();
        Some(format!("[{}]", entries?.join(",")))
    };
    let rec = match &ct.rec {
        None => "null".to_string(),
        Some(record) => map(&record.fields)?,
    };
    // A product's rows, each a list of conjuncts; `null` exactly where `rec` is.
    let rows = match &ct.rec {
        None => "null".to_string(),
        Some(record) => {
            let rows: Option<Vec<String>> = record
                .rows
                .iter()
                .map(|row| {
                    let conjuncts: Option<Vec<String>> = row
                        .iter()
                        .map(|r| pred_json(&r.predicate, &mut Vec::new()))
                        .collect();
                    Some(format!("[{}]", conjuncts?.join(",")))
                })
                .collect();
            format!("[{}]", rows?.join(","))
        }
    };
    let var = match &ct.var {
        None => "null".to_string(),
        Some(v) => map(&v.tags)?,
    };
    let fun = match &ct.fun {
        None => "null".to_string(),
        Some(cf) => {
            // A function over binders is a dependent sum, which `CompactTy` has no slot
            // for — outside the concrete fragment, like a `history_slot`.
            if !cf.binders.is_empty() {
                return None;
            }
            let kind = match cf.kind {
                // `Data` and `Plain` are one wire value: the model has no
                // plain-versus-sum axis, so "pinned to data" is all it can say.
                KindPin::Data | KindPin::Plain => "data",
                KindPin::Compute => "compute",
                KindPin::Conflict => "conflict",
                KindPin::Unpinned => "unknown",
                KindPin::Sum(_) => return None,
            };
            // The operands in the order the merges met them, which the model reads as a
            // left-leaning tree, the order coalesce folds them in.
            let ops: Option<Vec<String>> = cf
                .operands
                .iter()
                .map(|o| {
                    Some(format!(
                        r#"{{"dom":{},"cod":{}}}"#,
                        cty_json(&o.domain)?,
                        cty_json(&o.codomain)?
                    ))
                })
                .collect();
            format!(r#"{{"kind":"{kind}","ops":[{}]}}"#, ops?.join(","))
        }
    };
    // `null` for no refinement contribution and `[]` for a value that carries none:
    // the sentinel the model mirrors, and the merge identity the two differ by.
    let refinements = match &ct.refinements {
        None => "null".to_string(),
        Some(set) => {
            let preds: Option<Vec<String>> = set
                .iter()
                .map(|r| pred_json(&r.predicate, &mut Vec::new()))
                .collect();
            format!("[{}]", preds?.join(","))
        }
    };
    let width = match &ct.width {
        None => "null".to_string(),
        Some(w) => width_json(w),
    };
    Some(format!(
        r#"{{"atoms":[{}],"rec":{rec},"rows":{rows},"var":{var},"fn":{fun},"refinements":{refinements},"width":{width}}}"#,
        atoms?.join(",")
    ))
}

/// A tuple width in the model's `TupleWidth` schema. A conflict drops the two widths it keeps:
/// coalesce reads them only for its diagnostic.
fn width_json(w: &TupleWidth) -> String {
    match w {
        TupleWidth::Exactly(n) => format!(r#"{{"k":"exactly","n":{n}}}"#),
        TupleWidth::AtLeast { listed, closed } => {
            let closed = closed.map_or("null".to_string(), |n| n.to_string());
            format!(r#"{{"k":"atLeast","listed":{listed},"closed":{closed}}}"#)
        }
        TupleWidth::Conflict(_) => r#"{"k":"conflict"}"#.to_string(),
    }
}

/// One merge operand: a bound as `compact_go` builds it, the empty contribution a
/// `Hole` compacts to (the merge identity), a refined variable that no bound
/// reaches, or a refined `Int` or range. The refined variable names no shape and
/// carries refinements, the operand whose refinements a positive merge drops beside
/// one naming a shape. The refined `Int` or range is what a positive merge widens
/// into `Int` or a wider range (`PendingJoin::mint`); `gen_ty` refines a leaf only under
/// a Pi binder, which reaches that merge in a handful of steps per run. A generated
/// function sometimes carries a kind *variable*, which is the only way to reach
/// `KindMerge::Unknown`.
fn gen_bound(solver: &mut Solver, rng: &mut Rng) -> CompactType {
    if rng.chance(1, 10) {
        return compact_type(solver, &Type::Hole).term;
    }
    if rng.chance(1, 10) {
        let var = cambra::ccl::infer::solver::fresh_var(solver, 0);
        let refined = Type::refined_one(var, Refinement::born(gen_pred(rng)));
        return compact_type(solver, &refined).term;
    }
    if rng.chance(1, 8) {
        let leaf = if rng.chance(1, 3) {
            Type::Base(BaseType::Int)
        } else {
            Type::UIntRange(2 + rng.below(3))
        };
        let refined = Type::refined_one(leaf, Refinement::born(gen_pred(rng)));
        return compact_type(solver, &refined).term;
    }
    let ty = gen_ty(rng, 3, Fragment::Modelled);
    let ty = open_some_tuples(rng, ty);
    let ty = maybe_kind_var(rng, solver, ty);
    compact_type(solver, &ty).term
}

/// The bounds one case folds: at least `fewest` drawn by [`gen_bound`], or a [`gen_dep_pair`]'s
/// two sides, which state one relation between positions through a dependent tuple, a root
/// refinement, or neither. Their join keeps which positions came from one side.
fn gen_bounds(solver: &mut Solver, rng: &mut Rng, fewest: u64) -> Vec<CompactType> {
    if rng.chance(1, 6) {
        let (lhs, rhs) = gen_dep_pair(rng);
        return [lhs, rhs]
            .iter()
            .map(|t| {
                let t = close_all(solver, t);
                let t = open_some_tuples(rng, t);
                compact_type(solver, &t).term
            })
            .collect();
    }
    (0..fewest + rng.below(3))
        .map(|_| gen_bound(solver, rng))
        .collect()
}

/// Reopen some of a generated type's non-empty tuples, so the bounds carry open widths too. A
/// bound stands for a demand as well as a value's type, and an open tuple is only ever a demand,
/// so `gen_ty` (which stands for values) never builds one.
fn open_some_tuples(rng: &mut Rng, ty: Type) -> Type {
    match ty {
        Type::Tuple(ts) => {
            let ts: Vec<Type> = ts.into_iter().map(|t| open_some_tuples(rng, t)).collect();
            if !ts.is_empty() && rng.chance(1, 3) {
                Type::OpenTuple(ts)
            } else {
                Type::Tuple(ts)
            }
        }
        Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            capabilities,
        } => Type::Fun {
            binder,
            fun_kind,
            domain: Box::new(open_some_tuples(rng, *domain)),
            codomain: Box::new(open_some_tuples(rng, *codomain)),
            capabilities,
        },
        Type::Record(fs) => Type::Record(
            fs.into_iter()
                .map(|(n, t)| (n, open_some_tuples(rng, t)))
                .collect(),
        ),
        Type::Variant(tags, o) => Type::Variant(
            tags.into_iter()
                .map(|(k, t)| (k, open_some_tuples(rng, t)))
                .collect(),
            o,
        ),
        Type::Refinement(b, r) => Type::Refinement(Box::new(open_some_tuples(rng, *b)), r),
        other => other,
    }
}

/// Erase every function binder. `CompactTy` has no binder slot, so the model always
/// materializes `name: None` and cannot predict `coalesce_compact_go`'s
/// `kept_name`; the comparison drops the binder on this side rather than pretend
/// the model decides it.
fn strip_binders(t: &Type) -> Type {
    match t {
        Type::Fun {
            binder: _,
            fun_kind,
            domain,
            codomain,
            capabilities: _,
        } => Type::Fun {
            binder: cambra::ccl::FunBinder::None,
            fun_kind: fun_kind.clone(),
            domain: Box::new(strip_binders(domain)),
            codomain: Box::new(strip_binders(codomain)),
            capabilities: cambra::ccl::capabilities::Capabilities::none(),
        },
        Type::Tuple(ts) => Type::Tuple(ts.iter().map(strip_binders).collect()),
        Type::OpenTuple(ts) => Type::OpenTuple(ts.iter().map(strip_binders).collect()),
        Type::DepTuple(cs) => Type::DepTuple(
            cs.iter()
                .map(|(n, t)| (n.clone(), strip_binders(t)))
                .collect(),
        ),
        Type::Record(fs) => Type::Record(
            fs.iter()
                .map(|(n, t)| (n.clone(), strip_binders(t)))
                .collect(),
        ),
        Type::Variant(tags, o) => Type::Variant(
            tags.iter()
                .map(|(k, t)| (k.clone(), strip_binders(t)))
                .collect(),
            *o,
        ),
        Type::Refinement(b, cs) => Type::Refinement(Box::new(strip_binders(b)), cs.clone()),
        other => other.clone(),
    }
}

/// The wire form of one materialization outcome. `None` when the type falls
/// outside the model's grammar (a nested `Infer`, say).
fn coalesce_outcome(r: &Result<Type, CoalesceError>) -> Option<String> {
    match r {
        // A position with nothing concrete materializes to a fresh variable, which
        // the model reports as a fact rather than a type: `Ty` has no `Infer` node,
        // so the refinements the Rust hangs on it are outside the comparison too.
        Ok(t) if matches!(peel(t), Type::Infer(_)) => Some(r#"{"k":"unresolved"}"#.to_string()),
        Ok(t) => Some(format!(
            r#"{{"k":"ok","ty":{}}}"#,
            ty_json(&strip_binders(t))?
        )),
        Err(e) => {
            let kind = match e {
                CoalesceError::IncompatibleBounds { .. }
                | CoalesceError::TupleWidthConflict { .. } => "IncompatibleBounds",
                CoalesceError::UnresolvedPartial { .. } => "UnresolvedPartial",
                CoalesceError::RecursiveType { .. } => "RecursiveType",
                CoalesceError::DomainJoinConflict { .. } => "DomainJoinConflict",
                CoalesceError::KindConflict { .. } => "KindConflict",
                CoalesceError::OpenDependentTuple { .. } => "OpenDependentTuple",
                // Three rejections the model has no counterpart for: a kind edge whose two
                // sides state incomparable kinds, a witness whose binder is not in scope
                // where the reference materialized, and a domain naming a binder a
                // contribution joins over. None is reachable from the fragment this oracle
                // serializes: a sum leaves it at `ty_json`, and a graph built here records no
                // join violation. So report no verdict rather than inventing a wire name.
                CoalesceError::KindMismatch { .. }
                | CoalesceError::WitnessScope { .. }
                | CoalesceError::NoJoinOverBinder { .. } => {
                    return None;
                }
            };
            Some(format!(r#"{{"k":"err","kind":"{kind}"}}"#))
        }
    }
}

/// A type with its refinement layers peeled.
fn peel(t: &Type) -> &Type {
    match t {
        Type::Refinement(b, _) => peel(b),
        other => other,
    }
}

/// Differential on **materialization**: coalesce each bound the fold produces and
/// check the outcome against the model. This is the pass on the other side of the
/// merge, and the one where the resolved kind's domain rule lives.
#[test]
fn differential_coalesce_vs_lean_model() {
    let Some(oracle) = oracle_or_skip("differential_coalesce_vs_lean_model") else {
        return;
    };
    let seed: u64 = env_or("CAMBRA_DIFF_SEED", 0xC0A1);
    let n: usize = env_or("CAMBRA_DIFF_N", 4000);

    let solver = &mut Solver::new();
    let mut rng = Rng::new(seed);
    let mut cases: Vec<String> = Vec::new();
    while cases.len() < n {
        let pol = rng.chance(1, 2);
        let bounds = gen_bounds(solver, &mut rng, 1);
        let mut acc = bounds[0].clone();
        for b in &bounds[1..] {
            acc = CompactType::merge_bounds(solver, pol, acc, b.clone());
        }
        // Materialized at the merge's polarity: a join and a meet settle a chain of `Int` and
        // ranges at opposite ends.
        let (Some(ct), Some(got)) = (
            cty_json(&acc),
            coalesce_outcome(&coalesce_position(solver, &acc, pol)),
        ) else {
            panic!("generator produced a bound outside the wire schema: {acc:?}");
        };
        cases.push(format!(
            r#"{{"op":"coalesce","pol":{pol},"ct":{ct},"got":{got}}}"#
        ));
    }

    let verdicts = ask_oracle(oracle, &cases);
    let mismatches: Vec<String> = verdicts
        .iter()
        .zip(&cases)
        .filter(|(v, _)| v.as_str() != "ok")
        .map(|(v, case)| format!("{v}\n  case: {case}"))
        .collect();
    eprintln!(
        "coalesce differential: {} bounds (seed {seed}), {} mismatches",
        cases.len(),
        mismatches.len()
    );
    assert_eq!(
        verdicts.len(),
        cases.len(),
        "oracle answered {}/{}",
        verdicts.len(),
        cases.len()
    );
    assert!(
        mismatches.is_empty(),
        "{} coalesce mismatches (seed {seed}, n {n}); first 5:\n{}",
        mismatches.len(),
        mismatches[..mismatches.len().min(5)].join("\n")
    );
}

/// A Σ binder's kind over `Type`, on the wire. Reuses [`ty_json`], so a parameter or candidate
/// outside the concrete fragment takes the whole kind out with it.
fn tk_json(k: &TypeKind) -> Option<String> {
    Some(match k {
        TypeKind::Type => r#"{"k":"everyType"}"#.to_string(),
        TypeKind::UIntRanges => r#"{"k":"uintRanges"}"#.to_string(),
        TypeKind::SubtypesOf(p) => format!(r#"{{"k":"subtypesOf","param":{}}}"#, ty_json(p)?),
        TypeKind::Enumerated(ds) => {
            let each = ds.iter().map(ty_json).collect::<Option<Vec<_>>>()?;
            format!(r#"{{"k":"candidates","ds":[{}]}}"#, each.join(","))
        }
        // A family parameter's kind, which no Σ binder has: the model has no spelling for it.
        TypeKind::Family { .. } => return None,
    })
}

/// A kind over generated types, weighted toward the arms whose answer reads the type: the
/// universe admits everything, so generating it checks only that both sides know it.
fn gen_type_kind(rng: &mut Rng) -> TypeKind {
    match rng.below(10) {
        0 => TypeKind::Type,
        1..=3 => TypeKind::UIntRanges,
        4..=5 => TypeKind::SubtypesOf(Box::new(gen_ty(rng, 2, Fragment::Modelled))),
        _ => TypeKind::Enumerated(
            (0..rng.below(3))
                .map(|_| gen_ty(rng, 2, Fragment::Modelled))
                .collect(),
        ),
    }
}

fn admits_cases(seed: u64, n: usize) -> (Vec<String>, usize) {
    let solver = &mut Solver::new();
    solver.record_entailments();
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(n);
    let mut admitted = 0usize;
    while cases.len() < n {
        let kind = gen_type_kind(&mut rng);
        let named = rng.chance(1, 2);
        let ty = match &kind {
            TypeKind::Enumerated(ds) if named && !ds.is_empty() => {
                ds[rng.below(ds.len() as u64) as usize].clone()
            }
            TypeKind::SubtypesOf(p) if named => (**p).clone(),
            _ => gen_ty(&mut rng, 2, Fragment::Modelled),
        };
        // Enter the model's concrete fragment, which is closed, as the subtyping differential
        // does.
        let kind = kind.map_children(|t| close_all(solver, t));
        let ty = close_all(solver, &ty);
        let (Some(k), Some(t)) = (tk_json(&kind), ty_json(&ty)) else {
            panic!(
                "generator produced a membership case outside the wire schema \
                 (seed {seed}, case {}): {kind:?} / {ty:?}",
                cases.len()
            );
        };
        let got = admits_resolved(solver, &ty, &kind, &[], &NoScope);
        admitted += usize::from(got);
        let asked = asked_json(&solver.take_entailments());
        cases.push(format!(
            r#"{{"op":"admits","kind":{k},"ty":{t},"got":{got},"asked":{asked}}}"#
        ));
    }
    (cases, admitted)
}

/// `admits_resolved`, the membership check at materialization, against the model's
/// `admitsCheck`, on the concrete fragment. `Ty` carries no inference variable, the one thing the
/// check abstains on, so each case is a decision on both sides.
///
/// Half the subjects are drawn from the kind's own parameter or candidates. A sampler that only
/// ever asks about an unrelated type checks one of the two answers, and the refusing one is
/// already the easy side.
#[test]
fn differential_admits_vs_lean_model() {
    let Some(oracle) = oracle_or_skip("differential_admits_vs_lean_model") else {
        return;
    };
    let seed: u64 = env_or("CAMBRA_DIFF_SEED", 0x5EED);
    let n: usize = env_or("CAMBRA_DIFF_N", 4000);

    let (cases, admitted) = admits_cases(seed, n);

    let verdicts = ask_oracle(oracle, &cases);
    let mismatches: Vec<String> = verdicts
        .iter()
        .zip(&cases)
        .filter(|(v, _)| v.as_str() != "ok")
        .map(|(v, case)| format!("{v}\n  case: {case}"))
        .collect();
    eprintln!(
        "admits differential: {} cases (seed {seed}), rust admitted {admitted}, {} mismatches",
        cases.len(),
        mismatches.len()
    );
    assert_eq!(
        verdicts.len(),
        cases.len(),
        "oracle answered {}/{} cases",
        verdicts.len(),
        cases.len()
    );
    // Both answers, or the sweep is checking one of them.
    assert!(
        admitted > cases.len() / 20 && admitted < cases.len() - cases.len() / 20,
        "one-sided sweep: {admitted} of {} admitted (seed {seed})",
        cases.len()
    );
    assert!(
        mismatches.is_empty(),
        "{} admits mismatches (seed {seed}, n {n}); first 5:\n{}",
        mismatches.len(),
        mismatches[..mismatches.len().min(5)].join("\n")
    );
}

/// A Σ binder's kind on the wire. Reuses [`cty_json`] for the positions it carries, so a
/// parameter or candidate outside the wire schema takes the whole kind out with it.
fn ctk_json(k: &CompactTypeKind) -> Option<String> {
    Some(match k {
        CompactTypeKind::Type => r#"{"k":"everyType"}"#.to_string(),
        CompactTypeKind::UIntRanges => r#"{"k":"uintRanges"}"#.to_string(),
        CompactTypeKind::SubtypesOf(p) => {
            format!(r#"{{"k":"subtypesOf","param":{}}}"#, cty_json(p)?)
        }
        CompactTypeKind::Enumerated(ds) => {
            let each = ds.iter().map(cty_json).collect::<Option<Vec<_>>>()?;
            format!(r#"{{"k":"candidates","ds":[{}]}}"#, each.join(","))
        }
    })
}

/// A Σ binder's kind: the two that name members carry generated positions, the two that state a
/// property carry nothing. Weighted toward the member-naming pair, which is where the rows that
/// can disagree live — and a candidate list of length zero is generated, since the empty kind is
/// what both degenerate parameters answer.
fn gen_kind(solver: &mut Solver, rng: &mut Rng) -> CompactTypeKind {
    match rng.below(10) {
        0 => CompactTypeKind::Type,
        1 => CompactTypeKind::UIntRanges,
        2..=5 => CompactTypeKind::SubtypesOf(Box::new(gen_bound(solver, rng))),
        _ => {
            CompactTypeKind::Enumerated((0..rng.below(3)).map(|_| gen_bound(solver, rng)).collect())
        }
    }
}

/// Each generated fold runs twice: merge by merge, as the model folds, and as one compaction fold
/// (`CompactType::in_a_fold`), whose merges leave their joins pending and so compare positions
/// holding joins not yet built. A fold's step is checked with the joins built, so the model reads
/// the sets the fold builds.
fn type_kind_merge_cases(seed: u64, n: usize) -> Vec<String> {
    let solver = &mut Solver::new();
    let mut rng = Rng::new(seed);
    let mut cases = Vec::new();
    while cases.len() < n {
        let pol = rng.chance(1, 2);
        let kinds: Vec<CompactTypeKind> = (0..2 + rng.below(3))
            .map(|_| gen_kind(solver, &mut rng))
            .collect();
        let mut steps = fold_steps(solver, &kinds, |solver, acc, k| {
            CompactTypeKind::merge_kinds(solver, pol, acc, k)
        });
        let folded = CompactType::in_a_fold(solver, |solver| {
            fold_steps(solver, &kinds, |solver, acc, k| {
                CompactTypeKind::merge_kinds(solver, pol, acc, k)
            })
        });
        steps.extend(folded.into_iter().map(|(acc, k, merged)| {
            (
                acc.with_joins_built(solver),
                k,
                merged.with_joins_built(solver),
            )
        }));
        for (acc, k, merged) in steps {
            let (Some(l), Some(r), Some(g)) = (ctk_json(&acc), ctk_json(&k), ctk_json(&merged))
            else {
                panic!(
                    "generator produced a kind merge outside the wire schema \
                     (seed {seed}, case {}): {acc:?} / {k:?} -> {merged:?}",
                    cases.len()
                );
            };
            cases.push(format!(
                r#"{{"op":"mergeKind","pol":{pol},"lhs":{l},"rhs":{r},"got":{g}}}"#
            ));
        }
    }
    cases
}

/// Each step of folding `items` by `merge`: its accumulator, its item, and their merge.
fn fold_steps<T: Clone>(
    solver: &mut Solver,
    items: &[T],
    mut merge: impl FnMut(&mut Solver, T, T) -> T,
) -> Vec<(T, T, T)> {
    let mut acc = items[0].clone();
    let mut steps = Vec::new();
    for item in &items[1..] {
        let merged = merge(solver, acc.clone(), item.clone());
        steps.push((acc, item.clone(), merged.clone()));
        acc = merged;
    }
    steps
}

/// The kind merge, folded, against the model's `mergeTypeKind`.
///
/// A **fold** rather than a pair, because the parameters worth testing are ones the merge itself
/// builds: two incomparable bounds meet to a parameter naming two shapes, which no single
/// generated type is, and which is exactly the state the rows that read a parameter must refuse.
/// The generator reaches the other degenerate parameter directly — `gen_bound` returns a
/// position compacted from a `Hole`, which names no shape.
#[test]
fn differential_type_kind_merge_vs_lean_model() {
    let Some(oracle) = oracle_or_skip("differential_type_kind_merge_vs_lean_model") else {
        return;
    };
    let seed: u64 = env_or("CAMBRA_DIFF_SEED", 0x5EED);
    let n: usize = env_or("CAMBRA_DIFF_N", 4000);

    let cases = type_kind_merge_cases(seed, n);

    let verdicts = ask_oracle(oracle, &cases);
    let mismatches: Vec<String> = verdicts
        .iter()
        .zip(&cases)
        .filter(|(v, _)| v.as_str() != "ok")
        .map(|(v, case)| format!("{v}\n  case: {case}"))
        .collect();
    eprintln!(
        "kind merge differential: {} steps (seed {seed}), {} mismatches",
        cases.len(),
        mismatches.len()
    );
    assert_eq!(
        verdicts.len(),
        cases.len(),
        "oracle answered {}/{} cases",
        verdicts.len(),
        cases.len()
    );
    assert!(
        mismatches.is_empty(),
        "{} kind merge mismatches (seed {seed}, n {n}); first 5:\n{}",
        mismatches.len(),
        mismatches[..mismatches.len().min(5)].join("\n")
    );
}

/// Differential on the *polar merge*: fold generated bound lists exactly as
/// `compact_go` folds a variable's bounds, and check every step against the
/// model's `merge`. Each step's `lhs` is the previous step's result, so the
/// conflicted and multi-alternative states only merging produces are operands
/// too — which is where a pairwise rule and an associative one diverge. Each fold
/// also runs as one compaction fold, as `type_kind_merge_cases` runs it, and the
/// oracle judges those steps as `"foldMerge"` cases.
#[test]
fn differential_polar_merge_vs_lean_model() {
    let Some(oracle) = oracle_or_skip("differential_polar_merge_vs_lean_model") else {
        return;
    };
    let seed: u64 = env_or("CAMBRA_DIFF_SEED", 0x5EED);
    let n: usize = env_or("CAMBRA_DIFF_N", 4000);

    let solver = &mut Solver::new();
    let mut rng = Rng::new(seed);
    let mut cases: Vec<String> = Vec::new();
    while cases.len() < n {
        let pol = rng.chance(1, 2);
        let bounds = gen_bounds(solver, &mut rng, 2);
        let stepwise = fold_steps(solver, &bounds, |solver, acc, b| {
            CompactType::merge_bounds(solver, pol, acc, b)
        });
        let folded = CompactType::in_a_fold(solver, |solver| {
            fold_steps(solver, &bounds, |solver, acc, b| {
                CompactType::merge_bounds(solver, pol, acc, b)
            })
        });
        let folded: Vec<_> = folded
            .into_iter()
            .map(|(acc, b, merged)| {
                (
                    acc.with_joins_built(solver),
                    b,
                    merged.with_joins_built(solver),
                )
            })
            .collect();
        let steps = (stepwise.into_iter().map(|step| ("merge", step)))
            .chain(folded.into_iter().map(|step| ("foldMerge", step)));
        for (op, (acc, b, merged)) in steps {
            let (Some(l), Some(r), Some(g)) = (cty_json(&acc), cty_json(&b), cty_json(&merged))
            else {
                panic!("generator produced a bound outside the wire schema: {acc:?} / {b:?}");
            };
            cases.push(format!(
                r#"{{"op":"{op}","pol":{pol},"lhs":{l},"rhs":{r},"got":{g}}}"#
            ));
        }
    }

    let verdicts = ask_oracle(oracle, &cases);
    let mismatches: Vec<String> = verdicts
        .iter()
        .zip(&cases)
        .filter(|(v, _)| v.as_str() != "ok")
        .map(|(v, case)| format!("{v}\n  case: {case}"))
        .collect();
    eprintln!(
        "merge differential: {} steps (seed {seed}), {} mismatches",
        cases.len(),
        mismatches.len()
    );
    assert_eq!(
        verdicts.len(),
        cases.len(),
        "oracle answered {}/{} cases",
        verdicts.len(),
        cases.len()
    );
    assert!(
        mismatches.is_empty(),
        "{} merge mismatches (seed {seed}, n {n}); first 5:\n{}",
        mismatches.len(),
        mismatches[..mismatches.len().min(5)].join("\n")
    );
}

#[test]
fn differential_concrete_subtype_vs_lean_model() {
    let Some(oracle) = oracle_or_skip("differential_concrete_subtype_vs_lean_model") else {
        return;
    };
    let seed: u64 = env_or("CAMBRA_DIFF_SEED", 0xC0FFEE);
    let n: usize = env_or("CAMBRA_DIFF_N", 4000);

    let solver = &mut Solver::new();
    solver.record_entailments();
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(n);
    while cases.len() < n {
        let (lhs, rhs) = match rng.below(10) {
            0 => {
                let t = gen_ty(&mut rng, 3, Fragment::Modelled);
                let t = open_some_tuples(&mut rng, t);
                (t.clone(), t)
            }
            1 | 2 => {
                let t = gen_ty(&mut rng, 3, Fragment::Modelled);
                let e = edit(&mut rng, &t, Fragment::Modelled);
                (t, e)
            }
            3 | 4 => gen_path_pair(&mut rng),
            5 => gen_dep_pair(&mut rng),
            _ => gen_pair(&mut rng, 3),
        };
        // Enter the model's concrete fragment, which is closed — what
        // construction produces, and what the model's grammar means.
        let (lhs, rhs) = (close_all(solver, &lhs), close_all(solver, &rhs));
        let (Some(lj), Some(rj)) = (ty_json(&lhs), ty_json(&rhs)) else {
            panic!("generator produced a type outside the concrete wire schema: {lhs:?} / {rhs:?}");
        };
        let mut cache = ConstrainCache::new();
        let rust = constrain_subtype(solver, &lhs, &rhs, &mut cache).is_ok();
        let asked = asked_json(&solver.take_entailments());
        let line = format!(r#"{{"op":"sub","lhs":{lj},"rhs":{rj},"asked":{asked}}}"#);
        if let Some(path) = std::env::var_os("CAMBRA_DIFF_DUMP") {
            dump_case(std::path::Path::new(&path), &line);
        }
        cases.push((line, rust));
    }

    let lines: Vec<String> = cases.iter().map(|(line, _)| line.clone()).collect();
    let verdicts_out = ask_oracle(oracle, &lines);

    let mut mismatches = Vec::new();
    for (i, (line, (case, rust))) in verdicts_out.iter().zip(&cases).enumerate() {
        match line.as_str() {
            "true" if *rust => {}
            "false" if !*rust => {}
            "true" | "false" => {
                mismatches.push(format!("case {i}: rust={rust} lean={line}\n  {case}"))
            }
            other => mismatches.push(format!("case {i}: oracle said {other:?}\n  {case}")),
        }
    }
    let verdicts = verdicts_out.len();

    let accepted = cases.iter().filter(|(_, rust)| *rust).count();
    eprintln!(
        "differential: {} cases (seed {seed}), rust accepted {accepted}, rejected {}",
        cases.len(),
        cases.len() - accepted
    );
    assert_eq!(
        verdicts,
        cases.len(),
        "oracle answered {verdicts}/{} cases",
        cases.len()
    );
    assert!(
        mismatches.is_empty(),
        "{} verdict mismatches (seed {seed}, n {n}); first 10:\n{}",
        mismatches.len(),
        mismatches[..mismatches.len().min(10)].join("\n")
    );
}

/// A free reference's wire spelling is its identity, not its display name.
/// `Name::fresh` mints a `Unique` whose identity is its `uid`, so two binders
/// spelled alike are distinct to the solver; encoding them alike would make the
/// model accept a refinement demand the solver rejects.
#[test]
fn two_uniquified_binders_that_render_alike_encode_apart() {
    let x1 = Name::fresh("x");
    let x2 = Name::fresh("x");
    assert_ne!(x1, x2, "`fresh` mints a distinct uid per binder");
    assert_eq!(x1.field_key(), x2.field_key(), "they render alike");

    let encode = |n: &Name| pred_json(&TypedExpr::var(n.clone()), &mut Vec::new()).unwrap();
    assert_ne!(
        encode(&x1),
        encode(&x2),
        "the wire spelling must carry the uid, or the comparison loses the distinction"
    );
    assert_eq!(encode(&x1), encode(&x1), "and it is stable for one binder");
}

#[test]
fn harness_admits_generator_stays_in_wire_fragment() {
    for seed in [0x5EED, 1, 0xC0A1] {
        let (cases, admitted) = admits_cases(seed, 4000);
        assert_eq!(cases.len(), 4000);
        assert!(
            admitted > 200 && admitted < 3800,
            "one-sided sweep, seed {seed}"
        );
    }
}

#[test]
fn harness_kind_merge_generator_stays_in_wire_fragment() {
    for seed in [0x5EED, 1, 0xC0A1] {
        let cases = type_kind_merge_cases(seed, 4000);
        // The final fold runs to completion both ways, so it can add at most five extra steps.
        assert!((4000..=4005).contains(&cases.len()));
    }
}

#[test]
fn harness_dump_writes_one_line_per_case() {
    let mut bytes = Vec::new();
    let path = std::path::Path::new("cases.jsonl");
    write_dump_case(&mut bytes, path, r#"{"op":"sub"}"#);
    write_dump_case(&mut bytes, path, r#"{"op":"admits"}"#);
    assert_eq!(bytes, b"{\"op\":\"sub\"}\n{\"op\":\"admits\"}\n");
}

#[test]
#[should_panic(expected = "cannot open CAMBRA_DIFF_DUMP")]
fn harness_dump_open_failure_is_loud() {
    dump_case(std::path::Path::new(env!("CARGO_MANIFEST_DIR")), "{}");
}

#[test]
#[should_panic(expected = "cannot write CAMBRA_DIFF_DUMP cases.jsonl: injected write failure")]
fn harness_dump_write_failure_is_loud() {
    struct FailingWriter;
    impl Write for FailingWriter {
        fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
            Err(std::io::Error::other("injected write failure"))
        }

        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    write_dump_case(
        &mut FailingWriter,
        std::path::Path::new("cases.jsonl"),
        "{}",
    );
}

#[test]
fn bug_plain_and_data_pins_have_the_same_wire_encoding() {
    let mut plain = compact_type(
        &mut Solver::new(),
        &Type::data_fun(Type::UIntRange(1), Type::Base(BaseType::Int)),
    )
    .term;
    plain.fun.as_mut().unwrap().kind = KindPin::Plain;
    let mut data = plain.clone();
    data.fun.as_mut().unwrap().kind = KindPin::Data;
    // BUG: the wire and model lack the distinction between a plain collection and
    // a data function whose plain-or-sum slot is unresolved. They must encode apart
    // before the oracle can check the solver's behavior for both pins.
    assert_eq!(cty_json(&plain).unwrap(), cty_json(&data).unwrap());
}
