//! Differential tests for solver operations against the Lean model.
//!
//! Operation tags, execution and replay are specified in `formal/README.md`,
//! "The differential oracles" and "Running it". Encoder exclusions are specified in
//! `formal/design.md`, "The differential oracles".
//!
//! Each driver compares generated cases and checks the returned verdict count.
//! [`oracle_or_skip`] permits a missing binary locally but rejects it under CI.
//! Each driver reports an encoding failure.

use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};
use std::rc::Rc;

mod type_gen;

use cambra::ccl::infer::solver::coalesce::{coalesce_position, coalesce_witness_kind};
use cambra::ccl::infer::solver::compact::{
    AtomKey, CompactType, CompactTypeKind, KindPin, TupleWidth, compact_type,
};
use cambra::ccl::infer::solver::constrain::admits_resolved;
use cambra::ccl::infer::solver::smt::NoScope;
use cambra::ccl::infer::solver::{CoalesceError, ConstrainCache, Solver, constrain_subtype};
use cambra::ccl::{
    BaseType, BinOpKind, CompareKind, FieldKey, FunKind, InferVar, InferVarId, Lit, Name, Openness,
    ProjKey, Refinement, Telescope, Type, TypeKind, TypedExpr, TypedExprNode, ccl_utils,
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
    match &e.node {
        TypedExprNode::Var(n) if *n == Name::elem() => Some(r#"{"k":"elem"}"#.to_string()),
        // The index alone: the reference's spelling hint is display metadata the
        // oracle must not see, since identity ignores it (`PiRef`).
        TypedExprNode::Var(Name::PiBound(r)) => {
            Some(format!(r#"{{"k":"piBound","i":{}}}"#, r.index))
        }
        TypedExprNode::Var(n) => Some(match scope.iter().rposition(|b| b == n) {
            Some(i) => format!(r#"{{"k":"boundVar","i":{}}}"#, scope.len() - 1 - i),
            None => format!(r#"{{"k":"var","x":"{}"}}"#, name_identity(n)),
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
                    .map(|r| pred_json(&r.predicate, scope))
                    .collect::<Option<Vec<_>>>()?,
                None => Vec::new(),
            };
            refs.sort();
            Some(format!(
                r#"{{"k":"cast","v":{},"refs":[{}]}}"#,
                pred_json(value, scope)?,
                refs.join(",")
            ))
        }
        // The model's lambda binds one parameter.
        TypedExprNode::Lambda { params, body } => {
            let [param] = params.as_slice() else {
                return None;
            };
            scope.push(param.name.clone());
            let body = pred_json(body, scope);
            scope.pop();
            Some(format!(r#"{{"k":"lam","body":{}}}"#, body?))
        }
        TypedExprNode::Lit(Lit::Int(n)) => Some(format!(r#"{{"k":"litInt","n":{n}}}"#)),
        TypedExprNode::Lit(Lit::Bool(b)) => Some(format!(r#"{{"k":"litBool","b":{b}}}"#)),
        TypedExprNode::Lit(Lit::String(s)) => Some(format!(r#"{{"k":"litStr","s":"{s}"}}"#)),
        TypedExprNode::Lit(Lit::Unit) => Some(r#"{"k":"litUnit"}"#.to_string()),
        TypedExprNode::BinOp {
            left, op, right, ..
        } => Some(format!(
            r#"{{"k":"binop","op":"{op:?}","a":{},"b":{}}}"#,
            pred_json(left, scope)?,
            pred_json(right, scope)?
        )),
        TypedExprNode::UnaryOp(op, inner, _) => Some(format!(
            r#"{{"k":"unop","op":"{op:?}","a":{}}}"#,
            pred_json(inner, scope)?
        )),
        // Field and index access is an `Apply` of a `Proj` morphism, and the
        // model carries it as one node (`Predicate.proj`); a general `Apply` is
        // `Predicate.app`. Splitting on the function's shape is what keeps the two
        // apart, so the wire form matches the constructor the model compares.
        TypedExprNode::Apply { function, argument } => match &function.node {
            TypedExprNode::Proj(key) => Some(format!(
                r#"{{"k":"proj","a":{},"key":{}}}"#,
                pred_json(argument, scope)?,
                key_json(&proj_field_key(key))
            )),
            _ => Some(format!(
                r#"{{"k":"app","f":{},"a":{}}}"#,
                pred_json(function, scope)?,
                pred_json(argument, scope)?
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
                ty_json(domain)?,
                ty_json(codomain)?
            )
        }
        Type::Tuple(ts) => {
            let ts: Option<Vec<_>> = ts.iter().map(ty_json).collect();
            format!(r#"{{"k":"tuple","ts":[{}]}}"#, ts?.join(","))
        }
        Type::OpenTuple(ts) => {
            let ts: Option<Vec<_>> = ts.iter().map(ty_json).collect();
            format!(r#"{{"k":"openTuple","ts":[{}]}}"#, ts?.join(","))
        }
        Type::Record(fields) => {
            let fs: Option<Vec<_>> = fields
                .iter()
                .map(|(n, t)| Some(format!(r#"["{n}",{}]"#, ty_json(t)?)))
                .collect();
            format!(r#"{{"k":"record","fields":[{}]}}"#, fs?.join(","))
        }
        // Closed only: the model's `variant` node is an arm set with no
        // openness, so an open arm set is outside the fragment and falls
        // through to `None`.
        Type::Variant(tags, Openness::Closed) => {
            let ts: Option<Vec<_>> = tags
                .iter()
                .map(|(k, t)| Some(format!(r#"[{},{}]"#, key_json(k), ty_json(t)?)))
                .collect();
            format!(r#"{{"k":"variant","tags":[{}]}}"#, ts?.join(","))
        }
        // The model's `refined` node carries a whole refinement set, exactly like
        // `RefinementSet`.
        Type::Refinement(base, refinements) => {
            let preds: Option<Vec<String>> = refinements
                .iter()
                .map(|r| pred_json(&r.predicate, &mut Vec::new()))
                .collect();
            format!(
                r#"{{"k":"refined","base":{},"refinements":[{}]}}"#,
                ty_json(base)?,
                preds?.join(",")
            )
        }
        _ => return None,
    })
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
/// `None` for a contribution outside the fragment — a history slot, a dependent
/// tuple, a `ChanDom` atom, or a predicate outside the modeled `Predicate` vocabulary.
fn cty_json(ct: &CompactType) -> Option<String> {
    // A dependent tuple's components read one another by name, and the model has no
    // binders.
    if ct.history_slot.is_some() || ct.dep_tuple.is_some() {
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
        Some(m) => map(m)?,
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
            // Encode the one domain but omit the disagreement flag and diagnostic pair.
            // The model cannot reconstruct every conflict from this output alone.
            // See `formal/design.md`, "The fn slot holds one domain".
            format!(
                r#"{{"kind":"{kind}","dom":{},"cod":{}}}"#,
                cty_json(&cf.domain)?,
                cty_json(&cf.codomain)?
            )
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
        r#"{{"atoms":[{}],"rec":{rec},"var":{var},"fn":{fun},"refinements":{refinements},"width":{width}}}"#,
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

/// One merge operand: a bound as `compact_go` builds it, or the empty
/// contribution a `Hole` compacts to (the merge identity). A generated function
/// sometimes carries a kind *variable*, which is the only way to reach
/// `KindMerge::Unknown`.
fn gen_bound(solver: &mut Solver, rng: &mut Rng) -> CompactType {
    if rng.chance(1, 10) {
        return compact_type(solver, &Type::Hole).term;
    }
    let ty = gen_ty(rng, 3, Fragment::Modelled);
    let ty = open_some_tuples(rng, ty);
    let ty = maybe_kind_var(rng, solver, ty);
    compact_type(solver, &ty).term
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
                CoalesceError::OpaqueEscape { .. } => {
                    unreachable!("coalesce_position reads no graph-level barrier violations")
                }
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
        let bounds: Vec<CompactType> = (0..1 + rng.below(3))
            .map(|_| gen_bound(solver, &mut rng))
            .collect();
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
    kind_json_with(k, &ty_json)
}

fn kind_json_with(k: &TypeKind, encode: &impl Fn(&Type) -> Option<String>) -> Option<String> {
    Some(match k {
        TypeKind::Type => r#"{"k":"everyType"}"#.to_string(),
        TypeKind::UIntRanges => r#"{"k":"uintRanges"}"#.to_string(),
        TypeKind::SubtypesOf(p) => format!(r#"{{"k":"subtypesOf","param":{}}}"#, encode(p)?),
        TypeKind::LosslessSupertypesOf(p) => {
            format!(r#"{{"k":"losslessSupertypesOf","param":{}}}"#, encode(p)?)
        }
        TypeKind::LosslessSubtypesOf(p) => {
            format!(r#"{{"k":"losslessSubtypesOf","param":{}}}"#, encode(p)?)
        }
        TypeKind::Enumerated(ds) => {
            let each = ds.iter().map(encode).collect::<Option<Vec<_>>>()?;
            format!(r#"{{"k":"candidates","ds":[{}]}}"#, each.join(","))
        }
        compound @ (TypeKind::Union(_) | TypeKind::Intersection(_)) => {
            let (connective, operands) = match compound {
                TypeKind::Union(arms) => ("union", arms),
                TypeKind::Intersection(arms) => ("intersection", arms),
                _ => unreachable!(),
            };
            let arms = operands
                .iter()
                .map(|arm| kind_json_with(arm, encode))
                .collect::<Option<Vec<_>>>()?;
            format!(r#"{{"k":"{connective}","arms":[{}]}}"#, arms.join(","))
        }
    })
}

fn scoped_ty_json(ty: &Type, reference: &impl Fn(&Type) -> Option<usize>) -> Option<String> {
    if let Some(index) = reference(ty) {
        return Some(format!(r#"{{"k":"reference","index":{index}}}"#));
    }
    Some(match ty {
        Type::Refinement(base, filters) => {
            let base = scoped_ty_json(base, reference)?;
            let preds = filters
                .as_slice()
                .iter()
                .map(|f| pred_json(&f.predicate, &mut Vec::new()))
                .collect::<Option<Vec<_>>>()?;
            format!(
                r#"{{"k":"refined","base":{base},"preds":[{}]}}"#,
                preds.join(",")
            )
        }
        Type::Tuple(ts) if ts.len() == 2 => {
            let left = scoped_ty_json(&ts[0], reference)?;
            let right = scoped_ty_json(&ts[1], reference)?;
            format!(r#"{{"k":"pair","left":{left},"right":{right}}}"#)
        }
        Type::Fun {
            binder: cambra::ccl::FunBinder::None,
            fun_kind: kind @ (FunKind::Data(None) | FunKind::Compute),
            domain,
            codomain,
            ..
        } => {
            let kind = if matches!(kind, FunKind::Compute) {
                "compute"
            } else {
                "data"
            };
            let domain = scoped_ty_json(domain, reference)?;
            let codomain = scoped_ty_json(codomain, reference)?;
            format!(r#"{{"k":"function","kind":"{kind}","domain":{domain},"codomain":{codomain}}}"#)
        }
        _ => format!(r#"{{"k":"concrete","ty":{}}}"#, ty_json(ty)?),
    })
}

#[test]
fn differential_dependent_witness_membership_vs_lean_model() {
    use cambra::ccl::{FunBinder, Witness};

    fn witness(kind: TypeKind) -> Witness {
        Type::sum_over(kind, FunBinder::None, Type::Base(BaseType::Int))
            .sum()
            .unwrap()[0]
            .clone()
    }

    fn encode(ty: &Type, context: &[Witness]) -> Option<String> {
        scoped_ty_json(ty, &|ty| match ty {
            Type::WitnessRef(id) => context.iter().rev().position(|w| w.id() == id),
            _ => None,
        })
    }

    let Some(oracle) = oracle_or_skip("differential_dependent_witness_membership_vs_lean_model")
    else {
        return;
    };
    let mut solver = Solver::new();
    let mut cases = Vec::new();
    let int = Type::Base(BaseType::Int);
    let filter = TypedExpr::binop(
        TypedExpr::var(Name::elem()).with_ty(int.clone()),
        BinOpKind::Compare(CompareKind::NotEquals),
        TypedExpr::lit(Lit::int(1)).with_ty(int.clone()),
    )
    .with_ty(Type::Base(BaseType::Bool));
    for n in 0..16 {
        let range = Type::UIntRange(n);
        let outer = witness(TypeKind::Enumerated(vec![range.clone()]));
        let alias = witness(TypeKind::Enumerated(vec![Type::WitnessRef(*outer.id())]));
        let inner = witness(TypeKind::Intersection(vec![
            TypeKind::Enumerated(vec![Type::WitnessRef(*alias.id())]),
            TypeKind::SubtypesOf(Box::new(Type::UIntRange(n + 1))),
        ]));
        let bare = Type::WitnessRef(*inner.id());
        let filtered = ccl_utils::refine_with_bare(bare.clone(), &filter);
        let scope = [outer, alias, inner];
        let context = scope
            .iter()
            .enumerate()
            .map(|(i, w)| kind_json_with(&w.type_kind(), &|ty| encode(ty, &scope[..i])).unwrap())
            .collect::<Vec<_>>()
            .join(",");
        let dense = TypeKind::UIntRanges;
        let union = TypeKind::Union(vec![dense.clone(), TypeKind::Enumerated(vec![int.clone()])]);
        let exact = TypeKind::Enumerated(vec![ccl_utils::refine_with_bare(range, &filter)]);
        for (ty, kind) in [
            (&bare, &dense),
            (&bare, &union),
            (&filtered, &dense),
            (&filtered, &union),
            (&filtered, &exact),
            (&bare, &exact),
        ] {
            let got = admits_resolved(&mut solver, ty, kind, &scope, &NoScope);
            let ty = encode(ty, &scope).unwrap();
            let kind = kind_json_with(kind, &|ty| encode(ty, &scope)).unwrap();
            cases.push(format!(
                r#"{{"op":"scopedAdmits","scope":[{context}],"ty":{ty},"kind":{kind},"got":{got}}}"#
            ));
        }
    }
    let verdicts = ask_oracle(oracle, &cases);
    assert_eq!(verdicts.len(), cases.len());
    for (case, verdict) in cases.iter().zip(verdicts) {
        assert_eq!(verdict, "ok", "{case}");
    }
    eprintln!(
        "dependent witness membership differential: {} cases",
        cases.len()
    );
}

#[test]
fn differential_dependent_scheme_transformations_vs_lean_model() {
    use cambra::ccl::{PolyParam, PolyType, TypeParam, scheme_oracle};

    fn encode(ty: &Type, params: &[PolyParam]) -> String {
        scoped_ty_json(ty, &|ty| match ty {
            Type::Param(p) => params.iter().rev().position(|param| param.param.id == p.id),
            _ => None,
        })
        .expect("modeled scheme body with every parameter reference in scope")
    }

    fn scope_json(params: &[PolyParam]) -> String {
        params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                kind_json_with(p.kind.type_kind().expect("ordinary parameter"), &|t| {
                    Some(encode(t, &params[..i]))
                })
                .expect("modeled classifier")
            })
            .collect::<Vec<_>>()
            .join(",")
    }

    fn product(types: &[Type]) -> Type {
        match types {
            [] => Type::Base(BaseType::Unit),
            [ty] => ty.clone(),
            [first, tail @ ..] => Type::Tuple(vec![first.clone(), product(tail)]),
        }
    }

    let Some(oracle) =
        oracle_or_skip("differential_dependent_scheme_transformations_vs_lean_model")
    else {
        return;
    };
    let mut cases = Vec::new();
    for n in 0..12 {
        let range = Type::UIntRange(n);
        let int = Type::Base(BaseType::Int);
        let a = TypeParam::generalized("A", None);
        let b = TypeParam::generalized("B", None);
        let c = TypeParam::generalized("C", None);
        let d = TypeParam::generalized("D", None);
        let e = TypeParam::generalized("E", None);
        let refs = [&a, &b, &c, &d, &e].map(|p| Type::Param(Rc::clone(p)));
        let params: Vec<_> = [
            (a, TypeKind::Enumerated(vec![range.clone()])),
            (
                b,
                TypeKind::Enumerated(vec![int.clone(), Type::Base(BaseType::Bool)]),
            ),
            (
                c,
                TypeKind::Intersection(vec![
                    TypeKind::Enumerated(vec![refs[0].clone()]),
                    TypeKind::LosslessSubtypesOf(Box::new(refs[0].clone())),
                ]),
            ),
            (d, TypeKind::Enumerated(vec![refs[2].clone()])),
            (e, TypeKind::LosslessSupertypesOf(Box::new(refs[3].clone()))),
        ]
        .into_iter()
        .map(|(param, kind)| PolyParam {
            param,
            kind: kind.into(),
            bound_at: None,
        })
        .collect();
        let scope = scope_json(&params);
        let mut add_case = |body: &Type, args: &str, got: &Type| {
            let body = encode(body, &params);
            let (params, body_after) = match got {
                Type::Poly(poly) => (poly.params.as_slice(), &poly.body),
                t => (&[][..], t),
            };
            let remaining = scope_json(params);
            let result = encode(body_after, params);
            cases.push(format!(
                r#"{{"op":"scopedScheme","scope":[{scope}],"body":{body},"arguments":{args},"remaining":[{remaining}],"result":{result}}}"#
            ));
        };
        for body in [
            refs[4].clone(),
            Type::Tuple(vec![refs[1].clone(), refs[3].clone()]),
            int.clone(),
        ] {
            add_case(
                &body,
                "null",
                &scheme_oracle::requantify(&params, body.clone()),
            );
        }
        for arguments in [
            [Some(range.clone()), None, None, None, None],
            [None, Some(int.clone()), None, None, None],
            [Some(range.clone()), None, None, Some(range.clone()), None],
            [
                Some(range.clone()),
                Some(int.clone()),
                Some(range.clone()),
                Some(range.clone()),
                Some(range.clone()),
            ],
        ] {
            let domain = product(
                &refs
                    .iter()
                    .zip(&arguments)
                    .filter(|(_, a)| a.is_some())
                    .map(|(r, _)| r.clone())
                    .collect::<Vec<_>>(),
            );
            let input = product(&arguments.iter().flatten().cloned().collect::<Vec<_>>());
            let body = Type::data_fun(domain, product(&refs));
            let scheme = Type::Poly(Rc::new(PolyType {
                params: params.clone(),
                requires: Vec::new(),
                body: body.clone(),
            }));
            let args = arguments
                .iter()
                .map(|arg| {
                    arg.as_ref()
                        .map_or_else(|| "null".to_string(), |ty| encode(ty, &[]))
                })
                .collect::<Vec<_>>()
                .join(",");
            add_case(
                &body,
                &format!("[{args}]"),
                &scheme_oracle::instantiate(&scheme, &input),
            );
        }
    }
    let verdicts = ask_oracle(oracle, &cases);
    assert_eq!(verdicts.len(), cases.len());
    for (case, verdict) in cases.iter().zip(verdicts) {
        assert_eq!(verdict, "ok", "{case}");
    }
    eprintln!("dependent scheme differential: {} cases", cases.len());
}

/// A kind over generated types, weighted toward the arms whose answer reads the type: the
/// universe admits everything, so generating it checks only that both sides know it.
fn gen_leaf_kind(rng: &mut Rng) -> TypeKind {
    match rng.below(10) {
        0 => TypeKind::Type,
        1..=2 => TypeKind::UIntRanges,
        3..=4 => TypeKind::SubtypesOf(Box::new(gen_ty(rng, 2, Fragment::Modelled))),
        5..=6 => TypeKind::LosslessSubtypesOf(Box::new(gen_ty(rng, 2, Fragment::Modelled))),
        _ => TypeKind::Enumerated(
            (0..rng.below(3))
                .map(|_| gen_ty(rng, 2, Fragment::Modelled))
                .collect(),
        ),
    }
}

fn gen_type_kind(rng: &mut Rng) -> TypeKind {
    use cambra::ccl::KindConnective;
    if rng.chance(1, 3) {
        let connective = if rng.chance(1, 2) {
            KindConnective::Union
        } else {
            KindConnective::Intersection
        };
        TypeKind::combine(connective, vec![gen_leaf_kind(rng), gen_leaf_kind(rng)])
    } else {
        gen_leaf_kind(rng)
    }
}

// Membership in a subtype-bound kind invokes the SMT refinement check in Rust. The
// structural Lean relation does not decide tautologies; keep literal true predicates
// out of that generated fragment. Enumerated membership still compares them by identity.
fn without_literal_true(ty: &Type) -> Type {
    let mut ty = ty.clone();
    ty.walk_children_mut(|child| *child = without_literal_true(child));
    if let Type::Refinement(base, refinements) = ty {
        Type::refined(
            *base,
            refinements
                .iter()
                .filter(|r| !matches!(r.predicate.node, TypedExprNode::Lit(Lit::Bool(true))))
                .cloned()
                .collect(),
        )
    } else {
        ty
    }
}

fn admits_cases(seed: u64, n: usize) -> (Vec<String>, usize) {
    let solver = &mut Solver::new();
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
            TypeKind::SubtypesOf(p) | TypeKind::LosslessSubtypesOf(p) if named => (**p).clone(),
            TypeKind::LosslessSubtypesOf(p) if rng.chance(1, 2) => {
                edit(&mut rng, p, Fragment::Modelled)
            }
            _ => gen_ty(&mut rng, 2, Fragment::Modelled),
        };
        // Enter the model's concrete fragment, which is closed, as the subtyping differential
        // does.
        fn has_bound(kind: &TypeKind) -> bool {
            match kind {
                TypeKind::SubtypesOf(_) | TypeKind::LosslessSubtypesOf(_) => true,
                TypeKind::Union(arms) | TypeKind::Intersection(arms) => arms.iter().any(has_bound),
                _ => false,
            }
        }
        // A bound anywhere in the kind reaches the SMT check, so every child and the subject
        // drop literal `true` predicates. A candidate and a subject drawn from it drop the same
        // ones, so their identity is kept.
        let bound_kind = has_bound(&kind);
        let kind = kind.map_children(|t| {
            let t = close_all(solver, t);
            if bound_kind {
                without_literal_true(&t)
            } else {
                t
            }
        });
        let ty = close_all(solver, &ty);
        let ty = if bound_kind {
            without_literal_true(&ty)
        } else {
            ty
        };
        let (Some(k), Some(t)) = (tk_json(&kind), ty_json(&ty)) else {
            panic!(
                "generator produced a membership case outside the wire schema \
                 (seed {seed}, case {}): {kind:?} / {ty:?}",
                cases.len()
            );
        };
        let got = admits_resolved(solver, &ty, &kind, &[], &NoScope);
        admitted += usize::from(got);
        cases.push(format!(
            r#"{{"op":"admits","kind":{k},"ty":{t},"got":{got}}}"#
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

#[test]
fn differential_finite_kind_queries_vs_lean_model() {
    use cambra::ccl::infer::solver::constrain::{
        contains_resolved, kind_comparison_type_for_oracle,
    };
    use cambra::ccl::infer::solver::smt::NoScope;
    let Some(oracle) = oracle_or_skip("differential_finite_kind_queries_vs_lean_model") else {
        return;
    };
    let mut solver = Solver::new();
    let mut rng = Rng::new(24301);
    let types = [
        Type::Base(BaseType::Int),
        Type::Base(BaseType::String),
        Type::UIntRange(0),
        Type::UIntRange(1),
        Type::UIntRange(3),
        Type::record(vec![("x".into(), Type::Base(BaseType::Int))]),
        Type::record(vec![
            ("x".into(), Type::Base(BaseType::Int)),
            ("y".into(), Type::Base(BaseType::Int)),
        ]),
    ];
    let finite = |rng: &mut Rng| {
        TypeKind::Enumerated(
            (0..rng.below(4))
                .map(|_| types[rng.below(types.len() as u64) as usize].clone())
                .collect(),
        )
    };
    let atom = |rng: &mut Rng| {
        let i = rng.below(types.len() as u64) as usize;
        match rng.below(5) {
            0 => TypeKind::Type,
            1 => TypeKind::UIntRanges,
            2 => TypeKind::LosslessSubtypesOf(Box::new(types[i].clone())),
            3 => TypeKind::SubtypesOf(Box::new(types[i].clone())),
            _ => finite(rng),
        }
    };
    let mut cases = Vec::new();
    for _ in 0..1200 {
        let sub = TypeKind::Union(vec![
            TypeKind::Intersection(vec![finite(&mut rng), atom(&mut rng)]),
            TypeKind::Intersection(vec![finite(&mut rng), atom(&mut rng)]),
        ]);
        let sup = TypeKind::Union(vec![atom(&mut rng), atom(&mut rng)]);
        let contained = contains_resolved(&mut solver, &sub, &sup, &[], &NoScope);
        let comparison_type = kind_comparison_type_for_oracle(&sub).map_or_else(
            || "null".into(),
            |ty| ty_json(&ty).expect("modeled comparison type"),
        );
        let sub = tk_json(&sub).expect("modeled classifier");
        let sup = tk_json(&sup).expect("modeled classifier");
        cases.push(format!(r#"{{"op":"finiteKind","sub":{sub},"sup":{sup},"comparisonType":{comparison_type},"contained":{contained}}}"#));
    }
    let verdicts = ask_oracle(oracle, &cases);
    assert_eq!(verdicts.len(), cases.len());
    for (case, verdict) in cases.iter().zip(verdicts) {
        assert_eq!(verdict, "ok", "{case}");
    }
}

#[test]
fn differential_dense_range_kind_queries_vs_lean_model() {
    use cambra::ccl::infer::solver::constrain::contains_resolved;
    use cambra::ccl::infer::solver::smt::NoScope;

    fn length(rng: &mut Rng) -> u64 {
        match rng.below(3) {
            0 => rng.below(6),
            1 => 4_000_000_000 + rng.below(6),
            _ => u64::MAX - rng.below(6),
        }
    }

    fn kind(rng: &mut Rng, depth: u8) -> TypeKind {
        if depth != 0 {
            match rng.below(3) {
                0 => return TypeKind::Union(vec![kind(rng, depth - 1), kind(rng, depth - 1)]),
                1 => {
                    return TypeKind::Intersection(vec![
                        kind(rng, depth - 1),
                        kind(rng, depth - 1),
                    ]);
                }
                _ => {}
            }
        }
        match rng.below(7) {
            0 => TypeKind::Type,
            1 => TypeKind::UIntRanges,
            2 => TypeKind::SubtypesOf(Box::new(Type::UIntRange(length(rng)))),
            3 => TypeKind::LosslessSubtypesOf(Box::new(Type::UIntRange(length(rng)))),
            4 => TypeKind::LosslessSupertypesOf(Box::new(Type::Base(BaseType::Int))),
            5 => TypeKind::LosslessSupertypesOf(Box::new(Type::Base(BaseType::String))),
            _ => TypeKind::Enumerated(
                (0..rng.below(5))
                    .map(|_| Type::UIntRange(length(rng)))
                    .collect(),
            ),
        }
    }

    let Some(oracle) = oracle_or_skip("differential_dense_range_kind_queries_vs_lean_model") else {
        return;
    };
    let mut rng = Rng::new(15049);
    let mut solver = Solver::new();
    let cap = TypeKind::SubtypesOf(Box::new(Type::UIntRange(u64::MAX)));
    let mut cases = Vec::new();
    let mut accepted = 0;
    for _ in 0..1_600 {
        let source = TypeKind::Intersection(vec![cap.clone(), kind(&mut rng, 3)]);
        let target = kind(&mut rng, 3);
        let dense = TypeKind::Intersection(vec![TypeKind::UIntRanges, source.clone()]);
        let contained = contains_resolved(&mut solver, &dense, &target, &[], &NoScope);
        accepted += usize::from(contained);
        let sub = tk_json(&source).expect("modeled source");
        let sup = tk_json(&target).expect("modeled target");
        cases.push(format!(
            r#"{{"op":"rangeKind","sub":{sub},"sup":{sup},"contained":{contained}}}"#
        ));
    }
    assert!(0 < accepted && accepted < cases.len());
    let verdicts = ask_oracle(oracle, &cases);
    assert_eq!(verdicts.len(), cases.len());
    for (case, verdict) in cases.iter().zip(verdicts) {
        assert_eq!(verdict, "ok", "{case}");
    }
    eprintln!(
        "kind range differential: {} cases, {accepted} contained",
        cases.len()
    );
}

/// Containment for a source of bounds against the model's membership. A source built from
/// `SubtypesOf`, `LosslessSubtypesOf` and `LosslessSupertypesOf` has no finite cover and no range test, so
/// `contains_resolved` decides it in the last branch of `Query::satisfiable`
/// (`infer/solver/type_kinds.rs`): the joint bound and least member, the shapes the bounds fix,
/// and exclusion by an upper bound or by composing lossless edges. A refutation there is an
/// accepted containment, so for each containment Rust accepts the oracle checks that the target
/// admits every probe the source admits. The pool's variants and tuples put lossless edges on both
/// sides of the forgetting steps.
#[test]
fn differential_bound_kind_containment_vs_lean_model() {
    use cambra::ccl::KindConnective;
    use cambra::ccl::infer::solver::constrain::contains_resolved;

    /// A bound near the others: one of `pool`, or a directed edit of one, in the model's
    /// concrete fragment.
    fn bound(rng: &mut Rng, solver: &mut Solver, pool: &[Type]) -> Type {
        let base = &pool[rng.below(pool.len() as u64) as usize];
        let ty = if rng.chance(1, 3) {
            edit(rng, base, Fragment::Modelled)
        } else {
            base.clone()
        };
        without_literal_true(&close_all(solver, &ty))
    }

    fn kind(rng: &mut Rng, solver: &mut Solver, pool: &[Type], depth: u8) -> TypeKind {
        if depth != 0 && rng.chance(1, 2) {
            let connective = if rng.chance(1, 2) {
                KindConnective::Union
            } else {
                KindConnective::Intersection
            };
            let operands = vec![
                kind(rng, solver, pool, depth - 1),
                kind(rng, solver, pool, depth - 1),
            ];
            return TypeKind::combine(connective, operands);
        }
        let bound = Box::new(bound(rng, solver, pool));
        match rng.below(3) {
            0 => TypeKind::SubtypesOf(bound),
            1 => TypeKind::LosslessSubtypesOf(bound),
            _ => TypeKind::LosslessSupertypesOf(bound),
        }
    }

    let Some(oracle) = oracle_or_skip("differential_bound_kind_containment_vs_lean_model") else {
        return;
    };
    let seed: u64 = env_or("CAMBRA_DIFF_SEED", 0x5EED);
    let n: usize = env_or("CAMBRA_DIFF_N", 4000);
    let mut solver = Solver::new();
    let mut rng = Rng::new(seed);
    let int = Type::Base(BaseType::Int);
    let string = Type::Base(BaseType::String);
    let record = |fields: Vec<(&str, Type)>| {
        Type::Record(fields.into_iter().map(|(n, t)| (n.into(), t)).collect())
    };
    let variant = |arms: Vec<(&str, Type)>| {
        Type::Variant(
            arms.into_iter()
                .map(|(n, t)| (FieldKey::Name(n.into()), t))
                .collect(),
            Openness::Closed,
        )
    };
    let pool = [
        int.clone(),
        string.clone(),
        Type::UIntRange(3),
        record(vec![("a", int.clone())]),
        record(vec![("a", int.clone()), ("b", int.clone())]),
        record(vec![("b", int.clone())]),
        record(vec![("a", string.clone())]),
        record(vec![("a", record(vec![("b", int.clone())]))]),
        record(vec![(
            "a",
            record(vec![("b", int.clone()), ("c", string.clone())]),
        )]),
        variant(vec![("red", Type::Base(BaseType::Unit))]),
        variant(vec![
            ("red", Type::Base(BaseType::Unit)),
            ("green", Type::Base(BaseType::Unit)),
        ]),
        variant(vec![
            ("a", record(vec![("a", int.clone())])),
            ("b", Type::Base(BaseType::Unit)),
        ]),
        variant(vec![(
            "a",
            record(vec![("a", int.clone()), ("b", int.clone())]),
        )]),
        Type::Tuple(vec![int.clone(), int.clone()]),
        Type::OpenTuple(vec![int.clone()]),
    ];
    let mut probes: Vec<Type> = pool.to_vec();
    for base in &pool {
        for _ in 0..3 {
            let probe = edit(&mut rng, base, Fragment::Modelled);
            probes.push(without_literal_true(&close_all(&mut solver, &probe)));
        }
    }
    for _ in 0..16 {
        let probe = gen_ty(&mut rng, 2, Fragment::Modelled);
        probes.push(without_literal_true(&close_all(&mut solver, &probe)));
    }
    let probes_json = probes
        .iter()
        .map(|p| ty_json(p).expect("probe is representable"))
        .collect::<Vec<_>>()
        .join(",");
    let queries = n / 2;
    let mut cases = Vec::new();
    for _ in 0..queries {
        let source = kind(&mut rng, &mut solver, &pool, 2);
        let target = kind(&mut rng, &mut solver, &pool, 2);
        if !contains_resolved(&mut solver, &source, &target, &[], &NoScope) {
            continue;
        }
        let sub = tk_json(&source).expect("modeled source");
        let sup = tk_json(&target).expect("modeled target");
        cases.push(format!(
            r#"{{"op":"boundKind","sub":{sub},"sup":{sup},"probes":[{probes_json}]}}"#
        ));
    }
    // Both answers, or the sweep checks one of them.
    assert!(
        queries / 20 < cases.len() && cases.len() < queries - queries / 20,
        "one-sided sweep: {} of {queries} containments accepted (seed {seed})",
        cases.len()
    );
    let verdicts = ask_oracle(oracle, &cases);
    assert_eq!(verdicts.len(), cases.len());
    let mismatches: Vec<String> = verdicts
        .iter()
        .zip(&cases)
        .filter(|(v, _)| v.as_str() != "ok")
        .map(|(v, case)| format!("{v}\n  case: {case}"))
        .collect();
    eprintln!(
        "bound kind containment differential: {} accepted of {queries} (seed {seed}), {} mismatches",
        cases.len(),
        mismatches.len()
    );
    assert!(
        mismatches.is_empty(),
        "{} bound kind containment mismatches (seed {seed}, n {n}); first 5:\n{}",
        mismatches.len(),
        mismatches[..mismatches.len().min(5)].join("\n")
    );
}

#[test]
fn differential_scoped_witness_equality_vs_lean_model() {
    use cambra::ccl::{FunBinder, WitnessId};
    use std::collections::HashMap;

    fn witness_type_json(ty: &Type, names: &mut HashMap<WitnessId, usize>) -> Option<String> {
        let mut name = |id: &WitnessId| {
            let fresh = names.len();
            *names.entry(*id).or_insert(fresh)
        };
        match ty {
            Type::WitnessRef(id) => Some(format!(r#"{{"k":"reference","name":{}}}"#, name(id))),
            Type::Tuple(ts) if ts.len() == 2 => {
                let left = witness_type_json(&ts[0], names)?;
                let right = witness_type_json(&ts[1], names)?;
                Some(format!(r#"{{"k":"pair","left":{left},"right":{right}}}"#))
            }
            Type::Fun {
                binder: FunBinder::None,
                domain,
                codomain,
                ..
            } if ty.sum().is_some() => {
                let [witness] = ty.sum()? else { return None };
                let name = name(witness.id());
                let kind = tk_json(&witness.type_kind())?;
                let domain = witness_type_json(domain, names)?;
                let codomain = witness_type_json(codomain, names)?;
                Some(format!(
                    r#"{{"k":"sum","name":{name},"kind":{kind},"body":{{"k":"pair","left":{domain},"right":{codomain}}}}}"#
                ))
            }
            ty => Some(format!(r#"{{"k":"concrete","ty":{}}}"#, ty_json(ty)?)),
        }
    }

    let Some(oracle) = oracle_or_skip("differential_scoped_witness_equality_vs_lean_model") else {
        return;
    };
    let mut solver = Solver::new();
    let mut cases = Vec::new();
    for n in 0..32 {
        let sum = || {
            Type::sum_over(
                TypeKind::Enumerated(vec![Type::UIntRange(n)]),
                FunBinder::None,
                Type::Base(BaseType::Int),
            )
        };
        let original = sum();
        let mut changed = original.clone();
        let Type::Fun { fun_kind, .. } = &mut changed else {
            unreachable!()
        };
        let witness = &mut fun_kind.witnesses_mut()[0];
        *witness = witness.map_types(|_| Type::UIntRange(n + 1));
        let reused = Type::Tuple(vec![original.clone(), original.clone()]);
        let fresh = Type::Tuple(vec![sum(), sum()]);
        let pairs = [
            (&original, &changed),
            (&changed, &original),
            (&reused, &fresh),
            (&fresh, &reused),
        ];
        for (lhs, rhs) in pairs {
            let equal = admits_resolved(
                &mut solver,
                lhs,
                &TypeKind::Enumerated(vec![rhs.clone()]),
                &[],
                &NoScope,
            );
            let mut names = HashMap::new();
            let lhs = witness_type_json(lhs, &mut names).expect("modeled shape");
            let rhs = witness_type_json(rhs, &mut names).expect("modeled shape");
            cases.push(format!(
                r#"{{"op":"witnessEq","lhs":{lhs},"rhs":{rhs},"equal":{equal}}}"#
            ));
        }
    }
    let verdicts = ask_oracle(oracle, &cases);
    assert_eq!(verdicts.len(), cases.len());
    for (case, verdict) in cases.iter().zip(verdicts) {
        assert_eq!(verdict, "ok", "{case}");
    }
    eprintln!("scoped witness differential: {} cases", cases.len());
}

fn compact_witness_kind(solver: &mut Solver, kind: &TypeKind) -> CompactTypeKind {
    match kind {
        TypeKind::Enumerated(ds) => {
            CompactTypeKind::Enumerated(ds.iter().map(|d| compact_type(solver, d).term).collect())
        }
        TypeKind::UIntRanges => CompactTypeKind::UIntRanges,
        TypeKind::SubtypesOf(d) => {
            CompactTypeKind::SubtypesOf(Box::new(compact_type(solver, d).term))
        }
        TypeKind::LosslessSubtypesOf(d) => {
            CompactTypeKind::LosslessSubtypesOf(Box::new(compact_type(solver, d).term))
        }
        TypeKind::LosslessSupertypesOf(d) => {
            CompactTypeKind::LosslessSupertypesOf(Box::new(compact_type(solver, d).term))
        }
        TypeKind::Type => CompactTypeKind::Type,
        TypeKind::Union(_) | TypeKind::Intersection(_) => {
            unreachable!("the generated kind is a leaf")
        }
    }
}

fn type_kind_merge_cases(seed: u64, n: usize) -> Vec<String> {
    let solver = &mut Solver::new();
    let mut rng = Rng::new(seed);
    let int = Type::Base(BaseType::Int);
    let r3 = Type::UIntRange(3);
    let mut probes: Vec<Type> = (0..7).map(Type::UIntRange).collect();
    probes.extend([
        int.clone(),
        Type::Base(BaseType::Bool),
        Type::Record(vec![("key".into(), int.clone())]),
        Type::Record(vec![
            ("key".into(), int.clone()),
            ("value".into(), Type::Base(BaseType::Int)),
        ]),
    ]);
    let cases_json = probes
        .iter()
        .map(|p| ty_json(p).expect("probe is representable"))
        .collect::<Vec<_>>()
        .join(",");
    let sample = |rng: &mut Rng| {
        let width = probes.len() as u64;
        match rng.below(12) {
            0 => TypeKind::Type,
            1..=2 => TypeKind::UIntRanges,
            3..=5 => TypeKind::SubtypesOf(Box::new(probes[rng.below(width) as usize].clone())),
            6..=8 => {
                TypeKind::LosslessSubtypesOf(Box::new(probes[rng.below(width) as usize].clone()))
            }
            _ => TypeKind::Enumerated(
                (0..rng.below(4))
                    .map(|_| probes[rng.below(width) as usize].clone())
                    .collect(),
            ),
        }
    };
    let mut cases = Vec::new();
    let mut record = |pol, lhs: &CompactTypeKind, rhs: &CompactTypeKind| {
        let got = CompactTypeKind::merge_kinds(solver, pol, lhs.clone(), rhs.clone());
        let mut encode = |kind| {
            let ty = coalesce_witness_kind(solver, kind, pol).expect("closed witness kind");
            tk_json(&ty).expect("all witness classifiers are representable")
        };
        let (l, r, g) = (encode(lhs), encode(rhs), encode(&got));
        cases.push(format!(
            r#"{{"op":"mergeKind","pol":{pol},"lhs":{l},"rhs":{r},"got":{g},"probes":[{cases_json}]}}"#
        ));
        got
    };
    let ranges = CompactTypeKind::UIntRanges;
    let compact = |t| compact_witness_kind(&mut Solver::new(), &t);
    record(
        false,
        &ranges,
        &compact(TypeKind::LosslessSubtypesOf(Box::new(r3.clone()))),
    );
    record(false, &ranges, &compact(TypeKind::SubtypesOf(Box::new(r3))));
    let singleton = compact(TypeKind::Enumerated(vec![int.clone()]));
    let all_int = compact(TypeKind::LosslessSubtypesOf(Box::new(int)));
    let left = record(true, &ranges, &singleton);
    record(true, &left, &all_int);
    let right = record(true, &singleton, &all_int);
    record(true, &ranges, &right);
    for _ in 0..n.div_ceil(3) {
        let pol = rng.chance(1, 2);
        let mut acc = compact(sample(&mut rng));
        for _ in 0..3 {
            acc = record(pol, &acc, &compact(sample(&mut rng)));
        }
    }
    cases.truncate(n.max(6));
    // An open operand: a bound naming an unresolved variable. The merge keeps it
    // (`src/ccl/design/type-inference.md`, "Kind merges"). The variable then resolves to a probe,
    // which is substituted into the three materialized kinds before they are compared.
    fn resolve(ty: &Type, var: InferVarId, to: &Type) -> Type {
        if matches!(ty, Type::Infer(v) if v.uid == var) {
            return to.clone();
        }
        let mut ty = ty.clone();
        ty.walk_children_mut(|child| *child = resolve(child, var, to));
        ty
    }
    for _ in 0..n.div_ceil(8) {
        let pol = rng.chance(1, 2);
        let var = InferVar::fresh_in(solver, 0, &Telescope::empty());
        let open = Box::new(Type::Infer(var.clone()));
        let open = compact_witness_kind(
            solver,
            &match rng.below(3) {
                0 => TypeKind::SubtypesOf(open),
                1 => TypeKind::LosslessSubtypesOf(open),
                _ => TypeKind::Enumerated(vec![*open]),
            },
        );
        let other = compact(sample(&mut rng));
        let (lhs, rhs) = if rng.chance(1, 2) {
            (open, other)
        } else {
            (other, open)
        };
        let got = CompactTypeKind::merge_kinds(solver, pol, lhs.clone(), rhs.clone());
        let resolved = &probes[rng.below(probes.len() as u64) as usize];
        let mut encode = |kind| {
            let ty = coalesce_witness_kind(solver, kind, pol).expect("closed but for the variable");
            let ty = ty.map_children(|t| resolve(t, var.uid, resolved));
            tk_json(&ty).expect("all witness classifiers are representable")
        };
        let (l, r, g) = (encode(&lhs), encode(&rhs), encode(&got));
        cases.push(format!(
            r#"{{"op":"mergeKind","pol":{pol},"lhs":{l},"rhs":{r},"got":{g},"probes":[{cases_json}]}}"#
        ));
    }
    cases
}

/// Compare each operation against independently evaluated witness membership.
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
/// too — which is where a pairwise rule and an associative one diverge.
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
        let bounds: Vec<CompactType> = (0..2 + rng.below(3))
            .map(|_| gen_bound(solver, &mut rng))
            .collect();
        let mut acc = bounds[0].clone();
        for b in &bounds[1..] {
            let merged = CompactType::merge_bounds(solver, pol, acc.clone(), b.clone());
            let (Some(l), Some(r), Some(g)) = (cty_json(&acc), cty_json(b), cty_json(&merged))
            else {
                panic!("generator produced a bound outside the wire schema: {acc:?} / {b:?}");
            };
            cases.push(format!(
                r#"{{"op":"merge","pol":{pol},"lhs":{l},"rhs":{r},"got":{g}}}"#
            ));
            acc = merged;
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
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(n);
    while cases.len() < n {
        let (lhs, rhs) = match rng.below(8) {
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
            _ => gen_pair(&mut rng, 3),
        };
        // Enter the model's concrete fragment, which is closed — what
        // construction produces, and what the model's grammar means.
        let (lhs, rhs) = (close_all(solver, &lhs), close_all(solver, &rhs));
        let (Some(lj), Some(rj)) = (ty_json(&lhs), ty_json(&rhs)) else {
            panic!("generator produced a type outside the concrete wire schema: {lhs:?} / {rhs:?}");
        };
        if let Some(path) = std::env::var_os("CAMBRA_DIFF_DUMP") {
            dump_case(
                std::path::Path::new(&path),
                &format!(r#"{{"op":"sub","lhs":{lj},"rhs":{rj}}}"#),
            );
        }
        let mut cache = ConstrainCache::new();
        let rust = constrain_subtype(solver, &lhs, &rhs, &mut cache).is_ok();
        cases.push((format!(r#"{{"op":"sub","lhs":{lj},"rhs":{rj}}}"#), rust));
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
        // The final fold runs to completion and can add at most two extra steps, and the merges
        // with an open operand add one step for each eight.
        let open = 4000usize.div_ceil(8);
        assert!((4000 + open..=4002 + open).contains(&cases.len()));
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
