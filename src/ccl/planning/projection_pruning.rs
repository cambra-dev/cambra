//! Projection pruning: a source reads the fields the chain after it uses.
//!
//! `source(𝑆) ≫ 𝑓₀ ≫ …` reads every field of the source's values, and the head 𝑓₀ of the
//! chain takes the record apart with projections. This pass collects the leaves 𝑓₀ reads, a
//! leaf being a path of projections such as `.1` or `.1 ≫ .0`, pushes them into the source as
//! `source(𝑆, [𝑝₁, …, 𝑝ₙ])`, and retargets the projections of 𝑓₀ to the tuple of those leaves,
//! so the reader fetches those columns alone. For `sum([b.1 + b.2 + b.3 for b in source3()])`
//! the chain
//!
//! ```text
//! source(source3) ≫ ((.1, .2) ▷ zip ≫ add, .3) ▷ zip ≫ add
//! ```
//!
//! becomes
//!
//! ```text
//! source(source3, [1, 2, 3]) ≫ ((.0, .1) ▷ zip ≫ add, .2) ▷ zip ≫ add
//! ```
//!
//! The paths of the node depend only on which leaves the head reads. They are sorted, so
//! `b.2 - b.0` and `b.0 + b.2` give the same `source(𝑆, [0, 2])`. No path lies inside another:
//! where the head reads `.1` whole and `.1 ≫ .0`, the source reads `[1]` and the longer read
//! becomes `.𝑘 ≫ .0` on the leaf. A path goes through tuples, records and dependent tuples only,
//! and ends before a projection whose type is dependent; the step that crosses anything else
//! stays in the head.
//!
//! A head that is the projection itself, or a zip of the projections `.0 … .𝑛−1` in order, is
//! the identity on what the source now yields, and the pass drops it.
//!
//! A strength is pruned the same way. Its paired value is the source, and the body its `map`
//! applies is the head, reading the paired value as the first component of each row:
//! `𝐹 ▷ strength_over ≫ 𝑏 ▷ map` becomes `(𝐹, 𝑝) ▷ strength_over ≫ 𝑏′ ▷ map`, where `𝑝` is
//! the paths `𝑏` reads after `.0` (`src/ccl/design/optimization.md`, "A strength pairs only
//! what its body reads").
//!
//! It runs on the planned, point-free tree, where the head of the chain is built from a few
//! shapes: a projection, a composition (whose leading projections are a path and whose first
//! other step receives the record), a zip, a tuple of functions or a record of functions (each
//! of which receives it), and a constant or a literal (which ignore it). Any other head may
//! read the record whole, and the source is left as it is.

use crate::ccl::Duplicate;
use crate::ccl::ccl_utils::{apply_primitive, is_builtin};
use crate::ccl::infer::solver::Closed;
use crate::ccl::lambda_elim::{id, strength_over_part};
use crate::ccl::planning::{replace_constant_domain_type, set_domain_ty};
use crate::ccl::provenance;
use crate::ccl::subst::open_codomain;
use crate::ccl::ty::FunKind;
use crate::ccl::{Builtin, Expr, ProjKey, Type, TypedExprNode};

/// One projection step of a path: its key, and the type of what it yields.
type Step = (ProjKey, Type);

/// Where a function's reads of a producer's values start.
#[derive(Clone, Copy)]
enum Reach {
    /// The function takes the value itself: the head of a source's chain.
    Whole,
    /// The function takes a pair whose first component is the value, and whose second it may
    /// read but nothing prunes: the body a strength's `map` applies, `(𝑥, 𝑣)`.
    First,
}

/// The leaves a source is pruned to, and the value the source then yields.
struct Plan {
    /// The paths the source reads, sorted, none a prefix of another.
    paths: Vec<Vec<ProjKey>>,
    /// One leaf's type, or the tuple of the leaves' types.
    value: Type,
}

impl Plan {
    /// The pruning that serves every read, or `None` where a read's path is empty.
    fn serving(reads: &[Vec<Step>]) -> Option<Self> {
        let mut order: Vec<(Vec<ProjKey>, usize)> = reads
            .iter()
            .enumerate()
            .map(|(n, steps)| (steps.iter().map(|(key, _)| key.clone()).collect(), n))
            .collect();
        order.sort();
        let (mut paths, mut leaves): (Vec<Vec<ProjKey>>, Vec<Type>) = (Vec::new(), Vec::new());
        for (path, n) in order {
            if paths.last().is_some_and(|kept| path.starts_with(kept)) {
                continue;
            }
            leaves.push(reads[n].get(path.len().checked_sub(1)?)?.1.clone());
            paths.push(path);
        }
        let value = match leaves.as_slice() {
            [only] => only.clone(),
            _ => Type::Tuple(leaves.clone()),
        };
        Some(Plan { paths, value })
    }

    /// The position of the kept path that `path` starts with.
    fn position_of(&self, path: &[ProjKey]) -> usize {
        self.paths
            .iter()
            .position(|kept| path.starts_with(kept))
            .expect("every read is served by a kept path")
    }

    /// The step from what the source yields to a leaf's position, yielding `yields`: the
    /// identity where the source yields one leaf.
    fn step(&self, position: usize, yields: Type) -> Expr {
        match self.paths.len() {
            1 => id().with_ty(Type::fun(self.value.clone(), self.value.clone())),
            _ => Expr::proj_index(position).with_ty(Type::fun(self.value.clone(), yields)),
        }
    }
}

/// Push the leaves each source's chain reads into the source, throughout `expr`.
pub(super) fn run(expr: &mut Expr) {
    let chain = expr.node_id();
    let mut alone = None;
    if let TypedExprNode::Compose(elts) = &mut expr.node {
        // The rewrite mints the nodes of the retargeted head, and a recording keyed on the
        // chain says where they came from. `Nature::Machinery`: pruning has no source
        // counterpart.
        let _recording = provenance::enter(
            chain,
            "planning.projection_pruning",
            provenance::Nature::Machinery,
        );
        prune_source_projections(elts);
        // A chain of the source alone, its head dropped, is the source.
        if elts.len() == 1 {
            alone = elts.pop();
        }
    }
    if let Some(source) = alone {
        *expr = source;
    }
    expr.walk_children_mut(run);
}

fn prune_source_projections(elts: &mut Vec<Expr>) {
    let mut i = 0;
    while i + 1 < elts.len() {
        let (before, after) = elts.split_at_mut(i + 1);
        let (source, head) = (&mut before[i], &mut after[0]);
        let drop_head = match prune(source, head) {
            Some(plan) => is_identity(head, &plan),
            None => {
                if let Some((strength, map)) = super::strength_values::factor(source, head) {
                    *source = strength;
                    *head = map;
                }
                pair_strength_part(source, head);
                false
            }
        };
        if drop_head {
            elts.remove(i + 1);
        }
        i += 1;
    }
}

/// Prune `source`, a source read whole, to the leaves its chain's `head` reads, and retarget
/// the head. `None` where the source is left alone.
fn prune(source: &mut Expr, head: &mut Expr) -> Option<Plan> {
    if !matches!(&source.node, TypedExprNode::Source(_, paths) if paths.is_empty()) {
        return None;
    }
    let mut reads = Vec::new();
    if !collect_reads(head, Reach::Whole, &mut reads) || reads.is_empty() {
        return None;
    }
    let plan = Plan::serving(&reads)?;
    let domain = source.ty.domain()?;
    let ty = Type::fun_like_or_hole(&mut Closed::default(), &source.ty, &domain, &plan.value);
    if ty.is_unresolved() {
        return None;
    }
    let value = plan.value.clone();
    retarget(head, &plan, Reach::Whole, &value);
    if let TypedExprNode::Source(_, paths) = &mut source.node {
        paths.clone_from(&plan.paths);
    }
    source.ty = ty;
    Some(plan)
}

/// Pair a strength with only the part of its paired value that the `map` after it reads:
/// `𝐹 ▷ strength_over ≫ 𝑏 ▷ map  ⟹  (𝐹, 𝑝) ▷ strength_over ≫ 𝑏′ ▷ map`, where `𝑝` is the
/// path `𝑏` reads after `.0`, or the `zip` of the paths it reads, and `𝑏′` reads `.0`, or
/// `.0 ≫ .𝑖`, in their place (`src/ccl/design/optimization.md`, "A strength pairs only what its
/// body reads").
///
/// The strength is natural in the value it pairs, so selecting `𝑝` of each row's paired value
/// after pairing is selecting it before.
fn pair_strength_part(strength: &mut Expr, map: &mut Expr) {
    let TypedExprNode::Apply {
        argument: source,
        function,
    } = &strength.node
    else {
        return;
    };
    // A strength that already has a part pairs a tuple of operands.
    if !is_builtin(function, Builtin::StrengthOver)
        || matches!(source.node, TypedExprNode::Tuple(_))
    {
        return;
    }
    let TypedExprNode::Apply {
        argument: body,
        function,
    } = &map.node
    else {
        return;
    };
    let opened = crate::ccl::generalize::opened(&body.ty);
    // A generalized body, `∀ 𝐷. …`, is read through its opened type, and every type built below
    // is put back under the quantifier of the type it replaces.
    let generalized = matches!(&body.ty, Type::Poly(p) if p.is_generalized());
    // A body whose type is refined but not generalized is not pruned.
    if !is_builtin(function, Builtin::Map)
        || (!generalized && !std::ptr::eq(opened, &body.ty))
        || crate::ccl::subst::is_dependent(opened)
    {
        return;
    }
    let Some(Type::Tuple(pair)) = opened.domain().map(|d| d.peel_refinements().clone()) else {
        return;
    };
    let [enclosing, value] = pair.as_slice() else {
        return;
    };
    let mut reads = Vec::new();
    if !collect_reads(body, Reach::First, &mut reads) || reads.is_empty() {
        return;
    }
    let Some(plan) = Plan::serving(&reads) else {
        return;
    };
    let Some(map_codomain) = crate::ccl::generalize::opened(&map.ty).codomain() else {
        return;
    };
    let part_enclosing = match generalized {
        true => match crate::ccl::generalize::opened(&source.ty).domain() {
            Some(domain) => domain,
            None => return,
        },
        false => enclosing.clone(),
    };
    // Under a generalized body every kept path must project in the source's frame.
    if generalized
        && !plan.paths.iter().all(|kept| {
            let mut domain = Some(part_enclosing.clone());
            kept.iter().all(|key| {
                domain = domain.as_ref().and_then(|d| component(d, key));
                domain.is_some()
            })
        })
    {
        return;
    }
    // Each kept path as projections of the enclosing value, typed by the steps of a read it
    // serves.
    let path_of = |kept: &[ProjKey]| {
        // The first read of exactly this path, the one `Plan::serving` takes the leaf from.
        let steps = reads
            .iter()
            .find(|read| keys_of(read) == kept)
            .expect("a kept path is a path some read reads");
        // Typed in the source's frame: under a generalized body, the body's type parameters
        // are not the source's, so the part reads the source's own domain.
        let mut domain = part_enclosing.clone();
        let projections: Vec<Expr> = steps[..kept.len()]
            .iter()
            .map(|(key, yields)| {
                let yields = match generalized {
                    true => component(&domain, key).expect("checked above: the path projects"),
                    false => yields.clone(),
                };
                let projection = Expr::new(TypedExprNode::Proj(key.clone()))
                    .with_ty(Type::fun(domain.clone(), yields.clone()));
                domain = yields;
                projection
            })
            .collect();
        match <[Expr; 1]>::try_from(projections) {
            Ok([only]) => only,
            Err(projections) => {
                Expr::compose(projections).with_ty(Type::fun(part_enclosing.clone(), domain))
            }
        }
    };
    let part = match plan.paths.as_slice() {
        [only] => path_of(only),
        kept => {
            let parts: Vec<Expr> = kept.iter().map(|path| path_of(path)).collect();
            let parts_ty = Type::Tuple(parts.iter().map(|part| part.ty.clone()).collect());
            let yields = Type::Tuple(
                parts
                    .iter()
                    .map(|part| part.ty.codomain().expect("a part is a function"))
                    .collect(),
            );
            apply_primitive(
                Expr::tuple(parts).with_ty(parts_ty),
                Builtin::Zip,
                Type::fun(part_enclosing.clone(), yields),
            )
        }
    };
    // The part is typed in the source's frame. A leaf whose type mentions a type parameter, as
    // a group's domain does, names the source's parameter where the body names its own, so
    // such a part is not paired under a generalized body.
    if generalized
        && part
            .ty
            .codomain()
            .is_none_or(|leaf| mentions_a_param(&leaf))
    {
        return;
    }
    let fun_kind = strength.ty.fun_kind().cloned().unwrap_or(FunKind::Compute);
    let opened_strength = crate::ccl::generalize::opened(&strength.ty);
    let (Some(strength_input), Some(strength_collection)) =
        (opened_strength.domain(), opened_strength.codomain())
    else {
        return;
    };
    let Some(map_collection) = crate::ccl::generalize::opened(&map.ty).domain() else {
        return;
    };
    let source_ty = crate::ccl::generalize::opened(&source.ty).clone();
    // The strength takes the source's input and ranges over the source's collection's domain,
    // so those two types name the source's parameters where the strength names its own.
    let (Some(source_input), Some(source_keys), Some(strength_keys)) = (
        source_ty.domain(),
        source_ty.codomain().and_then(|c| c.domain()),
        strength_collection.domain(),
    ) else {
        return;
    };
    let in_source = Type::Tuple(vec![source_input, source_keys]);
    let in_strength = Type::Tuple(vec![strength_input, strength_keys]);
    let mut opened_source = source.as_ref().duplicate();
    opened_source.ty = source_ty.clone();
    let mut paired = strength_over_part(opened_source, part, &fun_kind);
    // Each node of a generalized term quantifies its own copies of the type parameters. The
    // paired type is built in the source's frame and read in the strength's, and the collection
    // it yields is read in the map's.
    let opened_paired =
        crate::ccl::generalize::renamed_by_match(&paired.ty, &in_source, &in_strength);
    paired.ty = regeneralized(&strength.ty, opened_paired.clone());
    debug_assert!(
        match &strength.ty {
            Type::Poly(p) if generalized => !opened_paired.holds_type(&|ty| {
                matches!(ty, Type::Param(q) if q.generalized
                    && !p.params.iter().any(|bound| bound.param.id == q.id))
            }),
            _ => true,
        },
        "a strength with a part names only the parameters its own quantifier binds: {opened_paired}"
    );
    let Some(collection) = opened_paired.codomain() else {
        return;
    };
    // The row in the body's frame: the part's leaf mentions no type parameter, and the value is
    // the one the body already takes.
    let row = Type::Tuple(vec![plan.value.clone(), value.clone()]);
    debug_assert!(
        !generalized
            || collection.codomain().is_some_and(|paired_row| matches!(
                paired_row.peel_refinements(),
                Type::Tuple(parts) if parts.len() == 2
                    && parts[0].peel_refinements() == plan.value.peel_refinements()
            )),
        "a part typed in the source's frame yields the leaf the body reads: {collection}"
    );
    debug_assert!(
        generalized
            || collection
                .codomain()
                .is_some_and(|paired_row| *paired_row.peel_refinements() == row),
        "a strength with a part pairs what the part yields with each value: {collection}"
    );
    let mut body = body.as_ref().duplicate();
    retarget(&mut body, &plan, Reach::First, &row);
    debug_assert_eq!(
        body.ty.domain().as_ref(),
        Some(&row),
        "a retargeted body takes the row the strength now pairs"
    );
    let strengthened = crate::ccl::generalize::renamed_by_match(
        &open_codomain(&opened_paired, &collection),
        &strength_collection,
        &map_collection,
    );
    *map = apply_primitive(
        body,
        Builtin::Map,
        regeneralized(&map.ty, Type::fun(strengthened, map_codomain)),
    );
    *strength = paired;
}

/// Whether `ty` mentions a type parameter anywhere in its structure, directly or as a family's.
fn mentions_a_param(ty: &Type) -> bool {
    ty.holds_type(&|ty| matches!(ty, Type::Param(_) | Type::FamilyApp(_)))
}

/// The type `key` projects from `ty`: a tuple's component or a record's field.
fn component(ty: &Type, key: &ProjKey) -> Option<Type> {
    match (ty.peel_refinements(), key) {
        (Type::Tuple(tys), ProjKey::Index(i)) => tys.get(*i).cloned(),
        (Type::Record(fields), ProjKey::Field(name)) => fields
            .iter()
            .find(|(label, _)| label == name)
            .map(|(_, ty)| ty.clone()),
        _ => None,
    }
}

/// `body` under the quantifier of `like`, if `like` is generalized; `body` itself otherwise.
pub(super) fn regeneralized(like: &Type, body: Type) -> Type {
    match like {
        Type::Poly(p) if p.is_generalized() => {
            let mut like = like.clone();
            if let Type::Poly(p) = &mut like {
                std::rc::Rc::make_mut(p).body = body;
            }
            like
        }
        _ => body,
    }
}

/// Does the projection `proj` read a tuple, a record or a dependent tuple, the only values a
/// path goes through, at a component whose type names no other? A dependent projection's
/// codomain reads its input, which a pruned value's type would leave unbound.
fn reads_a_product(proj: &Expr) -> bool {
    proj.ty.domain().is_some_and(|d| {
        matches!(
            d.peel_refinements(),
            Type::Tuple(_) | Type::Record(_) | Type::DepTuple(..)
        )
    }) && !crate::ccl::subst::is_dependent(crate::ccl::generalize::opened(&proj.ty))
}

/// The projection steps at the front of `elts`, while each reads a product ([`reads_a_product`]).
fn leading_path(elts: &[Expr]) -> Vec<Step> {
    elts.iter()
        .map_while(|e| match &e.node {
            TypedExprNode::Proj(key) if reads_a_product(e) => Some((key.clone(), e.ty.codomain()?)),
            _ => None,
        })
        .collect()
}

/// Collect the leaves the function `e` reads off its input, each as the path of projections
/// that reaches it, from where `reach` says the reads start. `false` where `e` may read the
/// value whole.
///
/// A literal and a `const` ignore their input, and the argument of a `const` is a closed value
/// whose own projections are not reads of the input.
fn collect_reads(e: &Expr, reach: Reach, reads: &mut Vec<Vec<Step>>) -> bool {
    match &e.node {
        TypedExprNode::Lit(_) => true,
        TypedExprNode::Proj(_) => read_path(std::slice::from_ref(e), reach, reads),
        TypedExprNode::Compose(elts) => {
            read_path(elts, reach, reads)
                || elts
                    .first()
                    .is_some_and(|first| collect_reads(first, reach, reads))
        }
        TypedExprNode::Apply { function, .. } if is_builtin(function, Builtin::Const) => true,
        TypedExprNode::Apply { function, argument } if is_builtin(function, Builtin::Zip) => {
            collect_reads(argument, reach, reads)
        }
        TypedExprNode::Tuple(elts) => elts.iter().all(|elt| collect_reads(elt, reach, reads)),
        TypedExprNode::Record(entries) => entries
            .iter()
            .all(|entry| collect_reads(&entry.value, reach, reads)),
        _ => false,
    }
}

/// Record the path at the front of `elts` as a read. `false` where there is none.
///
/// Under [`Reach::First`] the read is the path after a leading `.0`, a `.0` alone reads the
/// value whole, and a path starting with `.1` reads the second component, which is no read of
/// the value.
fn read_path(elts: &[Expr], reach: Reach, reads: &mut Vec<Vec<Step>>) -> bool {
    let path = leading_path(elts);
    let read = match reach {
        Reach::Whole => path,
        Reach::First => match path.split_first() {
            Some(((ProjKey::Index(0), _), rest)) => rest.to_vec(),
            Some(((ProjKey::Index(1), _), _)) => return true,
            _ => return false,
        },
    };
    if read.is_empty() {
        return false;
    }
    reads.push(read);
    true
}

/// Retarget the function `e` to take `input`, what its input now is: each path it reads becomes
/// the step to that leaf's position, followed by the steps of the read that lie beyond the kept
/// path. Under [`Reach::First`] the step follows the leading `.0`, and a read of `.1` only
/// takes the new input.
fn retarget(e: &mut Expr, plan: &Plan, reach: Reach, input: &Type) {
    match &mut e.node {
        // Ignores its input, so nothing to retarget.
        TypedExprNode::Lit(_) => {}
        TypedExprNode::Proj(_) => {
            let path = leading_path(std::slice::from_ref(e));
            match reach {
                Reach::Whole => {
                    let position = plan.position_of(&keys_of(&path));
                    *e = plan.step(position, path[0].1.clone());
                }
                Reach::First => {
                    debug_assert!(
                        matches!(path[0].0, ProjKey::Index(1)),
                        "collect_reads admits a lone projection of the pair only at `.1`"
                    );
                    set_retargeted_domain(&mut e.ty, reach, input, plan);
                }
            }
        }
        TypedExprNode::Compose(elts) => {
            set_retargeted_domain(&mut e.ty, reach, input, plan);
            let path = leading_path(elts);
            let (head, read) = match reach {
                Reach::Whole => (0, path.as_slice()),
                Reach::First => match path.first() {
                    Some((ProjKey::Index(0), _)) => (1, &path[1..]),
                    Some((ProjKey::Index(1), _)) => {
                        set_retargeted_domain(&mut elts[0].ty, reach, input, plan);
                        return;
                    }
                    _ => (0, &path[..0]),
                },
            };
            if read.is_empty() {
                if let Some(first) = elts.first_mut() {
                    retarget(first, plan, reach, input);
                }
                return;
            }
            let position = plan.position_of(&keys_of(read));
            let kept = plan.paths[position].len();
            let step = plan.step(position, read[kept - 1].1.clone());
            let replacement = match reach {
                Reach::Whole => vec![step],
                // The first component is now what the part yields, under the function kind of
                // the `.0` it replaces; the step to the leaf's position follows it, where the part
                // yields several leaves.
                Reach::First => {
                    let first = Expr::proj_index(0).with_ty(Type::fun_like(
                        &elts[0].ty,
                        retargeted_domain(&elts[0].ty, reach, input, plan),
                        plan.value.clone(),
                    ));
                    match plan.paths.len() {
                        1 => vec![first],
                        _ => vec![first, step],
                    }
                }
            };
            elts.splice(..head + kept, replacement);
            if elts.len() > 1 && is_builtin(&elts[0], Builtin::Id) {
                elts.remove(0);
            }
            if elts.len() == 1 {
                // Under `Reach::First` the lone element stands for the whole read, whose slot in
                // an enclosing tuple or record is typed by the chain's own type.
                let chain_ty = e.ty.clone();
                *e = elts.remove(0);
                if let Reach::First = reach {
                    e.ty = chain_ty;
                }
            }
        }
        TypedExprNode::Apply { function, .. } if is_builtin(function, Builtin::Const) => {
            let domain = retargeted_domain(&e.ty, reach, input, plan);
            replace_constant_domain_type(e, &domain);
        }
        TypedExprNode::Apply { function, argument } => {
            debug_assert!(
                is_builtin(function, Builtin::Zip),
                "collect_reads admitted a zip"
            );
            let mut output = e.ty.clone();
            set_retargeted_domain(&mut output, reach, input, plan);
            retarget(argument, plan, reach, input);
            *e = apply_primitive(argument.as_ref().duplicate(), Builtin::Zip, output);
        }
        TypedExprNode::Tuple(elts) => {
            if let Type::Tuple(tys) = &mut e.ty {
                for ty in tys
                    .iter_mut()
                    .filter(|ty| matches!(crate::ccl::generalize::opened(ty), Type::Fun { .. }))
                {
                    set_retargeted_domain(ty, reach, input, plan);
                }
            }
            for elt in elts {
                retarget(elt, plan, reach, input);
            }
        }
        TypedExprNode::Record(entries) => {
            if let Type::Record(tys) = &mut e.ty {
                for (_, ty) in tys.iter_mut().filter(|(_, ty)| {
                    matches!(crate::ccl::generalize::opened(ty), Type::Fun { .. })
                }) {
                    set_retargeted_domain(ty, reach, input, plan);
                }
            }
            for entry in entries {
                retarget(&mut entry.value, plan, reach, input);
            }
        }
        other => unreachable!("collect_reads admitted {other:?}"),
    }
}

/// The domain a retargeted function `fun_ty` takes. Under `Reach::Whole` it takes `input`. Under
/// `Reach::First` the function keeps the second component of its own domain and takes what the
/// part yields as the first: each node of a generalized body quantifies its own copies of the type
/// parameters, so the value is typed in each node's frame, and only the part's leaf, which
/// mentions none, is shared.
fn retargeted_domain(fun_ty: &Type, reach: Reach, input: &Type, plan: &Plan) -> Type {
    match reach {
        Reach::Whole => input.clone(),
        Reach::First => {
            let domain = crate::ccl::generalize::opened(fun_ty).domain();
            match domain.as_ref().map(Type::peel_refinements) {
                Some(Type::Tuple(pair)) if pair.len() == 2 => {
                    Type::Tuple(vec![plan.value.clone(), pair[1].clone()])
                }
                _ => {
                    debug_assert!(
                        false,
                        "a function reading the pair's first component takes the pair: {fun_ty}"
                    );
                    input.clone()
                }
            }
        }
    }
}

/// [`set_domain_ty`] to the [`retargeted_domain`].
fn set_retargeted_domain(fun_ty: &mut Type, reach: Reach, input: &Type, plan: &Plan) {
    let domain = retargeted_domain(fun_ty, reach, input, plan);
    set_domain_ty(fun_ty, &domain);
}

fn keys_of(path: &[Step]) -> Vec<ProjKey> {
    path.iter().map(|(key, _)| key.clone()).collect()
}

/// Is the retargeted `head` the identity on what the source yields: `id`, or the zip of the
/// projections `.0 … .𝑛−1` of the `𝑛` leaves, in order?
fn is_identity(head: &Expr, plan: &Plan) -> bool {
    if is_builtin(head, Builtin::Id) {
        return true;
    }
    let TypedExprNode::Apply { function, argument } = &head.node else {
        return false;
    };
    let TypedExprNode::Tuple(elts) = &argument.node else {
        return false;
    };
    is_builtin(function, Builtin::Zip)
        && elts.len() == plan.paths.len()
        && elts
            .iter()
            .enumerate()
            .all(|(n, elt)| matches!(&elt.node, TypedExprNode::Proj(ProjKey::Index(k)) if *k == n))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::RecordEntry;
    use crate::ccl::lambda_elim::zip_pair;
    use crate::ccl::planning::test_helpers::{compose, data_fun_ty, fun_ty, int_ty, tuple_ty};
    use crate::ccl::ty::FunKind;
    use crate::ccl::{ArithmeticKind, BinOpKind, Label, Lit};

    /// The values of the source below: four integers.
    fn record_ty() -> Type {
        tuple_ty(vec![int_ty(); 4])
    }

    fn pair_ty() -> Type {
        tuple_ty(vec![int_ty(), int_ty()])
    }

    /// Values with a pair inside: `(Int, (Int, Int), Int)`.
    fn nested_ty() -> Type {
        tuple_ty(vec![int_ty(), pair_ty(), int_ty()])
    }

    fn positions() -> Type {
        Type::UIntRange(3)
    }

    /// `source(s, paths)`: `0..3 ⤇ value`.
    fn source(paths: Vec<Vec<usize>>, value: Type) -> Expr {
        let paths = paths
            .into_iter()
            .map(|path| path.into_iter().map(ProjKey::Index).collect())
            .collect();
        Expr::new(TypedExprNode::Source("s".into(), paths)).with_ty(data_fun_ty(positions(), value))
    }

    /// The paths of the source at the head of the pruned chain.
    fn paths_of(chain: &Expr) -> Vec<Vec<ProjKey>> {
        let TypedExprNode::Compose(elts) = &chain.node else {
            panic!("a chain")
        };
        let TypedExprNode::Source(_, paths) = &elts[0].node else {
            panic!("a source first")
        };
        paths.clone()
    }

    /// `.𝑖` reading `domain` and yielding `yields`.
    fn project_to(i: usize, domain: Type, yields: Type) -> Expr {
        Expr::proj_index(i).with_ty(fun_ty(domain, yields))
    }

    /// `.𝑖` on `domain`, yielding an integer.
    fn project(i: usize, domain: Type) -> Expr {
        project_to(i, domain, int_ty())
    }

    fn identity(ty: Type) -> Expr {
        id().with_ty(fun_ty(ty.clone(), ty))
    }

    /// `(f, g) ▷ zip`.
    fn zip(f: Expr, g: Expr) -> Expr {
        zip_pair(f, g, &FunKind::Compute)
    }

    /// A composition that reads `domain` and yields an integer, typed as a planned one is.
    fn steps(domain: Type, elts: Vec<Expr>) -> Expr {
        compose(elts).with_ty(fun_ty(domain, int_ty()))
    }

    fn add() -> Expr {
        Expr::builtin(Builtin::BinOp(BinOpKind::Arithmetic(ArithmeticKind::Add)))
            .with_ty(fun_ty(pair_ty(), int_ty()))
    }

    fn double() -> Expr {
        Expr::var("double").with_ty(fun_ty(int_ty(), int_ty()))
    }

    fn pruned(mut expr: Expr) -> Expr {
        run(&mut expr);
        expr
    }

    /// The head of a chain that reads two fields makes the source read those two, sorted, and
    /// each projection reads the position of its field in them.
    #[test]
    fn a_source_reads_the_fields_its_chain_projects() {
        let term = compose(vec![
            source(vec![], record_ty()),
            zip(project(3, record_ty()), project(1, record_ty())),
            add(),
        ]);
        let want = compose(vec![
            source(vec![vec![1], vec![3]], pair_ty()),
            zip(project(1, pair_ty()), project(0, pair_ty())),
            add(),
        ]);
        assert_eq!(pruned(term), want);
    }

    /// The node depends only on which fields the head reads, so two reads of the same fields in
    /// different orders are the same source.
    #[test]
    fn the_paths_of_a_source_do_not_depend_on_the_order_of_the_reads() {
        let read = |first, second| {
            pruned(compose(vec![
                source(vec![], record_ty()),
                zip(project(first, record_ty()), project(second, record_ty())),
                add(),
            ]))
        };
        assert_eq!(paths_of(&read(2, 0)), paths_of(&read(0, 2)));
        assert_eq!(
            paths_of(&read(2, 0)),
            vec![vec![ProjKey::Index(0)], vec![ProjKey::Index(2)]]
        );
    }

    /// A nested zip, as `b.1 + b.2 + b.3` plans, is read through to its leaves.
    #[test]
    fn a_nested_zip_is_read_through_to_its_projections() {
        let triple = tuple_ty(vec![int_ty(); 3]);
        let inner = |domain: Type, a, b| {
            steps(
                domain.clone(),
                vec![zip(project(a, domain.clone()), project(b, domain)), add()],
            )
        };
        let term = compose(vec![
            source(vec![], record_ty()),
            zip(inner(record_ty(), 1, 2), project(3, record_ty())),
            add(),
        ]);
        let want = compose(vec![
            source(vec![vec![1], vec![2], vec![3]], triple.clone()),
            zip(inner(triple.clone(), 0, 1), project(2, triple)),
            add(),
        ]);
        assert_eq!(pruned(term), want);
    }

    /// A head that is the projection itself is the identity on the one leaf the source yields,
    /// and the pass drops it. So is the first step of a composition.
    #[test]
    fn a_head_that_is_one_projection_is_dropped() {
        let term = compose(vec![
            source(vec![], record_ty()),
            project(2, record_ty()),
            double(),
        ]);
        let want = compose(vec![source(vec![vec![2]], int_ty()), double()]);
        assert_eq!(pruned(term), want);

        let term = compose(vec![
            source(vec![], record_ty()),
            steps(record_ty(), vec![project(2, record_ty()), double()]),
        ]);
        assert_eq!(pruned(term), want);
    }

    /// A zip of the projections `.0 … .𝑛−1` in order is the identity on the tuple of the leaves
    /// the source yields, and the pass drops it.
    #[test]
    fn a_zip_of_the_leaves_in_order_is_dropped() {
        let term = compose(vec![
            source(vec![], record_ty()),
            zip(project(1, record_ty()), project(2, record_ty())),
            add(),
        ]);
        let want = compose(vec![source(vec![vec![1], vec![2]], pair_ty()), add()]);
        assert_eq!(pruned(term), want);

        // Out of order, it swaps the leaves.
        let swapped = compose(vec![
            source(vec![], record_ty()),
            zip(project(2, record_ty()), project(1, record_ty())),
            add(),
        ]);
        let want = compose(vec![
            source(vec![vec![1], vec![2]], pair_ty()),
            zip(project(1, pair_ty()), project(0, pair_ty())),
            add(),
        ]);
        assert_eq!(pruned(swapped), want);
    }

    /// A field projected twice is read once, and a constant beside a projection reads nothing.
    #[test]
    fn a_repeated_field_is_read_once_and_a_constant_reads_nothing() {
        let one = |domain: Type| {
            Expr::apply(
                Expr::lit(Lit::Int(1)).with_ty(int_ty()),
                Expr::builtin(Builtin::Const)
                    .with_ty(fun_ty(int_ty(), fun_ty(domain.clone(), int_ty()))),
            )
            .with_ty(fun_ty(domain, int_ty()))
        };
        let term = compose(vec![
            source(vec![], record_ty()),
            zip(project(1, record_ty()), one(record_ty())),
        ]);
        let want = compose(vec![
            source(vec![vec![1]], int_ty()),
            zip(identity(int_ty()), one(int_ty())),
        ]);
        assert_eq!(pruned(term), want);

        let twice = compose(vec![
            source(vec![], record_ty()),
            zip(project(1, record_ty()), project(1, record_ty())),
        ]);
        assert_eq!(paths_of(&pruned(twice)), vec![vec![ProjKey::Index(1)]]);
    }

    /// A path goes through nested tuples: `.1 ≫ .0` is the leaf at `[1, 0]`, and the projection
    /// after the source reads its position.
    #[test]
    fn a_path_goes_through_nested_tuples() {
        let reads = |domain: Type, inner: Expr, outer: Expr| {
            zip(
                steps(domain.clone(), vec![inner, outer]),
                project(2, domain),
            )
        };
        let term = compose(vec![
            source(vec![], nested_ty()),
            reads(
                nested_ty(),
                project_to(1, nested_ty(), pair_ty()),
                project(0, pair_ty()),
            ),
            add(),
        ]);
        let want = compose(vec![
            source(vec![vec![1, 0], vec![2]], pair_ty()),
            zip(project(0, pair_ty()), project(1, pair_ty())),
            add(),
        ]);
        // `.0` and `.1` of the pair are the leaves in order, so the zip is dropped.
        let want = compose(vec![want_paths(&want), add()]);
        assert_eq!(pruned(term), want);
    }

    /// The source of a chain whose head was dropped, as `want` keeps it.
    fn want_paths(chain: &Expr) -> Expr {
        let TypedExprNode::Compose(elts) = &chain.node else {
            panic!("a chain")
        };
        elts[0].duplicate()
    }

    /// No path lies inside another: where the head reads `.1` whole and `.1 ≫ .0`, the source
    /// reads `[1]` and the longer read keeps its step beyond the leaf.
    #[test]
    fn a_read_inside_another_read_goes_through_the_shorter_path() {
        let term = compose(vec![
            source(vec![], nested_ty()),
            zip(
                project_to(1, nested_ty(), pair_ty()),
                steps(
                    nested_ty(),
                    vec![project_to(1, nested_ty(), pair_ty()), project(0, pair_ty())],
                ),
            ),
            add(),
        ]);
        let want = compose(vec![
            source(vec![vec![1]], pair_ty()),
            zip(identity(pair_ty()), project(0, pair_ty())),
            add(),
        ]);
        assert_eq!(pruned(term), want);
    }

    /// Only the leading projections of a composition are a path. The step after them reads what
    /// the path yields, not the record.
    #[test]
    fn the_steps_after_a_path_are_not_reads_of_the_record() {
        let f = || Expr::var("f").with_ty(fun_ty(pair_ty(), int_ty()));
        let term = compose(vec![
            source(vec![], nested_ty()),
            steps(
                nested_ty(),
                vec![project_to(1, nested_ty(), pair_ty()), f()],
            ),
        ]);
        let want = compose(vec![source(vec![vec![1]], pair_ty()), f()]);
        assert_eq!(pruned(term), want);
    }

    /// A head that may read the record whole and a source that is already pruned are left as
    /// they are.
    #[test]
    fn a_source_is_left_alone_where_pruning_does_not_apply() {
        let f = || Expr::var("f").with_ty(fun_ty(record_ty(), int_ty()));
        let whole = compose(vec![source(vec![], record_ty()), f()]);
        assert_eq!(pruned(whole.duplicate()), whole);

        let already = compose(vec![
            source(vec![vec![0], vec![1]], pair_ty()),
            zip(project(0, pair_ty()), project(1, pair_ty())),
        ]);
        assert_eq!(pruned(already.duplicate()), already);
    }

    /// A chain that reads every field still names them, in sorted order, and the zip of the
    /// leaves in order is the identity.
    #[test]
    fn a_chain_that_reads_every_field_prunes_to_all_of_them() {
        let all = compose(vec![
            source(vec![], record_ty()),
            zip(
                steps(
                    record_ty(),
                    vec![zip(project(2, record_ty()), project(0, record_ty())), add()],
                ),
                steps(
                    record_ty(),
                    vec![zip(project(3, record_ty()), project(1, record_ty())), add()],
                ),
            ),
        ]);
        assert_eq!(
            paths_of(&pruned(all)),
            (0..4).map(|n| vec![ProjKey::Index(n)]).collect::<Vec<_>>()
        );
    }

    /// A dependent projection names its input in its type, which no pruned value can stand
    /// for, so a head reading one keeps its source whole.
    #[test]
    fn a_dependent_projection_keeps_the_source_whole() {
        let t = crate::ccl::Name::fresh("t");
        let dependent = Type::Fun {
            binder: crate::ccl::FunBinder::Whole(t.clone()),
            fun_kind: FunKind::Compute,
            domain: Box::new(pair_ty()),
            codomain: Box::new(Type::refined_one(
                int_ty(),
                crate::ccl::Refinement::born(std::rc::Rc::new(Expr::var(t))),
            )),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        let term = compose(vec![source(vec![], pair_ty()), {
            let arms = vec![
                project(0, pair_ty()),
                Expr::proj_index(1).with_ty(dependent),
            ];
            let arms_ty = Type::Tuple(arms.iter().map(|arm| arm.ty.clone()).collect());
            let yields = Type::Tuple(
                arms.iter()
                    .map(|arm| arm.ty.codomain().expect("a function"))
                    .collect(),
            );
            apply_primitive(
                Expr::tuple(arms).with_ty(arms_ty),
                Builtin::Zip,
                fun_ty(pair_ty(), yields),
            )
        }]);
        assert_eq!(pruned(term.duplicate()), term);
    }

    /// A record of functions of the record, as `(x=b.1, y=b.3)` plans, is read through to its
    /// projections.
    #[test]
    fn a_record_of_projections_is_read_through_to_its_fields() {
        let record_of = |domain: Type, x: usize, y: usize| {
            let fields = vec![
                ("x".into(), project(x, domain.clone())),
                ("y".into(), project(y, domain.clone())),
            ];
            let ty = Type::Record(
                fields
                    .iter()
                    .map(|(name, f): &(Label, Expr)| (name.clone(), f.ty.clone()))
                    .collect(),
            );
            let result = Type::Record(vec![("x".into(), int_ty()), ("y".into(), int_ty())]);
            Expr::apply(
                Expr::new(TypedExprNode::Record(RecordEntry::minted(fields))).with_ty(ty.clone()),
                Expr::builtin(Builtin::Zip)
                    .with_ty(fun_ty(ty, fun_ty(domain.clone(), result.clone()))),
            )
            .with_ty(fun_ty(domain, result))
        };
        let term = compose(vec![
            source(vec![], record_ty()),
            record_of(record_ty(), 1, 3),
        ]);
        let want = compose(vec![
            source(vec![vec![1], vec![3]], pair_ty()),
            record_of(pair_ty(), 0, 1),
        ]);
        assert_eq!(pruned(term), want);
    }

    /// A literal and a `const` read nothing of the input, and a projection inside the `const`'s
    /// argument is a read of some other value.
    #[test]
    fn a_literal_and_a_const_read_no_field() {
        let mut reads = Vec::new();
        assert!(collect_reads(
            &Expr::lit(Lit::Int(7)).with_ty(int_ty()),
            Reach::Whole,
            &mut reads
        ));

        let other = tuple_ty(vec![int_ty(); 2]);
        let argument = Expr::apply(
            Expr::var("pair").with_ty(other.clone()),
            project(1, other.clone()),
        )
        .with_ty(int_ty());
        let constant = Expr::apply(
            argument,
            Expr::builtin(Builtin::Const).with_ty(fun_ty(int_ty(), fun_ty(record_ty(), int_ty()))),
        )
        .with_ty(fun_ty(record_ty(), int_ty()));
        assert!(collect_reads(&constant, Reach::Whole, &mut reads));
        assert!(
            reads.is_empty(),
            "no field of the record is read: {reads:?}"
        );
    }

    /// A chain that is the source and a head the pass drops is the source itself, not a
    /// composition of one step.
    #[test]
    fn a_chain_left_with_only_the_source_is_the_source() {
        let term = compose(vec![source(vec![], record_ty()), project(2, record_ty())])
            .with_ty(data_fun_ty(positions(), int_ty()));
        assert_eq!(pruned(term), source(vec![vec![2]], int_ty()));
    }

    /// The steps before and after the pruned source stay where they are: `keys ≫ source ≫ .1 ≫ f`
    /// becomes `keys ≫ source(𝑆, [1]) ≫ f`.
    #[test]
    fn the_steps_around_a_pruned_source_are_kept() {
        let keys = || Expr::var("keys").with_ty(data_fun_ty(positions(), positions()));
        let term = compose(vec![
            keys(),
            source(vec![], record_ty()),
            project(1, record_ty()),
            double(),
        ]);
        let want = compose(vec![keys(), source(vec![vec![1]], int_ty()), double()]);
        assert_eq!(pruned(term), want);
    }
}

#[cfg(test)]
mod strength_part_tests {
    use super::*;
    use crate::ccl::RecordEntry;
    use crate::ccl::lambda_elim::strength_over;
    use crate::ccl::planning::test_helpers::{data_fun_ty, fun_ty, int_ty, tuple_ty};
    use crate::ccl::{Label, Lit, Name};

    /// One read a strength's mapped body makes of its row `(𝑥, 𝑣)`.
    #[derive(Clone, Copy, Debug)]
    enum Read {
        /// A path of `𝑥` after `.0`.
        Path(&'static [usize]),
        /// `𝑣`, `.1`.
        Value,
        /// A path of `𝑥`, then `neg`.
        PathThenNeg(&'static [usize]),
        /// `𝑣`, then `neg`.
        ValueThenNeg,
        /// `(path, .1) ▷ zip ≫ add`: a zip inside the body's zip.
        PathPlusValue(&'static [usize]),
    }

    fn pair_ty() -> Type {
        tuple_ty(vec![int_ty(), int_ty()])
    }

    /// The enclosing value `((Int, Int), (Int, Int), 0..3 ⤇ Int)`: two pairs to read paths of,
    /// and the collection the strength iterates.
    fn enclosing() -> Type {
        tuple_ty(vec![
            pair_ty(),
            pair_ty(),
            data_fun_ty(Type::UIntRange(3), int_ty()),
        ])
    }

    /// The row the body takes: the enclosing value and one value of the collection.
    fn row() -> Type {
        tuple_ty(vec![enclosing(), int_ty()])
    }

    /// The type a path of the enclosing value reaches.
    fn reached(path: &[usize]) -> Type {
        match path.len() {
            1 => pair_ty(),
            _ => int_ty(),
        }
    }

    fn neg() -> Expr {
        Expr::builtin(Builtin::Neg).with_ty(fun_ty(int_ty(), int_ty()))
    }

    /// `read` as a function of the row.
    fn arm(read: Read) -> Expr {
        let then_neg =
            |read: Expr| Expr::compose(vec![read, neg()]).with_ty(fun_ty(row(), int_ty()));
        match read {
            Read::PathThenNeg(path) => then_neg(arm(Read::Path(path))),
            Read::ValueThenNeg => then_neg(arm(Read::Value)),
            Read::PathPlusValue(path) => {
                let add = Expr::builtin(Builtin::BinOp(crate::ccl::BinOpKind::Arithmetic(
                    crate::ccl::ArithmeticKind::Add,
                )))
                .with_ty(fun_ty(pair_ty(), int_ty()));
                Expr::compose(vec![
                    zip_of(vec![arm(Read::Path(path)), arm(Read::Value)]),
                    add,
                ])
                .with_ty(fun_ty(row(), int_ty()))
            }
            Read::Value => Expr::proj_index(1).with_ty(fun_ty(row(), int_ty())),
            Read::Path(path) => {
                let mut domain = enclosing();
                let mut elts = vec![Expr::proj_index(0).with_ty(fun_ty(row(), enclosing()))];
                for (depth, &k) in path.iter().enumerate() {
                    let yields = reached(&path[..=depth]);
                    elts.push(Expr::proj_index(k).with_ty(fun_ty(domain, yields.clone())));
                    domain = yields;
                }
                Expr::compose(elts).with_ty(fun_ty(row(), reached(path)))
            }
        }
    }

    /// `(𝑓₁, …, 𝑓ₙ) ▷ zip` over the row.
    fn zip_of(arms: Vec<Expr>) -> Expr {
        let tys: Vec<Type> = arms.iter().map(|arm| arm.ty.clone()).collect();
        let yields = Type::Tuple(
            tys.iter()
                .map(|ty| ty.codomain().expect("a function"))
                .collect(),
        );
        apply_primitive(
            Expr::tuple(arms).with_ty(Type::Tuple(tys)),
            Builtin::Zip,
            fun_ty(row(), yields),
        )
    }

    /// `.2 ▷ strength_over ≫ body ▷ map` over [`enclosing`].
    fn chain(body: Expr) -> Expr {
        let source = Expr::proj_index(2).with_ty(fun_ty(
            enclosing(),
            data_fun_ty(Type::UIntRange(3), int_ty()),
        ));
        let strength = strength_over(source, &FunKind::Compute);
        let strengthened = strength.ty.codomain().expect("a function");
        let mapped = data_fun_ty(Type::UIntRange(3), body.ty.codomain().expect("a function"));
        let map = apply_primitive(body, Builtin::Map, Type::fun(strengthened, mapped.clone()));
        Expr::compose(vec![strength, map]).with_ty(Type::fun(enclosing(), mapped))
    }

    /// `expr` pruned, rendered, after planning's own check accepts its types.
    fn pruned(mut expr: Expr) -> String {
        run(&mut expr);
        let rendered = crate::ccl::symbolic::symbolic(&expr);
        if let Err(errors) = crate::ccl::planning::FragmentChecker::default().check(&expr) {
            panic!("the pruned term {rendered} is ill-typed: {errors:?}");
        }
        rendered
    }

    /// Every order of `items`.
    fn orders<T: Copy>(items: &[T]) -> Vec<Vec<T>> {
        if items.len() <= 1 {
            return vec![items.to_vec()];
        }
        let mut out = Vec::new();
        for (i, &first) in items.iter().enumerate() {
            let mut rest = items.to_vec();
            rest.remove(i);
            for mut tail in orders(&rest) {
                tail.insert(0, first);
                out.push(tail);
            }
        }
        out
    }

    /// For every order of `reads`, the body zipping them pairs `part`, and each read becomes
    /// the expression the table gives it. The part depends only on which paths are read.
    fn check_every_order(reads: &[(Read, &str)], part: &str) {
        for order in orders(reads) {
            let body = zip_of(order.iter().map(|(read, _)| arm(*read)).collect());
            let arms: Vec<&str> = order.iter().map(|(_, want)| *want).collect();
            assert_eq!(
                pruned(chain(body)),
                format!(
                    "(.2, {part}) ▷ strength_over ≫ ({}) ▷ zip ▷ map",
                    arms.join(", ")
                ),
                "reads in the order {:?}",
                order.iter().map(|(read, _)| *read).collect::<Vec<_>>()
            );
        }
    }

    /// Two disjoint paths and the value: the part zips the paths in path order.
    #[test]
    fn two_disjoint_paths_in_every_order() {
        check_every_order(
            &[
                (Read::Path(&[0, 0]), ".0 ≫ .0"),
                (Read::Path(&[1, 1]), ".0 ≫ .1"),
                (Read::Value, ".1"),
            ],
            "(.0 ≫ .0, .1 ≫ .1) ▷ zip",
        );
    }

    /// The same keys in the opposite order within a path are another path.
    #[test]
    fn paths_with_their_keys_swapped_in_every_order() {
        check_every_order(
            &[
                (Read::Path(&[1, 0]), ".0 ≫ .1"),
                (Read::Path(&[0, 1]), ".0 ≫ .0"),
                (Read::Value, ".1"),
            ],
            "(.0 ≫ .1, .1 ≫ .0) ▷ zip",
        );
    }

    /// Three paths of two depths: each read takes the position of its path in path order.
    #[test]
    fn three_paths_of_two_depths_in_every_order() {
        check_every_order(
            &[
                (Read::Path(&[1]), ".0 ≫ .2"),
                (Read::Path(&[0, 1]), ".0 ≫ .1"),
                (Read::Path(&[0, 0]), ".0 ≫ .0"),
                (Read::Value, ".1"),
            ],
            "(.0 ≫ .0, .0 ≫ .1, .1) ▷ zip",
        );
    }

    /// A path inside another is served by the shorter one: the part pairs it alone, and the
    /// longer read keeps its steps beyond it.
    #[test]
    fn a_path_inside_another_in_every_order() {
        check_every_order(
            &[
                (Read::Path(&[0]), ".0"),
                (Read::Path(&[0, 1]), ".0 ≫ .1"),
                (Read::Value, ".1"),
            ],
            ".0",
        );
        check_every_order(
            &[
                (Read::Path(&[1, 0]), ".0 ≫ .0"),
                (Read::Path(&[1]), ".0"),
                (Read::Path(&[1, 1]), ".0 ≫ .1"),
            ],
            ".1",
        );
    }

    /// A path inside one kept path, beside a disjoint one: the inner read steps to its kept
    /// path's position and then on.
    #[test]
    fn a_path_inside_another_beside_a_disjoint_one_in_every_order() {
        check_every_order(
            &[
                (Read::Path(&[0, 0]), ".0 ≫ .0 ≫ .0"),
                (Read::Path(&[0]), ".0 ≫ .0"),
                (Read::Path(&[1, 1]), ".0 ≫ .1"),
            ],
            "(.0, .1 ≫ .1) ▷ zip",
        );
    }

    /// A path read twice is paired once.
    #[test]
    fn a_path_read_twice_in_every_order() {
        check_every_order(
            &[
                (Read::Path(&[1, 0]), ".0"),
                (Read::Path(&[1, 0]), ".0"),
                (Read::Value, ".1"),
            ],
            ".1 ≫ .0",
        );
    }

    /// A zip inside a zip is read through, in every nesting order.
    #[test]
    fn a_zip_inside_a_zip_in_every_order() {
        let inner = [(Read::Path(&[0, 0]), ".0 ≫ .0"), (Read::Value, ".1")];
        let outer = (Read::Path(&[1, 1]), ".0 ≫ .1");
        for inner_order in orders(&inner) {
            let inner_body = || zip_of(inner_order.iter().map(|(read, _)| arm(*read)).collect());
            let inner_want = format!(
                "({}) ▷ zip",
                inner_order
                    .iter()
                    .map(|(_, want)| *want)
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            for inner_first in [true, false] {
                let (body, arms) = match inner_first {
                    true => (
                        zip_of(vec![inner_body(), arm(outer.0)]),
                        format!("{inner_want}, {}", outer.1),
                    ),
                    false => (
                        zip_of(vec![arm(outer.0), inner_body()]),
                        format!("{}, {inner_want}", outer.1),
                    ),
                };
                assert_eq!(
                    pruned(chain(body)),
                    format!(
                        "(.2, (.0 ≫ .0, .1 ≫ .1) ▷ zip) ▷ strength_over ≫ ({arms}) ▷ zip ▷ map"
                    ),
                );
            }
        }
    }

    /// Reads followed by a step, and a zip inside the body's zip: each read is retargeted and
    /// the step after it stays.
    #[test]
    fn reads_followed_by_steps_in_every_order() {
        check_every_order(
            &[
                (Read::PathThenNeg(&[0, 1]), ".0 ≫ .0 ≫ neg"),
                (Read::ValueThenNeg, ".1 ≫ neg"),
                (Read::PathPlusValue(&[1, 0]), "(.0 ≫ .1, .1) ▷ zip ≫ add"),
            ],
            "(.0 ≫ .1, .1 ≫ .0) ▷ zip",
        );
    }

    /// A strength inside another's body: the outer body reads its row's `.0` whole, as the
    /// inner strength's input, so the outer strength stays whole and the inner one pairs its
    /// part.
    #[test]
    fn a_strength_inside_another_pairs_only_its_own_part() {
        let inner = chain(arm(Read::Path(&[0, 0])));
        let inner_ty = inner.ty.codomain().expect("a function");
        let body = Expr::compose(vec![
            Expr::proj_index(0).with_ty(fun_ty(row(), enclosing())),
            inner,
        ])
        .with_ty(fun_ty(row(), inner_ty));
        assert_eq!(
            pruned(chain(body)),
            ".2 ▷ strength_over ≫ (.0 ≫ ((.2, .0 ≫ .0) ▷ strength_over ≫ .0 ▷ map)) ▷ map"
        );
    }

    /// Each row supplies a different collection of pairs. Only the first field of each
    /// value and the scalar part of the enclosing row reach the strength.
    #[test]
    fn both_sides_of_a_per_row_strength_project_before_pairing() {
        let collection = data_fun_ty(Type::UIntRange(3), pair_ty());
        let outer = tuple_ty(vec![int_ty(), collection.clone()]);
        let row = tuple_ty(vec![outer.clone(), pair_ty()]);
        let project =
            |index, domain, result| Expr::proj_index(index).with_ty(fun_ty(domain, result));
        let source = project(1, outer.clone(), collection);
        let strength = strength_over(source, &FunKind::Compute);
        let path = |first, domain: Type| {
            Expr::compose(vec![
                project(first, row.clone(), domain.clone()),
                project(0, domain, int_ty()),
            ])
            .with_ty(fun_ty(row.clone(), int_ty()))
        };
        let body = crate::ccl::lambda_elim::zip_pair(
            path(1, pair_ty()),
            path(0, outer.clone()),
            &FunKind::Compute,
        );
        let mapped = data_fun_ty(Type::UIntRange(3), pair_ty());
        let map = apply_primitive(
            body,
            Builtin::Map,
            fun_ty(strength.ty.codomain().unwrap(), mapped.clone()),
        );
        let term = Expr::compose(vec![strength, map]).with_ty(fun_ty(outer, mapped));
        assert_eq!(
            pruned(term),
            "(.1 ≫ .0 ▷ map, .0) ▷ strength_over ≫ (.1, .0) ▷ zip ▷ map"
        );
    }

    #[test]
    fn computing_both_value_fields_keeps_a_two_field_product() {
        let collection = data_fun_ty(Type::UIntRange(3), pair_ty());
        let row = tuple_ty(vec![collection.clone(), pair_ty()]);
        let field = |i| {
            Expr::compose(vec![
                Expr::proj_index(1).with_ty(fun_ty(row.clone(), pair_ty())),
                Expr::proj_index(i).with_ty(fun_ty(pair_ty(), int_ty())),
            ])
            .with_ty(fun_ty(row.clone(), int_ty()))
        };
        let body = crate::ccl::lambda_elim::zip_pair(field(1), field(0), &FunKind::Compute);
        let source = id().with_ty(fun_ty(collection.clone(), collection.clone()));
        let strength = strength_over(source, &FunKind::Compute);
        let map = apply_primitive(
            body,
            Builtin::Map,
            fun_ty(strength.ty.codomain().unwrap(), collection),
        );
        assert!(super::super::strength_values::factor(&strength, &map).is_none());
    }

    /// A single path read alone is the part, and the read becomes `.0`.
    #[test]
    fn a_single_path_is_the_part() {
        let body = arm(Read::Path(&[1, 1]));
        assert_eq!(
            pruned(chain(body)),
            "(.2, .1 ≫ .1) ▷ strength_over ≫ .0 ▷ map"
        );
    }

    /// A record of reads is read through to its fields.
    #[test]
    fn a_record_of_reads_is_read_through() {
        let fields: Vec<(Label, Expr)> = vec![
            ("v".into(), arm(Read::Value)),
            ("p".into(), arm(Read::Path(&[0, 1]))),
        ];
        let ty = Type::Record(
            fields
                .iter()
                .map(|(name, f)| (name.clone(), f.ty.clone()))
                .collect(),
        );
        let yields = Type::Record(vec![("v".into(), int_ty()), ("p".into(), int_ty())]);
        let body = apply_primitive(
            Expr::new(TypedExprNode::Record(RecordEntry::minted(fields))).with_ty(ty),
            Builtin::Zip,
            fun_ty(row(), yields),
        );
        assert_eq!(
            pruned(chain(body)),
            "(.2, .0 ≫ .1) ▷ strength_over ≫ (v: .1, p: .0) ▷ zip ▷ map"
        );
    }

    /// A `const` arm reads nothing of the row.
    #[test]
    fn a_const_arm_reads_nothing() {
        let seven = Expr::lit(Lit::Int(7)).with_ty(int_ty());
        let constant = apply_primitive(seven, Builtin::Const, fun_ty(row(), int_ty()));
        let body = zip_of(vec![constant, arm(Read::Path(&[0, 0]))]);
        assert_eq!(
            pruned(chain(body)),
            "(.2, .0 ≫ .0) ▷ strength_over ≫ (7 ▷ const, .0) ▷ zip ▷ map"
        );
    }

    /// A body that reads the enclosing value whole, or none of it, leaves the strength as it is.
    #[test]
    fn a_body_reading_the_value_whole_or_not_at_all_is_left_alone() {
        let whole = Expr::proj_index(0).with_ty(fun_ty(row(), enclosing()));
        for body in [
            zip_of(vec![whole, arm(Read::Path(&[0, 0]))]),
            arm(Read::Value),
        ] {
            let term = chain(body);
            let before = crate::ccl::symbolic::symbolic(&term);
            assert_eq!(pruned(term), before);
        }
    }

    /// A path ends before a dependent projection, whose type names its input: the part is the
    /// path up to it, and the dependent projection stays in the body. The hand-built dependent
    /// type has an untyped predicate, so the term is rendered without the fragment check.
    #[test]
    fn a_dependent_projection_ends_the_path() {
        let t = Name::fresh("t");
        let dependent = Type::Fun {
            binder: crate::ccl::FunBinder::Whole(t.clone()),
            fun_kind: FunKind::Compute,
            domain: Box::new(pair_ty()),
            codomain: Box::new(Type::refined_one(
                int_ty(),
                crate::ccl::Refinement::born(std::rc::Rc::new(Expr::var(t))),
            )),
            capabilities: crate::ccl::capabilities::Capabilities::none(),
        };
        let read = Expr::compose(vec![
            Expr::proj_index(0).with_ty(fun_ty(row(), enclosing())),
            Expr::proj_index(0).with_ty(fun_ty(enclosing(), pair_ty())),
            Expr::proj_index(1).with_ty(dependent),
        ])
        .with_ty(fun_ty(row(), int_ty()));
        let mut term = chain(read);
        run(&mut term);
        assert_eq!(
            crate::ccl::symbolic::symbolic(&term),
            "(.2, .0) ▷ strength_over ≫ (.0 ≫ .1) ▷ map"
        );
    }
}
