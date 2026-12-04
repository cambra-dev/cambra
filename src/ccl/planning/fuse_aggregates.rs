//! Fold several aggregations of one collection as one `aggregates`
//! (`src/ccl/design/optimization.md`, "Aggregations of one collection fold as one").

use smol_str::SmolStr;

use super::*;
use crate::ccl::expr::RecordEntry;
use crate::ccl::ty::{FunBinder, FunKind};
use crate::ccl::{AggregateComponent, AggregateKind, Aggregates, Label};

/// Rewrite every `zip` whose arms each aggregate an element-wise map of the zip's input into a
/// map to records followed by one `aggregates`:
///
/// ```text
/// (𝑎₁: 𝑔₁ ▷ map ≫ 𝛼₁, …, 𝑎ₙ: 𝑔ₙ ▷ map ≫ 𝛼ₙ) ▷ zip
///     ⟹  (𝑎₁: 𝑔₁, …, 𝑎ₙ: 𝑔ₙ) ▷ zip ▷ map ≫ aggregates(𝑎₁: 𝛼₁, …, 𝑎ₙ: 𝛼ₙ)
/// ```
///
/// The zip's input is a collection, `𝐷 ⤇ 𝑉`, and each `𝑔ᵢ` maps one element `𝑉 ⇒ 𝑊ᵢ`. A tuple
/// zip fuses the same way, its fields named by position. Bottom-up, so a zip inside an arm is
/// fused before the arm is read. An arm that filters its elements before it folds them becomes a
/// component with a keep field ([`arm_fold`]). A zip that has other arms besides at least two
/// such aggregations fuses those beside the others ([`fused_arms`]).
///
/// A run of adjacent `let`s that each aggregate an element-wise map of one let-bound collection
/// `𝑋` folds the same way, into one `let` of the `aggregates` that each binding projects:
///
/// ```text
/// let 𝑥₁ = (𝑋 ≫ 𝑔₁) ▷ 𝛼₁ in … let 𝑥ₙ = (𝑋 ≫ 𝑔ₙ) ▷ 𝛼ₙ in body
///     ⟹  let 𝑥 = (𝑋 ≫ (𝑔₁, …, 𝑔ₙ) ▷ zip) ▷ aggregates(_0: 𝛼₁, …) in let 𝑥₁ = 𝑥.0 in … body
/// ```
///
/// A binding that folds the elements of `𝑋` satisfying a predicate joins the run the same way,
/// with a keep field ([`folded_let`]).
///
/// The `let` rewrite runs before the walk descends, so it reads a run from its first binding: a
/// run fused from its second binding would leave the first beside an `aggregates`, which is no
/// component. The `zip` rewrite runs after the walk, so it reads arms already fused.
pub(super) fn fuse_aggregates(expr: &mut Expr) {
    fuse_let_run(expr);
    expr.walk_children_mut(fuse_aggregates);
    if let Some(fused) = fused_arms(None, expr) {
        *expr = fused;
        return;
    }
    // A zip whose arms read a pair the step before it builds ([`ArmZip`]).
    let TypedExprNode::Compose(elts) = &expr.node else {
        return;
    };
    let [.., pair, arms] = elts.as_slice() else {
        return;
    };
    let Some(fused) = fused_arms(Some(pair), arms) else {
        return;
    };
    let TypedExprNode::Compose(elts) = &mut expr.node else {
        unreachable!("matched above")
    };
    elts.truncate(elts.len() - 2);
    // The fused steps join the chain, which `simplify` left flat. A chain that was only the pair
    // and its arms is the fused steps themselves.
    let TypedExprNode::Compose(steps) = fused.node else {
        unreachable!("fused arms are a chain of steps")
    };
    elts.extend(steps);
    debug_assert!(elts.len() >= 2, "a chain holds at least two steps");
}

/// A `zip` of arms read over the group they fold. The arms read the group itself, or a pair of
/// it that the chain builds just before them:
///
/// ```text
/// (𝑎: 𝑟, 𝑏: 𝑠) ▷ zip                                  arms over the group
/// (𝑓₀, 𝑓₁) ▷ zip ≫ (𝑎: .0 ≫ 𝑟, 𝑏: .1 ≫ 𝑠) ▷ zip        arms over a pair of the group
/// ```
///
/// Lambda elimination builds the pair where a comprehension reads the group beside another
/// collection made of it: `(a=sum(g), b=sum([x for x in [y for y in g if 𝑝] if 𝑞]))` pairs `g`
/// with its filtered copy. The arms over the group are the case whose pair is `id`.
struct ArmZip<'a> {
    /// Each arm with the field its result is stored under, a record's label or a tuple
    /// position's field name, and a record arm's entry.
    arms: Vec<(SmolStr, Option<&'a RecordEntry>, &'a Expr)>,
    /// The pair's components, or `None` where the arms read the group itself.
    pair: Option<&'a [Expr]>,
    /// The group, a collection `𝐷 ⤇ 𝑉`.
    input: Type,
    /// What the zip yields: a record or a tuple of the arms' results.
    result: Type,
}

impl<'a> ArmZip<'a> {
    /// The arms of `arms`, read through `pair` where there is one.
    fn read(pair: Option<&'a Expr>, arms: &'a Expr) -> Option<Self> {
        let TypedExprNode::Apply { argument, function } = &arms.node else {
            return None;
        };
        if !is_builtin(function, Builtin::Zip) {
            return None;
        }
        let read: Vec<(SmolStr, Option<&RecordEntry>, &Expr)> = match &argument.node {
            TypedExprNode::Record(entries) => entries
                .iter()
                .map(|e| (e.label.runtime_key(), Some(e), &e.value))
                .collect(),
            TypedExprNode::Tuple(elts) => elts
                .iter()
                .enumerate()
                .map(|(i, e)| (crate::interpreter::tuple_field(i), None, e))
                .collect(),
            _ => return None,
        };
        // A codomain that reads the zip's input through a binder reads what the rewrite
        // replaces.
        if read.len() < 2 || !reads_no_binder(&arms.ty) {
            return None;
        }
        let (components, input) = match pair {
            None => (None, arms.ty.domain()?),
            Some(pair) => {
                if !reads_no_binder(&pair.ty) {
                    return None;
                }
                let TypedExprNode::Apply { argument, function } = &pair.node else {
                    return None;
                };
                if !is_builtin(function, Builtin::Zip) {
                    return None;
                }
                let TypedExprNode::Tuple(components) = &argument.node else {
                    return None;
                };
                (Some(components.as_slice()), pair.ty.domain()?)
            }
        };
        Some(ArmZip {
            arms: read,
            pair: components,
            input,
            result: arms.ty.codomain()?,
        })
    }

    /// The type of the field `field` of what the zip yields.
    fn result_of(&self, field: &SmolStr) -> Option<Type> {
        match self.result.peel_refinements() {
            Type::Record(fields) => fields
                .iter()
                .find(|(label, _)| label.runtime_key() == *field)
                .map(|(_, ty)| ty.clone()),
            Type::Tuple(elts) => self
                .arms
                .iter()
                .position(|(f, _, _)| f == field)
                .and_then(|i| elts.get(i).cloned()),
            _ => None,
        }
    }

    /// The arm `arm` of a zip over a pair, `.𝑖 ≫ 𝑟`, as a function of the group: `𝑓ᵢ ≫ 𝑟`, with
    /// an `id` component dropped.
    fn through_pair(&self, arm: &Expr) -> Option<Expr> {
        let components = self.pair.expect("the arms read a pair");
        let (head, rest) = match &arm.node {
            TypedExprNode::Compose(steps) => steps.split_first()?,
            _ => (arm, &[][..]),
        };
        let TypedExprNode::Proj(ProjKey::Index(i)) = head.node else {
            return None;
        };
        let component = components.get(i)?;
        let mut steps: Vec<Expr> = Vec::new();
        if !is_builtin(component, Builtin::Id) {
            match &component.node {
                TypedExprNode::Compose(inner) => {
                    steps.extend(inner.iter().map(Duplicate::duplicate))
                }
                _ => steps.push(component.duplicate()),
            }
        }
        steps.extend(rest.iter().map(Duplicate::duplicate));
        match steps.len() {
            0 => None,
            1 => steps.pop(),
            _ => Some(typed_compose(steps)),
        }
    }

    /// `arm` read as one component of the fused `aggregates` ([`arm_fold`]), an arm over the group
    /// as it is and one over a pair through its component.
    fn fold(&self, arm: &Expr, element: &Type) -> Option<Arm> {
        match self.pair {
            None => arm_fold(arm, element),
            Some(_) => arm_fold(&self.through_pair(arm)?, element),
        }
    }
}

/// The fused form of the zip `arms`, read through `pair` where there is one ([`ArmZip`]), where
/// at least two arms aggregate an element-wise map of the group. The result is a function of the
/// group.
///
/// Where every arm does, it is `row ▷ map ≫ aggregates(…)`. Otherwise the fused arms fold beside
/// the others, which read the pair as they did, and each field is read back into the zip's
/// shape:
///
/// ```text
/// pair ≫ (𝑎: 𝑟₁, 𝑏: 𝑟₂, 𝑐: 𝑠, 𝑑: 𝑡) ▷ zip
///     ⟹  (fused?: fused(𝑎: 𝑟₁, 𝑏: 𝑟₂), rest?: pair ≫ (𝑐: 𝑠, 𝑑: 𝑡) ▷ zip) ▷ zip
///          ≫ (𝑎: .fused? ≫ .𝑎, 𝑏: .fused? ≫ .𝑏, 𝑐: .rest? ≫ .𝑐, 𝑑: .rest? ≫ .𝑑) ▷ zip
/// ```
///
/// A lone unfused arm is `rest?` itself, `pair ≫ 𝑠`, read back as `.rest?`.
///
/// The fused arms read the group through their components of the pair, so a component a fused
/// arm reads becomes steps of the row. The arms left unfused read one copy of the pair together,
/// so the pair is built once for all of them, not once per arm.
fn fused_arms(pair: Option<&Expr>, arms: &Expr) -> Option<Expr> {
    let zip = ArmZip::read(pair, arms)?;
    let input = zip.input.peel_refinements().clone();
    let Type::Fun {
        fun_kind: FunKind::Data(_),
        codomain: element,
        ..
    } = &input
    else {
        return None;
    };
    let element = (**element).clone();
    // The recording spans the rewrite: reading an arm through the pair duplicates its component,
    // `arm_fold` duplicates its stages, and the subset form duplicates the pair and the unfused
    // arms. A zip whose arms do not fuse drops the copies, as transients of this node.
    let _g = provenance::enter(
        arms.node_id(),
        "planning.fuse_aggregates",
        provenance::Nature::Machinery,
    );
    let mut folds = Vec::with_capacity(zip.arms.len());
    let mut unfused = Vec::new();
    for (field, _, arm) in &zip.arms {
        match zip.fold(arm, &element) {
            Some(fold) => folds.push((field.clone(), fold)),
            None => unfused.push((field.clone(), *arm)),
        }
    }
    if folds.len() < 2 {
        return None;
    }
    // A zip over the group keeps its own type, a generalized one included. Over a pair, the
    // fused steps take the pair's input.
    let ty = match pair {
        None => arms.ty.clone(),
        Some(_) => Type::fun(zip.input.clone(), zip.result.clone()),
    };
    if unfused.is_empty() {
        return Some(fused(folds, &element, &input, zip.result.clone()).with_ty(ty));
    }
    let fused_names: Vec<SmolStr> = folds.iter().map(|(f, _)| f.clone()).collect();
    let record_of = |fields: &[SmolStr]| -> Option<Type> {
        Some(Type::record(
            fields
                .iter()
                .map(|f| Some((Label::from_runtime_key(f), zip.result_of(f)?)))
                .collect::<Option<Vec<_>>>()?,
        ))
    };
    let fused_ty = record_of(&fused_names)?;
    let fused = fused(folds, &element, &input, fused_ty.clone());

    // The arms left unfused, over what they read: `pair ≫ (𝑐: 𝑠, …) ▷ zip`, or `(𝑐: 𝑠, …) ▷ zip`
    // over the group. A lone one is the arm itself, `pair ≫ 𝑠`. Operator conversion compiles a
    // one-arm zip over a collection to a `RecordWrap` of the arm's values at the zip's level
    // (`zip_arms_named_at`), and a collection-valued arm's values there are no column; the
    // `a_subset_beside_a_collection_fuses` case fails without it. Two or more arms compile to a
    // `Zip`, which pairs collection-valued arms.
    let lone = match unfused.as_slice() {
        [(field, _)] => Some(field.clone()),
        _ => None,
    };
    let (rest_over, rest_ty) = match unfused.as_slice() {
        [(field, arm)] => (arm.duplicate(), zip.result_of(field)?),
        _ => {
            let names: Vec<SmolStr> = unfused.iter().map(|(f, _)| f.clone()).collect();
            let ty = record_of(&names)?;
            let rest_zip = record_zip(
                unfused
                    .iter()
                    .map(|(f, arm)| (f.clone(), arm.duplicate()))
                    .collect(),
                Type::fun(arms.ty.domain()?, ty.clone()),
            );
            (rest_zip, ty)
        }
    };
    let rest = match pair {
        Some(pair) => Expr::compose(vec![pair.duplicate(), rest_over])
            .with_ty(Type::fun(zip.input.clone(), rest_ty.clone())),
        None => rest_over,
    };

    // `(fused?: …, rest?: …) ▷ zip`, a function of the group.
    let fused_key = SmolStr::new(FUSED_FIELD);
    let rest_key = SmolStr::new(REST_FIELD);
    let inner_ty = Type::record(vec![
        (Label::from_runtime_key(&fused_key), fused_ty.clone()),
        (Label::from_runtime_key(&rest_key), rest_ty.clone()),
    ]);
    let inner = record_zip(
        vec![(fused_key.clone(), fused), (rest_key.clone(), rest)],
        Type::fun(zip.input.clone(), inner_ty.clone()),
    );

    // The zip's own shape, each field read from where it now stands.
    let read_back = |field: &SmolStr| -> Option<Expr> {
        let project = |key: &SmolStr, from: &Type, to: Type| {
            Expr::proj_field(Label::from_runtime_key(key)).with_ty(Type::fun(from.clone(), to))
        };
        if lone.as_ref() == Some(field) {
            return Some(project(&rest_key, &inner_ty, rest_ty.clone()));
        }
        let (key, part_ty) = if fused_names.contains(field) {
            (&fused_key, &fused_ty)
        } else {
            (&rest_key, &rest_ty)
        };
        Some(typed_compose(vec![
            project(key, &inner_ty, part_ty.clone()),
            project(field, part_ty, zip.result_of(field)?),
        ]))
    };
    let shape = match zip.arms.first() {
        Some((_, Some(_), _)) => {
            let entries = zip
                .arms
                .iter()
                .map(|(field, entry, _)| {
                    let entry = entry.expect("a record zip's arms are entries");
                    Some(RecordEntry {
                        label: entry.label.clone(),
                        label_occurrence: entry.label_occurrence.duplicate(),
                        value: read_back(field)?,
                    })
                })
                .collect::<Option<Vec<_>>>()?;
            let ty = Type::record(
                entries
                    .iter()
                    .map(|e| (e.label.clone(), e.value.ty.clone()))
                    .collect(),
            );
            Expr::new(TypedExprNode::Record(entries)).with_ty(ty)
        }
        _ => {
            let elts = zip
                .arms
                .iter()
                .map(|(field, _, _)| read_back(field))
                .collect::<Option<Vec<_>>>()?;
            let ty = Type::Tuple(elts.iter().map(|e| e.ty.clone()).collect());
            Expr::tuple(elts).with_ty(ty)
        }
    };
    let reshape = apply_primitive(shape, Builtin::Zip, Type::fun(inner_ty, zip.result.clone()));
    Some(Expr::compose(vec![inner, reshape]).with_ty(ty))
}

/// The fields of the intermediate record of a zip fused beside arms that do not fuse: the fused
/// arms' record and the other arms' record. A CHL identifier holds no `?` (the `Ident` token in
/// `chl-parser/src/lexer.rs`), so neither field is an arm's field.
const FUSED_FIELD: &str = "fused?";
const REST_FIELD: &str = "rest?";

/// `(𝑓₁: 𝑒₁, …) ▷ zip : ty`, each field labelled by its runtime key.
fn record_zip(fields: Vec<(SmolStr, Expr)>, ty: Type) -> Expr {
    let entries: Vec<RecordEntry> = fields
        .into_iter()
        .map(|(field, value)| RecordEntry {
            label: Label::from_runtime_key(&field),
            label_occurrence: crate::ccl::expr::Occurrence::mint(),
            value,
        })
        .collect();
    let arms_ty = Type::record(
        entries
            .iter()
            .map(|e| (e.label.clone(), e.value.ty.clone()))
            .collect(),
    );
    apply_primitive(
        Expr::new(TypedExprNode::Record(entries)).with_ty(arms_ty),
        Builtin::Zip,
        ty,
    )
}

/// `row ▷ map ≫ aggregates(…) : (𝐷 ⤇ 𝑉) ⇒ result_ty`, folding each of `arms` into its field.
fn fused(arms: Vec<(SmolStr, Arm)>, element: &Type, input: &Type, result_ty: Type) -> Expr {
    let mut fields = Vec::with_capacity(arms.len());
    let mut components = Vec::with_capacity(arms.len());
    for (field, Arm { map, keep, kind }) in arms {
        let keep = keep.map(|keep| {
            let name = keep_field(&field);
            fields.push((name.clone(), keep));
            name
        });
        fields.push((field.clone(), map));
        components.push(AggregateComponent {
            field: Some(field),
            kind,
            keep,
        });
    }
    let row = row(fields, element);
    let row_ty = row.ty.codomain().expect("a row map").clone();
    // `row ▷ map : (𝐷 ⤇ 𝑉) ⇒ (𝐷 ⤇ {𝑎₁: 𝑊₁, …})`: the input's own domain and binder, holding
    // records. The refinements of the input as a whole are peeled: they constrain values, which
    // the records replace.
    let rows_ty = with_codomain(input, row_ty);
    let mapped = apply_primitive(row, Builtin::Map, Type::fun(input.clone(), rows_ty.clone()));
    let aggregate = Expr::builtin(Builtin::Aggregates(Aggregates::new(components)))
        .with_ty(Type::fun(rows_ty, result_ty.clone()));
    Expr::compose(vec![mapped, aggregate]).with_ty(Type::fun(input.clone(), result_ty))
}

/// `(𝑓₁: 𝑔₁, …) ▷ zip : 𝑉 ⇒ {𝑓₁: 𝑊₁, …}`, the record each `element` maps to, with each field
/// labelled by its runtime key: the field an `aggregates` component names.
fn row(fields: Vec<(SmolStr, Expr)>, element: &Type) -> Expr {
    let entries: Vec<RecordEntry> = fields
        .into_iter()
        .map(|(field, map)| RecordEntry {
            label: Label::from_runtime_key(&field),
            label_occurrence: crate::ccl::expr::Occurrence::mint(),
            value: map,
        })
        .collect();
    let maps_ty = Type::record(
        entries
            .iter()
            .map(|e| (e.label.clone(), e.value.ty.clone()))
            .collect(),
    );
    let row_ty = Type::record(
        entries
            .iter()
            .map(|e| {
                let value = e.value.ty.codomain().expect("an element map").clone();
                (e.label.clone(), value)
            })
            .collect(),
    );
    apply_primitive(
        Expr::new(TypedExprNode::Record(entries)).with_ty(maps_ty),
        Builtin::Zip,
        Type::fun(element.clone(), row_ty),
    )
}

/// The field of a row that holds whether the component folding `field` folds the row. An arm's
/// field is a CHL label or a tuple position's name, and neither holds `?`, so the name is no
/// other field's.
fn keep_field(field: &SmolStr) -> SmolStr {
    smol_str::format_smolstr!("{field}?")
}

/// An arm of a fused `zip` read as one component of the `aggregates`: the map from an element to
/// the value it folds, the predicate on an element that says whether it is folded, and the kind it
/// folds by.
struct Arm {
    map: Expr,
    keep: Option<Expr>,
    kind: AggregateKind,
}

/// An arm that folds an element-wise map of its input, read as one component, with its map and
/// its predicate retyped to take one `element`. The arm is a bare `𝛼`, whose map `simplify`
/// removed as `id`, or a chain `𝑠₁ ≫ … ≫ 𝑠ₖ ≫ 𝛼`. Each step `𝑠ᵢ` is an element map `𝑔 ▷ map`
/// or a per-group filter `𝑞 ▷ filter_values ▷ map`. Each filter reads the element as the maps
/// before it leave it, so its predicate is those maps then `𝑞`, and the keep predicate is the
/// conjunction of the filters'. The maps and the filters after the first filter must
/// [fault nowhere](faults_nowhere).
///
/// A constant arm reaches here as planning writes a comprehension whose body reads no element,
/// `(map_domain, 𝑐 ▷ const) ▷ curry_over ≫ 𝛼`: over the input's own keys, which is
/// `(𝑐 ▷ const) ▷ map`.
fn arm_fold(arm: &Expr, element: &Type) -> Option<Arm> {
    let id = || Expr::builtin(Builtin::Id).with_ty(Type::fun(element.clone(), element.clone()));
    if let TypedExprNode::Builtin(fold) = &arm.node {
        let kind = fold.as_aggregate().filter(is_component)?;
        return Some(Arm {
            map: id(),
            keep: None,
            kind,
        });
    }
    let TypedExprNode::Compose(elts) = &arm.node else {
        return None;
    };
    let (fold, steps) = elts.split_last()?;
    let TypedExprNode::Builtin(fold) = &fold.node else {
        return None;
    };
    let kind = fold.as_aggregate().filter(is_component)?;
    if let [step] = steps
        && let Some(constant) = constant_over_own_keys(step, element)
    {
        return Some(Arm {
            map: constant,
            keep: None,
            kind,
        });
    }
    // The element maps so far, and the conjunction of the filters' predicates so far.
    let mut maps: Vec<Expr> = Vec::new();
    let mut keep: Option<Expr> = None;
    for step in steps {
        let TypedExprNode::Apply { argument, function } = &step.node else {
            return None;
        };
        if !is_builtin(function, Builtin::Map) {
            return None;
        }
        let (stage, is_filter) = match &argument.node {
            TypedExprNode::Apply {
                argument: predicate,
                function: filter,
            } if is_builtin(filter, Builtin::FilterValues) => (&**predicate, true),
            _ => (&**argument, false),
        };
        // Each stage takes the element as the maps before it leave it.
        let takes = maps.last().map_or_else(
            || element.clone(),
            |m| m.ty.codomain().expect("a map").clone(),
        );
        if stage.ty.domain()?.peel_refinements() != takes.peel_refinements() {
            return None;
        }
        // Each stage, a map or a predicate, becomes a field of the row, so it must keep every
        // element: one it drops, at a `variant_project` say, would drop from every component's
        // row.
        if !crate::ccl::simplify::preserves_domain(stage) {
            return None;
        }
        // A stage after a filter, a map or another filter, runs fused on the elements the filter
        // drops, so it must fault nowhere.
        if keep.is_some() && !faults_nowhere(stage) {
            return None;
        }
        if is_filter {
            // The filter's predicate conjoins the keep field.
            let predicate = chain(
                maps.iter()
                    .map(Duplicate::duplicate)
                    .chain([stage.duplicate()])
                    .collect(),
            );
            keep = join::combine_predicates(keep, Some(predicate));
        } else {
            maps.push(stage.duplicate());
        }
    }
    let map = if maps.is_empty() { id() } else { chain(maps) };
    Some(Arm { map, keep, kind })
}

/// `𝑔₁ ≫ … ≫ 𝑔ₙ`, or `𝑔₁` alone.
fn chain(mut maps: Vec<Expr>) -> Expr {
    match maps.len() {
        1 => maps.pop().expect("one map"),
        _ => typed_compose(maps),
    }
}

/// Whether `map` cannot fault on any element: a chain of projections, `id`, constants of
/// literals, comparisons, boolean logic, and a `zip` of such maps.
///
/// A map after a filter runs only on the elements the filter keeps
/// (`filter_values`, `src/ccl/ops.rs`), and the fused row runs it on every element. A map that
/// faults on an element the filter drops, `//` by zero say, would fault in the fused form only.
/// No operation records whether it is partial, so this admits only forms that fault on no input.
/// Arithmetic is left out: `//` faults at zero.
fn faults_nowhere(map: &Expr) -> bool {
    match &map.node {
        TypedExprNode::Proj(_) | TypedExprNode::Builtin(Builtin::Id | Builtin::NotFn) => true,
        TypedExprNode::Builtin(Builtin::BinOp(op)) => {
            matches!(op, BinOpKind::Compare(_) | BinOpKind::BoolLogic(_))
        }
        TypedExprNode::Compose(elts) => elts.iter().all(faults_nowhere),
        TypedExprNode::Apply { argument, function } if is_builtin(function, Builtin::Const) => {
            matches!(argument.node, TypedExprNode::Lit(_))
        }
        TypedExprNode::Apply { argument, function } if is_builtin(function, Builtin::Zip) => {
            match &argument.node {
                TypedExprNode::Tuple(elts) => elts.iter().all(faults_nowhere),
                TypedExprNode::Record(entries) => entries.iter().all(|e| faults_nowhere(&e.value)),
                _ => false,
            }
        }
        _ => false,
    }
}

/// `(map_domain, 𝑐 ▷ const) ▷ curry_over` read as `𝑐 ▷ const`, taking one `element`.
fn constant_over_own_keys(step: &Expr, element: &Type) -> Option<Expr> {
    let TypedExprNode::Apply { argument, function } = &step.node else {
        return None;
    };
    if !is_builtin(function, Builtin::CurryOver) {
        return None;
    }
    let TypedExprNode::Tuple(pair) = &argument.node else {
        return None;
    };
    let [keys, morphism] = pair.as_slice() else {
        return None;
    };
    if !is_builtin(keys, Builtin::MapDomain) {
        return None;
    }
    let TypedExprNode::Apply {
        argument: constant,
        function: konst,
    } = &morphism.node
    else {
        return None;
    };
    if !is_builtin(konst, Builtin::Const) {
        return None;
    }
    let value_ty = constant.ty.clone();
    Some(apply_primitive(
        (**constant).duplicate(),
        Builtin::Const,
        Type::fun(element.clone(), value_ty),
    ))
}

/// `collection`, a data function, with its codomain replaced by `codomain`.
fn with_codomain(collection: &Type, codomain: Type) -> Type {
    let Type::Fun {
        binder,
        fun_kind,
        domain,
        capabilities,
        ..
    } = collection
    else {
        unreachable!("the zip's input is a collection: {collection}")
    };
    Type::Fun {
        binder: binder.clone(),
        fun_kind: fun_kind.clone(),
        domain: domain.clone(),
        codomain: Box::new(codomain),
        capabilities: capabilities.clone(),
    }
}

/// One `let` of a run that [`fuse_let_run`] folds: its source, and its element map and
/// aggregation.
struct Folded {
    source: Source,
    map: Expr,
    keep: Option<Expr>,
    kind: AggregateKind,
}

/// The collection an aggregated `let` reads.
enum Source {
    /// A let-bound collection, read by name.
    Var(Name, Type),
    /// The `iterate` that enumerates a domain, for a comprehension whose body reads no element.
    Domain(Type),
}

/// Fold the run of aggregated `let`s that starts at `expr` into one, where the run holds at
/// least two over one let-bound collection.
fn fuse_let_run(expr: &mut Expr) {
    if !matches!(expr.node, TypedExprNode::Let { .. }) {
        return;
    }
    let _g = provenance::enter(
        expr.node_id(),
        "planning.fuse_aggregates",
        provenance::Nature::Machinery,
    );
    // The run's `let`s, outermost first, each read as a fold.
    let mut run: Vec<(Name, Folded)> = Vec::new();
    let mut node = &*expr;
    while let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &node.node
    {
        let Some(folded) = folded_let(bound_expr) else {
            break;
        };
        // A later binding's map and predicate must not read an earlier binding, which the
        // fused `let` binds only after the fold.
        let reads = |name: &Name| {
            ccl_utils::count_free(name, &folded.map) > 0
                || folded
                    .keep
                    .as_ref()
                    .is_some_and(|keep| ccl_utils::count_free(name, keep) > 0)
        };
        if run.iter().any(|(name, _)| reads(name)) {
            break;
        }
        run.push((binding.name.clone(), folded));
        node = body;
    }
    // The run's collection, which every `let` reads by name or by its domain.
    let Some((name, collection)) = run.iter().find_map(|(_, f)| match &f.source {
        Source::Var(name, ty) => Some((name.clone(), ty.clone())),
        Source::Domain(_) => None,
    }) else {
        return;
    };
    // An `iterate` enumerates its domain, refinements included, so it reads the collection's
    // keys exactly where the two domains are one type.
    let domain = collection.peel_refinements().domain();
    let same = |f: &Folded| match &f.source {
        Source::Var(n, _) => *n == name,
        Source::Domain(d) => Some(d) == domain.as_ref(),
    };
    let len = run.iter().take_while(|(_, f)| same(f)).count();
    if len < 2 {
        return;
    }
    run.truncate(len);
    let Type::Fun {
        codomain: element, ..
    } = collection.peel_refinements()
    else {
        return;
    };
    let element = (**element).clone();

    let mut fields = Vec::with_capacity(len);
    let mut components = Vec::with_capacity(len);
    let mut results = Vec::with_capacity(len);
    for (i, (_, folded)) in run.into_iter().enumerate() {
        let field = crate::interpreter::tuple_field(i);
        let keep = folded.keep.map(|keep| {
            let name = keep_field(&field);
            fields.push((name.clone(), keep));
            name
        });
        components.push(AggregateComponent {
            field: Some(field.clone()),
            kind: folded.kind,
            keep,
        });
        let map = match folded.source {
            Source::Var(..) => folded.map,
            // A constant read per key is the same constant per element.
            Source::Domain(_) => {
                let TypedExprNode::Apply { argument, .. } = folded.map.node else {
                    unreachable!("a domain's map is a constant")
                };
                let value_ty = argument.ty.clone();
                apply_primitive(
                    *argument,
                    Builtin::Const,
                    Type::fun(element.clone(), value_ty),
                )
            }
        };
        fields.push((field, map));
    }
    // Each `let`'s result type, its binder's type.
    let mut node = &*expr;
    for _ in 0..len {
        let TypedExprNode::Let { binding, body, .. } = &node.node else {
            unreachable!("the run is a chain of `let`s")
        };
        results.push(binding.ty.clone());
        node = body;
    }
    let row = row(fields, &element);
    let rows = typed_compose(vec![Expr::var(name).with_ty(collection), row]);
    let result_ty = Type::Tuple(results.clone());
    let fused = apply_primitive(
        rows,
        Builtin::Aggregates(Aggregates::new(components)),
        result_ty.clone(),
    );
    let aggregates = Name::fresh("__aggregates");

    // Each `let` of the run binds its projection of the `aggregates`.
    let mut node = &mut *expr;
    for (i, result) in results.into_iter().enumerate() {
        let TypedExprNode::Let {
            bound_expr, body, ..
        } = &mut node.node
        else {
            unreachable!("the run is a chain of `let`s")
        };
        let projection = Expr::new(TypedExprNode::Proj(ProjKey::Index(i)))
            .with_ty(Type::fun(result_ty.clone(), result.clone()));
        **bound_expr = Expr::apply(
            Expr::var(aggregates.clone()).with_ty(result_ty.clone()),
            projection,
        )
        .with_ty(result);
        node = body;
    }
    let run = std::mem::replace(expr, Expr::new(TypedExprNode::Abstract));
    let ty = run.ty.clone();
    *expr =
        Expr::let_bind(aggregates, crate::ccl::expr::Occurrence::mint(), fused, run).with_ty(ty);
}

/// A `let`'s initializer read as a fold of an element-wise map of a collection: `(𝑋 ≫ 𝑔) ▷ 𝛼`
/// over a let-bound `𝑋`, `𝑋 ▷ 𝛼` folding its elements as they are, or `(iterate ≫ 𝑐 ▷ const)
/// ▷ 𝛼` over a domain. A domain's map is `𝑐 ▷ const` as written; the fused map retypes it.
///
/// `(iterate ▷ ((𝑋 ≫ 𝑞) ▷ restrict) ≫ cast(𝑣) ≫ …) ▷ 𝛼` folds the elements of `𝑋` that satisfy
/// `𝑞`, with `𝑞` its predicate. Its map reads `𝑣` at each kept key, so it must
/// [fault nowhere](faults_nowhere).
fn folded_let(bound: &Expr) -> Option<Folded> {
    let TypedExprNode::Apply { argument, function } = &bound.node else {
        return None;
    };
    let TypedExprNode::Builtin(fold) = &function.node else {
        return None;
    };
    let kind = fold.as_aggregate().filter(is_component)?;
    let collection_var = |e: &Expr| match &e.node {
        TypedExprNode::Var(name)
            if matches!(
                e.ty.peel_refinements(),
                Type::Fun {
                    fun_kind: FunKind::Data(_),
                    ..
                }
            ) =>
        {
            Some(Source::Var(name.clone(), e.ty.clone()))
        }
        _ => None,
    };
    if let Some(source) = collection_var(argument) {
        let element = argument.ty.peel_refinements().codomain()?.clone();
        let id = Expr::builtin(Builtin::Id).with_ty(Type::fun(element.clone(), element));
        return Some(Folded {
            source,
            map: id,
            keep: None,
            kind,
        });
    }
    let TypedExprNode::Compose(elts) = &argument.node else {
        return None;
    };
    let (head, rest) = elts.split_first()?;
    if let Some((name, collection, keep)) = restricted_source(head) {
        let element = collection.peel_refinements().codomain()?.clone();
        let (cast, after) = rest.split_first()?;
        let TypedExprNode::Cast { value, .. } = &cast.node else {
            return None;
        };
        // The value the cast reads at each kept key, as a map of the collection's element.
        let read = match &value.node {
            TypedExprNode::Var(n) if *n == name => {
                Expr::builtin(Builtin::Id).with_ty(Type::fun(element.clone(), element.clone()))
            }
            TypedExprNode::Apply {
                argument: constant,
                function,
            } if is_builtin(function, Builtin::Const) => apply_primitive(
                (**constant).duplicate(),
                Builtin::Const,
                Type::fun(element.clone(), constant.ty.clone()),
            ),
            TypedExprNode::Compose(elts)
                if matches!(elts.first().map(|e| &e.node), Some(TypedExprNode::Var(n)) if *n == name)
                    && elts.len() > 1 =>
            {
                chain(elts[1..].iter().map(Duplicate::duplicate).collect())
            }
            _ => return None,
        };
        // The read and the maps after it run only at the keys the restriction keeps.
        if !(faults_nowhere(&read) && after.iter().all(faults_nowhere)) {
            return None;
        }
        let map = chain(
            std::iter::once(read)
                .chain(after.iter().map(Duplicate::duplicate))
                .collect(),
        );
        return Some(Folded {
            source: Source::Var(name, collection),
            map,
            keep: Some(keep),
            kind,
        });
    }
    if ccl_utils::is_iterate_marker(head) {
        let [constant] = rest else {
            return None;
        };
        let TypedExprNode::Apply { function, .. } = &constant.node else {
            return None;
        };
        if !is_builtin(function, Builtin::Const) {
            return None;
        }
        return Some(Folded {
            source: Source::Domain(head.ty.domain()?.clone()),
            map: constant.duplicate(),
            keep: None,
            kind,
        });
    }
    let source = collection_var(head)?;
    // The maps must keep every key: one they drop would drop from every component's row.
    if !rest.iter().all(crate::ccl::simplify::preserves_domain) {
        return None;
    }
    let map = match rest {
        [] => return None,
        [g] => g.duplicate(),
        gs => typed_compose(gs.iter().map(Duplicate::duplicate).collect()),
    };
    Some(Folded {
        source,
        map,
        keep: None,
        kind,
    })
}

/// The let-bound collection an iteration restricted by a predicate on its elements reads, its
/// type, and the predicate: `iterate ▷ ((𝑋 ≫ 𝑞) ▷ restrict)`, which iterates the keys of `𝑋`
/// whose elements satisfy `𝑞`. The `iterate` enumerates the domain of `𝑋`.
fn restricted_source(head: &Expr) -> Option<(Name, Type, Expr)> {
    let TypedExprNode::Apply {
        argument: iteration,
        function,
    } = &head.node
    else {
        return None;
    };
    if !(is_builtin(iteration, Builtin::Iterate) || ccl_utils::is_iterate_marker(iteration)) {
        return None;
    }
    let TypedExprNode::Apply {
        argument: predicate,
        function: restrict,
    } = &function.node
    else {
        return None;
    };
    if !is_builtin(restrict, Builtin::Restrict) {
        return None;
    }
    let TypedExprNode::Compose(elts) = &predicate.node else {
        return None;
    };
    let (collection, q) = elts.split_first()?;
    let TypedExprNode::Var(name) = &collection.node else {
        return None;
    };
    // The predicate becomes the keep field of the row, so it must keep every element.
    if q.is_empty() || !q.iter().all(crate::ccl::simplify::preserves_domain) {
        return None;
    }
    // The iteration enumerates the collection's own keys, refinements included.
    if iteration.ty.domain()? != collection.ty.peel_refinements().domain()? {
        return None;
    }
    Some((
        name.clone(),
        collection.ty.clone(),
        chain(q.iter().map(Duplicate::duplicate).collect()),
    ))
}

/// Whether the function type `ty` reads its input through no binder, so a rewrite may build its
/// steps' types from its domain and codomain alone.
fn reads_no_binder(ty: &Type) -> bool {
    match ty.peel_refinements() {
        Type::Poly(p) if p.is_generalized() => reads_no_binder(&p.body),
        Type::Fun { binder, .. } => matches!(binder, FunBinder::None),
        _ => false,
    }
}

/// Whether `kind` can be one component of several ([`Aggregates`]): a total fold.
fn is_component(kind: &AggregateKind) -> bool {
    !kind.is_partial()
}
