//! A loop step cut at its completions (`src/ccl/design/mutability.md`, "A loop step cut at its
//! completions").
//!
//! A step that feeds a request to a `with begin():` block and reads the block's value at its own
//! position cannot be one value per position: the value depends on the commit, and the commit on
//! the request. [`cut_at_completions`] splits the writer body the walk built into step values
//! over the loop's positions, by what each part of it is computed from. The first holds
//! everything that reads no completion of the step. Each later one holds what reads a completion
//! of a request the one before it feeds, and reads the values computed before it off a tap of
//! the one before it.

use super::{FeedSite, binding, tvar};
use crate::ccl::ccl_utils::{closed_let_type, free_names, tag_test, tap_fired};
use crate::ccl::infer::solver::Closed;
use crate::ccl::provenance;
use crate::ccl::subst::{Subst, type_free_vars};
use crate::ccl::{
    BaseType, Branch, Builtin, Expr, F_WRITES, FieldKey, Label, Lit, Name, Occurrence, RecordEntry,
    Type, TypedExprNode,
};
use std::collections::{BTreeSet, HashMap, HashSet};

/// The request channels each name's value is computed from at the same position, directly or
/// through the values it reads: the requests its value is a completion of ([`completions_of`]).
pub(crate) type Completions = HashMap<Name, HashSet<Name>>;

/// The request channels each binder in `expr` is computed from at the same position. A read in
/// the history slot of a `get_prev_*` guard reads earlier positions only, so it counts for
/// none: a block's value is a completion of its own request, and not of the requests of the
/// other blocks on its store, which reach it through the store's history. Empty where `expr`
/// declares no request channel.
pub(super) fn completions_of(expr: &Expr) -> Completions {
    let mut definitions: Vec<(&Name, &Expr)> = Vec::new();
    collect_bindings(expr, &mut definitions);
    let requests: HashSet<&Name> = definitions
        .iter()
        .map(|(n, _)| *n)
        .filter(|n| n.is_request())
        .collect();
    if requests.is_empty() {
        return Completions::new();
    }
    let live: BTreeSet<Name> = definitions.iter().map(|(n, _)| (*n).clone()).collect();
    let reads: Vec<(&Name, BTreeSet<Name>)> = definitions
        .iter()
        .map(|(n, definition)| {
            let mut reads = BTreeSet::new();
            crate::ccl::letrec::collect_noncausal_refs(definition, &live, &mut reads);
            (*n, reads)
        })
        .collect();
    let mut completions: Completions = reads
        .iter()
        .map(|(n, r)| {
            let direct = r.iter().filter(|m| requests.contains(m)).cloned().collect();
            ((*n).clone(), direct)
        })
        .collect();
    loop {
        let mut changed = false;
        for (n, r) in &reads {
            let gained: HashSet<Name> = r
                .iter()
                .filter_map(|m| completions.get(m))
                .flatten()
                .filter(|c| !completions[*n].contains(*c))
                .cloned()
                .collect();
            if !gained.is_empty() {
                completions
                    .get_mut(*n)
                    .expect("every binder has an entry")
                    .extend(gained);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    completions.retain(|_, c| !c.is_empty());
    completions
}

/// Each `let` and recurrence binder in `expr` with its definition.
fn collect_bindings<'e>(expr: &'e Expr, out: &mut Vec<(&'e Name, &'e Expr)>) {
    match &expr.node {
        TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } => out.push((&binding.name, bound_expr)),
        TypedExprNode::LetRec { bindings, .. } => {
            out.extend(bindings.iter().map(|(b, definition)| (&b.name, definition)));
        }
        _ => {}
    }
    expr.walk_children(|c| collect_bindings(c, out));
}

/// A writer body cut at its completions ([`cut_at_completions`]).
pub(super) struct Cut {
    /// The step values in order. The first is over the loop's item, and each after it over the
    /// tap of the one before it.
    pub(super) steps: Vec<Step>,
    /// The step value whose decision writes the loop's variables. Where the loop has variables
    /// its body's parameter is the tuple of their snapshots, then its item, and it is the
    /// recurrence.
    pub(super) writer: usize,
    /// The first step value that reads the variables' snapshots, or the writer where none before
    /// it does. It and each step value after it up to the writer read the variables' values at
    /// the end of the previous position, so each takes their snapshots beside its item, as the
    /// writer does.
    pub(super) recurrence: usize,
}

/// One step value of a cut writer body.
pub(super) struct Step {
    /// `λ 𝑞 → …`, its decision at its parameter.
    pub(super) body: Expr,
    /// For a step value after the first, the field of the decision of the one before it whose
    /// tap holds its item, and its item's type: the record of the values the step values before
    /// it computed that it and the step values after it read.
    pub(super) crossing: Option<(Label, Type)>,
    /// The feeds whose taps its decision carries, each with its index among the walk's feeds,
    /// which is source order. A later step value's feed's row reads its item for each value it
    /// read that crosses into the step.
    pub(super) feeds: Vec<(usize, FeedSite)>,
}

/// One binding of a writer body's chain, a `let` or a recurrence group, its body detached.
struct Entry {
    node: Expr,
    reads: BTreeSet<Name>,
}

impl Entry {
    fn binders(&self) -> Vec<(&Name, &Type)> {
        match &self.node.node {
            TypedExprNode::Let { binding, .. } => vec![(&binding.name, &binding.ty)],
            TypedExprNode::LetRec { bindings, .. } => {
                bindings.iter().map(|(b, _)| (&b.name, &b.ty)).collect()
            }
            _ => unreachable!("a chain entry is a binding"),
        }
    }
}

/// Cut `body`, a writer body `λ 𝑝 → chain ending in its decision` that the walk built with the
/// taps of `feeds`, at the completions of its step. Where `snapshots` is not 0, `𝑝` is the tuple
/// of that many variables' snapshots, then the item.
///
/// A completion of the step is a value computed from a request channel that one of the step's
/// own taps feeds. Each binding of the chain and each field of the decision has a level: the
/// highest of the levels of the bindings it reads, and one more than the level of the tap feeding
/// each request channel a completion it reads is computed from. The step value at level 𝑘 holds
/// the bindings and the fields of level 𝑘. A snapshot is the variable's value at the end of the
/// previous position, so a step value at any level reads it. Each step value from the first that
/// reads one up to the writer takes the snapshots beside its item ([`Cut::recurrence`]).
///
/// # Errors
///
/// [`UNORDERED_STEP`], where a binding of the step both feeds a request and reads a completion
/// of it: no order of step values computes it.
pub(super) fn cut_at_completions(
    body: Expr,
    mut feeds: Vec<FeedSite>,
    snapshots: usize,
    completions: &Completions,
) -> Result<Cut, &'static str> {
    let fed: HashSet<&Name> = feeds.iter().map(|f| &f.defer).collect();
    let reads_completion = |n: &Name| {
        completions
            .get(n)
            .is_some_and(|channels| channels.iter().any(|c| fed.contains(c)))
    };
    if fed.is_empty() || !free_names(&body).iter().any(reads_completion) {
        return Ok(uncut(body, feeds));
    }
    let _g = provenance::enter(body.node_id(), "letrec.cut", provenance::Nature::Expansion);
    let mut lambda = body;
    let TypedExprNode::Lambda {
        params,
        body: chain,
    } = &mut lambda.node
    else {
        panic!(
            "letrec phase: a writer body is a lambda, got {}",
            crate::ccl::symbolic::symbolic(&lambda)
        )
    };
    let [param] = params.as_slice() else {
        panic!("letrec phase: a writer body takes one parameter")
    };
    let (param, param_ty) = (param.name.clone(), param.ty.clone());
    let mut entries = Vec::new();
    let mut tail = std::mem::take(&mut **chain);
    while matches!(
        tail.node,
        TypedExprNode::Let { .. } | TypedExprNode::LetRec { .. }
    ) {
        let rest = take_body(&mut tail);
        entries.push(Entry {
            reads: entry_reads(&tail),
            node: tail,
        });
        tail = rest;
    }
    let TypedExprNode::Record(fields) = &mut tail.node else {
        panic!(
            "letrec phase: a writer body ends in its decision record, got {}",
            crate::ccl::symbolic::symbolic(&tail)
        )
    };
    // A field reads what its value reads, and a tap's row too, which a later step states over
    // its own item.
    let mut fields: Vec<(RecordEntry, BTreeSet<Name>)> = std::mem::take(fields)
        .into_iter()
        .map(|f| {
            let mut reads = free_names(&f.value);
            if let Some(feed) = feeds.iter().find(|feed| feed.field == f.label) {
                reads.extend(type_free_vars(&feed.value.row));
            }
            (f, reads)
        })
        .collect();
    let channel_of: HashMap<&Label, &Name> = feeds.iter().map(|f| (&f.field, &f.defer)).collect();
    let writes = fields
        .iter()
        .position(|(f, _)| f.label == F_WRITES)
        .expect("a writer decision has its writes");

    // A branch merge's slots are levelled apart: a slot that feeds a request stands below one
    // that reads the request's completion.
    let merges = slot_entries(&mut entries, &mut fields, &feeds);
    let Levels {
        entries: mut entry_level,
        fields: field_level,
        channels: channel_level,
    } = levels(&entries, &fields, &channel_of, completions).ok_or(UNORDERED_STEP)?;
    let slot_reads = split_merges(
        &mut entries,
        &mut entry_level,
        merges,
        &channel_level,
        completions,
    );
    for e in &mut entries {
        if slot_reads.iter().any(|(slot, _)| e.reads.contains(slot)) {
            for (slot, read) in &slot_reads {
                replace_var(&mut e.node, slot, read);
            }
            e.reads = entry_reads(&e.node);
        }
    }
    for (f, reads) in &mut fields {
        if slot_reads.iter().any(|(slot, _)| reads.contains(slot)) {
            for (slot, read) in &slot_reads {
                replace_var(&mut f.value, slot, read);
                reads.remove(slot);
            }
            reads.extend(free_names(&f.value));
        }
    }
    let last = entry_level
        .iter()
        .chain(&field_level)
        .copied()
        .max()
        .unwrap_or(0);
    if last == 0 {
        // The completions it reads are of requests other steps feed.
        tail.node = TypedExprNode::Record(fields.into_iter().map(|(f, _)| f).collect());
        **chain = close(entries.into_iter().map(|e| e.node).collect(), tail);
        retype_lambda(&mut lambda);
        return Ok(uncut(lambda, feeds));
    }
    let writer = field_level[writes];
    // The first level below the writer's that reads a snapshot.
    let recurrence = entries
        .iter()
        .zip(&entry_level)
        .filter(|(e, _)| reads_snapshot(&e.node, &param, snapshots))
        .map(|(_, l)| *l)
        .chain(
            fields
                .iter()
                .zip(&field_level)
                .filter(|((f, _), _)| reads_snapshot(&f.value, &param, snapshots))
                .map(|(_, l)| *l),
        )
        .filter(|l| *l < writer)
        .min()
        .unwrap_or(writer);
    let in_recurrence = |level: usize| (recurrence..=writer).contains(&level);

    // What each level binds and what each level reads. Each level of the recurrence binds the
    // parameter, rebuilt from its own snapshots and the item; a step value before it reads only
    // the item off it, which level 0 binds.
    let item = (writer > 0).then(|| {
        let Type::Tuple(components) = &param_ty else {
            panic!("letrec phase: the parameter of a writer with variables is a tuple")
        };
        (Name::fresh("__item"), components[snapshots].clone())
    });
    let mut bound: Vec<(Name, Type, usize)> = vec![(param.clone(), param_ty.clone(), recurrence)];
    let mut read_at: Vec<HashSet<Name>> = vec![HashSet::new(); last + 1];
    if let Some((x, x_ty)) = &item {
        bound.push((x.clone(), x_ty.clone(), 0));
        for at in &mut read_at[recurrence.max(1)..=writer] {
            at.insert(x.clone());
        }
        let components: Vec<Expr> = (0..=snapshots)
            .map(|i| match i == snapshots {
                true => tvar(x, x_ty.clone()),
                false => super::proj_of(&param, &param_ty, i, &tuple_component(&param_ty, i)),
            })
            .collect();
        let below_writer = |e: &mut Expr| {
            read_item_as(e, &param, snapshots, &components);
            assert!(
                !free_names(e).contains(&param) && !reads_in_types(e, &param),
                "letrec phase: a step value before a loop's writes reads the loop's parameter \
                 other than its item: {}",
                crate::ccl::symbolic::symbolic(e)
            );
        };
        for (entry, level) in entries.iter_mut().zip(&entry_level) {
            if *level < recurrence {
                below_writer(&mut entry.node);
                entry.reads.remove(&param);
                entry.reads.insert(x.clone());
            }
        }
        for ((f, reads), level) in fields.iter_mut().zip(&field_level) {
            if *level < recurrence {
                below_writer(&mut f.value);
                reads.remove(&param);
                reads.insert(x.clone());
            }
        }
        // A row is stored outside the step value, where it reads the item for the parameter.
        for feed in &mut feeds {
            let at = fields
                .iter()
                .position(|(f, _)| f.label == feed.field)
                .expect("each tap is a field of the decision");
            if field_level[at] < recurrence {
                crate::ccl::subst::rewrite_pairing_projections(
                    &param,
                    &components,
                    &mut feed.value.row,
                );
                assert!(
                    !type_free_vars(&feed.value.row).contains(&param),
                    "letrec phase: a row fed before a loop's writes reads the loop's parameter \
                     other than its item: {}",
                    feed.value.row
                );
            }
        }
    }
    for (entry, level) in entries.iter().zip(&entry_level) {
        for (name, ty) in entry.binders() {
            bound.push((name.clone(), ty.clone(), *level));
        }
        read_at[*level].extend(entry.reads.iter().cloned());
    }
    for ((_, reads), level) in fields.iter().zip(&field_level) {
        read_at[*level].extend(reads.iter().cloned());
    }
    // The names that cross out of level 𝑘: bound at or below it and read above it. The
    // parameter crosses out of the writer's level only: each level of the recurrence binds its
    // own.
    let crossing: Vec<Vec<(Name, Type)>> = (0..last)
        .map(|k| {
            bound
                .iter()
                .filter(|(n, _, l)| {
                    *l <= k
                        && (*n != param || k >= writer)
                        && read_at[k + 1..].iter().any(|r| r.contains(n))
                })
                .map(|(n, ty, _)| (n.clone(), ty.clone()))
                .collect()
        })
        .collect();
    let chain_binders: HashSet<&Name> = bound.iter().map(|(n, _, _)| n).collect();
    for names in &crossing {
        for (name, ty) in names {
            let reads: Vec<Name> = type_free_vars(ty)
                .into_iter()
                .filter(|n| chain_binders.contains(n))
                .collect();
            assert!(
                reads.is_empty(),
                "letrec phase: `{name}`, which a later step value of a loop reads, has a type \
                 reading {reads:?}, which the step value binds"
            );
        }
    }
    let item_ty = |names: &[(Name, Type)]| {
        Type::record(
            names
                .iter()
                .enumerate()
                .map(|(i, (_, ty))| (crossing_label(i), ty.clone()))
                .collect(),
        )
    };

    let mut part_entries: Vec<Vec<Expr>> = (0..=last).map(|_| Vec::new()).collect();
    for (entry, level) in entries.into_iter().zip(entry_level) {
        part_entries[level].push(entry.node);
    }
    let mut part_fields: Vec<Vec<RecordEntry>> = (0..=last).map(|_| Vec::new()).collect();
    for ((field, _), level) in fields.into_iter().zip(field_level) {
        part_fields[level].push(field);
    }
    let mut feeds: Vec<Option<FeedSite>> = feeds.into_iter().map(Some).collect();

    let mut steps = Vec::new();
    // The name each crossing name has in the step value being built.
    let mut renames: HashMap<Name, Name> = HashMap::new();
    for (k, (entries, mut fields)) in part_entries.into_iter().zip(part_fields).enumerate() {
        let labels: HashSet<Label> = fields.iter().map(|f| f.label.clone()).collect();
        let mut step_feeds: Vec<(usize, FeedSite)> = feeds
            .iter_mut()
            .enumerate()
            .filter(|(_, f)| f.as_ref().is_some_and(|f| labels.contains(&f.field)))
            .map(|(i, f)| (i, f.take().expect("filtered on one")))
            .collect();
        let mut nodes = Vec::new();
        // The step's parameter. The first binds the loop's item, or the writer's parameter where
        // it is in the recurrence, and then binds the item off it for the levels after it. A
        // later one binds what crosses into it off its item, and one in the recurrence rebuilds
        // the writer's parameter from its snapshots and the item.
        let crossing_in = (k > 0).then(|| (&crossing[k - 1], item_ty(&crossing[k - 1])));
        let (step_param, step_param_ty) = match (&crossing_in, &item) {
            (None, Some((x, x_ty))) if !in_recurrence(k) => (x.clone(), x_ty.clone()),
            (None, Some((x, x_ty))) => {
                let read = super::proj_of(&param, &param_ty, snapshots, x_ty);
                nodes.push(Expr::let_in(
                    binding(x.clone(), x_ty.clone()),
                    read,
                    Expr::default(),
                ));
                (param.clone(), param_ty.clone())
            }
            (None, None) => (param.clone(), param_ty.clone()),
            (Some(_), _) if in_recurrence(k) => {
                let mut components = tuple_components(&param_ty);
                components[snapshots] = crossing_in.as_ref().expect("matched").1.clone();
                (Name::fresh("__p"), Type::Tuple(components))
            }
            (Some((_, item_ty)), _) => (Name::fresh("__q"), item_ty.clone()),
        };
        if let Some((names, item_ty)) = &crossing_in {
            let q = match in_recurrence(k) {
                true => {
                    let q = Name::fresh("__q");
                    let read = super::proj_of(&step_param, &step_param_ty, snapshots, item_ty);
                    nodes.push(Expr::let_in(
                        binding(q.clone(), item_ty.clone()),
                        read,
                        Expr::default(),
                    ));
                    q
                }
                false => step_param.clone(),
            };
            let mut next = HashMap::new();
            for (i, (name, ty)) in names.iter().enumerate() {
                let fresh = Name::fresh_like(name);
                let read = field_of(tvar(&q, item_ty.clone()), &crossing_label(i), ty);
                nodes.push(Expr::let_in(
                    binding(fresh.clone(), ty.clone()),
                    read,
                    Expr::default(),
                ));
                next.insert(name.clone(), fresh);
            }
            if in_recurrence(k) {
                let (x, x_ty) = item
                    .as_ref()
                    .expect("a step value of the recurrence after the first has an item");
                let mut components: Vec<Expr> = (0..snapshots)
                    .map(|i| {
                        super::proj_of(
                            &step_param,
                            &step_param_ty,
                            i,
                            &tuple_component(&param_ty, i),
                        )
                    })
                    .collect();
                components.push(tvar(&next[x], x_ty.clone()));
                let rebuilt = Name::fresh_like(&param);
                nodes.push(Expr::let_in(
                    binding(rebuilt.clone(), param_ty.clone()),
                    Expr::tuple(components).with_ty(param_ty.clone()),
                    Expr::default(),
                ));
                next.insert(param.clone(), rebuilt);
            }
            renames = next;
        }
        let rename = Subst::renaming(renames.iter().map(|(a, b)| (a.clone(), b.clone())));
        for mut node in entries {
            rename.rewrite_expr(&mut node);
            nodes.push(node);
        }
        for f in &mut fields {
            rename.rewrite_expr(&mut f.value);
        }
        for (_, f) in &mut step_feeds {
            if k > 0 {
                f.condition = None;
            }
        }
        // A step value of the recurrence before the writer is a writer that writes nothing.
        if in_recurrence(k) && k != writer {
            fields.insert(
                0,
                RecordEntry::new(
                    F_WRITES,
                    Occurrence::mint(),
                    Expr::lit(Lit::Unit).with_ty(Type::Base(BaseType::Unit)),
                ),
            );
        }
        // The values the step values after it read, as a tap that fires at every position.
        if k < last {
            let names = &crossing[k];
            let record_ty = item_ty(names);
            let values: Vec<(Label, Expr)> = names
                .iter()
                .enumerate()
                .map(|(i, (name, ty))| {
                    let name = renames.get(name).unwrap_or(name);
                    (crossing_label(i), tvar(name, ty.clone()))
                })
                .collect();
            let record = Expr::new(TypedExprNode::Record(RecordEntry::minted(values)))
                .with_ty(record_ty.clone());
            fields.push(RecordEntry::new(
                cross_label(k),
                Occurrence::mint(),
                tap_fired(record, record_ty),
            ));
        }
        let decision_ty = Type::record(
            fields
                .iter()
                .map(|f| (f.label.clone(), f.value.ty.clone()))
                .collect(),
        );
        let decision = if k == 0 {
            let mut decision = std::mem::take(&mut tail);
            decision.node = TypedExprNode::Record(fields);
            decision.with_ty(decision_ty)
        } else {
            Expr::new(TypedExprNode::Record(fields)).with_ty(decision_ty)
        };
        let step_chain = close(nodes, decision);
        // A later step's feed's row is its tap's type lifted past the step's bindings, which
        // reads the step's item where the tap read a value crossing into it.
        if k > 0 {
            for (_, f) in &mut step_feeds {
                f.value.row = fired_payload(&crate::ccl::ccl_utils::decision_field_ty(
                    &step_chain.ty,
                    &f.field,
                ));
            }
        }
        let body = if k == 0 {
            let TypedExprNode::Lambda { params, body } = &mut lambda.node else {
                unreachable!("matched a lambda")
            };
            params[0].name = step_param;
            params[0].ty = step_param_ty;
            **body = step_chain;
            retype_lambda(&mut lambda);
            std::mem::take(&mut lambda)
        } else {
            Expr::lambda(step_param, Occurrence::mint(), step_param_ty, step_chain)
        };
        steps.push(Step {
            body,
            crossing: crossing_in.map(|(_, item_ty)| (cross_label(k - 1), item_ty)),
            feeds: step_feeds,
        });
    }
    debug_assert!(
        feeds.iter().all(Option::is_none),
        "every tap of a cut writer body is in one step value"
    );
    Ok(Cut {
        steps,
        writer,
        recurrence,
    })
}

/// The type a tap `` {`fired{𝑉} | `idle} `` carries where it fires, `𝑉`.
fn fired_payload(tap_ty: &Type) -> Type {
    match tap_ty.peel_refinements() {
        Type::Variant(arms, _) => arms
            .iter()
            .find(|(k, _)| *k == FieldKey::Name(crate::ccl::V_FIRED))
            .map(|(_, ty)| ty.clone())
            .unwrap_or_else(|| panic!("a tap has a `fired` arm: {tap_ty}")),
        other => panic!("a tap is a variant, got {other}"),
    }
}

/// A writer body that is one step value.
fn uncut(body: Expr, feeds: Vec<FeedSite>) -> Cut {
    Cut {
        steps: vec![Step {
            body,
            crossing: None,
            feeds: feeds.into_iter().enumerate().collect(),
        }],
        writer: 0,
        recurrence: 0,
    }
}

/// Whether `e` reads one of the first `snapshots` components of the tuple `p`.
fn reads_snapshot(e: &Expr, p: &Name, snapshots: usize) -> bool {
    let is_read = matches!(
        &e.node,
        TypedExprNode::Apply { function, argument }
            if matches!(&argument.node, TypedExprNode::Var(n) if n == p)
                && matches!(&function.node,
                    TypedExprNode::Proj(crate::ccl::ProjKey::Index(i)) if *i < snapshots)
    );
    is_read || e.any_child(|c| reads_snapshot(c, p, snapshots))
}

/// `e` with each read of component 𝑖 of the tuple `p` replaced by `components[𝑖]`, in its terms
/// and its types.
fn read_item_as(e: &mut Expr, p: &Name, slot: usize, components: &[Expr]) {
    super::replace_slot_reads(e, p, slot, &components[slot]);
    rewrite_types(e, &mut |ty| {
        crate::ccl::subst::rewrite_pairing_projections(p, components, ty)
    });
}

/// Apply `f` to every type slot in `e`.
fn rewrite_types(e: &mut Expr, f: &mut impl FnMut(&mut Type)) {
    e.walk_type_slots_mut(&mut *f);
    e.walk_children_mut(|c| rewrite_types(c, f));
}

/// Whether a type in `e` reads `name`.
fn reads_in_types(e: &Expr, name: &Name) -> bool {
    let mut found = false;
    e.walk_type_slots(|ty| found |= type_free_vars(ty).contains(name));
    found || e.any_child(|c| reads_in_types(c, name))
}

/// The components of the tuple type `ty`.
fn tuple_components(ty: &Type) -> Vec<Type> {
    match ty {
        Type::Tuple(components) => components.clone(),
        other => panic!("letrec phase: a writer's parameter is a tuple, got {other}"),
    }
}

/// Component `i` of the tuple type `ty`.
fn tuple_component(ty: &Type, i: usize) -> Type {
    tuple_components(ty).swap_remove(i)
}

/// What [`cut_at_completions`] answers for a step whose levels have no fixed point. An inner loop
/// whose variable passes through a block in it is one binding of the outer loop's step, its
/// history, which feeds the block's request and reads the block's value.
pub(super) const UNORDERED_STEP: &str = "a binding of this loop's step both feeds a block's \
     request and reads the block's value, as a loop in the step that passes a variable through \
     the block does; that is not compiled yet";

/// The levels of a writer body's chain and decision ([`levels`]).
struct Levels {
    entries: Vec<usize>,
    fields: Vec<usize>,
    /// The level of the field feeding each request channel.
    channels: HashMap<Name, usize>,
}

/// The level of each of `entries` and of each of `fields`, to a fixed point: a tap's level
/// moves the completions of the channel it feeds. `None` where there is none: a binding reads a
/// completion of a request it feeds, so its level rises each round.
fn levels(
    entries: &[Entry],
    fields: &[(RecordEntry, BTreeSet<Name>)],
    channel_of: &HashMap<&Label, &Name>,
    completions: &Completions,
) -> Option<Levels> {
    let mut entry_level = vec![0usize; entries.len()];
    let mut field_level = vec![0usize; fields.len()];
    let mut channels = HashMap::new();
    for round in 0.. {
        if round > 2 * fields.len() + 1 {
            return None;
        }
        let mut channel_level: HashMap<&Name, usize> = HashMap::new();
        for ((f, _), level) in fields.iter().zip(&field_level) {
            if let Some(c) = channel_of.get(&f.label) {
                let at = channel_level.entry(*c).or_insert(0);
                *at = (*at).max(*level);
            }
        }
        let mut binder_level: HashMap<&Name, usize> = HashMap::new();
        let level_of = |reads: &BTreeSet<Name>, binder_level: &HashMap<&Name, usize>| {
            reads
                .iter()
                .map(|n| {
                    let completed = completions
                        .get(n)
                        .into_iter()
                        .flatten()
                        .filter_map(|c| channel_level.get(c))
                        .map(|at| at + 1);
                    completed
                        .chain(binder_level.get(n).copied())
                        .max()
                        .unwrap_or(0)
                })
                .max()
                .unwrap_or(0)
        };
        let mut changed = false;
        for (entry, level) in entries.iter().zip(entry_level.iter_mut()) {
            let now = level_of(&entry.reads, &binder_level);
            changed |= now != *level;
            *level = now;
            for (name, _) in entry.binders() {
                binder_level.insert(name, now);
            }
        }
        for ((_, reads), level) in fields.iter().zip(field_level.iter_mut()) {
            let now = level_of(reads, &binder_level);
            changed |= now != *level;
            *level = now;
        }
        if !changed {
            channels = channel_level
                .into_iter()
                .map(|(c, level)| (c.clone(), level))
                .collect();
            break;
        }
    }
    Some(Levels {
        entries: entry_level,
        fields: field_level,
        channels,
    })
}

/// The level of a binding reading `reads`: the highest level among the binders it reads, the
/// arm-local ones in `local`, and one more than the level of the tap feeding each request
/// channel a value it reads is a completion of ([`levels`]).
fn level_reading(
    reads: &BTreeSet<Name>,
    binder_level: &HashMap<Name, usize>,
    local: &HashMap<Name, usize>,
    channel_level: &HashMap<Name, usize>,
    completions: &Completions,
) -> usize {
    reads
        .iter()
        .map(|n| {
            completions
                .get(n)
                .into_iter()
                .flatten()
                .filter_map(|c| channel_level.get(c))
                .map(|at| at + 1)
                .chain(binder_level.get(n).copied())
                .chain(local.get(n).copied())
                .max()
                .unwrap_or(0)
        })
        .max()
        .unwrap_or(0)
}

/// What a chain entry's definitions read.
fn entry_reads(node: &Expr) -> BTreeSet<Name> {
    match &node.node {
        TypedExprNode::Let { bound_expr, .. } => free_names(bound_expr),
        TypedExprNode::LetRec { bindings, .. } => {
            bindings.iter().flat_map(|(_, d)| free_names(d)).collect()
        }
        _ => unreachable!("a chain entry is a binding"),
    }
}

/// A branch merge, a `let` whose value is the tuple of what leaves each arm of a branch
/// (`super::WriterWalk::merge_as_tuple`), stood in for by one entry per slot while levels are
/// computed ([`slot_entries`]).
struct Merge {
    /// The index of its first slot's entry.
    at: usize,
    /// The merge's `let`, its body detached.
    node: Expr,
    /// The binder that names each slot where the chain read it.
    slots: Vec<(Name, Type)>,
}

/// The width of the tuple the merge `node` binds, where `node` is one: a `let` of a guarded
/// `Case` each arm of which is `let`s ending in a tuple.
fn merge_width(node: &Expr) -> Option<usize> {
    let TypedExprNode::Let {
        binding,
        bound_expr,
        ..
    } = &node.node
    else {
        return None;
    };
    let TypedExprNode::Case {
        scrutinee: None,
        branches,
        ..
    } = &bound_expr.node
    else {
        return None;
    };
    let Type::Tuple(slots) = binding.ty.peel_refinements() else {
        return None;
    };
    let width = slots.len();
    let ends_in_tuple = |body: &Expr| {
        let mut at = body;
        while let TypedExprNode::Let { body, .. } = &at.node {
            at = body;
        }
        matches!(&at.node, TypedExprNode::Tuple(items) if items.len() == width)
    };
    (width >= 2 && branches.iter().all(|b| ends_in_tuple(&b.body))).then_some(width)
}

/// Whether `e` reads `m` only through projections of its components, in its terms, and not in
/// its types.
fn reads_only_components(e: &Expr, m: &Name) -> bool {
    let is_component = matches!(
        &e.node,
        TypedExprNode::Apply { function, argument }
            if matches!(&argument.node, TypedExprNode::Var(n) if n == m)
                && matches!(&function.node, TypedExprNode::Proj(crate::ccl::ProjKey::Index(_)))
    );
    if is_component {
        return true;
    }
    let mut in_types = false;
    e.walk_type_slots(|ty| in_types |= type_free_vars(ty).contains(m));
    !in_types
        && !matches!(&e.node, TypedExprNode::Var(n) if n == m)
        && !e.any_child(|c| !reads_only_components(c, m))
}

/// An arm of a branch merge, split into its `let`s, each with its body detached, and the
/// tuple of the values leaving it.
fn take_arm(body: Expr) -> (Vec<Expr>, Vec<Expr>) {
    let mut lets = Vec::new();
    let mut at = body;
    while matches!(at.node, TypedExprNode::Let { .. }) {
        let rest = take_body(&mut at);
        lets.push(at);
        at = rest;
    }
    let TypedExprNode::Tuple(items) = at.node else {
        unreachable!("a merge's arm ends in its tuple ([`merge_width`])")
    };
    (lets, items)
}

/// What the `j`th value leaving the arm `body` reads, through the arm's own bindings, which it
/// names too: their completions count for its level.
fn arm_slot_reads(body: &Expr, j: usize) -> BTreeSet<Name> {
    let mut lets = Vec::new();
    let mut at = body;
    while let TypedExprNode::Let {
        binding,
        bound_expr,
        body,
    } = &at.node
    {
        lets.push((&binding.name, &**bound_expr));
        at = body;
    }
    let TypedExprNode::Tuple(items) = &at.node else {
        unreachable!("a merge's arm ends in its tuple ([`merge_width`])")
    };
    let mut reads = free_names(&items[j]);
    for (name, bound) in lets.into_iter().rev() {
        if reads.contains(name) {
            reads.extend(free_names(bound));
        }
    }
    reads
}

/// Stand in for each branch merge among `entries` with one entry per slot, which reads what the
/// slot's value reads in every arm and the guards, and make the chain and `fields` read each
/// slot through its stand-in's binder. A merge the chain reads whole, or in a type, or the row
/// of one of `feeds` reads, stays one entry.
fn slot_entries(
    entries: &mut Vec<Entry>,
    fields: &mut [(RecordEntry, BTreeSet<Name>)],
    feeds: &[FeedSite],
) -> Vec<Merge> {
    let mut merges = Vec::new();
    let mut p = 0;
    while p < entries.len() {
        let Some(width) = merge_width(&entries[p].node) else {
            p += 1;
            continue;
        };
        let TypedExprNode::Let {
            binding,
            bound_expr,
            ..
        } = &entries[p].node.node
        else {
            unreachable!("a merge is a `let` ([`merge_width`])")
        };
        let m = binding.name.clone();
        let readable = entries[p + 1..]
            .iter()
            .all(|e| reads_only_components(&e.node, &m))
            && fields
                .iter()
                .all(|(f, _)| reads_only_components(&f.value, &m))
            && feeds
                .iter()
                .all(|f| !type_free_vars(&f.value.row).contains(&m));
        if !readable {
            p += 1;
            continue;
        }
        let slots: Vec<(Name, Type)> = (0..width)
            .map(|j| (Name::fresh_like(&m), tuple_component(&binding.ty, j)))
            .collect();
        let TypedExprNode::Case { branches, .. } = &bound_expr.node else {
            unreachable!("a merge binds a `Case` ([`merge_width`])")
        };
        let guards: BTreeSet<Name> = branches.iter().flat_map(|b| free_names(&b.guard)).collect();
        let slot_reads: Vec<BTreeSet<Name>> = (0..width)
            .map(|j| {
                let mut reads = guards.clone();
                for b in branches {
                    reads.extend(arm_slot_reads(&b.body, j));
                }
                reads
            })
            .collect();
        let read_slots = |e: &mut Expr| {
            for (j, (slot, ty)) in slots.iter().enumerate() {
                super::replace_slot_reads(e, &m, j, &tvar(slot, ty.clone()));
            }
        };
        for e in &mut entries[p + 1..] {
            read_slots(&mut e.node);
            e.reads = entry_reads(&e.node);
        }
        for (f, reads) in fields.iter_mut() {
            if reads.contains(&m) {
                read_slots(&mut f.value);
                reads.remove(&m);
                reads.extend(free_names(&f.value));
            }
        }
        let stand_ins = slots
            .iter()
            .zip(slot_reads)
            .map(|((slot, ty), reads)| Entry {
                node: Expr::let_in(
                    binding_of(slot, ty),
                    crate::ccl::ccl_utils::unit_expr(),
                    Expr::default(),
                ),
                reads,
            });
        let node = entries
            .splice(p..=p, stand_ins)
            .next()
            .expect("spliced one")
            .node;
        merges.push(Merge { at: p, node, slots });
        p += width;
    }
    merges
}

fn binding_of(name: &Name, ty: &Type) -> crate::ccl::TypedBinding {
    binding(name.clone(), ty.clone())
}

/// Replace each merge's stand-ins with the merge, cut at the levels of its slots, and return how
/// each slot is read: a component of the merge that binds it. A merge whose slots stand at one
/// level is bound there whole.
///
/// A merge whose slots stand at several levels is one `Case` per level. The first is over the
/// branch's guards. Each arm binds the values its slots at that level read, and leaves them with
/// the arm that ran, as a tag `` `__arm𝑖 `` whose payload holds the values the arm's later
/// slots read. Each later level's `Case` matches that tag and binds the payload's values, so the
/// arm's guard is evaluated once.
fn split_merges(
    entries: &mut Vec<Entry>,
    entry_level: &mut Vec<usize>,
    merges: Vec<Merge>,
    channel_level: &HashMap<Name, usize>,
    completions: &Completions,
) -> Vec<(Name, SlotRead)> {
    let mut slot_reads = Vec::new();
    for merge in merges.into_iter().rev() {
        let width = merge.slots.len();
        let slot_level = entry_level[merge.at..merge.at + width].to_vec();
        let binder_level: HashMap<Name, usize> = entries
            .iter()
            .zip(entry_level.iter())
            .flat_map(|(e, level)| e.binders().into_iter().map(|(n, _)| (n.clone(), *level)))
            .collect();
        let level_of = |reads: &BTreeSet<Name>, local: &HashMap<Name, usize>| {
            level_reading(reads, &binder_level, local, channel_level, completions)
        };
        let split = split_merge(merge.node, &merge.slots, &slot_level, &level_of);
        slot_reads.extend(split.reads);
        let (nodes, levels): (Vec<Expr>, Vec<usize>) = split.entries.into_iter().unzip();
        entries.splice(
            merge.at..merge.at + width,
            nodes.into_iter().map(|node| Entry {
                reads: entry_reads(&node),
                node,
            }),
        );
        entry_level.splice(merge.at..merge.at + width, levels);
    }
    slot_reads
}

/// A read of a merge's slot: component `index` of the merge `merge`, of type `ty`.
struct SlotRead {
    merge: Name,
    ty: Type,
    index: usize,
    slot_ty: Type,
}

/// `e` with each read of `name` replaced by `read`.
fn replace_var(e: &mut Expr, name: &Name, read: &SlotRead) {
    if matches!(&e.node, TypedExprNode::Var(n) if n == name) {
        *e = super::proj_of(&read.merge, &read.ty, read.index, &read.slot_ty);
        return;
    }
    e.walk_children_mut(|c| replace_var(c, name, read));
}

/// What a merge becomes ([`split_merge`]).
struct SplitMerge {
    /// The entries, each with its level.
    entries: Vec<(Expr, usize)>,
    /// How each slot is read.
    reads: Vec<(Name, SlotRead)>,
}

/// The entries the merge `node` becomes and how each of its slots is read ([`split_merges`]).
fn split_merge(
    mut node: Expr,
    slots: &[(Name, Type)],
    slot_level: &[usize],
    level_of: &impl Fn(&BTreeSet<Name>, &HashMap<Name, usize>) -> usize,
) -> SplitMerge {
    let mut levels = slot_level.to_vec();
    levels.sort_unstable();
    levels.dedup();
    let TypedExprNode::Let {
        binding: merge,
        bound_expr,
        ..
    } = &mut node.node
    else {
        unreachable!("a merge is a `let` ([`merge_width`])")
    };
    let (merge_name, merge_ty) = (merge.name.clone(), merge.ty.clone());
    let read_slot = |name: &Name, ty: &Type, index: usize, j: usize| {
        let (slot, slot_ty) = &slots[j];
        let read = SlotRead {
            merge: name.clone(),
            ty: ty.clone(),
            index,
            slot_ty: slot_ty.clone(),
        };
        (slot.clone(), read)
    };
    if let [level] = levels[..] {
        let reads = (0..slots.len())
            .map(|j| read_slot(&merge_name, &merge_ty, j, j))
            .collect();
        return SplitMerge {
            entries: vec![(node, level)],
            reads,
        };
    }
    let last = levels.len() - 1;
    let piece_of = |level: usize| {
        levels
            .iter()
            .position(|l| *l >= level)
            .expect("a binding an arm's slot reads stands at or below the slot")
    };
    let slot_piece: Vec<usize> = slot_level.iter().map(|l| piece_of(*l)).collect();
    let TypedExprNode::Case { branches, .. } = std::mem::take(&mut **bound_expr).node else {
        unreachable!("a merge binds a `Case` ([`merge_width`])")
    };
    // Each arm's guard, and per level the `let`s it binds there and the values it leaves there.
    struct Arm {
        guard: Expr,
        lets: Vec<Vec<Expr>>,
        items: Vec<Vec<Expr>>,
    }
    let arms: Vec<Arm> = branches
        .into_iter()
        .map(|b| {
            let (lets, items) = take_arm(b.body);
            let mut arm = Arm {
                guard: b.guard,
                lets: (0..=last).map(|_| Vec::new()).collect(),
                items: (0..=last).map(|_| Vec::new()).collect(),
            };
            let mut local = HashMap::new();
            for node in lets {
                let level = level_of(&entry_reads(&node), &local);
                for (name, _) in let_binders(&node) {
                    local.insert(name, level);
                }
                arm.lets[piece_of(level)].push(node);
            }
            for (item, piece) in items.into_iter().zip(&slot_piece) {
                arm.items[*piece].push(item);
            }
            arm
        })
        .collect();
    // The names each arm leaves each level with for the levels above it.
    let crossing: Vec<Vec<Vec<(Name, Type)>>> = arms
        .iter()
        .map(|arm| {
            (0..last)
                .map(|k| {
                    let read_above: BTreeSet<Name> = (k + 1..=last)
                        .flat_map(|at| {
                            arm.lets[at]
                                .iter()
                                .flat_map(entry_reads)
                                .chain(arm.items[at].iter().flat_map(free_names))
                        })
                        .collect();
                    arm.lets[..=k]
                        .iter()
                        .flatten()
                        .flat_map(let_binders)
                        .filter(|(n, _)| read_above.contains(n))
                        .collect()
                })
                .collect()
        })
        .collect();
    let label = |i: usize| Label::new(format!("__arm{i}"));
    let payload_ty = |names: &[(Name, Type)]| match names {
        [] => Type::Base(BaseType::Unit),
        _ => Type::record(
            names
                .iter()
                .enumerate()
                .map(|(i, (_, ty))| (crossing_label(i), ty.clone()))
                .collect(),
        ),
    };
    let tag_ty: Vec<Type> = (0..last)
        .map(|k| {
            Type::variant(
                crossing
                    .iter()
                    .enumerate()
                    .map(|(i, c)| (FieldKey::Name(label(i)), payload_ty(&c[k])))
                    .collect(),
            )
        })
        .collect();
    let piece_ty: Vec<Type> = (0..=last)
        .map(|k| {
            let mut components: Vec<Type> = slots
                .iter()
                .zip(&slot_piece)
                .filter(|(_, piece)| **piece == k)
                .map(|((_, ty), _)| ty.clone())
                .collect();
            if k < last {
                components.push(tag_ty[k].clone());
            }
            Type::Tuple(components)
        })
        .collect();
    let piece_name: Vec<Name> = (0..=last)
        .map(|k| match k {
            0 => merge_name.clone(),
            _ => Name::fresh_like(&merge_name),
        })
        .collect();
    let mut pieces: Vec<Vec<Branch>> = (0..=last).map(|_| Vec::new()).collect();
    let arm_count = arms.len();
    for (i, (arm, crossing)) in arms.into_iter().zip(&crossing).enumerate() {
        let Arm { guard, lets, items } = arm;
        // The name each value the arm bound below the level being built has in it.
        let mut current: HashMap<Name, Name> = HashMap::new();
        let mut guard = Some(guard);
        for (k, (lets, items)) in lets.into_iter().zip(items).enumerate() {
            let mut nodes = Vec::new();
            let guard = match k {
                0 => guard.take().expect("the first level takes the arm's guard"),
                _ => {
                    let tag = || {
                        super::proj_of(
                            &piece_name[k - 1],
                            &piece_ty[k - 1],
                            tuple_components(&piece_ty[k - 1]).len() - 1,
                            &tag_ty[k - 1],
                        )
                    };
                    let names = &crossing[k - 1];
                    if !names.is_empty() {
                        let payload = payload_ty(names);
                        let project =
                            Expr::builtin(Builtin::VariantProject(FieldKey::Name(label(i))))
                                .with_ty(Type::fun(tag_ty[k - 1].clone(), payload.clone()));
                        let read = Expr::apply(tag(), project).with_ty(payload.clone());
                        let at = Name::fresh("__payload");
                        nodes.push(Expr::let_in(
                            binding_of(&at, &payload),
                            read,
                            Expr::default(),
                        ));
                        for (c, (name, ty)) in names.iter().enumerate() {
                            let fresh = Name::fresh_like(name);
                            nodes.push(Expr::let_in(
                                binding_of(&fresh, ty),
                                field_of(tvar(&at, payload.clone()), &crossing_label(c), ty),
                                Expr::default(),
                            ));
                            current.insert(name.clone(), fresh);
                        }
                    }
                    match i + 1 == arm_count {
                        true => Expr::lit(Lit::Bool(true)).with_ty(Type::Base(BaseType::Bool)),
                        false => tag_test(&tag(), label(i)),
                    }
                }
            };
            let rename = Subst::renaming(current.iter().map(|(a, b)| (a.clone(), b.clone())));
            for mut node in lets {
                rename.rewrite_expr(&mut node);
                nodes.push(node);
            }
            let mut values: Vec<Expr> = items
                .into_iter()
                .map(|mut item| {
                    rename.rewrite_expr(&mut item);
                    item
                })
                .collect();
            if k < last {
                let names = &crossing[k];
                let payload = match names.as_slice() {
                    [] => crate::ccl::ccl_utils::unit_expr(),
                    _ => Expr::new(TypedExprNode::Record(RecordEntry::minted(
                        names
                            .iter()
                            .enumerate()
                            .map(|(c, (name, ty))| {
                                let name = current.get(name).unwrap_or(name);
                                (crossing_label(c), tvar(name, ty.clone()))
                            })
                            .collect::<Vec<_>>(),
                    )))
                    .with_ty(payload_ty(names)),
                };
                let wrap = Expr::builtin(Builtin::VariantWrap(FieldKey::Name(label(i))))
                    .with_ty(Type::fun(payload.ty.clone(), tag_ty[k].clone()));
                values.push(Expr::apply(payload, wrap).with_ty(tag_ty[k].clone()));
            }
            let tuple = Expr::tuple(values).with_ty(piece_ty[k].clone());
            pieces[k].push(Branch {
                pattern: None,
                guard,
                body: close(nodes, tuple),
            });
        }
    }
    let mut out = Vec::new();
    let mut reads = Vec::new();
    for (k, branches) in pieces.into_iter().enumerate() {
        let case = Expr::new(TypedExprNode::Case {
            scrutinee: None,
            branches,
            refuted: Default::default(),
        })
        .with_ty(piece_ty[k].clone())
        .absorbing_children_capabilities();
        let piece = match k {
            0 => {
                let TypedExprNode::Let {
                    binding,
                    bound_expr,
                    ..
                } = &mut node.node
                else {
                    unreachable!("a merge is a `let` ([`merge_width`])")
                };
                binding.ty = piece_ty[0].clone();
                **bound_expr = case;
                std::mem::take(&mut node)
            }
            _ => Expr::let_in(
                binding_of(&piece_name[k], &piece_ty[k]),
                case,
                Expr::default(),
            ),
        };
        out.push((piece, levels[k]));
        let mut index = 0;
        for (j, piece) in slot_piece.iter().enumerate() {
            if *piece == k {
                reads.push(read_slot(&piece_name[k], &piece_ty[k], index, j));
                index += 1;
            }
        }
    }
    SplitMerge {
        entries: out,
        reads,
    }
}

/// The binders of the chain entry `node`, owned.
fn let_binders(node: &Expr) -> Vec<(Name, Type)> {
    match &node.node {
        TypedExprNode::Let { binding, .. } => vec![(binding.name.clone(), binding.ty.clone())],
        _ => unreachable!("an arm of a merge binds with `let`s ([`take_arm`])"),
    }
}

/// The field of a step value's decision whose tap holds the item of the step value after it.
fn cross_label(level: usize) -> Label {
    Label::new(format!("__cross{level}"))
}

/// The field of a later step value's item holding the `i`th name crossing into it.
fn crossing_label(i: usize) -> Label {
    Label::new(format!("__c{i}"))
}

/// `node`'s body, detached.
fn take_body(node: &mut Expr) -> Expr {
    match &mut node.node {
        TypedExprNode::Let { body, .. } | TypedExprNode::LetRec { body, .. } => {
            std::mem::take(&mut **body)
        }
        _ => unreachable!("a chain entry is a binding"),
    }
}

/// `nodes`, bindings with their bodies detached, over `tail`, each typed as its body makes it.
fn close(nodes: Vec<Expr>, tail: Expr) -> Expr {
    nodes.into_iter().rev().fold(tail, |body, mut node| {
        let ty = match &node.node {
            TypedExprNode::Let {
                binding,
                bound_expr,
                ..
            } => closed_let_type(&mut Closed::default(), binding, bound_expr, body.ty.clone()),
            _ => body.ty.clone(),
        };
        match &mut node.node {
            TypedExprNode::Let { body: slot, .. } | TypedExprNode::LetRec { body: slot, .. } => {
                **slot = body;
            }
            _ => unreachable!("a chain entry is a binding"),
        }
        node.ty = ty;
        node.absorbing_children_capabilities()
    })
}

/// Type `lambda`, whose body changed, as its new body makes it.
fn retype_lambda(lambda: &mut Expr) {
    let TypedExprNode::Lambda { params, body } = &lambda.node else {
        unreachable!("retyping a lambda")
    };
    lambda.ty = Type::fun_of_params(
        params
            .iter()
            .map(|p| (p.name.clone(), p.ty.clone()))
            .collect(),
        body.ty.clone(),
        crate::ccl::FunKind::Compute,
    );
}

/// `value ▷ .field`, typed `ty`.
fn field_of(value: Expr, field: &Label, ty: &Type) -> Expr {
    let project = Expr::proj_field(field.clone()).with_ty(Type::fun(value.ty.clone(), ty.clone()));
    Expr::apply(value, project).with_ty(ty.clone())
}
