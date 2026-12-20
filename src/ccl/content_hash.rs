//! Fingerprints of CCL terms for matching and change classification.
//!
//! [`content_hash`] hashes free variables by spelling. [`resolved_hash`] instead uses
//! caller-supplied binder correspondences; [`own_hash`] uses those correspondences but
//! excludes children and selected type slots to localize changes. Bound term references
//! are positional in all three operations.
//!
//! These 64-bit hashes are not collision-free equality proofs. The comparison contract,
//! type participation and ordering rules are owned by `src/ccl/design/diffing.md`,
//! "Content addressing modulo α" and "Three hashes, three questions".
//!
//! Binding scopes come from [`crate::ccl::scope::for_each_scoped_item`]. The implementation
//! accepts every [`TypedExprNode`] variant without inspecting compiler phase metadata.
//! [`hash_all`] recomputes each subterm independently; see `src/ccl/design/diffing.md`,
//! "Standalone hashing is the matcher's precondition".

use crate::ccl::Label;
use crate::ccl::module_type::AliasType;
use std::collections::HashMap;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

use super::scope::{ScopedItem, for_each_scoped_item};
use super::{Builtin, FunKind, Lit, Name, ProjKey, Type, TypedBinding, TypedExpr, TypedExprNode};

/// A 64-bit term fingerprint under the chosen free-variable and structural hashing rules.
/// Equal fingerprints can collide; they do not prove term equivalence.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ContentHash(pub u64);

/// Pointer identity of a node within a borrowed tree, used as a side-table key
/// — the same convention as [`crate::ccl::PredicateId`]. Valid only for the
/// lifetime of the borrow the hashes were computed from; never dereferenced.
pub type NodeId = *const TypedExpr;

/// The standalone α-invariant content hash of a single (sub)term.
///
/// "Standalone" means free variables are resolved against the empty
/// environment: a variable bound *above* `e` is treated as free and hashed by
/// [`hash_free_var`]. This is what makes a subterm match its twin in another
/// program regardless of how deeply each sits — the GumTree precondition.
pub fn content_hash(e: &TypedExpr) -> ContentHash {
    let _memo = HeldTermMemo::enter();
    ContentHash(hash_rel(
        e,
        &mut Vec::new(),
        &mut Vec::new(),
        FreeVars::BySpelling,
    ))
}

/// The α-invariant hash of `e` with its free variables resolved **through the
/// enclosing scope** rather than by spelling — the classification counterpart
/// to [`content_hash`]. See `src/ccl/design/diffing.md`, "Three hashes, three
/// questions".
///
/// `scope` lists the binders `e` sits under, innermost last, each paired with its
/// *correspondent* — a token that corresponding binders of the two programs
/// share. A free variable then hashes to the correspondent of the binder it
/// resolves to, so a binding renamed between versions is invisible, and a
/// same-spelled binding of something else is not mistaken for it.
pub fn resolved_hash(e: &TypedExpr, scope: &[(&Name, u64)]) -> ContentHash {
    let _memo = HeldTermMemo::enter();
    ContentHash(hash_rel(
        e,
        &mut Vec::new(),
        &mut Vec::new(),
        FreeVars::ByBinder(scope),
    ))
}

/// Hash the node-local payload used to distinguish a change here from a change below.
/// `scope` has the same correspondence-token contract as in [`resolved_hash`].
/// Included fields and omitted type slots are specified in `src/ccl/design/diffing.md`,
/// "Three hashes, three questions". Equal fingerprints do not prove equivalence.
pub fn own_hash(e: &TypedExpr, scope: &[(&Name, u64)]) -> ContentHash {
    let _memo = HeldTermMemo::enter();
    let free = FreeVars::ByBinder(scope);
    let env = &mut Vec::new();
    let wenv = &mut Vec::new();
    let mut h = DefaultHasher::new();
    std::mem::discriminant(&e.node).hash(&mut h);
    hash_payload(e, env, wenv, free, Fold::Own, &mut h);
    for_each_scoped_item(e, &mut |item| match item {
        ScopedItem::VarRef(name) => hash_name_ref(name, env, free, &mut h),
        ScopedItem::KeyRef(name) => hash_key_ref(name, &mut h),
        ScopedItem::Child { .. } | ScopedItem::TypeSlot { .. } => {}
    });
    hash_opt_type(e.user_annotation.as_ref(), env, wenv, free, &mut h);
    ContentHash(h.finish())
}

/// How a variable that is *free* in the subterm being hashed is identified —
/// the one place the hash's meaning is a choice rather than a consequence of
/// the term.
#[derive(Clone, Copy)]
pub enum FreeVars<'r> {
    /// By the binder's stable spelling ([`Name::base`]). Context-free: a
    /// subterm hashes the same wherever it sits and in whichever program, which
    /// is exactly what a matcher looking for a subterm's twin needs.
    BySpelling,
    /// By the identity of the binder it resolves to, taken up to a
    /// correspondence between the two programs — `(name, correspondent)`
    /// innermost last. Context-sensitive, and only meaningful once a
    /// correspondence exists, so this is for classifying a matching, not for
    /// producing one.
    ByBinder(&'r [(&'r Name, u64)]),
}

/// The standalone [`content_hash`] of every subterm of `root`, keyed by node
/// pointer identity ([`NodeId`]). The returned map borrows nothing but its keys
/// are addresses into `root`, so it must not outlive `root`.
pub fn hash_all(root: &TypedExpr) -> HashMap<NodeId, ContentHash> {
    let mut out = HashMap::new();
    collect(root, &mut out);
    out
}

fn collect(e: &TypedExpr, out: &mut HashMap<NodeId, ContentHash>) {
    out.insert(e as NodeId, content_hash(e));
    e.walk_children(|c| collect(c, out));
}

/// Hash the identity of a variable that is *free* in the subterm under
/// consideration, per [`FreeVars`].
///
/// Never hash the whole `Name`. A binder may be `Raw` in one lowering and
/// `Unique`/`Synthetic` — carrying a globally-fresh, run-varying `uid` — in
/// another: a tree hashed before `uniquify` holds raw binders and one hashed
/// after it holds minted ones, and uids are non-deterministic *by design*.
///
/// Under [`FreeVars::BySpelling`] the identity is the spelling, which is what
/// survives independent compilation. Its imprecision — two distinct binders
/// sharing a spelling compare equal — is why [`FreeVars::ByBinder`] exists.
/// Under that variant a variable still free in the *whole program* (a source
/// name, say) has nothing to resolve to, so it falls back to its spelling.
fn hash_free_var(name: &Name, free: FreeVars<'_>, state: &mut DefaultHasher) {
    match free {
        FreeVars::BySpelling => hash_spelling(name, state),
        FreeVars::ByBinder(scope) => match scope.iter().rev().find(|(n, _)| *n == name) {
            Some((_, correspondent)) => {
                0u8.hash(state);
                correspondent.hash(state);
            }
            None => {
                1u8.hash(state);
                hash_spelling(name, state);
            }
        },
    }
}

/// Hash `name`'s stable spelling: [`Name::base`], and the index of an element reference
/// `__elem^𝑛`, which `base` spells `__elem` at every `𝑛`. `__elem` hashes its base alone.
fn hash_spelling(name: &Name, state: &mut DefaultHasher) {
    name.base().hash(state);
    if let Some(up) = name.elem_index().filter(|&up| up > 0) {
        up.hash(state);
    }
}

/// Borrow predicates from an immediately refined function domain in a cast target.
///
/// Other target forms return no predicates. Standalone hash order gives the differ
/// a canonical child order under the fingerprint assumptions; equal hashes have no
/// structural tie-break. The accessor does not enumerate arbitrary nested type predicates.
/// See `src/ccl/design/diffing.md`, "Order-insensitivity where the language is".
pub(crate) fn cast_target_predicates(target: &Type) -> Vec<&TypedExpr> {
    let Type::Fun { domain, .. } = target else {
        return Vec::new();
    };
    let Type::Refinement(_, refinements) = domain.as_ref() else {
        return Vec::new();
    };
    let mut predicates: Vec<&TypedExpr> =
        refinements.iter().map(|r| r.predicate.as_ref()).collect();
    predicates.sort_unstable_by_key(|p| content_hash(p).0);
    predicates
}

/// Resolve and hash a variable *reference* (a use site, not a binder): a De
/// Bruijn index if its binder is in `env` (bound within the subterm), else a
/// free-variable identity. `env` holds the in-scope binders, innermost last, so
/// the first match scanning from the back is the lexically-closest binder —
/// this is what makes shadowing resolve correctly.
fn hash_name_ref(name: &Name, env: &[&Name], free: FreeVars<'_>, state: &mut DefaultHasher) {
    record_name(name, env.iter().rposition(|b| *b == name), env.len(), free);
    match env.iter().rev().position(|b| *b == name) {
        Some(debruijn) => {
            0u8.hash(state); // tag: bound
            debruijn.hash(state);
        }
        None => {
            1u8.hash(state); // tag: free
            hash_free_var(name, free, state);
        }
    }
}

fn hash_evaluated_key(
    key: Option<&crate::ccl::place::EvaluatedKey>,
    env: &[&Name],
    free: FreeVars<'_>,
    state: &mut DefaultHasher,
) {
    use crate::ccl::place::EvaluatedKey;
    match key {
        None => 0u8.hash(state),
        Some(EvaluatedKey::Value(name)) => {
            1u8.hash(state);
            if name.pi_bound_index().is_some() {
                2u8.hash(state);
                name.hash(state);
            } else {
                hash_name_ref(name, env, free, state);
            }
        }
        Some(EvaluatedKey::Literal(lit)) => {
            2u8.hash(state);
            lit.hash(state);
        }
    }
}

fn hash_footprint_key(
    key: Option<&crate::ccl::place::FootprintKey>,
    env: &[&Name],
    free: FreeVars<'_>,
    state: &mut DefaultHasher,
) {
    use crate::ccl::place::FootprintKey;
    match key {
        None => 0u8.hash(state),
        Some(FootprintKey::Evaluated(key)) => hash_evaluated_key(Some(key), env, free, state),
        Some(FootprintKey::Project(value, step)) => {
            3u8.hash(state);
            hash_footprint_key(Some(value.as_ref()), env, free, state);
            hash_footprint_path(std::slice::from_ref(step.as_ref()), env, free, state);
        }
        // A read point numbers the body's reads, so it is no part of what the key names.
        Some(FootprintKey::Deref(value, _)) => {
            4u8.hash(state);
            hash_footprint_key(Some(value.as_ref()), env, free, state);
        }
    }
}

fn hash_footprint_root(
    root: &crate::ccl::place::FootprintRoot,
    env: &[&Name],
    free: FreeVars<'_>,
    state: &mut DefaultHasher,
) {
    use crate::ccl::place::FootprintRoot;
    match root {
        FootprintRoot::Binding(name) => hash_name_ref(name, env, free, state),
        FootprintRoot::Cell {
            binding: Some(name),
            ..
        } => hash_name_ref(name, env, free, state),
        FootprintRoot::Cell {
            binding: None,
            addresses,
            key,
        } => {
            std::mem::discriminant(root).hash(state);
            hash_type(addresses, &mut env.to_vec(), &mut Vec::new(), free, state);
            hash_footprint_key(key.as_ref(), env, free, state);
        }
    }
}

fn hash_footprint_path(
    path: &[crate::ccl::place::FootprintStep],
    env: &[&Name],
    free: FreeVars<'_>,
    state: &mut DefaultHasher,
) {
    use crate::ccl::place::FootprintStep;
    path.len().hash(state);
    for step in path {
        std::mem::discriminant(step).hash(state);
        match step {
            FootprintStep::Field(key) => key.hash(state),
            FootprintStep::Index(key) => hash_evaluated_key(key.as_ref(), env, free, state),
        }
    }
}

/// Hash the requirements and effects `capabilities` states, each variable it names by its position
/// in `env`, as any other name is, so two compilations naming one variable by different ids
/// hash alike. An unresolved variable contributes only that it is one.
fn hash_capabilities(
    capabilities: &crate::ccl::capabilities::Capabilities,
    env: &[&Name],
    free: FreeVars<'_>,
    state: &mut DefaultHasher,
) {
    let crate::ccl::capabilities::Repr::Known(set) = capabilities.repr() else {
        0u8.hash(state);
        return;
    };
    1u8.hash(state);
    set.requires.len().hash(state);
    for r in &set.requires {
        r.trait_().hash(state);
        if let Some(region) = r.footprint() {
            if !region.path.is_empty() {
                hash_footprint_path(&region.path, env, free, state);
            }
            hash_footprint_root(&region.root, env, free, state);
        }
        if let Some(realm) = r.transaction_realm() {
            hash_type(realm, &mut env.to_vec(), &mut Vec::new(), free, state);
        }
    }
    set.causes.len().hash(state);
    for e in &set.causes {
        std::mem::discriminant(e).hash(state);
        if let Some(region) = e.footprint() {
            hash_footprint_root(&region.root, env, free, state);
            if !region.path.is_empty() {
                hash_footprint_path(&region.path, env, free, state);
            }
        } else if let Some(x) = e.variable() {
            hash_name_ref(x, env, free, state);
        }
    }
}

/// Hash a type with the caller's term and witness environments. Recursive type fields and
/// predicate terms retain the witness scope. Unresolved type identities and witness references
/// outside that scope are not distinguished; see
/// `src/ccl/design/diffing.md`, "The hash is type-aware".
fn hash_type<'a>(
    ty: &'a Type,
    env: &mut Vec<&'a Name>,
    wenv: &mut Vec<crate::ccl::ty::WitnessId>,
    free: FreeVars<'_>,
    state: &mut DefaultHasher,
) {
    use Type as T;
    std::mem::discriminant(ty).hash(state);
    match ty {
        T::Base(b) => b.hash(state),
        T::UIntRange(n) => n.hash(state),
        T::DataSource(s) => s.hash(state),
        // The channel domain's identity *is* its name (its `ChanLevel` is
        // deliberately identity-transparent and hashes to nothing). Fold the
        // spelling, not the whole `Name`: a channel binder carries a
        // run-varying `uid`, exactly like a free term variable.
        T::ChanDom(name, _level) => name.base().hash(state),
        // A type parameter's identity is per-compilation, like a binder's `uid`, so
        // its spelling is what is folded. Only a generalized one survives inference.
        T::Param(param) => param.spelling.hash(state),
        // A family is a parameter, folded by its spelling, applied to terms the type holds,
        // each hashed as a predicate is.
        T::FamilyApp(app) => {
            app.param.spelling.hash(state);
            for a in &app.args {
                hash_held(&a.term, env, wenv, free).hash(state);
            }
        }
        // A declaration is identified by its module's path and its name, the same in
        // every compilation. Two versions of a program may declare one name differently,
        // and the hash is what compares them, so it folds the declaration's body too: each
        // constructor's name and parameter types, in declaration order. A declaration
        // reaches no other declaration that reaches it back, so the fold ends.
        T::Nominal(decl, args) => {
            decl.hash(state);
            let ctors = &decl.body().ctors;
            ctors.len().hash(state);
            for ctor in ctors {
                ctor.name.hash(state);
                ctor.params.len().hash(state);
                for (_, t) in &ctor.params {
                    hash_type(t, &mut Vec::new(), &mut Vec::new(), free, state);
                }
            }
            args.len().hash(state);
            for t in args {
                hash_type(t, env, wenv, free, state);
            }
        }
        T::Split { input, output } => {
            hash_type(input, env, wenv, free, state);
            hash_type(output, env, wenv, free, state);
        }
        T::Poly(poly) => {
            for p in &poly.params {
                p.param.spelling.hash(state);
            }
            for t in poly.types() {
                hash_type(t, env, wenv, free, state);
            }
        }
        // `SharedHole`'s id joins `Infer`'s uid as an identity that is only
        // meaningful inside the tree that minted it (ids are per
        // `LoweringContext`), so it says nothing about content: two programs
        // that differ only in how many holes were minted before this one are
        // the same program here. The discriminant, hashed above, still
        // separates a shared hole from a plain one.
        T::Hole | T::BarrierHole(_) | T::SharedHole(_) | T::Infer(_) | T::Undetermined(_) => {}
        // A bounded annotation's ceiling is content, not an identity: `x <: Int`
        // and `x <: Str` state different obligations. The discriminant separates
        // it from a plain `Hole`.
        T::BoundedHole(bound) | T::Txn(bound) => hash_type(bound, env, wenv, free, state),
        // The kind is content: a data function's domain *is* its data and its
        // joins have to be lossless, so `A ⇒ B` and `A ⤇ B` are not the same
        // computation. A `FunKind::Var`'s `uid` is a per-compilation identity
        // like `Infer`'s, so only its pin participates — what the one value
        // reaching it fixed it to. The Pi binder stays out: it is bound
        // in `codomain`, and α-invariance is the point of this hash.
        T::Fun {
            domain,
            codomain,
            fun_kind,
            binder,
            capabilities,
        } => {
            binder.parameter_count().hash(state);
            std::mem::discriminant(fun_kind).hash(state);
            hash_capabilities(capabilities, env, free, state);
            if let FunKind::Var(v) = fun_kind {
                std::mem::discriminant(&v.resolved()).hash(state);
            }
            // The Σ slot is content, not decoration: `Σ (σ: 𝐾). σ ⤇ 𝑉` and `𝐷 ⤇ 𝑉` are
            // distinct types, and the kind's discriminant alone cannot separate them —
            // both are `Data`. The arity and each binder's kind are hashed; the binder
            // *ids* are not, and instead scope the domain and codomain below.
            let ws = fun_kind.witnesses();
            ws.len().hash(state);
            for w in ws {
                std::mem::discriminant(&w.type_kind()).hash(state);
                for c in w.types() {
                    hash_type(c, env, wenv, free, state);
                }
                wenv.push(*w.id());
            }
            hash_type(domain, env, wenv, free, state);
            hash_type(codomain, env, wenv, free, state);
            wenv.truncate(wenv.len() - ws.len());
        }
        // Bound references retain their position through nested types and predicate terms.
        // A free witness reference contributes only its discriminant.
        T::WitnessRef(w) => {
            record_witness(*w, wenv.iter().rposition(|b| b == w));
            if let Some(depth) = wenv.iter().rev().position(|b| b == w) {
                depth.hash(state);
            }
        }
        // The projected sum is a term the type holds, hashed as a predicate is.
        T::WitnessProjection(p) => {
            p.position.hash(state);
            hash_held(&p.term, env, wenv, free).hash(state);
        }
        T::Tuple(tys) | T::OpenTuple(tys) => {
            tys.len().hash(state);
            for t in tys {
                hash_type(t, env, wenv, free, state);
            }
        }
        // References between components are indices, so the names stay out, as a
        // `Fun`'s binder does.
        T::DepTuple(cs) => {
            cs.len().hash(state);
            for (_, t) in cs {
                hash_type(t, env, wenv, free, state);
            }
        }
        // The body's references to the binders are indices, so the names stay out, as a
        // `Fun`'s binder does.
        T::Family { binders, body } => {
            binders.len().hash(state);
            for (_, t) in binders {
                hash_type(t, env, wenv, free, state);
            }
            hash_type(body, env, wenv, free, state);
        }
        T::Record(fields) => hash_type_fields(fields, env, wenv, free, state),
        // Openness is not decoration: an open arm set commits only to the arms it
        // lists, so a closed and an open type over the same arms make different
        // demands and are not the same computation.
        T::Variant(fields, openness) => {
            openness.hash(state);
            hash_type_fields(fields, env, wenv, free, state);
        }
        // A refinement set is a set: its physical order carries nothing, so the
        // predicate hashes sort before they fold — the canonicalization
        // `hash_rel` applies to its AC nodes.
        T::Refinement(base, refinements) => {
            hash_type(base, env, wenv, free, state);
            let mut predicates: Vec<u64> = refinements
                .iter()
                .map(|r| hash_held(&r.predicate, env, wenv, free))
                .collect();
            predicates.sort_unstable();
            predicates.hash(state);
        }
        T::History {
            function,
            history_kind,
        } => {
            history_kind.hash(state);
            hash_type(function, env, wenv, free, state);
        }
    }
}

/// [`hash_type`] over what a type alias names: its type, or each entry of its
/// Module type with the entry's name.
fn hash_alias_type<'a>(
    ty: &'a AliasType,
    env: &mut Vec<&'a Name>,
    wenv: &mut Vec<crate::ccl::ty::WitnessId>,
    free: FreeVars<'_>,
    state: &mut DefaultHasher,
) {
    std::mem::discriminant(ty).hash(state);
    match ty {
        AliasType::Type(ty) => hash_type(ty, env, wenv, free, state),
        AliasType::Module(module) => {
            module.entries.len().hash(state);
            for entry in &module.entries {
                entry.name.hash(state);
                hash_alias_type(&entry.ty, env, wenv, free, state);
            }
        }
    }
}

/// Fold named/tagged type fields into `state` order-insensitively: each
/// `(key, type)` is finalized to its own hash, then the set is sorted before
/// folding, so field declaration order does not matter.
fn hash_type_fields<'a, K: Hash>(
    fields: &'a [(K, Type)],
    env: &mut Vec<&'a Name>,
    wenv: &mut Vec<crate::ccl::ty::WitnessId>,
    free: FreeVars<'_>,
    state: &mut DefaultHasher,
) {
    let mut hs: Vec<u64> = fields
        .iter()
        .map(|(key, t)| {
            let mut h = DefaultHasher::new();
            key.hash(&mut h);
            hash_type(t, env, wenv, free, &mut h);
            h.finish()
        })
        .collect();
    hs.sort_unstable();
    hs.hash(state);
}

/// Hash an optional type, with a leading tag distinguishing `Some` from `None`.
fn hash_opt_type<'a>(
    ty: Option<&'a Type>,
    env: &mut Vec<&'a Name>,
    wenv: &mut Vec<crate::ccl::ty::WitnessId>,
    free: FreeVars<'_>,
    state: &mut DefaultHasher,
) {
    match ty {
        Some(t) => {
            1u8.hash(state);
            hash_type(t, env, wenv, free, state);
        }
        None => 0u8.hash(state),
    }
}

/// Hash a binder's declared type and user annotation. The binder's *name* is
/// folded into the De Bruijn environment by the caller, not hashed here.
///
/// Under [`Fold::Own`] the inferred `ty` is skipped: for a `let` it is the bound
/// expression's type, so folding it would report `let a = 1` → `let a = 2` at
/// the `Let` as well as at the literal. The `user_annotation` is authored and
/// stays either way.
fn hash_binding<'a>(
    b: &'a TypedBinding,
    env: &mut Vec<&'a Name>,
    wenv: &mut Vec<crate::ccl::ty::WitnessId>,
    free: FreeVars<'_>,
    fold: Fold,
    state: &mut DefaultHasher,
) {
    if fold == Fold::Whole {
        hash_type(&b.ty, env, wenv, free, state);
    }
    hash_opt_type(b.annotation_ty(), env, wenv, free, state);
    // Authored at the binder and derived from nothing else in the tree, so it
    // rides both folds: `y = e` and `y ^= e` are different programs.
    std::mem::discriminant(&b.transparency).hash(state);
}

/// How much of a node's payload a fold takes in.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Fold {
    /// Everything the node carries — what [`hash_rel`] wants, since the whole
    /// subtree's identity is the question.
    Whole,
    /// The node-local payload for [`own_hash`]; see `src/ccl/design/diffing.md`,
    /// "Three hashes, three questions" for the exclusions.
    Own,
}

/// Hash a register-key *label* occurrence — a [`TypedExprNode::Transact`] key
/// or writer footprint entry.
///
/// A key names a field of the mutable variable record the node denotes, not a
/// variable,
/// so it never resolves against the binder environment; its identity is its
/// spelling, exactly like a free variable's (and inherits that seam's
/// crudeness). The distinct tag keeps a label from colliding with a free
/// variable of the same spelling.
fn hash_key_ref(name: &Name, state: &mut DefaultHasher) {
    2u8.hash(state); // tag: register-key label
    hash_free_var(name, FreeVars::BySpelling, state);
}

/// Hash everything about a node that is **not** a child term and not a name
/// occurrence: literal payloads, operator kinds, variant tags, binder types,
/// a cast's target type, and the arities that make variable-width nodes
/// unambiguous.
///
/// The split exists so the child traversal below can be a fold over
/// [`for_each_scoped_item`] instead of a second copy of the binding rules. The
/// `match` is exhaustive on purpose: a new variant's payload must be declared
/// here, or two nodes differing only in it would hash equal.
///
/// Binder types are hashed *before* `env` is extended, because a binder's
/// declared type lives in the enclosing scope.
fn hash_payload<'a>(
    e: &'a TypedExpr,
    env: &mut Vec<&'a Name>,
    wenv: &mut Vec<crate::ccl::ty::WitnessId>,
    free: FreeVars<'_>,
    fold: Fold,
    h: &mut DefaultHasher,
) {
    use TypedExprNode as N;
    match &e.node {
        N::Borrow(place) | N::MutWrite { place, .. } => {
            use crate::ccl::place::Projection;
            place.path.len().hash(h);
            for step in &place.path {
                match step {
                    Projection::Field { key, .. } => {
                        0u8.hash(h);
                        key.hash(h);
                    }
                    Projection::Index(_) => 1u8.hash(h),
                }
            }
        }
        N::Member { domain, .. } => hash_type(domain, env, wenv, free, h),
        // The shape — how many generators, and how many guards each holds —
        // plus each generator's binder. The sources, guards and element are
        // children, reached by the scoped fold.
        N::Comprehension { generators, .. } => {
            generators.len().hash(h);
            for g in generators {
                hash_binding(&g.target, env, wenv, free, fold, h);
                g.guards.len().hash(h);
            }
        }
        N::Lit(Lit::Int(n)) => n.hash(h),
        N::Lit(Lit::String(s)) => s.hash(h),
        N::Lit(Lit::Bool(b)) => b.hash(h),
        N::Lit(Lit::Unit) => {}
        // A reading's site is left out: a reload pairs readings by where they sit; see the leaf
        // below.
        N::Builtin(Builtin::Reading(r)) => r.kind.hash(h),
        N::Builtin(b) => b.hash(h),
        N::Source(s, projection) => {
            s.hash(h);
            projection.hash(h);
        }
        // The spelling is the whole content: which variable it addresses is decided
        // by where the node sits, and the enclosing structure a reader hashes
        // carries that.
        N::LoadFrom(s) => s.hash(h),
        // Two readings of one kind hash alike: which values each reads is decided by where
        // it sits, as for a `LoadFrom`. This is correspondence between versions, not equality:
        // two readings at different sites are two calls, unequal as terms, and a pass that
        // merges equal terms compares them with `==`, never by this hash.
        N::Reading(r) => r.kind.hash(h),
        N::Begin {
            domain, commits_on, ..
        } => {
            hash_type(domain, env, wenv, free, h);
            commits_on.hash(h);
        }
        N::Proj(ProjKey::Index(i)) => i.hash(h),
        N::Proj(ProjKey::Field(f)) => f.hash(h),

        // Fully described by their children and/or name occurrences.
        N::Var(_)
        | N::Defer
        | N::Abstract
        | N::Error
        | N::Apply { .. }
        | N::ExprStmt { .. }
        | N::List(_)
        | N::Tuple(_)
        | N::Arguments(_)
        | N::Compose(_)
        | N::Copair(_)
        | N::DisjointJoin(_)
        | N::Realized { .. }
        | N::Feed { .. }
        | N::Define { .. } => {}

        // The cast's `target` is hashed in full, which includes any
        // domain-refinement predicate — a load-bearing term (a comprehension's
        // filter/join condition). A cast is precisely a type-level change, so
        // the target must participate.
        //
        // It stays out of an [`Fold::Own`] fold: the differ hands that same
        // predicate to its walk as a *child* (the one place its child set
        // departs from `walk_children`), so folding the target here too would
        // report one threshold edit twice — at the literal, and at the cast
        // above it. A change confined to the rest of the target still surfaces
        // at the cast, with nothing below it to explain it.
        N::Cast { target, .. } => {
            if fold == Fold::Whole {
                hash_type(target, env, wenv, free, h);
            }
        }
        // A type alias's content is its spelling and the type it names; its body is
        // its one child.
        N::LetType { name, ty, .. } => {
            name.hash(h);
            hash_alias_type(ty, env, wenv, free, h);
        }
        // A run's content is its name and its module; its body is its one child.
        N::Run { name, module, .. } => {
            name.hash(h);
            module.hash(h);
        }
        N::BinOp { op, .. } => op.hash(h),
        N::UnaryOp(kind, ..) => kind.hash(h),
        N::Aggregate { kind, .. } => kind.hash(h),
        N::VariantCtor { tag, .. } => tag.hash(h),
        N::NominalCtor { decl, ctor, .. } => {
            decl.hash(h);
            ctor.hash(h);
        }
        // The candidates' functions are children, reached by the scoped fold. Their
        // declarations and parameter counts are left out: those are what the functions'
        // names already say, and candidates that differ only there hash alike, which a hash
        // may do.
        N::Method { name, args, .. } => {
            name.hash(h);
            args.hash(h);
        }
        N::TraitFn {
            trait_, function, ..
        } => {
            trait_.hash(h);
            function.hash(h);
        }
        // Field *names* are folded together with their values in `hash_rel`,
        // which is what keeps `(a: 1, b: 2)` distinct from `(a: 2, b: 1)` under
        // the order-insensitive fold. An [`Fold::Own`] fold has no children to
        // pair them with, so it takes the names alone, sorted: a record's
        // labels are its own content, and a rename over an edited sibling would
        // otherwise go unreported.
        N::Record(fields) => {
            fields.len().hash(h);
            if fold == Fold::Own {
                let mut names: Vec<&Label> = fields.iter().map(|entry| &entry.label).collect();
                names.sort_unstable();
                names.hash(h);
            }
        }

        // A `MutDecl`'s history `Mut(V, D)` rides its binder's `ty`, so hashing the binding
        // covers the declaration's whole type-level content.
        N::Lambda { params, .. } => {
            params.len().hash(h);
            for b in params {
                hash_binding(b, env, wenv, free, fold, h);
            }
        }
        N::MutDecl {
            binding: b,
            storage,
            ..
        } => {
            storage.hash(h);
            hash_binding(b, env, wenv, free, fold, h)
        }
        N::Let { binding: b, .. } | N::For { target: b, .. } => {
            hash_binding(b, env, wenv, free, fold, h)
        }
        N::LetRec { bindings, .. } | N::DefGroup { bindings, .. } => {
            bindings.len().hash(h);
            for (b, _) in bindings {
                hash_binding(b, env, wenv, free, fold, h);
            }
        }
        N::Case {
            scrutinee,
            branches,
            refuted,
        } => {
            scrutinee.is_some().hash(h);
            refuted.hash(h);
            branches.len().hash(h);
            for br in branches {
                match &br.pattern {
                    Some(p) => {
                        1u8.hash(h);
                        p.head.hash(h);
                        hash_binding(&p.binding, env, wenv, free, fold, h);
                    }
                    None => 0u8.hash(h),
                }
            }
        }
        // A raise is its value, its one child.
        N::Raise { .. } => {}
        // Which types a `try` catches is part of what it denotes, and each clause binds its
        // exception in its body.
        N::Try { handlers, .. } => {
            handlers.len().hash(h);
            for handler in handlers {
                if fold == Fold::Whole {
                    hash_type(&handler.catches, env, wenv, free, h);
                }
                hash_binding(&handler.binding, env, wenv, free, fold, h);
            }
        }
        N::Transact {
            keys,
            writers,
            domain,
            parameter,
        } => {
            hash_type(domain, env, wenv, free, h);
            // A nested `Transact` is a different node from a top-level one with the same
            // writers, so the writer parameter contributes.
            parameter.is_some().hash(h);
            if let Some(t) = parameter {
                hash_type(t, env, wenv, free, h);
            }
            keys.len().hash(h);
            writers.len().hash(h);
            for w in writers {
                w.ordered.hash(h);
                w.point_reads.hash(h);
                w.read_keys.len().hash(h);
                w.write_keys.len().hash(h);
            }
        }
    }
}

/// The hashes of the terms types hold, for the duration of one outermost hashing call. A held
/// term is shared by every copy of the type that holds it, and the types of its own nodes hold
/// terms in turn, so hashing each occurrence afresh hashes a term once per path to it, a number
/// that grows exponentially with the nesting.
///
/// A term's hash is a function of the term and of the answers to the scope queries the walk
/// makes: where each name it reads from outside resolves ([`hash_name_ref`]) and where each
/// witness it reads from outside is bound. An entry holds the term's hash with the queries the
/// walk made and their answers, relative to the scope the term was hashed in. An occurrence reuses
/// an entry when every recorded query answers the same in its own scope, so the reused hash is the
/// one the walk would compute there. The queries are compared by value; nothing is keyed by a
/// hash.
///
/// An entry holds a [`Weak`](std::rc::Weak) to the term's allocation, which keeps the allocation,
/// and so its address, from being reused while the memo lives: an entry found at a live term's
/// address was hashed from that term ([`crate::ccl::held_facts`] keys its facts the same way).
struct HeldTermMemo {
    outermost: bool,
}

/// Where a name a held term reads from outside resolves, relative to the scope the term is hashed
/// in: the binder that many positions out from the innermost, or a free variable, by its
/// correspondent where [`FreeVars::ByBinder`] gives one and by its spelling otherwise.
#[derive(Clone, PartialEq, Eq, Hash)]
enum NameAnswer {
    Bound(usize),
    Free(Option<u64>),
}

/// One scope query a held term's hashing made, with its answer.
#[derive(Clone, PartialEq, Eq, Hash)]
enum ScopeQuery {
    Name(Name, NameAnswer),
    Witness(crate::ccl::ty::WitnessId, Option<usize>),
}

/// The queries a held term's hashing makes from outside the term, collected while it is hashed.
struct Recording {
    env_base: usize,
    wenv_base: usize,
    queries: std::collections::HashSet<ScopeQuery>,
}

struct HeldTermHash {
    /// Pins the term's address for the memo's lifetime; never read.
    _term: std::rc::Weak<TypedExpr>,
    queries: Vec<ScopeQuery>,
    hash: u64,
}

/// The memo: entries by the term's allocation and whether free variables resolve by binder.
type HeldTermHashes = HashMap<(*const TypedExpr, bool), Vec<HeldTermHash>>;

thread_local! {
    static HELD_TERM_HASHES: std::cell::RefCell<Option<HeldTermHashes>> =
        const { std::cell::RefCell::new(None) };
    static RECORDINGS: std::cell::RefCell<Vec<Recording>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

impl HeldTermMemo {
    fn enter() -> Self {
        let outermost = HELD_TERM_HASHES.with(|m| {
            let mut m = m.borrow_mut();
            let outermost = m.is_none();
            if outermost {
                *m = Some(HashMap::new());
            }
            outermost
        });
        Self { outermost }
    }
}

impl Drop for HeldTermMemo {
    fn drop(&mut self) {
        if self.outermost {
            HELD_TERM_HASHES.with(|m| *m.borrow_mut() = None);
        }
    }
}

/// Record, in each held term being hashed, a name query that resolves outside that term.
/// `found` is the index in `env` of the binder the name resolves to.
fn record_name(name: &Name, found: Option<usize>, env_len: usize, free: FreeVars<'_>) {
    RECORDINGS.with(|r| {
        let mut r = r.borrow_mut();
        if r.is_empty() {
            return;
        }
        let free_answer = || match free {
            FreeVars::BySpelling => None,
            FreeVars::ByBinder(scope) => scope
                .iter()
                .rev()
                .find(|(n, _)| *n == name)
                .map(|(_, c)| *c),
        };
        for rec in r.iter_mut() {
            let answer = match found {
                Some(i) if i >= rec.env_base => continue,
                Some(i) => NameAnswer::Bound(rec.env_base - 1 - i),
                None => NameAnswer::Free(free_answer()),
            };
            debug_assert!(env_len >= rec.env_base, "a recording's scope is a prefix");
            rec.queries.insert(ScopeQuery::Name(name.clone(), answer));
        }
    });
}

/// [`record_name`] for a witness reference; `found` is its index in `wenv`.
fn record_witness(w: crate::ccl::ty::WitnessId, found: Option<usize>) {
    RECORDINGS.with(|r| {
        for rec in r.borrow_mut().iter_mut() {
            let answer = match found {
                Some(i) if i >= rec.wenv_base => continue,
                Some(i) => Some(rec.wenv_base - 1 - i),
                None => None,
            };
            rec.queries.insert(ScopeQuery::Witness(w, answer));
        }
    });
}

/// Whether `query` answers as recorded in the scope `env`, `wenv`. Asking records the query in
/// the held terms around this one, as the walk's own query would.
fn answers_as_recorded(
    query: &ScopeQuery,
    env: &[&Name],
    wenv: &[crate::ccl::ty::WitnessId],
    free: FreeVars<'_>,
) -> bool {
    match query {
        ScopeQuery::Name(name, answer) => {
            let found = env.iter().rposition(|b| *b == name);
            record_name(name, found, env.len(), free);
            let now = match found {
                Some(i) => NameAnswer::Bound(env.len() - 1 - i),
                None => NameAnswer::Free(match free {
                    FreeVars::BySpelling => None,
                    FreeVars::ByBinder(scope) => scope
                        .iter()
                        .rev()
                        .find(|(n, _)| *n == name)
                        .map(|(_, c)| *c),
                }),
            };
            now == *answer
        }
        ScopeQuery::Witness(w, answer) => {
            let found = wenv.iter().rposition(|b| b == w);
            record_witness(*w, found);
            found.map(|i| wenv.len() - 1 - i) == *answer
        }
    }
}

/// [`hash_rel`] of a term a type holds, through [`HeldTermMemo`].
fn hash_held<'a>(
    term: &'a std::rc::Rc<TypedExpr>,
    env: &mut Vec<&'a Name>,
    wenv: &mut Vec<crate::ccl::ty::WitnessId>,
    free: FreeVars<'_>,
) -> u64 {
    let key = (
        std::rc::Rc::as_ptr(term),
        matches!(free, FreeVars::ByBinder(_)),
    );
    let candidates: Vec<(Vec<ScopeQuery>, u64)> = HELD_TERM_HASHES.with(|m| {
        m.borrow()
            .as_ref()
            .and_then(|m| m.get(&key))
            .map(|entries| {
                entries
                    .iter()
                    .map(|e| (e.queries.clone(), e.hash))
                    .collect()
            })
            .unwrap_or_default()
    });
    for (queries, hash) in candidates {
        if queries
            .iter()
            .all(|q| answers_as_recorded(q, env, wenv, free))
        {
            return hash;
        }
    }
    RECORDINGS.with(|r| {
        r.borrow_mut().push(Recording {
            env_base: env.len(),
            wenv_base: wenv.len(),
            queries: std::collections::HashSet::new(),
        })
    });
    let hashed = hash_rel(term, env, wenv, free);
    let recording = RECORDINGS
        .with(|r| r.borrow_mut().pop())
        .expect("the recording pushed above");
    HELD_TERM_HASHES.with(|m| {
        if let Some(m) = m.borrow_mut().as_mut() {
            m.entry(key).or_default().push(HeldTermHash {
                _term: std::rc::Rc::downgrade(term),
                queries: recording.queries.into_iter().collect(),
                hash: hashed,
            });
        }
    });
    hashed
}

/// Hash one subtree under its positional binder environment and free-name policy.
///
/// `for_each_scoped_item` supplies term references, key references and scoped children.
/// Each child restores the environment depth after recursion. Children of a node with
/// [`TypedExprNode::has_unordered_children`] are sorted; others retain traversal order.
/// See `src/ccl/design/diffing.md`, "Scoping comes from one place".
fn hash_rel<'a>(
    e: &'a TypedExpr,
    env: &mut Vec<&'a Name>,
    wenv: &mut Vec<crate::ccl::ty::WitnessId>,
    free: FreeVars<'_>,
) -> u64 {
    use TypedExprNode as N;
    let mut h = DefaultHasher::new();
    std::mem::discriminant(&e.node).hash(&mut h);
    hash_payload(e, env, wenv, free, Fold::Whole, &mut h);

    // Name occurrences fold as they are met; child hashes are collected in walk
    // order so the AC nodes below can canonicalize theirs first.
    let mut children: Vec<u64> = Vec::new();
    for_each_scoped_item(e, &mut |item| match item {
        ScopedItem::VarRef(name) => hash_name_ref(name, env, free, &mut h),
        ScopedItem::KeyRef(name) => hash_key_ref(name, &mut h),
        // A binder's type is hashed with its binding (`hash_payload`).
        ScopedItem::TypeSlot { .. } => {}
        ScopedItem::Child {
            expr: child,
            binders,
        } => {
            let depth = env.len();
            env.extend(binders.names());
            let hashed = hash_rel(child, env, wenv, free);
            env.truncate(depth);
            children.push(hashed);
        }
    });

    match &e.node {
        // Records are unordered by field name; field names are unique, so
        // sorting the (name, child-hash) pairs yields a canonical order.
        N::Record(fields) => {
            let mut entries: Vec<(&Label, u64)> = fields
                .iter()
                .map(|entry| &entry.label)
                .zip(children)
                .collect();
            entries.sort_unstable();
            entries.hash(&mut h);
        }
        // A disjoint join is the join in the partial-function order: associative
        // and commutative, so sorting the child hashes canonicalizes it. A
        // `Copair` is only associative — operand position picks the coproduct
        // tag, so `a ++ b` and `b ++ a` land on different domains — and folds in
        // position order with the ordered nodes below.
        // A realized conditional's legs are over distinct candidates, and which leg holds a
        // row is its gate's, not its position's, so they canonicalize the same way.
        node if node.has_unordered_children() => {
            children.sort_unstable();
            children.hash(&mut h);
        }
        _ => children.hash(&mut h),
    }

    // Inferred types and explicit annotations participate even before inference:
    // lowering can already construct non-Hole types and refinement predicates.
    hash_type(&e.ty, env, wenv, free, &mut h);
    hash_opt_type(e.user_annotation.as_ref(), env, wenv, free, &mut h);
    hash_capabilities(&e.capabilities, env, free, &mut h);
    h.finish()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ccl::Annotation;
    use crate::ccl::Occurrence;
    use crate::ccl::RecordEntry;
    use crate::ccl::{
        ArithmeticKind, BaseType, BinOpKind, CompareKind, Refinement, RefinementSet, Type,
    };
    use std::rc::Rc;

    fn var(name: &str) -> TypedExpr {
        TypedExpr::var(name)
    }
    fn int(n: i64) -> TypedExpr {
        TypedExpr::lit(Lit::int(n))
    }
    fn lam(param: &str, body: TypedExpr) -> TypedExpr {
        TypedExpr::lambda(param, Occurrence::mint(), Type::Hole, body)
    }
    fn add(l: TypedExpr, r: TypedExpr) -> TypedExpr {
        TypedExpr::binop(l, BinOpKind::Arithmetic(ArithmeticKind::Add), r)
    }
    fn mul(l: TypedExpr, r: TypedExpr) -> TypedExpr {
        TypedExpr::binop(l, BinOpKind::Arithmetic(ArithmeticKind::Mul), r)
    }
    fn h(e: &TypedExpr) -> ContentHash {
        content_hash(e)
    }

    /// Two versions of a program that declare one name with different constructors hash a
    /// value of the type differently, though no node of the tree changes.
    #[test]
    fn a_nominal_type_hashes_its_declaration() {
        use crate::ccl::nominal::{NominalCtor, NominalDecl};
        let span = chl_parser::ast::Span::new(chl_parser::FileId::ROOT, 0, 0);
        let light = |tags: &[&str]| {
            let decl = NominalDecl::declared("Light".into(), Vec::new(), span, false);
            decl.define(
                tags.iter()
                    .map(|t| NominalCtor::unwritten((*t).into(), span, Vec::new()))
                    .collect(),
            )
            .expect("no parameters to use");
            TypedExpr::lit(Lit::Unit).with_ty(Type::Nominal(decl, Vec::new()))
        };
        assert_eq!(h(&light(&["red", "green"])), h(&light(&["red", "green"])));
        assert_ne!(
            h(&light(&["red", "green"])),
            h(&light(&["red", "green", "blue"]))
        );
    }

    /// Element references at different indices read different elements, so they hash apart.
    #[test]
    fn element_references_hash_their_index() {
        let elem = |up| TypedExpr::var(Name::elem_at(up));
        assert_ne!(h(&elem(0)), h(&elem(1)));
        assert_ne!(h(&elem(1)), h(&elem(2)));
    }

    /// Two readings of one kind hash alike, so a reload pairs them by where they sit, and are
    /// unequal as terms, so nothing that merges equal terms makes them one call.
    #[test]
    fn two_readings_hash_alike_and_are_two_calls() {
        use crate::ccl::site::{PlaceKind, root_site};
        use crate::ccl::{Reading, ReadingKind};
        let (one, two) = (0, 1);
        let reading = |at: u32| Reading {
            kind: ReadingKind::Random,
            site: root_site(PlaceKind::Builtin, "next", at),
        };
        let leaf = |at| TypedExpr::new(TypedExprNode::Reading(reading(at)));
        let applied = |at| TypedExpr::builtin(Builtin::Reading(reading(at)));
        assert_eq!(h(&leaf(one)), h(&leaf(two)));
        assert_eq!(h(&applied(one)), h(&applied(two)));
        assert_ne!(leaf(one).node, leaf(two).node);
        assert_ne!(applied(one).node, applied(two).node);
    }
    #[test]
    fn bound_renaming_is_invisible() {
        // λx → x  ≡α  λy → y
        assert_eq!(h(&lam("x", var("x"))), h(&lam("y", var("y"))));
    }

    #[test]
    fn bound_var_distinct_from_free_var_of_same_shape() {
        // λx → x   (x bound)   is not   λx → y   (y free)
        assert_ne!(h(&lam("x", var("x"))), h(&lam("x", var("y"))));
    }

    #[test]
    fn renaming_under_a_free_context_is_invisible() {
        // λx → x + index  ≡α  λy → y + index   (the free `index` matches by name)
        assert_eq!(
            h(&lam("x", add(var("x"), var("index")))),
            h(&lam("y", add(var("y"), var("index")))),
        );
    }

    #[test]
    fn differing_free_var_breaks_the_match() {
        // λx → x + index  ≠  λx → x + count
        assert_ne!(
            h(&lam("x", add(var("x"), var("index")))),
            h(&lam("x", add(var("x"), var("count")))),
        );
    }

    #[test]
    fn shadowing_resolves_to_the_innermost_binder() {
        // λx → λx → x   (inner binds the use)  ≡α  λa → λb → b
        assert_eq!(
            h(&lam("x", lam("x", var("x")))),
            h(&lam("a", lam("b", var("b"))))
        );
        // ...and is distinct from λa → λb → a (outer-bound use).
        assert_ne!(
            h(&lam("x", lam("x", var("x")))),
            h(&lam("a", lam("b", var("a"))))
        );
    }

    #[test]
    fn free_subterm_matches_across_versions() {
        // The GumTree precondition: the same subterm in two versions hashes
        // equal even when its enclosing binder is bound to different things.
        // `x + y` is standalone-free in both, so it must match.
        let v1 = TypedExpr::let_bind("x", Occurrence::mint(), var("a"), add(var("x"), var("y")));
        let v2 = TypedExpr::let_bind("x", Occurrence::mint(), var("b"), add(var("x"), var("y")));
        let (TypedExprNode::Let { body: b1, .. }, TypedExprNode::Let { body: b2, .. }) =
            (&v1.node, &v2.node)
        else {
            unreachable!()
        };
        assert_eq!(h(b1), h(b2));
        // The whole `let`s differ, because the bound expressions differ.
        assert_ne!(h(&v1), h(&v2));
    }

    #[test]
    fn motivating_example_isolates_one_divergence() {
        // v1 writes `index`; v2 writes `2 * index`. The value subterm diverges;
        // an unchanged sibling (the key string) stays shared.
        let v1_val = var("index");
        let v2_val = mul(int(2), var("index"));
        assert_ne!(h(&v1_val), h(&v2_val));

        let key = TypedExpr::lit(Lit::String("idx".into()));
        assert_eq!(h(&key), h(&TypedExpr::lit(Lit::String("idx".into()))));
    }

    #[test]
    fn records_are_order_insensitive_tuples_are_not() {
        let rec_ab = TypedExpr::new(TypedExprNode::Record(vec![
            RecordEntry::new("a", Occurrence::mint(), int(1)),
            RecordEntry::new("b", Occurrence::mint(), int(2)),
        ]));
        let rec_ba = TypedExpr::new(TypedExprNode::Record(vec![
            RecordEntry::new("b", Occurrence::mint(), int(2)),
            RecordEntry::new("a", Occurrence::mint(), int(1)),
        ]));
        assert_eq!(h(&rec_ab), h(&rec_ba));

        let tup_12 = TypedExpr::tuple(vec![int(1), int(2)]);
        let tup_21 = TypedExpr::tuple(vec![int(2), int(1)]);
        assert_ne!(h(&tup_12), h(&tup_21));
    }

    #[test]
    fn disjoint_join_is_order_insensitive() {
        let j_ab = TypedExpr::disjoint_join(vec![var("a"), var("b")]);
        let j_ba = TypedExpr::disjoint_join(vec![var("b"), var("a")]);
        assert_eq!(h(&j_ab), h(&j_ba));
    }

    #[test]
    fn copair_is_order_sensitive() {
        let c_ab = TypedExpr::copair(vec![var("a"), var("b")]);
        let c_ba = TypedExpr::copair(vec![var("b"), var("a")]);
        assert_ne!(h(&c_ab), h(&c_ba));
    }

    #[test]
    fn hash_all_covers_every_node() {
        let e = TypedExpr::let_bind("x", Occurrence::mint(), var("a"), add(var("x"), var("y")));
        let map = hash_all(&e);
        // Let, bound_expr Var(a), body BinOp, BinOp's Var(x), Var(y) = 5 nodes.
        assert_eq!(map.len(), 5);
        assert_eq!(map[&(&e as NodeId)], content_hash(&e));
    }

    /// A `Var(x)` node carrying type `ty` — for exercising type-awareness with
    /// the term structure held fixed.
    fn typed(ty: Type) -> TypedExpr {
        TypedExpr::new(TypedExprNode::Var("x".into())).with_ty(ty)
    }

    #[test]
    fn function_parameter_count_participates_in_the_hash() {
        let int = Type::Base(BaseType::Int);
        let parameters = Type::fun_of_params(
            vec![("a".into(), int.clone()), ("b".into(), int.clone())],
            int.clone(),
            FunKind::Compute,
        );
        let tuple = Type::fun(Type::tuple(vec![int.clone(), int.clone()]), int);
        assert_ne!(h(&typed(parameters.clone())), h(&typed(tuple.clone())));
        assert_ne!(
            resolved_hash(&typed(parameters), &[]),
            resolved_hash(&typed(tuple), &[])
        );
    }

    #[test]
    fn inferred_type_participates_in_the_hash() {
        // Identical term, different inferred type → different hash.
        assert_ne!(
            h(&typed(Type::Base(BaseType::Int))),
            h(&typed(Type::Base(BaseType::Bool))),
        );
        assert_eq!(
            h(&typed(Type::Base(BaseType::Int))),
            h(&typed(Type::Base(BaseType::Int))),
        );
    }

    fn witness_pair_type(swapped: bool, domain: impl FnOnce(Type, Type, Type) -> Type) -> Type {
        use crate::ccl::ty::{TypeKind, Witness};

        let first = Witness::mint(TypeKind::UIntRanges);
        let second = Witness::mint(TypeKind::SubtypesOf(Box::new(Type::Base(BaseType::Int))));
        let mut refs = [
            Type::WitnessRef(*first.id()),
            Type::WitnessRef(*second.id()),
        ];
        let fixed_pair = Type::Tuple(refs.to_vec());
        if swapped {
            refs.swap(0, 1);
        }
        let [a, b] = refs;
        Type::sum_binding(
            first,
            Type::sum_binding(
                second,
                Type::data_fun(domain(a, b, fixed_pair), Type::Base(BaseType::Int)),
            ),
        )
    }

    fn assert_witness_positions(domain: impl Fn(Type, Type, Type) -> Type, label: &str) {
        let original = witness_pair_type(false, &domain);
        let renamed = witness_pair_type(false, &domain);
        let swapped = witness_pair_type(true, &domain);
        for authored in [false, true] {
            let expr = |ty| {
                if authored {
                    var("x").with_user_annotation(ty)
                } else {
                    typed(ty)
                }
            };
            let a = expr(original.clone());
            let b = expr(renamed.clone());
            let c = expr(swapped.clone());
            assert_eq!(
                content_hash(&a),
                content_hash(&b),
                "{label}: alpha-renaming"
            );
            assert_ne!(content_hash(&a), content_hash(&c), "{label}: positions");
            assert_eq!(resolved_hash(&a, &[]), resolved_hash(&b, &[]), "{label}");
            assert_ne!(resolved_hash(&a, &[]), resolved_hash(&c, &[]), "{label}");
            if authored {
                assert_eq!(own_hash(&a, &[]), own_hash(&b, &[]), "{label}");
                assert_ne!(own_hash(&a, &[]), own_hash(&c, &[]), "{label}");
            }
        }
    }

    #[test]
    fn witness_scope_crosses_type_containers() {
        use crate::ccl::{FieldKey, HistoryKind};

        for container in [
            "tuple", "record", "variant", "bounded", "function", "history",
        ] {
            assert_witness_positions(
                |a, b, _| match container {
                    "tuple" => Type::Tuple(vec![a, b]),
                    "record" => Type::Record(vec![("a".into(), a), ("b".into(), b)]),
                    "variant" => Type::variant(vec![
                        (FieldKey::Name("a".into()), a),
                        (FieldKey::Name("b".into()), b),
                    ]),
                    "bounded" => Type::BoundedHole(Box::new(Type::Tuple(vec![a, b]))),
                    "function" => Type::fun(a, b),
                    "history" => Type::history(b, a, HistoryKind::Overwrite),
                    _ => unreachable!(),
                },
                container,
            );
        }
    }

    #[test]
    fn witness_scope_crosses_refinement_predicate_type_slots() {
        for slot in [
            "inferred",
            "annotation",
            "binding",
            "binding_annotation",
            "cast",
            "child",
        ] {
            assert_witness_positions(
                |a, b, fixed_pair| {
                    let ty = Type::Tuple(vec![a, b]);
                    let predicate = match slot {
                        "inferred" => var("p").with_ty(ty),
                        "annotation" => var("p").with_user_annotation(ty),
                        "binding" => TypedExpr::lambda("p", Occurrence::mint(), ty, var("p")),
                        "binding_annotation" => {
                            let mut p = lam("p", var("p"));
                            let TypedExprNode::Lambda { params, .. } = &mut p.node else {
                                unreachable!()
                            };
                            params[0].user_annotation =
                                Some(Annotation::new(ty, Occurrence::mint()));
                            p
                        }
                        "cast" => TypedExpr::new(TypedExprNode::Cast {
                            value: Box::new(var("p")),
                            target: ty,
                        }),
                        "child" => lam("p", var("p").with_ty(ty)),
                        _ => unreachable!(),
                    };
                    Type::Refinement(
                        Box::new(fixed_pair),
                        RefinementSet::one(Refinement::born(Rc::new(predicate))),
                    )
                },
                slot,
            );
        }
    }

    #[test]
    fn nested_witness_scope_preserves_outer_references_and_restores_siblings() {
        use crate::ccl::ty::{TypeKind, Witness};

        assert_witness_positions(
            |a, b, fixed_pair| {
                let inner = Witness::mint(TypeKind::SubtypesOf(Box::new(fixed_pair)));
                let inner_ref = Type::WitnessRef(*inner.id());
                Type::Tuple(vec![
                    Type::sum_binding(
                        inner,
                        Type::data_fun(
                            Type::Tuple(vec![a.clone(), inner_ref]),
                            Type::Base(BaseType::Int),
                        ),
                    ),
                    Type::Tuple(vec![a, b]),
                ])
            },
            "nested sum",
        );

        let ty = witness_pair_type(false, |a, b, _| Type::Tuple(vec![a, b]));
        let outer = Witness::mint(TypeKind::Type);
        let mut wenv = vec![*outer.id()];
        hash_type(
            &ty,
            &mut Vec::new(),
            &mut wenv,
            FreeVars::BySpelling,
            &mut DefaultHasher::new(),
        );
        assert_eq!(wenv, vec![*outer.id()]);
    }

    #[test]
    fn swapped_witness_positions_are_not_shared_by_the_differ() {
        let domain = |a, b, _| Type::Tuple(vec![a, b]);
        let a = typed(witness_pair_type(false, domain));
        let b = typed(witness_pair_type(true, domain));
        let diff = crate::ccl::diff::diff(&a, &b);
        assert_eq!(diff.matched.len(), 1);
        assert_ne!(diff.matched[0].content, crate::ccl::diff::Content::Same);
        assert!(diff.shared_roots().is_empty());
    }

    #[test]
    fn fun_kind_participates_in_the_hash() {
        // A data function and a compute function over the same domain and
        // codomain are different computations: `⤇` says the domain *is* the
        // data, which is what drives iteration and forces joins to be lossless.
        let int = || Type::Base(BaseType::Int);
        assert_ne!(
            h(&typed(Type::fun(int(), int()))),
            h(&typed(Type::data_fun(int(), int()))),
        );
    }

    #[test]
    fn refinement_predicate_participates_in_the_hash() {
        // `{Int | __elem == n}` for two different `n`. The refinement predicate
        // is a *term* embedded in the type; changing it must change the hash.
        let refined = |n: i64| {
            let pred = TypedExpr::binop(
                TypedExpr::var(Name::elem()),
                BinOpKind::Compare(CompareKind::Equals),
                int(n),
            );
            typed(Type::Refinement(
                Box::new(Type::Base(BaseType::Int)),
                RefinementSet::one(Refinement::born(Rc::new(pred))),
            ))
        };
        assert_ne!(
            h(&refined(0)),
            h(&refined(5)),
            "differing predicate differs"
        );
        assert_eq!(h(&refined(0)), h(&refined(0)), "same predicate matches");
        // The refinement is also distinct from its bare base type.
        assert_ne!(h(&refined(0)), h(&typed(Type::Base(BaseType::Int))));
    }

    #[test]
    fn resolved_hash_follows_the_binder_not_the_spelling() {
        // Two occurrences of a free variable agree iff the binders they resolve
        // to correspond — whatever those binders happen to be called.
        let x = Name::raw("x");
        let y = Name::raw("y");
        let (e_x, e_y) = (add(var("x"), int(1)), add(var("y"), int(1)));

        // Same binder correspondent, different spellings: the same computation.
        assert_eq!(
            resolved_hash(&e_x, &[(&x, 7)]),
            resolved_hash(&e_y, &[(&y, 7)]),
        );
        // Same spelling, different binder correspondents: not the same computation.
        assert_ne!(
            resolved_hash(&e_x, &[(&x, 7)]),
            resolved_hash(&e_x, &[(&x, 8)]),
        );
        // Unresolvable in either scope: falls back to the spelling, so these
        // still differ from one another and agree with themselves.
        assert_eq!(resolved_hash(&e_x, &[]), resolved_hash(&e_x, &[]));
        assert_ne!(resolved_hash(&e_x, &[]), resolved_hash(&e_y, &[]));
        // A binder in scope is not the same as no binder at all.
        assert_ne!(resolved_hash(&e_x, &[(&x, 7)]), resolved_hash(&e_x, &[]));
    }

    #[test]
    fn resolved_hash_still_resolves_inner_binders_positionally() {
        // Binders *inside* the subterm keep their De Bruijn treatment — the
        // scope only supplies what is free.
        assert_eq!(
            resolved_hash(&lam("x", var("x")), &[]),
            resolved_hash(&lam("y", var("y")), &[]),
        );
    }

    #[test]
    fn user_annotation_participates_in_the_hash() {
        let annotated = |ann: Option<Type>| {
            let e = TypedExpr::new(TypedExprNode::Var("x".into()));
            match ann {
                Some(ty) => e.with_user_annotation(ty),
                None => e,
            }
        };
        assert_ne!(
            h(&annotated(Some(Type::Base(BaseType::Int)))),
            h(&annotated(Some(Type::Base(BaseType::Bool)))),
        );
        assert_ne!(
            h(&annotated(Some(Type::Base(BaseType::Int)))),
            h(&annotated(None))
        );
    }
}
