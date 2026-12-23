//! A feed's contribution from under nested loops, keyed by the tuple of the loops' positions
//! (`docs/chl-spec.md`, "8.4 Deferred collections").
//!
//! Two phases build this key. `channelize` rebuilds a nest it finds under a feed
//! ([`Nest`]), and `mut_elim` flattens the taps a recurrence's feeds rode
//! ([`flatten_nested_contribution`], through [`crate::ccl::mut_elim::hoist_feeds`]). Both
//! take a nest in one of two forms: the product of the loops' positions where no loop's source
//! reads an enclosing loop ([`nest_as_product`]), and otherwise one collection per level,
//! indexed by that level's position ([`indexed_nest`]), whose levels are then flattened.
//!
//! Both are the forms a multi-clause comprehension lowers to (`src/ccl/lower/comprehension.rs`),
//! rebuilt here on the typed tree because loops reach these phases as loops. The product
//! applies where no loop's source or filter reads an enclosing position, and keys the feed by
//! the plain tuple of positions, with each filter lifted onto it. Where one does, that loop's
//! keys depend on the enclosing position, so the nest is keyed by a dependent tuple, which the
//! indexed form builds a level at a time.

use crate::ccl::Occurrence;
use crate::ccl::infer::solver::Closed;
use crate::ccl::subst::Subst;
use std::rc::Rc;

use crate::ccl::Duplicate;
use crate::ccl::ccl_utils::{
    apply_primitive, cast_target_refinement, compose_typed_or_hole, count_free,
};
use crate::ccl::{
    Builtin, Expr, FunKind, Name, Refinement, RefinementSet, Type, TypedBinding, TypedExpr,
    TypedExprNode, provenance::NodeId,
};

/// A fed value together with the row its contribution is stored at. Every operation
/// applies the same binders, scopes and substitutions to both.
pub(crate) struct FeedValue {
    /// The fed value, typed as inference typed it. Inside a recurrence its type can read the
    /// writer's snapshot of a mutable variable. Channel assembly consumes it.
    pub value: Expr,
    /// The type a tap stores `value` at, which `value` inhabits: the row inference recorded on
    /// the feed ([`TypedExprNode::Feed`]), lifted through each level extraction wraps around
    /// the value. It reads the loops around the feed but no read of a mutable variable. The
    /// writer's snapshot replaces such a read with the previous value the history holds, so a
    /// tap type reading it would read the history that holds the row.
    pub row: Type,
}

impl Duplicate for FeedValue {
    fn copied(&self, ids: crate::ccl::Ids) -> Self {
        FeedValue {
            value: self.value.copied(ids),
            row: self.row.clone(),
        }
    }
}

impl FeedValue {
    pub(crate) fn new(value: Expr, row: Type) -> Self {
        assert!(
            !matches!(row, Type::Hole),
            "a lowered feed has an inferred row"
        );
        Self { value, row }
    }

    pub(crate) fn into_feed(
        self,
        target: Name,
        occurrence: Occurrence,
        site: Option<Rc<crate::ccl::site::Site>>,
    ) -> Expr {
        let mut feed = Expr::feed_at(target, occurrence, self.value, site);
        let TypedExprNode::Feed { row, .. } = &mut feed.node else {
            unreachable!("constructed a feed")
        };
        *row = self.row;
        feed.with_ty(Type::Base(crate::ccl::BaseType::Unit))
    }

    pub(crate) fn discharge_env(self, env: &std::collections::HashMap<Name, Expr>) -> Self {
        Self::new(
            Subst::discharge_env_in_place(self.value, env, crate::ccl::Ids::Fresh),
            Subst::discharge_env_in_type(&mut Closed::default(), &self.row, env),
        )
    }

    pub(crate) fn substitute(&mut self, subst: &Subst) {
        subst.rewrite_expr(&mut self.value);
        self.row = subst.apply_type(&self.row);
    }

    pub(crate) fn reads(&self, name: &Name) -> bool {
        crate::ccl::ccl_utils::free_reads(&self.value).contains(name)
            || crate::ccl::subst::type_free_vars(&self.row).contains(name)
    }

    pub(crate) fn bind_let(&mut self, binding: TypedBinding, definition: Expr) {
        self.row = crate::ccl::ccl_utils::closed_let_type(
            &mut Closed::default(),
            &binding,
            &definition,
            self.row.clone(),
        );
        self.value = Expr::let_in(binding, definition, std::mem::take(&mut self.value));
    }

    pub(crate) fn lambda(self, param: &TypedBinding, exemplar: Option<&Type>) -> Self {
        let row = contribution_type(param, self.row, exemplar);
        Self::new(contribution_lambda(param, self.value, exemplar), row)
    }

    pub(crate) fn apply_to(self, argument: Expr) -> Self {
        let row = crate::ccl::ccl_utils::applied_type(&self.row, &argument);
        let ty = crate::ccl::ccl_utils::applied_type(&self.value.ty, &argument);
        Self::new(Expr::apply(argument, self.value).with_ty(ty), row)
    }

    pub(crate) fn after(self, mut prefix: Vec<Expr>) -> Self {
        if prefix.is_empty() {
            return self;
        }
        let domain = prefix[0]
            .ty
            .read_view()
            .domain()
            .expect("a chain's head is a function");
        let codomain = self
            .row
            .read_view()
            .codomain()
            .expect("a chain's tail is a function");
        let stated = Type::fun_like(&prefix[0].ty, domain, codomain);
        prefix.push(self.value);
        let row = crate::ccl::ccl_utils::chain_type_with_last(&prefix, &self.row, stated);
        Self::new(compose_typed_or_hole(prefix), row)
    }

    pub(crate) fn one_row(self, domain: Type) -> Self {
        let ty = Type::data_fun(domain.clone(), self.value.ty.clone());
        let row = Type::data_fun(domain.clone(), self.row);
        let value = Expr::lambda("__unused", Occurrence::mint(), domain, self.value).with_ty(ty);
        Self::new(value, row)
    }

    /// The contribution without its outermost level, keyed by `()`: `value ▷ drop_unit_level`.
    /// A loop nested in the top position is keyed by the loops around it alone
    /// ([`crate::ccl::mut_elim::keyed_by_loops`]).
    pub(crate) fn without_unit_level(self) -> Self {
        let at = crate::ccl::ccl_utils::unit_expr();
        let ty = crate::ccl::ccl_utils::applied_type(&self.value.ty, &at);
        let row = crate::ccl::ccl_utils::applied_type(&self.row, &at);
        Self::new(apply_primitive(self.value, Builtin::DropUnitLevel, ty), row)
    }

    /// Indexing changes the nest's expression representation and preserves its type.
    pub(crate) fn indexed(self, levels: usize) -> Self {
        Self::new(indexed_nest(self.value, levels), self.row)
    }

    pub(crate) fn flatten(self, levels: usize) -> Self {
        let row = flattened_type(&self.row, levels);
        Self::new(flatten_nested_contribution(self.value, levels), row)
    }

    pub(crate) fn index_chain(&mut self, position: &Name) {
        if let Some(own) = index_chain(&mut self.value, position, false) {
            self.bind_position(position, &own);
        }
    }

    /// The extracted chain now binds its loop position as `position`. Close both the
    /// chain's input and any reads of the original position over that binder.
    fn bind_position(&mut self, original: &Name, position: &Name) {
        let Type::Fun {
            binder,
            fun_kind,
            domain,
            codomain,
            ..
        } = &self.row
        else {
            // Rebuilding the row drops a refinement around the function, so the row has none.
            unreachable!(
                "an indexed contribution's row is an unrefined function type, got {}",
                self.row
            )
        };
        let codomain = crate::ccl::subst::codomain_renamed(
            &mut Closed::default(),
            binder,
            domain,
            position,
            codomain,
        );
        let codomain = Subst::rename(original.clone(), position.clone()).apply_type(&codomain);
        self.row = Type::fun_over(
            position.clone(),
            (**domain).clone(),
            codomain,
            fun_kind.clone(),
        );
    }
}

/// `value`, a collection `levels` levels deep, read as that many loops: `𝑐 ≫ (λ 𝑢 → 𝑢)` for one
/// level, `𝑐 ≫ (λ 𝑢 → 𝑢 ≫ (λ 𝑣 → 𝑣))` for two. Each level of a feed's contribution is a loop
/// over a source ([`key_by_positions`], [`indexed_nest`]), and this is that form of a
/// collection that holds the values a feed fed under loops, such as a loop step's slot of a
/// shared value (`channelize`'s `slot_contribution`). A level whose values read its position
/// binds it: `λ 𝑟 → (𝑟 ▷ 𝑐) ▷ (λ 𝑢 → …)`.
pub(crate) fn as_generators(value: FeedValue, levels: usize) -> FeedValue {
    if levels == 0 {
        return value;
    }
    let ty = value.value.ty.clone();
    let dependent = matches!(
        ty.peel_refinements(),
        Type::Fun { binder: crate::ccl::FunBinder::Whole(key), codomain, .. }
            if crate::ccl::subst::codomain_depends_on(key, codomain)
    );
    if dependent {
        let domain = source_domain(&ty).expect("a level of a contribution is a collection");
        let position = crate::ccl::mut_elim::binding(Name::fresh("__level_at"), domain);
        let item = value.apply_to(Expr::var(&position.name).with_ty(position.ty.clone()));
        let element = crate::ccl::mut_elim::binding(Name::fresh("__level"), item.value.ty.clone());
        let inner = as_generators(
            FeedValue::new(
                Expr::var(&element.name).with_ty(element.ty.clone()),
                item.row.clone(),
            ),
            levels - 1,
        );
        return inner
            .lambda(&element, None)
            .apply_to(item.value)
            .lambda(&position, Some(&ty));
    }
    let item = source_item(&ty);
    let item_row = value
        .row
        .read_view()
        .codomain()
        .expect("a level of a contribution's row is a collection");
    let element = crate::ccl::mut_elim::binding(Name::fresh("__level"), item.clone());
    let inner = as_generators(
        FeedValue::new(Expr::var(&element.name).with_ty(item), item_row),
        levels - 1,
    );
    inner.lambda(&element, None).after(vec![value.value])
}

/// A feed out of a loop, lifted out of the loop with the values it fed: `view` holds them,
/// keyed by the positions of the `levels` loops around the feed, curried outermost first —
/// for an induction loop, `__hist ▷ .__to_<feed>` (`mut_elim::fold_induction_loop`); for a
/// `with begin():` block, a commit-record tap binding.
pub(crate) struct LoopFeed {
    pub defer: Name,
    pub view: FeedValue,
    pub levels: usize,
    /// The site of the feed the values came from, which the feed hoisted for them keeps
    /// ([`crate::ccl::site`]).
    pub site: Option<Rc<crate::ccl::site::Site>>,
}

/// `e` indexed by its position where it is the chain `source ≫ (λ 𝑥 → body)` a loop's
/// extraction builds ([`crate::ccl::ccl_utils::indexed_loop`]), keeping `e`'s id. The step reads
/// the position as `position`, which binds it where `same` holds and is renamed to a fresh
/// binder otherwise.
pub(crate) fn index_chain(e: &mut Expr, position: &Name, same: bool) -> Option<Name> {
    let TypedExprNode::Compose(elts) = &e.node else {
        return None;
    };
    if !(elts.len() == 2 && matches!(elts[1].node, TypedExprNode::Lambda { .. })) {
        return None;
    }
    let id = e.node_id();
    let TypedExprNode::Compose(mut elts) = std::mem::replace(&mut e.node, TypedExprNode::Defer)
    else {
        unreachable!("matched a Compose above")
    };
    let (Some(mut step), Some(source)) = (elts.pop(), elts.pop()) else {
        unreachable!("matched two elements above")
    };
    let name = if same {
        position.clone()
    } else {
        let fresh = position.refreshed();
        let at = Expr::var(&fresh).with_ty(source.ty.read_view().domain().unwrap_or(Type::Hole));
        Subst::discharge_in_place(&mut step, position, &at);
        fresh
    };
    let indexed = crate::ccl::ccl_utils::indexed_loop(Some(name.clone()), source, step);
    let ty = indexed.ty.clone();
    *e = Expr::preserve(id, indexed.node).with_ty(ty);
    Some(name)
}

/// `λ param → body`, a channel contribution built around a fed value, with the kind of
/// `exemplar`'s function (`Compute` where there is none) and dependent where `body`'s type
/// reads `param`: a row fed in a loop may read the loop's variable
/// (`src/ccl/design/type-inference.md`, "A history's value may depend on its position").
pub(crate) fn contribution_lambda(
    param: &TypedBinding,
    body: Expr,
    exemplar: Option<&Type>,
) -> Expr {
    let ty = contribution_type(param, body.ty.clone(), exemplar);
    Expr::lambda(
        &param.name,
        param.occurrence.duplicate(),
        param.ty.clone(),
        body,
    )
    .with_ty(ty)
}

fn contribution_type(param: &TypedBinding, codomain: Type, exemplar: Option<&Type>) -> Type {
    let fun_kind = exemplar
        .and_then(
            |t| match Type::fun_like(t, param.ty.clone(), codomain.clone()) {
                Type::Fun { fun_kind, .. } => Some(fun_kind),
                _ => None,
            },
        )
        .unwrap_or(FunKind::Compute);
    Type::fun_over(param.name.clone(), param.ty.clone(), codomain, fun_kind)
}

/// A feed's contribution from under `levels` loops, keyed by the tuple of their positions:
/// rebuilt over their product where it is one, and otherwise indexed per level and flattened
/// ([`Nest`]).
pub(crate) fn key_by_positions(value: Expr, levels: usize) -> Expr {
    match classify_nest(&value, levels) {
        Nest::Product(generators) => nest_as_product(value, generators),
        Nest::Indexed => flatten_nested_contribution(indexed_nest(value, levels), levels),
        Nest::Flat => flatten_nested_contribution(value, levels),
    }
}

/// A feed contribution flattened to one entry per position it was fed at.
///
/// `<<` appends at the site it is written, so a feed inside a loop contributes one value
/// per position of that loop — which is what the loop's tap holds. Inside a **nest** the
/// enclosing tap holds the inner loop's whole tap collection per enclosing position, one
/// level per level the feed sits under, so the contribution arrives curried. Flattening
/// each of those levels away is what makes the channel the innermost positions rather than
/// the groups they fall into.
///
/// `levels` is the number of loops the feed sits under, so the contribution's outer `levels`
/// collection levels are positions. A fed value may hold collections of its own, beneath
/// those: `out << [[1, 2], [3]]` appends a collection of collections whole, so nothing of it
/// is flattened.
///
pub(crate) fn flatten_nested_contribution(value: Expr, levels: usize) -> Expr {
    if levels < 2 {
        return value;
    }
    // One `uncurry(𝑛)` keys the outer `levels` levels by the tuple of their positions: a feed
    // under three loops is keyed by the three positions, not by a pair of a pair and a position
    // (`docs/chl-spec.md`, "8.4 Deferred collections"). A loop's own key
    // that is a tuple stays one component.
    let flat = flattened_type(&value.ty, levels);
    apply_primitive(value, Builtin::Uncurry(levels), flat)
}

fn flattened_type(ty: &Type, levels: usize) -> Type {
    if levels < 2 {
        return ty.clone();
    }
    let (components, elem) = opened_levels(ty, levels);
    keyed_by(components, elem)
}

/// The outer `levels` collection levels of a contribution, `(𝑘₀ : 𝐴₀) ⤇ … ⤇ (𝑘ₙ : 𝐴ₙ) ⤇ 𝐸`,
/// opened by name: each level's keys may read the levels above it, and `𝐸` all of them. An
/// inner loop whose positions depend on an outer loop's value is the case where `𝐴ᵢ` reads
/// `𝑘ⱼ` for `𝑗 < 𝑖`.
fn opened_levels(ty: &Type, levels: usize) -> (Vec<(Option<Name>, Type)>, Type) {
    let mut components = Vec::with_capacity(levels);
    let mut current = ty.clone();
    for _ in 0..levels {
        let level = current.peel_refinements().clone();
        let Type::Fun {
            fun_kind: FunKind::Data(_),
            binder,
            domain,
            codomain,
            ..
        } = &level
        else {
            unreachable!("a contribution has a collection level per loop it was fed under")
        };
        components.push((binder.whole().cloned(), (**domain).clone()));
        current = crate::ccl::subst::open_codomain(&level, codomain);
    }
    (components, current)
}

/// The collection `(key : (𝑐₀ : 𝐶₀) × … × 𝐶ₙ) ⤇ 𝐸` over the telescope `components`, with
/// `elem`'s reads of each component name `𝑐ᵢ` read as `key.𝑖`. Where no component reads an
/// earlier one the key is the plain tuple ([`Type::dep_tuple`]), and where `elem` reads none
/// the function is unnamed.
fn keyed_by(components: Vec<(Option<Name>, Type)>, elem: Type) -> Type {
    let tuple = Type::dep_tuple(components.clone());
    let key = Name::fresh("__key");
    // A projection binds the key, which its component can read.
    let project = |index: usize, component: &Type| {
        Expr::apply(
            Expr::var(&key).with_ty(tuple.clone()),
            Expr::proj_index(index).with_ty(Type::pi(
                key.clone(),
                tuple.clone(),
                component.clone(),
            )),
        )
        .with_ty(component.clone())
    };
    let elem = components
        .iter()
        .enumerate()
        .filter_map(|(index, (name, _))| Some((index, name.clone()?)))
        .fold(elem, |elem, (index, name)| {
            let component = tuple
                .component_type(index, project)
                .expect("a telescope has a component per name");
            Subst::discharge(name, project(index, &component)).apply_type(&elem)
        });
    if crate::ccl::subst::codomain_depends_on(&key, &elem) {
        Type::pi_kinded(key, tuple, elem, FunKind::Data(None))
    } else {
        Type::data_fun(tuple, elem)
    }
}

/// A feed's contribution from under nested loops, rebuilt over the product of the loops'
/// positions: `𝐴 ≫ (λ 𝑥 → 𝐵 ≫ (λ 𝑦 → 𝑣))` becomes
/// `λ 𝑝 : (𝐷𝐴, 𝐷𝐵) → (𝑝.0 ▷ 𝐴) ▷ (λ 𝑥 → (𝑝.1 ▷ 𝐵) ▷ (λ 𝑦 → 𝑣))`, at any depth. A feed is keyed
/// by the position of every loop around it, so the channel is one collection over the tuple of
/// positions rather than a collection per outer position. The form is the one a multi-clause
/// comprehension lowers to (`src/ccl/lower/comprehension.rs`), and a `let` around or between
/// the loops stays where it is.
///
/// The tuple's refinement carries the loops' filters, read at their components, which is
/// where planning applies them. A loop's filter is the refinement its source's cast adds
/// ([`refine_source_domain`](crate::ccl::channelize::refine_source_domain)); the cast is dropped from the loop's read, as a comprehension's
/// source carries none. No filter reads an enclosing loop's variable: that nest's keys depend
/// on the enclosing position, and [`indexed_nest`] builds it. A source's own domain refinement
/// stays on its component and is lifted as well; a present-key refinement is not a filter and
/// is not lifted.
///
/// [`classify_nest`] decides whether a contribution is that nest.
fn nest_as_product(contribution: Expr, generators: Vec<Generator>) -> Expr {
    let levels = generators.len();
    let domains: Vec<Type> = generators
        .iter()
        .map(|g| source_domain(&g.source().ty).expect("a loop's source is a collection"))
        .collect();
    let bare = Type::Tuple(domains.clone());
    let at = |index: usize| {
        Expr::apply(
            Expr::var(Name::elem()).with_ty(bare.clone()),
            Expr::proj_index(index).with_ty(Type::fun(bare.clone(), domains[index].clone())),
        )
        .with_ty(domains[index].clone())
    };
    let mut lifted = RefinementSet::new();
    for (index, generator) in generators.iter().enumerate() {
        // The keys this loop ranges over: its source's own refinements and, where it filters,
        // the ones its `cast` states, which the keys satisfy together. A present-key
        // refinement is not a filter and is not lifted.
        let mut refinements: Vec<Refinement> = domains[index].refinements().to_vec();
        if let TypedExprNode::Cast { target, .. } = &generator.iterated.node {
            for r in cast_target_refinement(target)
                .expect("a loop filter's cast states the filter (`make_cast` asserts it)")
                .iter()
            {
                if !refinements.contains(r) {
                    refinements.push(r.clone());
                }
            }
        }
        for r in refinements.iter().filter(|r| !r.is_collection_membership()) {
            let predicate = Subst::discharge(Name::elem(), at(index)).apply_expr(&r.predicate);
            debug_assert!(
                generators[..index]
                    .iter()
                    .all(|g| count_free(&g.param.name, &predicate) == 0),
                "a product nest's filter reads no enclosing loop's variable ([`generator_nest`])"
            );
            lifted.insert(Refinement::born(Rc::new(predicate)));
        }
    }
    let keys = Type::refined(bare, lifted);
    let record = Name::fresh("__iter_record");
    let nest_params: Vec<Name> = generators.iter().map(|g| g.param.name.clone()).collect();
    around_lets(contribution, &mut |nest| {
        let body = rebuild_nest(nest, 0, levels, &mut |depth, _, param, inner, was| {
            let position = Expr::apply(
                Expr::var(&record).with_ty(keys.clone()),
                Expr::proj_index(depth).with_ty(Type::fun(keys.clone(), domains[depth].clone())),
            )
            .with_ty(domains[depth].clone());
            read_level(
                position,
                generators[depth].source().duplicate(),
                param,
                inner,
                was.as_ref(),
                &nest_params,
            )
        });
        collection_over(&record, keys.clone(), body)
    })
}

/// How a feed's contribution from under nested loops is rebuilt to be keyed by the tuple of
/// the loops' positions (`docs/chl-spec.md`, "8.4 Deferred collections").
enum Nest {
    /// No loop's source reads an enclosing loop's binder or a name bound inside one, so the
    /// positions are a product: [`nest_as_product`].
    Product(Vec<Generator>),
    /// Generators, some source reading an enclosing loop, so its positions differ per
    /// enclosing position: [`indexed_nest`], then [`flatten_nested_contribution`].
    Indexed,
    /// One loop, or a level that is not a loop generator but a collection indexed by position
    /// or a gated unit: [`flatten_nested_contribution`] alone.
    Flat,
}

/// Which [`Nest`] `contribution` is, fed under `levels` loops.
fn classify_nest(contribution: &Expr, levels: usize) -> Nest {
    if levels < 2 {
        return Nest::Flat;
    }
    let mut generators = Vec::with_capacity(levels);
    match generator_nest(
        contribution,
        levels,
        &mut NestScope::default(),
        &mut generators,
    ) {
        Some(true) => Nest::Product(generators),
        Some(false) => Nest::Indexed,
        None => Nest::Flat,
    }
}

/// `build` applied beneath the `let`s that open `expr`, which stay around what it builds: a
/// `let` ahead of the outermost loop is bound once, not once per position.
fn around_lets(expr: Expr, build: &mut dyn FnMut(Expr) -> Expr) -> Expr {
    if !matches!(expr.node, TypedExprNode::Let { .. }) {
        return build(expr);
    }
    let TypedExpr {
        node:
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            },
        user_annotation,
        node_id,
        ..
    } = expr
    else {
        unreachable!("matched as a `let`")
    };
    rebuild_let(
        binding,
        bound_expr,
        user_annotation,
        node_id,
        around_lets(*body, build),
    )
}

/// The `let` at `node_id` rebuilt around a new `body`, which gives it its type.
fn rebuild_let(
    binding: TypedBinding,
    bound_expr: Box<Expr>,
    user_annotation: Option<Type>,
    node_id: NodeId,
    body: Expr,
) -> Expr {
    TypedExpr {
        user_annotation,
        ..Expr::let_in_preserving(node_id, binding, *bound_expr, body)
    }
}

/// One generator of a nest, as [`generator_nest`] reads it: the term the loop iterates and
/// the loop's binder.
struct Generator {
    /// The loop's source, under the `cast` that carries the loop's filter when it has one
    /// ([`refine_source_domain`](crate::ccl::channelize::refine_source_domain)).
    iterated: Expr,
    param: TypedBinding,
}

impl Generator {
    /// The collection the loop reads its elements from: the iterated term without its
    /// filter's `cast`.
    fn source(&self) -> &Expr {
        match &self.iterated.node {
            TypedExprNode::Cast { value, .. } => value,
            _ => &self.iterated,
        }
    }
}

/// The names [`generator_nest`] has passed: the binders of enclosing generators and the
/// names bound between them.
#[derive(Default)]
struct NestScope {
    binders: Vec<Name>,
    lets: Vec<Name>,
}

/// Whether `nest` is `levels` generators, each a source composed with a lambda over its
/// elements, and if so whether it is **independent**: no generator's source or filter reads an
/// enclosing generator's binder or a name bound inside one. Collects each generator into
/// `generators`, outermost first. `None` where a level is not a loop generator but a collection indexed by position or
/// a gated unit, which [`flatten_nested_contribution`] takes as it is.
///
/// Decided by the nest's shape and the names its terms read alone: no type is consulted.
fn generator_nest(
    nest: &Expr,
    levels: usize,
    scope: &mut NestScope,
    generators: &mut Vec<Generator>,
) -> Option<bool> {
    crate::util::ensure_sufficient_stack(|| {
        if levels == 0 {
            return Some(true);
        }
        match &nest.node {
            TypedExprNode::Let { binding, body, .. } => {
                if !scope.binders.is_empty() {
                    scope.lets.push(binding.name.clone());
                }
                generator_nest(body, levels, scope, generators)
            }
            TypedExprNode::Lambda { .. } => {
                let parts = crate::ccl::ccl_utils::loop_parts(nest)?;
                let (param, body) = (parts.element, parts.body);
                let iterated = parts.source.duplicate();
                let generator = Generator {
                    iterated,
                    param: param.duplicate(),
                };
                let reads = |names: &[Name], e: &Expr| names.iter().any(|n| count_free(n, e) > 0);
                let independent = !reads(&scope.binders, &generator.iterated)
                    && !reads(&scope.lets, &generator.iterated);
                generators.push(generator);
                scope.binders.push(param.name.clone());
                Some(generator_nest(body, levels - 1, scope, generators)? && independent)
            }
            TypedExprNode::Compose(elts) => {
                let [prefix @ .., last] = elts.as_slice() else {
                    return None;
                };
                let TypedExprNode::Lambda { params, body } = &last.node else {
                    return None;
                };
                let param = crate::ccl::one_param(params);
                let iterated = match prefix {
                    [] => return None,
                    [one] => one.duplicate(),
                    _ => compose_typed_or_hole(prefix.iter().map(Duplicate::duplicate).collect()),
                };
                let generator = Generator {
                    iterated,
                    param: param.duplicate(),
                };
                // Neither the source nor its filter may read an enclosing binder or a name bound
                // between the loops: the loop's keys would then depend on the enclosing position,
                // and the keys of the nest are a dependent tuple rather than a product.
                let reads = |names: &[Name], e: &Expr| names.iter().any(|n| count_free(n, e) > 0);
                let independent = !reads(&scope.binders, &generator.iterated)
                    && !reads(&scope.lets, &generator.iterated);
                generators.push(generator);
                scope.binders.push(param.name.clone());
                Some(generator_nest(body, levels - 1, scope, generators)? && independent)
            }
            _ => None,
        }
    })
}

/// The domain of a loop's source: a collection's, or, for a read of a deferred collection
/// (a generator's channel, typed by its place type until `channelize` assembles it), the place's
/// channel domain, which its read view states ([`Type::read_view`]).
fn source_domain(ty: &Type) -> Option<Type> {
    ty.read_view().domain()
}

/// The type of one item of a loop's source: a collection's codomain, or a deferred
/// collection's element type, as [`source_domain`] reads its domain.
fn source_item(ty: &Type) -> Type {
    ty.codomain()
        .or_else(|| ty.as_feed().map(|(_, element)| element.clone()))
        .unwrap_or_else(|| panic!("a loop's source is a collection, got {ty}"))
}

/// `nest` with each of its `levels` generators, a loop `λ 𝑟 → (𝑟 ▷ 𝑠) ▷ (λ 𝑥 → body)` or
/// `𝑠 ≫ (λ 𝑥 → body)`, rebuilt by `level`, which is handed the generator's depth, its source `𝑠`,
/// its binder `𝑥`, the rebuilt `body`, and the loop's position `𝑟` where it has one. Every `let`
/// stays in place.
fn rebuild_nest(
    nest: Expr,
    depth: usize,
    levels: usize,
    level: &mut dyn FnMut(usize, Expr, TypedBinding, Expr, Option<Name>) -> Expr,
) -> Expr {
    crate::util::ensure_sufficient_stack(|| {
        if depth == levels {
            return nest;
        }
        let TypedExpr {
            node,
            user_annotation,
            capabilities,
            own_capabilities,
            node_id,
            site,
            ..
        } = nest;
        match node {
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } => rebuild_let(
                binding,
                bound_expr,
                user_annotation,
                node_id,
                rebuild_nest(*body, depth, levels, level),
            ),
            TypedExprNode::Lambda { params, body } => {
                let rebuilt = TypedExpr {
                    node: TypedExprNode::Lambda { params, body },
                    ty: Type::Hole,
                    user_annotation,
                    capabilities,
                    own_capabilities,
                    node_id,
                    site,
                };
                let Ok((position, source, step)) = crate::ccl::ccl_utils::into_loop(rebuilt) else {
                    panic!("a loop level of a feed contribution is a loop over a source")
                };
                let TypedExprNode::Lambda { params, body } = step.node else {
                    unreachable!("into_loop's step is a lambda")
                };
                let param = crate::ccl::into_one_param(params);
                let inner = rebuild_nest(*body, depth + 1, levels, level);
                level(depth, source, param, inner, Some(position.name))
            }
            TypedExprNode::Compose(mut elts) => {
                let lambda = elts
                    .pop()
                    .expect("a generator has a source before its lambda");
                let TypedExprNode::Lambda { params, body } = lambda.node else {
                    panic!("a loop level of a feed contribution is `𝑠 ≫ (λ 𝑥 → body)`")
                };
                let param = crate::ccl::into_one_param(params);
                let source = match elts.len() {
                    1 => elts.pop().expect("one element"),
                    _ => compose_typed_or_hole(elts),
                };
                let inner = rebuild_nest(*body, depth + 1, levels, level);
                level(depth, source, param, inner, None)
            }
            other => panic!(
                "a loop level of a feed contribution is `𝑠 ≫ (λ 𝑥 → body)`, got {}",
                other.kind_name()
            ),
        }
    })
}

/// `(position ▷ source) ▷ (λ param → inner)`: one generator's step at `position`. The lambda's
/// type is dependent: a deeper generator's domain may name `param`, in a filter that reads it.
///
/// Where `inner`'s type reads a variable of the nest's loops (`nest_params`), as a row filtered
/// by one does, the step is `inner` with the read substituted for `param` in terms and types
/// alike, at every level, rather than a redex. The row's filter then reads the position, which
/// lambda elimination lifts onto the key as it lifts any filter reading a lambda's parameter.
/// Behind a redex, the variable the filter reads would be gone from the term by the time the
/// key's lambda is eliminated.
fn read_level(
    position: Expr,
    source: Expr,
    mut param: TypedBinding,
    mut inner: Expr,
    was: Option<&Name>,
    nest_params: &[Name],
) -> Expr {
    // A level that was a loop indexed by a position of its own reads it where its element's
    // type depends on it; that position is this one.
    if let Some(was) = was {
        let at = Subst::discharge(was.clone(), position.clone_preserving_ids());
        param.ty = at.apply_type(&param.ty);
        Subst::discharge_in_place(&mut inner, was, &position);
    }
    // A source whose values depend on their position holds, at this one, its codomain read
    // there.
    let item = match source.ty.read_view().peel_refinements() {
        Type::Fun {
            binder: crate::ccl::FunBinder::Whole(k),
            codomain,
            ..
        } => crate::ccl::subst::discharge_codomain(k, &position, codomain),
        _ => source_item(&source.ty),
    };
    let read = Expr::apply(position, source).with_ty(item);
    let row_reads = crate::ccl::subst::type_free_vars(&inner.ty);
    if nest_params.iter().any(|p| row_reads.contains(p)) {
        return Subst::discharge(param.name, read).apply_expr(&inner);
    }
    let ty = inner.ty.clone();
    // The step's binder is the loop's, so it keeps the loop binder's occurrence
    // (`contribution_lambda`).
    let lambda = contribution_lambda(&param, inner, None);
    Expr::apply(read, lambda).with_ty(ty)
}

/// `λ position : domain → body`, a collection over `domain`, keyed where `body`'s type reads
/// `position`. The position is a binder the pass makes for itself, so its occurrence is
/// minted.
fn collection_over(position: &Name, domain: Type, body: Expr) -> Expr {
    let value = body.ty.clone();
    let ty = Type::fun_over(position.clone(), domain.clone(), value, FunKind::Data(None));
    Expr::lambda(position, Occurrence::mint(), domain, body).with_ty(ty)
}

/// A feed's contribution from under `levels` loops, each level indexed by its own position:
/// `𝐴 ≫ (λ 𝑥 → 𝐵 ≫ (λ 𝑦 → 𝑣))` becomes
/// `λ 𝑟 : 𝐷𝐴 → (𝑟 ▷ 𝐴) ▷ (λ 𝑥 → λ 𝑞 : 𝐷𝐵 → (𝑞 ▷ 𝐵) ▷ (λ 𝑦 → 𝑣))`, the form a nested
/// comprehension lowers to (`src/ccl/lower/comprehension.rs`). A generator composed onto its
/// source is a pipeline, which a recurrence's body cannot hold per position of the recurrence;
/// the indexed form is a collection there like any other.
///
/// A `let` between two levels is bound inside the inner level's position lambda, next to the
/// read of that level's source, as it is in [`nest_as_product`]'s form.
pub(crate) fn indexed_nest(nest: Expr, levels: usize) -> Expr {
    let nest_params = loop_params(&nest, levels);
    rebuild_nest(nest, 0, levels, &mut |_, source, param, inner, was| {
        let inner = lets_into_position(inner);
        let domain = source_domain(&source.ty).expect("a loop's source is a collection");
        let position = Name::fresh("__iter_record");
        let step = read_level(
            Expr::var(&position).with_ty(domain.clone()),
            source,
            param,
            inner,
            was.as_ref(),
            &nest_params,
        );
        collection_over(&position, domain, step)
    })
}

/// The variables of the `levels` loops of `nest`, outermost first: each loop's element `𝑥`,
/// through the `let`s between them.
fn loop_params(nest: &Expr, levels: usize) -> Vec<Name> {
    let mut params = Vec::with_capacity(levels);
    let mut at = nest;
    while params.len() < levels {
        match &at.node {
            TypedExprNode::Let { body, .. } => at = body,
            TypedExprNode::Lambda { .. } => match crate::ccl::ccl_utils::loop_parts(at) {
                Some(parts) => {
                    params.push(parts.element.name.clone());
                    at = parts.body;
                }
                None => break,
            },
            TypedExprNode::Compose(elts) => match elts.last().map(|e| &e.node) {
                Some(TypedExprNode::Lambda {
                    params: lambda_params,
                    body,
                }) => {
                    params.extend(lambda_params.iter().map(|p| p.name.clone()));
                    at = body;
                }
                _ => break,
            },
            _ => break,
        }
    }
    params
}

/// `expr` with the `let`s that open it moved inside the position lambda they open onto, if
/// they open onto one.
fn lets_into_position(expr: Expr) -> Expr {
    crate::util::ensure_sufficient_stack(|| {
        let TypedExprNode::Let { .. } = &expr.node else {
            return expr;
        };
        let TypedExpr {
            node:
                TypedExprNode::Let {
                    binding,
                    bound_expr,
                    body,
                },
            user_annotation,
            node_id,
            ..
        } = expr
        else {
            unreachable!("matched as a `let`")
        };
        let body = lets_into_position(*body);
        // The position lambda moves out from under the `let`, so its type reads the binding as the
        // `let`'s own type would.
        let lambda_ty = crate::ccl::ccl_utils::closed_let_type(
            &mut Closed::default(),
            &binding,
            &bound_expr,
            body.ty.clone(),
        );
        let name = binding.name.clone();
        let rebind = |body: Expr| rebuild_let(binding, bound_expr, user_annotation, node_id, body);
        match body.node {
            // A filter that reads the binding refines the positions, so the binding stays where
            // the lambda's domain can name it.
            TypedExprNode::Lambda { params, body: step }
                if !crate::ccl::subst::type_free_vars(&crate::ccl::one_param(&params).ty)
                    .contains(&name) =>
            {
                let param = crate::ccl::into_one_param(params);
                TypedExpr {
                    node: TypedExprNode::Lambda {
                        params: vec![param],
                        body: Box::new(rebind(*step)),
                    },
                    ty: lambda_ty,
                    ..body
                }
            }
            node => rebind(TypedExpr { node, ..body }),
        }
    })
}
