//! Typed constructors for passes that run after inference.
//!
//! Each constructor takes typed children and stamps the type that the check after the phase
//! (`crate::ccl::infer::check`) derives for the node from them, by inference's rule for the
//! node. A constructor whose children do not fit its rule panics, naming the rule, so a pass
//! that builds terms only through these builds well-typed terms by construction, and the check
//! at the phase boundary confirms them.
//!
//! The rules stamp the unrefined type where inference would refine it from facts the children
//! do not carry: a checked lookup answers `Option(𝑉)`, not inference's
//! `{Option(𝑉) | (𝑘 : σ₁(𝑐)) == …}`. The check accepts the unrefined type, because nothing a
//! constructor builds demands the refinement.

use std::rc::Rc;

use crate::ccl::capabilities::{Capabilities, CapabilitySet, Effect, Requirement};
use crate::ccl::expr::{Branch, Pattern, PatternHead};
use crate::ccl::nominal::NominalDecl;
use crate::ccl::ops::{ArithmeticKind, BinOpKind, CompareKind};
use crate::ccl::place::{EvaluatedKey, Footprint, FootprintStep, Place, Projection};
use crate::ccl::{
    BaseType, BindingTransparency, Builtin, Duplicate, Expr, Lit, Name, Occurrence, StorageKind,
    Type, TypedBinding, TypedExprNode,
};

/// `name`, read at `ty`.
pub(crate) fn var(name: &Name, ty: Type) -> Expr {
    Expr::var(name.clone()).with_ty(ty)
}

/// `unit`.
pub(crate) fn unit() -> Expr {
    Expr::lit(Lit::Unit).with_ty(Type::Base(BaseType::Unit))
}

/// `(𝑒₀, …, 𝑒ₙ)`: the tuple of the components' types.
pub(crate) fn tuple(elts: Vec<Expr>) -> Expr {
    let ty = Type::tuple(elts.iter().map(|e| e.ty.clone()).collect());
    Expr::tuple(elts)
        .with_ty(ty)
        .absorbing_children_capabilities()
}

/// `𝑎 + 𝑏` or `𝑎 - 𝑏` over `Int`.
pub(crate) fn arithmetic(left: Expr, op: ArithmeticKind, right: Expr) -> Expr {
    for side in [&left, &right] {
        assert!(
            matches!(side.ty.peel_refinements(), Type::Base(BaseType::Int)),
            "integer arithmetic reads integers, got {}",
            side.ty
        );
    }
    Expr::binop(left, BinOpKind::Arithmetic(op), right)
        .with_ty(Type::Base(BaseType::Int))
        .absorbing_children_capabilities()
}

/// `𝑎 == 𝑏`, `𝑎 > 𝑏` and the other comparisons, over operands of one base type.
pub(crate) fn compare(left: Expr, op: CompareKind, right: Expr) -> Expr {
    assert!(
        left.ty.peel_refinements() == right.ty.peel_refinements(),
        "a comparison reads operands of one type, got {} and {}",
        left.ty,
        right.ty
    );
    Expr::binop(left, BinOpKind::Compare(op), right)
        .with_ty(Type::Base(BaseType::Bool))
        .absorbing_children_capabilities()
}

/// `(𝑐, 𝑘) ▷ lookup?`: the entry of the partial collection `𝑐` at `𝑘`, as an `Option`.
pub(crate) fn lookup_checked(collection: Expr, key: Expr, option: &Rc<NominalDecl>) -> Expr {
    let content = collection.ty.read_value_type().clone();
    let Some(entry) = content.peel_refinements().codomain() else {
        panic!("a checked lookup reads a collection, got {content}")
    };
    assert!(
        content.is_witness_indexed(),
        "a checked lookup reads a partial collection, got {content}"
    );
    let answer = Type::option_of(option, entry.clone());
    let pair = tuple(vec![collection, key]);
    let lookup =
        Expr::builtin(Builtin::LookupChecked).with_ty(Type::fun(pair.ty.clone(), answer.clone()));
    Expr::apply(pair, lookup)
        .with_ty(answer)
        .absorbing_children_capabilities()
}

/// `match 𝑜 { Option::some(payload) → some; Option::none → none }`, at the type both arms
/// share.
pub(crate) fn match_option(
    scrutinee: Expr,
    payload: &Name,
    some: Expr,
    none: Expr,
    option: &Rc<NominalDecl>,
) -> Expr {
    let Some(payload_ty) = scrutinee.ty.option_payload().cloned() else {
        panic!("an `Option` match reads an `Option`, got {}", scrutinee.ty)
    };
    assert_eq!(
        some.ty, none.ty,
        "the arms of an `Option` match share one type"
    );
    // A known constructor selects its arm.
    if matches!(scrutinee.node, TypedExprNode::NominalCtor { .. })
        && let TypedExprNode::NominalCtor {
            ctor,
            payload: value,
            ..
        } = scrutinee.node
    {
        return if ctor.as_str() == crate::ccl::V_SOME.name() {
            let_(payload, *value, some)
        } else {
            none
        };
    }
    let ty = some.ty.clone();
    let arm = |ctor: &str, name: Name, ty: Type, empty_payload: bool, body: Expr| Branch {
        pattern: Some(Pattern {
            head: PatternHead::Constructor {
                decl: Rc::clone(option),
                ctor: ctor.into(),
            },
            head_occurrence: Occurrence::mint(),
            binding: binding(name, ty),
            empty_payload,
        }),
        guard: Expr::lit(Lit::Bool(true)).with_ty(Type::Base(BaseType::Bool)),
        body,
    };
    let branches = vec![
        arm(
            crate::ccl::V_SOME.name(),
            payload.clone(),
            payload_ty,
            false,
            some,
        ),
        arm(
            crate::ccl::V_NONE.name(),
            Name::fresh("__match_payload"),
            Type::Base(BaseType::Unit),
            false,
            none,
        ),
    ];
    Expr::new(TypedExprNode::Case {
        scrutinee: Some(Box::new(scrutinee)),
        branches,
        refuted: Default::default(),
    })
    .with_ty(ty)
    .absorbing_children_capabilities()
}

/// A binding of `name` at `ty`.
pub(crate) fn binding(name: Name, ty: Type) -> TypedBinding {
    let mut binding = TypedBinding::new_unannotated(name, Occurrence::mint());
    binding.ty = ty;
    binding
}

/// `let name = bound in body`, at the body's type.
pub(crate) fn let_(name: &Name, bound: Expr, body: Expr) -> Expr {
    let ty = bound.ty.read_value_type().clone();
    Expr::let_in(binding(name.clone(), ty), bound, body).absorbing_children_capabilities()
}

/// `let name ^= cell in body`: the value of the root cell `cell`, of history type `history`,
/// read once. A root cell's history is indexed by a transaction domain.
pub(crate) fn read_root_cell(name: &Name, cell: &Name, history: &Type, body: Expr) -> Expr {
    opaque_let(name, cell_mention(cell, history, cell.clone().into()), body)
}

/// `let name ^= cell in (name, key) ▷ lookup?`: the checked lookup of one entry of `cell`. The
/// mention states the read of that entry alone, as inference records a lookup's
/// (`crate::ccl::infer::selection`), so entry-access planning reads one entry.
pub(crate) fn lookup_cell_entry(
    name: &Name,
    cell: &Name,
    history: &Type,
    key: Expr,
    option: &Rc<NominalDecl>,
) -> Expr {
    let Some(evaluated) = EvaluatedKey::of(&key) else {
        panic!("an entry lookup's key is a literal or an evaluated value's name")
    };
    let region = Footprint {
        root: cell.clone().into(),
        path: vec![FootprintStep::Index(Some(evaluated))],
    };
    let content = var(name, history.read_value_type().clone());
    opaque_let(
        name,
        cell_mention(cell, history, region),
        lookup_checked(content, key, option),
    )
}

/// A mention of the root cell `cell` that reads `region` of it.
fn cell_mention(cell: &Name, history: &Type, region: Footprint) -> Expr {
    assert!(
        history
            .history_parts()
            .is_some_and(|(domain, _, _)| domain.is_txn()),
        "a root cell's history is indexed by a transaction domain, `{cell}` has {history}"
    );
    var(cell, history.clone()).doing_of_its_own(&Capabilities::known(CapabilitySet {
        requires: [Requirement::read_cell_region(region)].into(),
        ..Default::default()
    }))
}

/// `let name ^= bound in body`: `bound`'s value under a binder whose witness stays abstract in
/// `body`'s types, as a cell read's binder is.
pub(crate) fn opaque_let(name: &Name, bound: Expr, body: Expr) -> Expr {
    let value = bound.ty.read_value_type().clone();
    let mut binding = binding(name.clone(), value);
    binding.transparency = BindingTransparency::Opaque;
    Expr::let_in(binding, bound, body).absorbing_children_capabilities()
}

/// A boolean literal.
pub(crate) fn bool(b: bool) -> Expr {
    Expr::lit(Lit::Bool(b)).with_ty(Type::Base(BaseType::Bool))
}

/// An integer literal.
pub(crate) fn int(n: i64) -> Expr {
    Expr::lit(Lit::Int(n.into())).with_ty(Type::Base(BaseType::Int))
}

/// `if condition then yes else no`, at the type both arms share.
pub(crate) fn if_else(condition: Expr, yes: Expr, no: Expr) -> Expr {
    assert!(
        matches!(condition.ty.peel_refinements(), Type::Base(BaseType::Bool)),
        "a condition is a `Bool`, got {}",
        condition.ty
    );
    assert!(
        yes.ty.peel_refinements() == no.ty.peel_refinements(),
        "the arms of a conditional share one type, got {} and {}",
        yes.ty,
        no.ty
    );
    let ty = yes.ty.peel_refinements().clone();
    let branch = |guard: Expr, body: Expr| Branch {
        pattern: None,
        guard,
        body,
    };
    Expr::new(TypedExprNode::Case {
        scrutinee: None,
        branches: vec![
            branch(condition, yes),
            branch(
                Expr::lit(Lit::Bool(true)).with_ty(Type::Base(BaseType::Bool)),
                no,
            ),
        ],
        refuted: Default::default(),
    })
    .with_ty(ty)
    .absorbing_children_capabilities()
}

/// `Option::some(value)`.
pub(crate) fn some(value: Expr, option: &Rc<NominalDecl>) -> Expr {
    let ty = Type::option_of(option, value.ty.peel_refinements().clone());
    nominal_ctor(option, crate::ccl::V_SOME.name(), value, ty)
}

/// `Option::none`, an `Option(payload)`.
pub(crate) fn none(payload: Type, option: &Rc<NominalDecl>) -> Expr {
    let ty = Type::option_of(option, payload);
    nominal_ctor(option, crate::ccl::V_NONE.name(), unit(), ty)
}

fn nominal_ctor(option: &Rc<NominalDecl>, ctor: &str, payload: Expr, ty: Type) -> Expr {
    Expr::new(TypedExprNode::NominalCtor {
        decl: Rc::clone(option),
        ctor: ctor.into(),
        payload: Box::new(payload),
    })
    .with_ty(ty)
    .absorbing_children_capabilities()
}

/// `λ 𝑥 → body` of the data function type `ty`. A collection is evaluated where it is built, so
/// the lambda does of its own what its body does; a compute function's body is latent in its
/// type instead.
pub(crate) fn data_lambda_of(param: TypedBinding, body: Expr, ty: Type) -> Expr {
    let own = body.capabilities.clone();
    Expr::lambda_of(vec![param], body)
        .with_ty(ty)
        .with_own_capabilities(own)
}

/// `λ (𝑥₀, …, 𝑥ₙ) → body`, a compute function of its parameters' types.
pub(crate) fn lambda(params: Vec<(Name, Type)>, body: Expr) -> Expr {
    let domain = match params.as_slice() {
        [(_, ty)] => ty.clone(),
        _ => Type::tuple(params.iter().map(|(_, ty)| ty.clone()).collect()),
    };
    let ty = Type::fun(domain, body.ty.clone());
    let params = params
        .into_iter()
        .map(|(name, ty)| binding(name, ty))
        .collect();
    Expr::lambda_of(params, body).with_ty(ty)
}

/// `cell := value`, for a cell of history type `history`.
pub(crate) fn write_whole(cell: &Name, history: &Type, value: Expr) -> Expr {
    assert!(
        history.read_value_type().peel_refinements() == value.ty.peel_refinements(),
        "a value written into {history} has its type, got {}",
        value.ty
    );
    Expr::mut_write_place(Place::whole(cell.clone(), Occurrence::mint()), value)
        .with_ty(Type::Base(BaseType::Unit))
        .doing_of_its_own(&writes_cell(cell))
}

/// `statement; body`.
pub(crate) fn then(statement: Expr, body: Expr) -> Expr {
    Expr::expr_stmt(statement, body).absorbing_children_capabilities()
}

/// `cell[key] := value`, for a cell of history type `history`.
pub(crate) fn write_entry(cell: &Name, history: &Type, key: Expr, value: Expr) -> Expr {
    let entry = history
        .read_value_type()
        .peel_refinements()
        .codomain()
        .unwrap_or_else(|| panic!("an entry is written into a collection, got {history}"));
    assert!(
        entry.peel_refinements() == value.ty.peel_refinements(),
        "an entry written into {history} has its entry type, got {}",
        value.ty
    );
    let place = Place {
        path: vec![Projection::Index(Box::new(key))],
        ..Place::whole(cell.clone(), Occurrence::mint())
    };
    Expr::mut_write_place(place, value)
        .with_ty(Type::Base(BaseType::Unit))
        .doing_of_its_own(&writes_cell(cell))
}

/// `cell.remove(key)`.
pub(crate) fn remove_entry(cell: &Name, key: Expr) -> Expr {
    let place = Place {
        path: vec![Projection::Index(Box::new(key))],
        ..Place::whole(cell.clone(), Occurrence::mint())
    };
    Expr::mut_remove_place(place, unit())
        .with_ty(Type::Base(BaseType::Unit))
        .doing_of_its_own(&writes_cell(cell))
}

/// The effect of a write of `cell`, which a write states of its own.
fn writes_cell(cell: &Name) -> Capabilities {
    Capabilities::known(CapabilitySet {
        causes: [Effect::WriteCell(cell.clone().into())].into(),
        ..Default::default()
    })
}

/// `cell : history := init in body`, a root cell.
pub(crate) fn cell_decl(cell: &Name, history: Type, init: Expr, body: Expr) -> Expr {
    assert!(
        history.read_value_type().peel_refinements() == init.ty.peel_refinements(),
        "a cell of {history} starts from a value of its type, got {}",
        init.ty
    );
    let ty = body.ty.clone();
    Expr::storage_decl(
        StorageKind::Cell,
        cell.clone(),
        Occurrence::mint(),
        history,
        init,
        body,
    )
    .with_ty(ty)
    .absorbing_children_capabilities()
}

/// `𝑚 ▷ unbox`: the sum `𝑚`, a variable, as the data function over its witness projected
/// through `𝑚` (`crate::ccl::ty::unbox_type`). A plain collection is itself.
pub(crate) fn unbox(m: Expr) -> Expr {
    assert!(
        matches!(m.node, TypedExprNode::Var(_)),
        "an unboxed sum is a variable, so its witness projects through a name"
    );
    let sum = m.ty.read_value_type().clone();
    let Some(stamp) = crate::ccl::ty::unbox_type(&sum) else {
        return m;
    };
    let term = Rc::new(m.duplicate());
    let unboxed = crate::ccl::ty::unboxed_type(&sum, &term)
        .expect("`unbox_type` stamped a type, so the argument is a sum");
    Expr::apply(m, Expr::builtin(Builtin::Unbox).with_ty(stamp))
        .with_ty(unboxed)
        .absorbing_children_capabilities()
}

/// `λ 𝑟 : 𝐷 → body(𝑟)`, the data function over the positions `𝐷` of `collection`, a data
/// function, with `body` given the position read at `𝐷`.
pub(crate) fn data_lambda(collection: &Expr, body: impl FnOnce(Expr) -> Expr) -> Expr {
    let Type::Fun {
        domain,
        fun_kind: crate::ccl::FunKind::Data(_),
        ..
    } = collection.ty.peel_refinements()
    else {
        panic!(
            "a data lambda ranges over a collection's positions, got {}",
            collection.ty
        )
    };
    let position = Name::fresh("__view_position");
    let body = body(var(&position, (**domain).clone()));
    let ty = Type::data_fun((**domain).clone(), body.ty.clone());
    data_lambda_of(binding(position, (**domain).clone()), body, ty)
}

/// `𝑚 ▷ unbox ▷ map_domain`: the keys of the map `m`, a variable, as the collection that maps each
/// position to itself, the form lowering gives `keys(𝑚)`.
pub(crate) fn keys(m: Expr) -> Expr {
    let values = unbox(m);
    let Type::Fun {
        domain,
        fun_kind: crate::ccl::FunKind::Data(_),
        ..
    } = values.ty.peel_refinements()
    else {
        panic!("the keys of a map are its positions, got {}", values.ty)
    };
    let positions = Type::data_fun((**domain).clone(), (**domain).clone());
    let function =
        Expr::builtin(Builtin::MapDomain).with_ty(Type::fun(values.ty.clone(), positions.clone()));
    Expr::apply(values, function)
        .with_ty(positions)
        .absorbing_children_capabilities()
}

/// `for target in iter do body(target)`: a statement loop over the positions of `iter`, a
/// collection whose element type does not read its position, in the form lowering gives a `for`
/// whose body writes (`crate::ccl::lower`, a `TypedExprNode::For` the transaction phase reads
/// inside `with begin():`). `body` is given the element, and is a statement. `site` names the
/// loop's place.
pub(crate) fn for_loop(
    target: &Name,
    iter: Expr,
    site: Option<Rc<crate::ccl::site::Site>>,
    body: impl FnOnce(Expr) -> Expr,
) -> Expr {
    let Type::Fun {
        codomain,
        binder,
        fun_kind: crate::ccl::FunKind::Data(_),
        ..
    } = iter.ty.peel_refinements()
    else {
        panic!(
            "a loop ranges over a collection's positions, got {}",
            iter.ty
        )
    };
    assert!(
        match binder {
            crate::ccl::FunBinder::Whole(name) =>
                !crate::ccl::subst::type_free_vars(codomain).contains(name),
            _ => true,
        },
        "a loop's element type reads no position here, got {}",
        iter.ty
    );
    let element = (**codomain).clone();
    let body = body(var(target, element.clone()));
    assert!(
        matches!(body.ty.peel_refinements(), Type::Base(BaseType::Unit)),
        "a loop's body is a statement, got {}",
        body.ty
    );
    let target = TypedBinding {
        site,
        ..binding(target.clone(), element)
    };
    Expr::new(TypedExprNode::For {
        position: Box::new(Name::fresh("__pos")),
        target,
        iter: Box::new(iter),
        body: Box::new(body),
    })
    .with_ty(Type::Base(BaseType::Unit))
    .absorbing_children_capabilities()
}

/// `𝑥 ▷ 𝑓`, the application of `function`, a data or compute function, at its codomain.
pub(crate) fn apply(argument: Expr, function: Expr) -> Expr {
    let Some(codomain) = function.ty.peel_refinements().codomain() else {
        panic!("an application applies a function, got {}", function.ty)
    };
    Expr::apply(argument, function)
        .with_ty(codomain)
        .absorbing_children_capabilities()
}

/// `Agg(𝑚 ▷ unbox)` as a comprehension, `Agg(λ 𝑟 : σ₁(𝑚) → 𝑟 ▷ (𝑚 ▷ unbox))`: the aggregate
/// `kind` of the values of the map `m`, a variable. `Sum`, `Max` and `Min` answer the value type.
pub(crate) fn aggregate_values(kind: crate::ccl::AggregateKind, m: Expr) -> Expr {
    use crate::ccl::AggregateKind;
    assert!(
        matches!(
            kind,
            AggregateKind::Sum | AggregateKind::Max | AggregateKind::Min
        ),
        "an aggregate of a collection's values answers the value type only for `sum`, `max` and \
         `min`, got {kind:?}"
    );
    let values = unbox(m.duplicate());
    aggregate_over(kind, m, |r| apply(r, values))
}

/// `empty_map`, a map of type `map`.
pub(crate) fn empty_map(map: Type) -> Expr {
    assert!(
        map.is_witness_indexed(),
        "an empty map is a partial collection, got {map}"
    );
    Expr::builtin(Builtin::EmptyMap).with_ty(map)
}

/// The place `cell[𝑘₀][𝑘₁]…`, for a cell of history type `history`, and the entry type there.
fn entry_place(cell: &Name, history: &Type, keys: Vec<Expr>) -> (Place, Type) {
    assert!(!keys.is_empty(), "an entry place indexes at least once");
    let mut entry = history.read_value_type().clone();
    for _ in &keys {
        entry = entry
            .peel_refinements()
            .codomain()
            .unwrap_or_else(|| panic!("an entry is indexed in a collection, got {history}"));
    }
    let place = Place {
        path: keys
            .into_iter()
            .map(|k| Projection::Index(Box::new(k)))
            .collect(),
        ..Place::whole(cell.clone(), Occurrence::mint())
    };
    (place, entry)
}

/// `cell[𝑘₀]…[𝑘ₙ] := value`: an entry of an entry, where every index but the last names an entry
/// the program has proved present.
pub(crate) fn write_entry_at(cell: &Name, history: &Type, keys: Vec<Expr>, value: Expr) -> Expr {
    let (place, entry) = entry_place(cell, history, keys);
    assert!(
        entry.peel_refinements() == value.ty.peel_refinements(),
        "an entry written into {history} has its entry type {entry}, got {}",
        value.ty
    );
    Expr::mut_write_place(place, value)
        .with_ty(Type::Base(BaseType::Unit))
        .doing_of_its_own(&writes_cell(cell))
}

/// `cell[𝑘₀]…[𝑘ₙ₋₁].remove(𝑘ₙ)`.
pub(crate) fn remove_entry_at(cell: &Name, history: &Type, keys: Vec<Expr>) -> Expr {
    let (place, _) = entry_place(cell, history, keys);
    Expr::mut_remove_place(place, unit())
        .with_ty(Type::Base(BaseType::Unit))
        .doing_of_its_own(&writes_cell(cell))
}

/// `let name : ty = bound in body`: `bound` read at `ty`, a supertype of its own type, as a
/// collection's position is read at the key type of the collection it came from.
pub(crate) fn let_at(name: &Name, ty: Type, bound: Expr, body: Expr) -> Expr {
    Expr::let_in(binding(name.clone(), ty), bound, body).absorbing_children_capabilities()
}

/// `Agg(λ 𝑟 : σ₁(𝑚) → body(𝑟))`: the aggregate `kind` of `body` at each position of the map
/// `m`, a variable. `Sum`, `Max` and `Min` answer `body`'s type.
pub(crate) fn aggregate_over(
    kind: crate::ccl::AggregateKind,
    m: Expr,
    body: impl FnOnce(Expr) -> Expr,
) -> Expr {
    use crate::ccl::AggregateKind;
    assert!(
        matches!(
            kind,
            AggregateKind::Sum | AggregateKind::Max | AggregateKind::Min
        ),
        "an aggregate over a collection's positions answers the element type only for `sum`, \
         `max` and `min`, got {kind:?}"
    );
    aggregate(kind, data_lambda(&unbox(m), body))
}

/// `Agg(input)`: the aggregate `kind` of the collection `input`, a data function. `Sum`, `Max`
/// and `Min` answer its value type.
pub(crate) fn aggregate(kind: crate::ccl::AggregateKind, input: Expr) -> Expr {
    use crate::ccl::AggregateKind;
    assert!(
        matches!(
            kind,
            AggregateKind::Sum | AggregateKind::Max | AggregateKind::Min
        ),
        "an aggregate answers its input's value type only for `sum`, `max` and `min`, got \
         {kind:?}"
    );
    let Type::Fun {
        codomain,
        fun_kind: crate::ccl::FunKind::Data(_),
        ..
    } = input.ty.peel_refinements()
    else {
        panic!("an aggregate folds a collection, got {}", input.ty)
    };
    let value = (**codomain).clone();
    Expr::aggregate(input, kind)
        .with_ty(value)
        .absorbing_children_capabilities()
}

/// `collection ▷ box`, read as the map type `ty`: a collection whose domain refines `ty`'s key
/// type, as a map of that key type.
pub(crate) fn boxed(collection: Expr, ty: Type) -> Expr {
    assert!(
        matches!(
            collection.ty.peel_refinements(),
            Type::Fun {
                fun_kind: crate::ccl::FunKind::Data(_),
                ..
            }
        ) && ty.is_witness_indexed(),
        "a box reads a collection as a map, got {} as {ty}",
        collection.ty
    );
    let function =
        Expr::builtin(Builtin::Box).with_ty(Type::fun(collection.ty.clone(), ty.clone()));
    Expr::apply(collection, function)
        .with_ty(ty)
        .absorbing_children_capabilities()
}

/// The group-by of the positions of `source`, a variable holding a collection, by `key`, a term
/// that reads the position as `__elem`, in the form lowering gives `groupby`
/// (`src/ccl/design/collections.md`, "`groupby`'s exact type"):
///
/// ```text
/// λ 𝑟 : {𝐾 | __elem ▷ ((λ 𝑝 → key[𝑝]) ▷ collection_contains)} → collapse(cast(λ 𝑖 : 𝐷 → element(𝑖), {𝐷 | key == 𝑟} ⤇ 𝑉))
/// ```
///
/// where `𝐷` is the positions of `source`. `element` is each member's value at its position,
/// and `collapse` makes a group's value of the group's collection of them.
pub(crate) fn groupby(
    source: &Expr,
    key: &Expr,
    element: impl FnOnce(Expr) -> Expr,
    collapse: impl FnOnce(Expr) -> Expr,
) -> Expr {
    groupby_values(unbox(source.duplicate()), key, element, collapse)
}

/// [`groupby`] over `values`, a data function rather than a map.
pub(crate) fn groupby_values(
    values: Expr,
    key: &Expr,
    element: impl FnOnce(Expr) -> Expr,
    collapse: impl FnOnce(Expr) -> Expr,
) -> Expr {
    let Type::Fun {
        domain: positions, ..
    } = values.ty.peel_refinements()
    else {
        panic!("a group-by groups a collection, got {}", values.ty)
    };
    let positions = (**positions).clone();
    let key_ty = key.ty.peel_refinements().clone();
    let bool_ty = Type::Base(BaseType::Bool);
    let image = data_lambda(&values, |p| at_elem(key, &p));
    let contains = Expr::builtin(Builtin::CollectionContains).with_ty(Type::fun(
        image.ty.clone(),
        Type::fun(key_ty.clone(), bool_ty.clone()),
    ));
    let present = apply(var(&Name::elem(), key_ty.clone()), apply(image, contains));
    let keys = crate::ccl::ccl_utils::refine_with_bare(key_ty.clone(), &present);
    let group_key = Name::fresh("__view_group_key");
    let in_group = compare(
        key.duplicate(),
        CompareKind::Equals,
        var(&group_key, key_ty),
    );
    let members = crate::ccl::ccl_utils::refine_with_bare(positions.clone(), &in_group);
    let member = Name::fresh("__view_member");
    let value = element(var(&member, positions.clone()));
    let value_ty = value.ty.clone();
    // The group is a lambda over all of `source`'s positions cast onto the group's members, as
    // lowering builds a group. Lambda elimination turns a lambda whose own parameter is refined
    // by the group key, and whose body does not read the key, into one collection for every key
    // (`const`), which drops the refinement: every group would hold every position
    // (`the_members_of_a_seeded_group_hold_their_own_positions` in `tests/it`).
    let whole = data_lambda_of(
        binding(member, positions.clone()),
        value,
        Type::data_fun(positions, value_ty.clone()),
    );
    let group_ty = Type::data_fun(members, value_ty);
    let group = Expr::cast(whole, group_ty.clone())
        .with_ty(group_ty)
        .absorbing_children_capabilities();
    let group = collapse(group);
    let ty = Type::data_fun(keys.clone(), group.ty.clone());
    data_lambda_of(binding(group_key, keys), group, ty)
}

/// `term` with each read of `__elem` replaced by `position`.
fn at_elem(term: &Expr, position: &Expr) -> Expr {
    fn go(e: Expr, position: &Expr) -> Expr {
        if matches!(&e.node, TypedExprNode::Var(n) if n.is_elem()) {
            return position.duplicate();
        }
        let mut e = e;
        e.map_children(|c| go(c, position));
        e.absorbing_children_capabilities()
    }
    let mut out = go(term.duplicate(), position);
    crate::ccl::scope::freshen_bound_names(&mut out, crate::ccl::Ids::Fresh);
    out
}

/// A unary compute lambda whose result type reads the parameter.
pub(crate) fn dependent_lambda(param: TypedBinding, body: Expr) -> Expr {
    let ty = Type::pi(param.name.clone(), param.ty.clone(), body.ty.clone());
    Expr::lambda_of(vec![param], body).with_ty(ty)
}

/// The two levels of `family` flattened over their original product domain. A change to
/// the element expression preserves both domains.
pub(crate) fn uncurry_pair(family: Expr, domain: Type) -> Expr {
    let element = family
        .ty
        .codomain()
        .and_then(|t| t.codomain())
        .expect("uncurry(2) takes two levels of data functions");
    let ty = Type::data_fun(domain, element);
    let stamp = Type::fun(family.ty.clone(), ty);
    apply(family, Expr::builtin(Builtin::Uncurry(2)).with_ty(stamp))
}
