//! Lowering `type` declarations and the names their constructors bind
//! (`docs/chl-spec.md`, "6.8 Nominal types and methods").
//!
//! A module's declarations lower in two steps around its type aliases, since an alias
//! may name a nominal type and a constructor's parameter type may name an alias.
//! [`declare_nominal_types`] gives each declaration a [`NominalDecl`] head, and
//! [`define_nominal_types`] lowers the constructors once the aliases are declared.
//!
//! A constructor that declares parameters is a function, bound around the whole module
//! as `Shape::rect` by [`bind_constructors`]. Its parameter carries the declared type as
//! an annotation, so a call discharges the type's refinements as any annotated
//! parameter's are discharged, and a parameterised type's constructor is polymorphic
//! through the `Poly` annotation a `def` with type parameters carries. A constructor
//! that declares none is a value, built where it is named.

use crate::ccl::Annotation;
use crate::ccl::Occurrence;
use crate::ccl::infer::solver::Closed;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use smol_str::SmolStr;

use super::constants::Refused;
use super::functions::refuse_misannotated_type_binder;
use super::stmts::{is_kind, is_mut_annotation, lower_type_expr, reserved_name};
use super::{LoweringContext, LoweringError};
use crate::ccl::Duplicate;
use crate::ccl::ccl_utils::strip_refinements;
use crate::ccl::nominal::{NominalCtor, NominalDecl, WrittenOrder};
use crate::ccl::ty::{PolyParam, PolyType, TypeKind, TypeParam, TypeParamId};
use crate::ccl::{
    Expr, FieldKey, Lit, MethodCandidate, Name, Pattern, PatternHead, Type, TypedBinding,
    TypedExprNode,
};
use crate::ccl::{Label, V_NONE, V_SOME};
use crate::chl_parser::ast::{
    AnnotationMode, ArmPattern, Clause, ConstructorPattern, Expr as ChlExpr, ImplBlock,
    KindAnnotation, MatchArm, Param, QualifiedName, Requirement, Span, Spanned, Stmt as ChlStmt,
    TraitType, TypeAnnotation, TypeDecl, TypeDeclBody, TypeParam as ChlTypeParam,
};

/// The name the function a declaration's member `name` declares is bound to, `Shape::rect`.
fn member_binding(decl: &NominalDecl, name: &str) -> String {
    format!("{}::{name}", decl.name)
}

fn type_decls(stmts: &[Spanned<ChlStmt>]) -> impl Iterator<Item = (&TypeDecl, Span)> {
    stmts.iter().filter_map(|s| match &s.node {
        ChlStmt::TypeDecl(decl) => Some((decl, s.span)),
        _ => None,
    })
}

/// A `def` declaring an associated function: `def N::f(…)`, or a `def f(…)` in `impl N(𝑃…):`.
pub(super) struct AssociatedDef<'a> {
    /// The type it belongs to: its qualifier, or the block's type.
    pub owner: &'a Spanned<SmolStr>,
    /// The qualifier a `def` in a block carries, `def M::f` in `impl N:`, which names no type
    /// of its own.
    pub stray_owner: Option<&'a Spanned<SmolStr>>,
    pub name: &'a Spanned<SmolStr>,
    pub type_params: &'a [ChlTypeParam],
    pub params: &'a [Param],
    pub output: Option<&'a Spanned<ChlExpr>>,
    pub requires: &'a Clause<Requirement>,
    pub causes: &'a Clause<TraitType>,
    pub body: &'a [Spanned<ChlStmt>],
    /// The block declaring it, if it is in one.
    pub block: Option<&'a ImplBlock>,
    /// The type parameters the block binds, none outside a block (`inherent_params`).
    pub block_params: Vec<Spanned<SmolStr>>,
    /// The `def`.
    pub span: Span,
}

/// The associated functions `stmt` declares: the one `def N::f(…)` declares, and each `def` of
/// an inherent `impl` block, a `pub def` as its `def`. An instance of a trait declares none.
pub(super) fn associated_defs<'a>(
    stmt: &'a Spanned<ChlStmt>,
    ctx: &LoweringContext,
) -> Result<Vec<AssociatedDef<'a>>, LoweringError> {
    fn view<'a>(
        def: &'a Spanned<ChlStmt>,
        block: Option<&'a ImplBlock>,
        block_params: Vec<Spanned<SmolStr>>,
    ) -> AssociatedDef<'a> {
        let def = match &def.node {
            ChlStmt::Pub { stmt, .. } => stmt.as_ref(),
            _ => def,
        };
        let ChlStmt::FunctionDef {
            owner,
            name,
            type_params,
            params,
            output,
            requires,
            causes,
            body,
            builtin: _,
        } = &def.node
        else {
            unreachable!("the parser builds an `impl` block of `def`s")
        };
        let (owner, stray_owner) = match (block, owner) {
            (Some(block), owner) => (&block.ty, owner.as_ref()),
            (None, Some(owner)) => (owner, None),
            (None, None) => unreachable!("a `def` outside a block is viewed with its owner"),
        };
        AssociatedDef {
            owner,
            stray_owner,
            name,
            type_params,
            params,
            output: output.as_ref(),
            requires,
            causes,
            body,
            block,
            block_params,
            span: def.span,
        }
    }
    Ok(match &stmt.node {
        ChlStmt::FunctionDef { owner: Some(_), .. } => vec![view(stmt, None, Vec::new())],
        // A type's own block names a type, and an instance of a trait is written `instance`.
        ChlStmt::Impl(block) if ctx.names_a_trait(block) => {
            let written = block_head(block);
            return Err(LoweringError::unsupported(
                block.ty.span,
                format!(
                    "`impl {written}` names a trait; an instance of a trait is written \
                     `instance {written}(…)`, and `impl` opens a type's own block"
                ),
            ));
        }
        // Declaring a function of another module's type is the extension that is **[Open]**
        // (`docs/chl-spec.md`, "Associated functions and methods").
        ChlStmt::Impl(block) if !block.qualifier.is_empty() => {
            return Err(LoweringError::unsupported(
                block.ty.span,
                format!(
                    "`impl {}` names a type through a module; a type's own block names a type \
                     its module declares",
                    block_head(block)
                ),
            ));
        }
        ChlStmt::Impl(block) if block.defs.is_empty() => {
            return Err(LoweringError::unsupported(
                block.ty.span,
                format!(
                    "`impl {}` defines no function; a type's `impl` block declares its \
                     associated functions, and only an instance of a trait that declares none \
                     is written without a block",
                    block.ty.node
                ),
            ));
        }
        ChlStmt::Impl(block) => {
            let params = inherent_params(block)?;
            block
                .defs
                .iter()
                .map(|d| view(d, Some(block), params.clone()))
                .collect()
        }
        _ => Vec::new(),
    })
}

/// Declare the head of each `type` among the module's top-level `stmts`.
pub(super) fn declare_nominal_types(
    stmts: &[Spanned<ChlStmt>],
    ctx: &mut LoweringContext,
) -> Vec<LoweringError> {
    let mut errors = Vec::new();
    for (decl, _) in type_decls(stmts) {
        let name = &decl.name;
        if let Some(what) = reserved_name(&name.node) {
            errors.push(LoweringError::unsupported(
                name.span,
                format!(
                    "`{}` is a built-in {what} and cannot be given another meaning",
                    name.node
                ),
            ));
            continue;
        }
        if let Some(first) = ctx.nominal_type(&name.node) {
            errors.push(
                LoweringError::unsupported(
                    name.span,
                    format!(
                        "`{}` is declared twice in this module; a `type` binds its name once",
                        name.node
                    ),
                )
                .with_related(first.span, "first declared here"),
            );
            continue;
        }
        let mut params: Vec<Rc<TypeParam>> = Vec::new();
        for param in &decl.params {
            if let Some(what) = reserved_name(&param.name) {
                errors.push(LoweringError::unsupported(
                    param.name_span,
                    format!(
                        "`{}` is a built-in {what} and cannot name a type parameter",
                        param.name
                    ),
                ));
            } else if params.iter().any(|p| p.spelling == param.name) {
                errors.push(LoweringError::unsupported(
                    param.name_span,
                    format!("type parameter `{}` is declared twice", param.name),
                ));
            } else {
                match family_indices(param) {
                    Ok(indices) if indices.is_empty() => {
                        params.push(TypeParam::declared(param.name.clone()))
                    }
                    Ok(indices) => params.push(TypeParam::declared_family(
                        param.name.clone(),
                        indices.len(),
                    )),
                    Err(e) => errors.push(e),
                }
            }
        }
        // A declaration is at its module's path, and the root's at the empty one.
        let module = ctx
            .module
            .labels
            .as_ref()
            .map_or_else(Vec::new, |path| path.segments().to_vec());
        let prelude_shadowed = crate::ccl::load::prelude_name(&module, &name.node)
            .is_some_and(|bound| ctx.prelude_names_declared.contains(&bound));
        let mut declared = NominalDecl::declared_in(
            module,
            name.node.clone(),
            params,
            name.span,
            matches!(decl.body, TypeDeclBody::Single(_)),
        );
        let fresh =
            Rc::get_mut(&mut declared).expect("a declaration just made has no other holder");
        fresh.prelude_shadowed = prelude_shadowed;
        fresh.is_abstract = decl.abstract_kw.is_some();
        ctx.nominal_types.push(declared);
    }
    errors
}

/// A `def`'s or a `forall`'s family parameter, `V: K => Type`: its index types, or `None` for a
/// parameter that takes a type, whose kind [`super::stmts::lower_kind`] reads
/// (`docs/chl-spec.md`, "Family parameters"). A bound on its values is a requirement,
/// `requires forall (k: K) V(k) <: U`.
pub(super) fn family_kind(
    param: &ChlTypeParam,
) -> Result<Option<Vec<&Spanned<ChlExpr>>>, LoweringError> {
    match &param.annotation {
        Some(KindAnnotation::Kind(kind)) => kind_arrow_indices(&param.name, kind),
        _ => Ok(None),
    }
}

/// The index types a type declaration's parameter declares, read off its kind: none for a
/// parameter of kind `Type`, written or not, and for a family parameter its kind's domain
/// ([`kind_arrow_indices`]).
fn family_indices(param: &ChlTypeParam) -> Result<Vec<&Spanned<ChlExpr>>, LoweringError> {
    let kind = match &param.annotation {
        None => return Ok(Vec::new()),
        Some(KindAnnotation::Kind(kind)) => kind,
        Some(KindAnnotation::Bound(bound)) => {
            return Err(LoweringError::unsupported(
                bound.span,
                format!(
                    "a type declaration's parameter takes a kind, `{}: Type`, and no bound",
                    param.name
                ),
            ));
        }
    };
    match kind_arrow_indices(&param.name, kind)? {
        Some(indices) => Ok(indices),
        None if matches!(&kind.node, ChlExpr::Name(n) if n == "Type") => Ok(Vec::new()),
        None => Err(LoweringError::unsupported(
            kind.span,
            format!(
                "the kind of `{}` is `Type`, or `K => Type` for a type for each value of `K`",
                param.name
            ),
        )),
    }
}

/// The index types a family parameter `name`'s kind arrow declares: `K` in `V: K => Type`, one
/// per component of a tuple domain, `K₁, K₂` in `V: {K₁, K₂} => Type`, as a function of two
/// parameters takes their tuple, and `K` in `V: (k: K) => Type` (`docs/chl-spec.md`, "Family
/// parameters"). `None` where `kind` is not an arrow to a kind.
fn kind_arrow_indices<'a>(
    name: &str,
    kind: &'a Spanned<ChlExpr>,
) -> Result<Option<Vec<&'a Spanned<ChlExpr>>>, LoweringError> {
    let ChlExpr::FunctionType {
        domain,
        arrow,
        codomain,
        requires,
        causes,
    } = &kind.node
    else {
        return Ok(None);
    };
    if let Some(span) = requires
        .items
        .first()
        .map(|r| r.span)
        .or_else(|| causes.items.first().map(|c| c.span))
    {
        return Err(LoweringError::unsupported(
            span,
            format!("`{name}`'s kind is a family's, which states no `requires` or `causes` clause"),
        ));
    }
    if !is_kind(&codomain.node) {
        return Ok(None);
    }
    if !matches!(&codomain.node, ChlExpr::Name(n) if n == "Type") {
        let hint = if matches!(codomain.node, ChlExpr::FunctionType { .. }) {
            format!(
                "; a family over two values is `{name}: {{A, B}} => Type`, applied as \
                 `{name}(a, b)`"
            )
        } else {
            String::new()
        };
        return Err(LoweringError::unsupported(
            codomain.span,
            format!(
                "`{name}` is a type for each value it is indexed by, so its kind is \
                 `K => Type`{hint}"
            ),
        ));
    }
    if matches!(arrow, chl_parser::ast::Arrow::Data) {
        return Err(LoweringError::unsupported(
            kind.span,
            format!("the kind arrow is `=>`: `{name}: K => Type`"),
        ));
    }
    match &domain.node {
        // The binder's name is a spelling: nothing in a kind reads it, so
        // `V: (k: K) => Type` is `V: K => Type`.
        ChlExpr::TypeBinder { name: binder, ty } => {
            refuse_misannotated_type_binder(binder, ty)?;
            Ok(Some(vec![&**ty]))
        }
        d if is_kind(d) => Err(LoweringError::unsupported(
            domain.span,
            format!(
                "`{name}` is indexed by values, so its kind's domain is a type, \
                 `{name}: K => Type`, and not a kind"
            ),
        )),
        ChlExpr::BraceGroup(parts)
            if parts.len() > 1
                && !parts
                    .iter()
                    .any(|p| matches!(p.node, ChlExpr::Rest) || p.node.is_variant_arms()) =>
        {
            Ok(Some(parts.iter().collect()))
        }
        _ => Ok(Some(vec![&**domain])),
    }
}

/// Where `decl` writes its type parameter `spelling`: once, in its head.
fn written_param_span(decl: &TypeDecl, spelling: &str) -> Option<Span> {
    decl.params
        .iter()
        .find(|p| p.name == spelling)
        .map(|p| p.name_span)
}

/// Lower the index types of each family parameter of `decl`, with its other parameters in
/// scope ([`NominalDecl::set_family_domains`]).
fn lower_family_domains(
    decl: &TypeDecl,
    head: &Rc<NominalDecl>,
    ctx: &mut LoweringContext,
) -> Result<(), LoweringError> {
    let aliases = ctx.snapshot_type_aliases();
    for param in head.declared_params().iter().filter(|p| p.arity == 0) {
        ctx.declare_type_throughout(
            param.spelling.as_str(),
            written_param_span(decl, &param.spelling),
            crate::ccl::module_type::AliasType::Type(Type::Param(Rc::clone(param))),
        );
    }
    let domains = decl
        .params
        .iter()
        .map(|p| {
            family_indices(p)?
                .into_iter()
                .map(|d| lower_parameter_type(d, ctx))
                .collect::<Result<Vec<_>, _>>()
        })
        .collect::<Result<Vec<_>, _>>();
    ctx.restore_type_aliases(aliases);
    head.set_family_domains(domains?);
    Ok(())
}

/// Lower the constructors of each `type` among the module's top-level `stmts`, whose
/// heads [`declare_nominal_types`] declared, and define every declaration.
///
/// A declaration is defined only after every declaration its constructors name, so
/// [`NominalDecl::define`] can read their variances. One that reaches itself is refused
/// before any declaration is defined, which keeps the `Rc` graph acyclic.
pub(super) fn define_nominal_types(
    stmts: &[Spanned<ChlStmt>],
    ctx: &mut LoweringContext,
) -> Vec<LoweringError> {
    let mut errors = Vec::new();
    // Every declaration's family domains before any constructor, which may apply another
    // declaration's family parameter.
    for (decl, _) in type_decls(stmts) {
        let head = ctx
            .nominal_type(&decl.name.node)
            .expect("`declare_nominal_types` declared every head, or lowering stopped");
        if let Err(e) = lower_family_domains(decl, &head, ctx) {
            errors.push(e);
        }
    }
    if !errors.is_empty() {
        return errors;
    }
    let mut lowered: Vec<(Rc<NominalDecl>, Vec<NominalCtor>)> = Vec::new();
    for (decl, _) in type_decls(stmts) {
        let head = ctx
            .nominal_type(&decl.name.node)
            .expect("`declare_nominal_types` declared every head, or lowering stopped");
        match lower_constructors(decl, &head, ctx) {
            Ok(ctors) => lowered.push((head, ctors)),
            Err(e) => errors.push(e),
        }
    }
    if !errors.is_empty() {
        return errors;
    }
    let edges: Vec<Vec<usize>> = lowered
        .iter()
        .map(|(_, ctors)| {
            NominalDecl::references(ctors)
                .iter()
                .filter_map(|r| lowered.iter().position(|(d, _)| d == r))
                .collect()
        })
        .collect();
    if let Some(cycle) = find_cycle(&edges) {
        let names: Vec<&str> = cycle.iter().map(|&i| lowered[i].0.name.as_str()).collect();
        let first = &lowered[cycle[0]].0;
        return vec![LoweringError::unsupported(
            first.span,
            format!(
                "`{}` reaches itself through its constructors' parameter types ({}); a \
                 recursive nominal type is not supported yet",
                first.name,
                names
                    .iter()
                    .chain(std::iter::once(&names[0]))
                    .copied()
                    .collect::<Vec<_>>()
                    .join(" → ")
            ),
        )];
    }
    let mut defined = vec![Progress::Pending; lowered.len()];
    let mut slots: Vec<Option<Vec<NominalCtor>>> = lowered
        .iter_mut()
        .map(|(_, c)| Some(std::mem::take(c)))
        .collect();
    for i in 0..lowered.len() {
        define_after_references(i, &lowered, &edges, &mut slots, &mut defined, &mut errors);
    }
    if errors.is_empty() {
        // A family's index types name only declared parameters, so an index type that leaves
        // out a nominal type's arguments is refused at the index type.
        for (decl, _) in type_decls(stmts) {
            let Some(head) = lowered
                .iter()
                .map(|(head, _)| head)
                .find(|head| head.name == decl.name.node)
            else {
                continue;
            };
            for (i, (param, written)) in head.declared_params().iter().zip(&decl.params).enumerate()
            {
                let Ok(indices) = family_indices(written) else {
                    continue;
                };
                for (domain, index) in head.family_domains(i).iter().zip(indices) {
                    let omits = domain.holds_type(&|ty| {
                        matches!(ty, Type::Nominal(d, args) if args.len() != d.params().len())
                    });
                    if omits {
                        errors.push(LoweringError::unsupported(
                            index.span,
                            format!(
                                "the index type of `{0}`'s family parameter `{1}` leaves out \
                                 nominal arguments, and a family's index type names them all; \
                                 name the index type as a parameter of `{0}`: \
                                 `type {0}(K, {1}: K => Type)`",
                                head.name, param.spelling
                            ),
                        ));
                    }
                }
            }
        }
    }
    errors
}

/// Complete the omitted suffix of each nominal application in a lowered type.
/// Constructors abstract over omissions; uses introduce inference holes.
pub(super) fn complete_omitted_arguments(
    ty: &mut Type,
    omitted: &mut impl FnMut(&TypeParam) -> Type,
) {
    ty.walk_children_mut(|child| complete_omitted_arguments(child, omitted));
    if let Type::Nominal(decl, args) = ty {
        debug_assert!(args.len() <= decl.params().len());
        args.extend(decl.params().iter().skip(args.len()).map(|p| omitted(p)));
    }
}

/// How far [`define_after_references`] has taken a declaration.
#[derive(Clone, Copy, PartialEq)]
enum Progress {
    Pending,
    Defined,
    /// Its `define` failed, or one it references failed, so it has no body to read.
    Failed,
}

/// Define declaration `i` after every declaration it references.
///
/// A declaration referencing one that failed is left undefined: `define` reads the variances
/// of the declarations it names, and a failed one has none. Its own error would only repeat
/// the first.
fn define_after_references(
    i: usize,
    lowered: &[(Rc<NominalDecl>, Vec<NominalCtor>)],
    edges: &[Vec<usize>],
    slots: &mut [Option<Vec<NominalCtor>>],
    defined: &mut [Progress],
    errors: &mut Vec<LoweringError>,
) {
    if defined[i] != Progress::Pending {
        return;
    }
    defined[i] = Progress::Defined;
    for &j in &edges[i] {
        define_after_references(j, lowered, edges, slots, defined, errors);
    }
    if edges[i].iter().any(|&j| defined[j] == Progress::Failed) {
        defined[i] = Progress::Failed;
        return;
    }
    let decl = &lowered[i].0;
    let mut ctors = slots[i].take().expect("each declaration is defined once");
    let mut anonymous = Vec::new();
    for ctor in &mut ctors {
        for (_, ty) in &mut ctor.params {
            complete_omitted_arguments(ty, &mut |_| {
                let param = TypeParam::anonymous(format!("_{}", anonymous.len() + 1));
                anonymous.push(Rc::clone(&param));
                Type::Param(param)
            });
        }
    }
    decl.set_anonymous_params(anonymous);
    if let Err(unused) = decl.define(ctors) {
        defined[i] = Progress::Failed;
        errors.push(LoweringError::unsupported(
            decl.span,
            format!(
                "type parameter `{}` of `{}` appears in no constructor's parameter type",
                unused.spelling, decl.name
            ),
        ));
    }
}

/// A cycle in the directed graph `edges`, as the nodes along it in order.
fn find_cycle(edges: &[Vec<usize>]) -> Option<Vec<usize>> {
    #[derive(Clone, Copy, PartialEq)]
    enum Mark {
        Unvisited,
        OnPath,
        Done,
    }
    fn visit(
        i: usize,
        edges: &[Vec<usize>],
        marks: &mut [Mark],
        path: &mut Vec<usize>,
    ) -> Option<Vec<usize>> {
        marks[i] = Mark::OnPath;
        path.push(i);
        for &j in &edges[i] {
            match marks[j] {
                Mark::OnPath => {
                    let start = path.iter().position(|&k| k == j).expect("on the path");
                    return Some(path[start..].to_vec());
                }
                Mark::Unvisited => {
                    if let Some(cycle) = visit(j, edges, marks, path) {
                        return Some(cycle);
                    }
                }
                Mark::Done => {}
            }
        }
        path.pop();
        marks[i] = Mark::Done;
        None
    }
    let mut marks = vec![Mark::Unvisited; edges.len()];
    (0..edges.len()).find_map(|i| {
        (marks[i] == Mark::Unvisited)
            .then(|| visit(i, edges, &mut marks, &mut Vec::new()))
            .flatten()
    })
}

/// Lower `decl`'s constructors, with its type parameters in scope.
fn lower_constructors(
    decl: &TypeDecl,
    head: &Rc<NominalDecl>,
    ctx: &mut LoweringContext,
) -> Result<Vec<NominalCtor>, LoweringError> {
    with_decl_params(decl, head, ctx, |ctx| {
        let mut ctors: Vec<NominalCtor> = Vec::new();
        match &decl.body {
            TypeDeclBody::Single(ty) => {
                let lowered = lower_parameter_type(ty, ctx)?;
                ctors.push(NominalCtor {
                    name: SmolStr::new_static("new"),
                    span: decl.name.span,
                    orders: vec![written_order(ty, &lowered)],
                    params: vec![(None, lowered)],
                })
            }
            TypeDeclBody::Constructors(lines) => {
                let mut seen: HashMap<&str, Span> = HashMap::new();
                for line in lines {
                    if let Some(&first) = seen.get(line.name.node.as_str()) {
                        return Err(LoweringError::unsupported(
                            line.name.span,
                            format!(
                                "`{}` declares the constructor `{}` twice",
                                decl.name.node, line.name.node
                            ),
                        )
                        .with_related(first, "first declared here"));
                    }
                    seen.insert(line.name.node.as_str(), line.name.span);
                    let params = line
                        .params
                        .iter()
                        .map(|p| {
                            let name = p.name.as_ref().map(|n| n.node.clone());
                            Ok((name, lower_parameter_type(&p.ty, ctx)?))
                        })
                        .collect::<Result<Vec<_>, LoweringError>>()?;
                    let orders = line
                        .params
                        .iter()
                        .zip(&params)
                        .map(|(p, (_, ty))| written_order(&p.ty, ty))
                        .collect();
                    ctors.push(NominalCtor {
                        name: line.name.node.clone(),
                        span: line.name.span,
                        params,
                        orders,
                    });
                }
            }
        }
        Ok(ctors)
    })
}

fn with_decl_params<T>(
    decl: &TypeDecl,
    head: &Rc<NominalDecl>,
    ctx: &mut LoweringContext,
    lower: impl FnOnce(&mut LoweringContext) -> Result<T, LoweringError>,
) -> Result<T, LoweringError> {
    let aliases = ctx.snapshot_type_aliases();
    let scoped = ctx.type_param_scope();
    for (i, param) in head.declared_params().iter().enumerate() {
        if param.arity == 0 {
            ctx.declare_type_throughout(
                param.spelling.as_str(),
                written_param_span(decl, &param.spelling),
                crate::ccl::module_type::AliasType::Type(Type::Param(Rc::clone(param))),
            );
        } else {
            ctx.family_params.push((
                param.spelling.clone(),
                Rc::clone(param),
                head.family_domains(i).to_vec(),
            ));
        }
        ctx.type_params_in_scope.push(param.spelling.to_string());
    }
    let result = lower(ctx);
    ctx.end_type_params(scoped);
    ctx.restore_type_aliases(aliases);
    result
}

/// Record nominal declarations' requirements after the module's traits are available.
/// Constructor payloads are defined first because trait signatures may name those types.
pub(super) fn declare_nominal_requirements(
    stmts: &[Spanned<ChlStmt>],
    ctx: &mut LoweringContext,
) -> Vec<LoweringError> {
    let mut errors = Vec::new();
    for (decl, _) in type_decls(stmts) {
        let head = ctx
            .nominal_type(&decl.name.node)
            .expect("a declared nominal head");
        let requirements = with_decl_params(decl, &head, ctx, |ctx| {
            lower_decl_requirements(decl, &head, ctx)
        });
        match requirements {
            Ok(requirements) => head.set_requirements(requirements),
            Err(error) => errors.push(error),
        }
    }
    errors
}

/// `decl`'s `requires` clause, lowered over its type parameters, which are in scope
/// (`docs/chl-spec.md`, "Declaring a nominal type"): what every application of the type requires
/// of its arguments, as a `def`'s clause states what every call requires.
fn lower_decl_requirements(
    decl: &TypeDecl,
    head: &Rc<NominalDecl>,
    ctx: &mut LoweringContext,
) -> Result<crate::ccl::nominal::DeclRequirements, LoweringError> {
    let mut params: Vec<PolyParam> = head
        .params()
        .iter()
        .enumerate()
        .map(|(i, p)| PolyParam {
            param: Rc::clone(p),
            kind: if p.arity == 0 {
                TypeKind::Type.into()
            } else {
                crate::ccl::ty::TypeParamKind::family(head.family_domains(i).to_vec(), None)
            },
            bound_at: None,
        })
        .collect();
    if decl.requires.is_empty() {
        return Ok(crate::ccl::nominal::DeclRequirements::default());
    }
    fn refuse_context(
        requires: &[Spanned<Requirement>],
        ctx: &LoweringContext,
    ) -> Result<(), LoweringError> {
        for req in requires {
            if super::clauses::is_context_item(req, ctx) {
                return Err(LoweringError::unsupported(
                    req.span,
                    "a nominal type declaration's `requires` clause accepts no context requirements; \
                     context belongs on a function type",
                ));
            }
            if let Requirement::Forall { requirements, .. } = &req.node {
                refuse_context(requirements, ctx)?;
            }
        }
        Ok(())
    }
    refuse_context(&decl.requires, ctx)?;
    let (requires, _) =
        super::stmts::lower_named_requirements(&decl.requires, Some(&mut params), ctx)?;
    Ok(crate::ccl::nominal::DeclRequirements { params, requires })
}

/// The order of the parameter type `ty` the declaration writes as `written`: each record it
/// writes by its fields as written, and what it names through an alias as
/// [`WrittenOrder::of_type`] reads it.
fn written_order(written: &Spanned<ChlExpr>, ty: &Type) -> WrittenOrder {
    match (&written.node, ty.peel_refinements()) {
        (ChlExpr::BraceRefinement { base, .. }, _) => written_order(base, ty),
        (ChlExpr::BraceRecord(fields), Type::Record(types)) => WrittenOrder::Fields(
            fields
                .iter()
                .map(|f| {
                    let field = types.iter().find(|(n, _)| n.name() == f.name.as_str());
                    let order =
                        field.map_or(WrittenOrder::Whole, |(_, t)| written_order(&f.value, t));
                    let label = field.map_or_else(|| f.name.as_str().into(), |(n, _)| n.clone());
                    (FieldKey::Name(label), order)
                })
                .collect(),
        ),
        (ChlExpr::BraceGroup(parts), Type::Tuple(elems)) if parts.len() == elems.len() => {
            WrittenOrder::Fields(
                parts
                    .iter()
                    .zip(elems)
                    .enumerate()
                    .map(|(i, (p, t))| (FieldKey::Index(i), written_order(p, t)))
                    .collect(),
            )
        }
        _ => WrittenOrder::of_type(ty),
    }
}

/// Lower a constructor's parameter type, which is written in full: nothing infers a
/// declaration's types.
fn lower_parameter_type(
    ty: &Spanned<ChlExpr>,
    ctx: &mut LoweringContext,
) -> Result<Type, LoweringError> {
    let lowered = lower_type_expr(ty, ctx)?;
    if lowered.holds_type(&|ty| matches!(ty, Type::Hole | Type::BoundedHole(_))) {
        return Err(LoweringError::unsupported(
            ty.span,
            "a constructor's parameter type is written in full; `_` leaves part of it to \
             inference, which no declaration has",
        ));
    }
    // A refinement in a declaration names only `_` and constants (`docs/chl-spec.md`, "6.4
    // Refinement syntax"). Each constant it names is replaced by its term, so the type reads
    // only the module's `const` parameters, which the constructor functions are bound below
    // (`bind_constructors`).
    let mut lowered = lowered;
    for name in crate::ccl::subst::type_free_vars(&lowered) {
        let base = SmolStr::from(name.base());
        if ctx.constants.param(&base).is_some() {
            continue;
        }
        let term = ctx.required_const(ty.span, |ctx| match base.split_once("::") {
            // Another module's constant, as this module writes it.
            Some((qualifier, member)) => ctx.qualified_const(qualifier, member, ty.span),
            // A binding of the module, or another module's constant through a `use` name.
            None => ctx.declared_const(&base, ty.span),
        });
        let term = match term {
            Ok(term) => term,
            Err(Refused(Some(error))) => return Err(error),
            // A member of a module with errors of its own, which those errors account for:
            // the type keeps no refinement, and reports nothing more.
            Err(Refused(None)) => return Ok(strip_refinements(&lowered)),
        };
        if !predicate_holds(&term) {
            return Err(LoweringError::unsupported(
                ty.span,
                format!(
                    "this refinement reads `{base}`, whose value is `{term}`; a tuple, a \
                     record or a list constant in a declaration's refinement is not \
                     supported yet"
                ),
            ));
        }
        replace_in_predicates(&mut lowered, &base, &mut || {
            predicate_term(
                &term,
                &|param| Name::raw(param.spelling.as_str()),
                ty.span,
                ctx,
            )
        });
    }
    Ok(lowered)
}

/// Whether a predicate can hold `term` ([`predicate_term`]).
pub(in crate::ccl::lower) fn predicate_holds(term: &crate::ccl::constant::ConstTerm) -> bool {
    use crate::ccl::constant::ConstTerm;
    match term {
        ConstTerm::Lit(_) | ConstTerm::Param(_) => true,
        ConstTerm::BinOp(_, l, r) => predicate_holds(l) && predicate_holds(r),
        ConstTerm::Neg(t) | ConstTerm::Not(t) => predicate_holds(t),
        ConstTerm::If(c, t, e) => predicate_holds(c) && predicate_holds(t) && predicate_holds(e),
        ConstTerm::Tuple(_)
        | ConstTerm::Record(_)
        | ConstTerm::List(_)
        | ConstTerm::Constructor(..) => false,
        ConstTerm::Primitive(p, args) => {
            matches!(
                p.operation().signature().result,
                crate::primitive::ResultType::Base(_)
            ) && args.iter().all(predicate_holds)
        }
        // A field or an element of a constant reads a tuple, a record or a list.
        ConstTerm::Field(..) | ConstTerm::Element(..) => false,
        // A predicate holds a call as its function's body over the arguments.
        ConstTerm::Call { .. } => term.inlined().is_ok_and(|t| predicate_holds(&t)),
    }
}

/// `term`, which [`predicate_holds`], as a predicate reads it, with each `const` parameter
/// read through the name `param` gives it, each node an image of `span`.
pub(in crate::ccl::lower) fn predicate_term(
    term: &crate::ccl::constant::ConstTerm,
    param: &dyn Fn(&crate::ccl::constant::ConstParam) -> Name,
    span: Span,
    ctx: &mut LoweringContext,
) -> Expr {
    use crate::ccl::UnaryOpKind;
    use crate::ccl::constant::ConstTerm;
    let expr = match term {
        ConstTerm::Call { .. } => {
            let inlined = term
                .inlined()
                .expect("a predicate holds the call's body over its arguments");
            return predicate_term(&inlined, param, span, ctx);
        }
        ConstTerm::Primitive(p, args) => {
            use crate::primitive::{ResultType, ScalarType};
            let base = |t| {
                Type::Base(match t {
                    ScalarType::Int => crate::ccl::BaseType::Int,
                    ScalarType::Bool => crate::ccl::BaseType::Bool,
                    ScalarType::String => crate::ccl::BaseType::String,
                })
            };
            let signature = p.operation().signature();
            let ResultType::Base(result) = signature.result else {
                unreachable!("a predicate holds only base primitive results");
            };
            let pack_ty = |mut types: Vec<Type>| {
                if types.len() == 1 {
                    types.pop().unwrap()
                } else {
                    Type::Tuple(types)
                }
            };
            let domain = pack_ty(signature.params.iter().copied().map(base).collect());
            let mut args: Vec<_> = args
                .iter()
                .map(|arg| predicate_term(arg, param, span, ctx))
                .collect();
            let argument = if args.len() == 1 {
                args.pop().unwrap()
            } else {
                ctx.tag_machinery(Expr::tuple(args), span, "lower.constant_primitive")
            };
            let function = ctx.tag_machinery(
                Expr::builtin(crate::ccl::Builtin::Primitive(p.operation()))
                    .with_ty(Type::fun(domain, base(result))),
                span,
                "lower.constant_primitive",
            );
            Expr::apply(argument, function)
        }
        ConstTerm::Lit(lit) => Expr::lit(lit.clone()),
        ConstTerm::Param(p) => Expr::var(param(p)),
        ConstTerm::BinOp(op, l, r) => {
            let l = predicate_term(l, param, span, ctx);
            let r = predicate_term(r, param, span, ctx);
            Expr::binop(l, *op, r)
        }
        ConstTerm::Neg(t) => Expr::unary(UnaryOpKind::Neg, predicate_term(t, param, span, ctx)),
        ConstTerm::Not(t) => Expr::unary(UnaryOpKind::Not, predicate_term(t, param, span, ctx)),
        // As a ternary lowers: the first branch whose guard holds.
        ConstTerm::If(c, t, e) => {
            let guard = predicate_term(c, param, span, ctx);
            let then = predicate_term(t, param, span, ctx);
            let otherwise = predicate_term(e, param, span, ctx);
            let always = ctx.tag_machinery(Expr::lit(Lit::Bool(true)), span, "lower.ternary_else");
            Expr::new(TypedExprNode::Case {
                scrutinee: None,
                branches: vec![
                    crate::ccl::Branch {
                        pattern: None,
                        guard,
                        body: then,
                    },
                    crate::ccl::Branch {
                        pattern: None,
                        guard: always,
                        body: otherwise,
                    },
                ],
                refuted: Default::default(),
            })
        }
        _ => unreachable!("a predicate holds `{term}`"),
    };
    ctx.tag_image(expr, span)
}

/// `ty` with each free reference to the raw name `name` in its predicates replaced by a
/// term `with` builds. Rebuilding a predicate copies it, and a copy mints nothing, so every
/// term is built before the rebuild that places it.
fn replace_in_predicates(ty: &mut Type, name: &str, with: &mut dyn FnMut() -> Expr) {
    use crate::ccl::scope::{
        ScopedItem, ScopedItemMut, for_each_scoped_item, for_each_scoped_item_mut,
    };
    let name = Name::raw(name);
    fn count(expr: &Expr, name: &Name) -> usize {
        if matches!(&expr.node, TypedExprNode::Var(n) if n == name) {
            return 1;
        }
        let mut n = 0;
        for_each_scoped_item(expr, &mut |item| {
            if let ScopedItem::Child { expr, binders } = item
                && !binders.shadows(name)
            {
                n += count(expr, name);
            }
        });
        n
    }
    fn replace(expr: &mut Expr, name: &Name, terms: &mut Vec<Expr>) {
        if matches!(&expr.node, TypedExprNode::Var(n) if n == name) {
            *expr = terms.pop().expect("a term is built for each reference");
            return;
        }
        let mut shadowed = false;
        for_each_scoped_item_mut(expr, &mut |item| match item {
            ScopedItemMut::VarRef(_) | ScopedItemMut::KeyRef(_) | ScopedItemMut::PlaceRef(_) => {}
            ScopedItemMut::Scope(binders) => shadowed = binders.iter().any(|b| b == name),
            ScopedItemMut::Child(child) if !shadowed => replace(child, name, terms),
            ScopedItemMut::Child(_) => {}
        });
    }
    let mut occurrences = 0;
    crate::ccl::ccl_utils::walk_refined_predicates(ty, &mut HashSet::new(), &mut |predicate, _| {
        occurrences += count(predicate, &name);
    });
    let mut terms: Vec<Expr> = (0..occurrences).map(|_| with()).collect();
    crate::ccl::ccl_utils::walk_refined_predicates_mut(
        ty,
        &crate::ccl::ccl_utils::PredMemo::new(),
        &(),
        &mut |predicate, _| {
            replace(predicate, &name, &mut terms);
            true
        },
    );
    debug_assert!(terms.is_empty(), "every term built is placed");
}

/// Record on each nominal type the module declares the module's type parameters and `const`
/// parameters it reaches ([`NominalDecl::implicit`], [`NominalDecl::implicit_consts`]): those
/// its constructors' parameter types name, those its associated functions reach (`reached`,
/// from [`associated_reach`]), and those each nominal type either names reaches,
/// transitively. Each type keeps the parameters in the order the module declares them, so
/// every instance lines its arguments up alike.
pub(super) fn settle_implicit(
    reached_by: &HashMap<String, AssociatedReach>,
    ctx: &LoweringContext,
) {
    let module_params = module_type_params(ctx);
    let module_consts = module_const_params(ctx);
    let is_module_const = |id: TypeParamId| module_consts.iter().any(|p| p.id == id);
    let decls = &ctx.nominal_types;
    let local = |d: &NominalDecl| {
        decls
            .iter()
            .position(|l| l.module == d.module && l.name == d.name)
    };
    // What each declaration names directly: the module's parameters, and the local
    // declarations whose parameters it reaches in turn.
    let mut reached: Vec<HashSet<TypeParamId>> = vec![HashSet::new(); decls.len()];
    let mut names: Vec<HashSet<usize>> = vec![HashSet::new(); decls.len()];
    // The `const` parameters each declaration reaches, by id, tracked as `reached` is.
    let mut consts: Vec<HashSet<TypeParamId>> = vec![HashSet::new(); decls.len()];
    let mut visit = |i: usize,
                     ty: &Type,
                     reached: &mut Vec<HashSet<TypeParamId>>,
                     consts: &mut Vec<HashSet<TypeParamId>>| {
        for name in crate::ccl::subst::type_free_vars(ty) {
            if let Some(param) = ctx.constants.param(name.base()) {
                consts[i].insert(param.id);
            }
        }
        each_param_and_decl(ty, &mut |found| match found {
            Found::Param(id) if module_params.iter().any(|p| p.id == id) => {
                reached[i].insert(id);
            }
            Found::Param(_) => {}
            Found::Decl(d) => match local(d) {
                Some(j) if j != i => {
                    names[i].insert(j);
                }
                Some(_) => {}
                None => {
                    for arg in d.implicit_args() {
                        each_param_and_decl(&arg, &mut |inner| {
                            if let Found::Param(id) = inner
                                && module_params.iter().any(|p| p.id == id)
                            {
                                reached[i].insert(id);
                            }
                        });
                    }
                    for arg in d.const_args() {
                        for param in arg.params() {
                            if is_module_const(param.id) {
                                consts[i].insert(param.id);
                            }
                        }
                    }
                }
            },
        });
    };
    for (i, decl) in decls.iter().enumerate() {
        for ctor in &decl.body().ctors {
            for (_, ty) in &ctor.params {
                visit(i, ty, &mut reached, &mut consts);
            }
        }
    }
    for function in &ctx.associated_functions {
        let (Some(i), Some(reach)) = (
            local(&function.decl),
            reached_by.get(&member_binding(&function.decl, &function.name)),
        ) else {
            continue;
        };
        for ty in &reach.types {
            visit(i, ty, &mut reached, &mut consts);
        }
        consts[i].extend(reach.consts.iter().copied());
    }
    loop {
        let mut changed = false;
        for i in 0..decls.len() {
            for j in names[i].clone() {
                let inherited: Vec<TypeParamId> = reached[j].iter().copied().collect();
                for id in inherited {
                    changed |= reached[i].insert(id);
                }
                let inherited: Vec<TypeParamId> = consts[j].iter().copied().collect();
                for id in inherited {
                    changed |= consts[i].insert(id);
                }
            }
        }
        if !changed {
            break;
        }
    }
    for ((decl, reached), consts) in decls.iter().zip(reached).zip(consts) {
        decl.set_implicit(
            module_params
                .iter()
                .filter(|p| reached.contains(&p.id))
                .cloned()
                .collect(),
        );
        decl.set_implicit_consts(
            module_consts
                .iter()
                .filter(|p| consts.contains(&p.id))
                .cloned()
                .collect(),
        );
    }
}

/// The `const` parameters of the module, in the order it declares them.
fn module_const_params(ctx: &LoweringContext) -> Vec<crate::ccl::constant::ConstParam> {
    let mut parameters: Vec<&super::modules::Parameter> = ctx.parameters.iter().collect();
    parameters.sort_by_key(|p| p.declared.start);
    parameters
        .iter()
        .filter_map(|p| Some(p.constant()?.param.clone()))
        .collect()
}

/// One error per associated function and instance function of the module that reaches,
/// through the bindings and functions of the module's top level, its state, a source, a value parameter without
/// `const`, a value member of a Module-typed parameter, or a member of a run the module
/// declares. Every import and run of a module shares a type that reaches no parameter, so
/// each copy of the type's functions must be the same function (`docs/chl-spec.md`,
/// "Associated functions and methods"). `chain` is the module's lowered top level.
///
/// With the errors, what each function reaches: an associated function's joins its type's
/// identity ([`settle_implicit`]), and an instance's decides whether the instance differs
/// between the module's copies ([`instances_reaching_parameters`]).
pub(super) fn associated_reach(
    chain: &Expr,
    ctx: &LoweringContext,
) -> (Vec<LoweringError>, Reaches) {
    let mut associated = HashMap::new();
    let mut instances = Vec::new();
    if ctx.associated_functions.is_empty() && ctx.instance_blocks.is_empty() {
        return (
            Vec::new(),
            Reaches {
                associated,
                instances,
            },
        );
    }
    // A copy with every binder minted, so a reference reads the binder it resolves to.
    let chain = crate::ccl::uniquify::run_in(chain.clone_preserving_ids(), &HashMap::new(), None);
    let value_params: HashMap<&str, Option<TypeParamId>> = ctx
        .parameters
        .iter()
        .filter(|p| matches!(p.kind, super::modules::ParameterKind::Value { .. }))
        .map(|p| (p.name.as_str(), p.constant().map(|c| c.param.id)))
        .collect();
    let module_params: Vec<&str> = ctx
        .parameters
        .iter()
        .filter(|p| matches!(p.kind, super::modules::ParameterKind::Module { .. }))
        .map(|p| p.name.as_str())
        .collect();
    let mut top: HashMap<Name, TopLevel<'_>> = HashMap::new();
    let mut at = &chain;
    loop {
        match &at.node {
            TypedExprNode::MutDecl { binding, body, .. } => {
                top.insert(binding.name.clone(), TopLevel::Is(Forbidden::State));
                at = body;
            }
            TypedExprNode::Let {
                binding,
                bound_expr,
                body,
            } => {
                let base = binding.name.base();
                let kind = if let Some(constant) = value_params.get(base) {
                    match constant {
                        Some(id) => TopLevel::Const(*id),
                        None => TopLevel::Is(Forbidden::ValueParameter),
                    }
                } else if let Some(parameter) = module_params.iter().find(|p| {
                    base.strip_prefix(**p)
                        .is_some_and(|rest| rest.starts_with("::"))
                }) {
                    TopLevel::Is(Forbidden::ModuleParameter(parameter))
                } else if matches!(bound_expr.node, TypedExprNode::Defer) {
                    TopLevel::Is(Forbidden::Feed)
                } else {
                    TopLevel::Defined(binding, bound_expr)
                };
                top.insert(binding.name.clone(), kind);
                at = body;
            }
            TypedExprNode::DefGroup { bindings, body } => {
                for (binding, def) in bindings {
                    top.insert(binding.name.clone(), TopLevel::Defined(binding, def));
                }
                at = body;
            }
            TypedExprNode::ExprStmt { body, .. }
            | TypedExprNode::LetType { body, .. }
            | TypedExprNode::Run { body, .. } => at = body,
            _ => break,
        }
    }
    let runs: HashSet<&str> = ctx
        .module
        .qualifiers
        .iter()
        .filter(|(_, q)| q.kind == super::modules::QualifierKind::Run)
        .map(|(name, _)| name.as_str())
        .collect();
    let mut errors = Vec::new();
    for function in &ctx.associated_functions {
        let binding = member_binding(&function.decl, &function.name);
        let Some((_, TopLevel::Defined(typed, def))) =
            top.iter().find(|(name, _)| name.base() == binding)
        else {
            continue;
        };
        let mut seen: HashSet<Name> = HashSet::new();
        let mut through: Vec<String> = Vec::new();
        let mut reach = AssociatedReach::default();
        reach.definition(typed, def);
        let found = first_reached(def, &top, &runs, ctx, &mut seen, &mut through, &mut reach);
        associated.insert(binding.clone(), reach);
        if let Some((what, reached)) = found {
            let through = match through.as_slice() {
                [] => String::new(),
                path => format!(", through `{}`", path.join("` → `")),
            };
            errors.push(LoweringError::unsupported(
                function.span,
                format!(
                    "the associated function `{binding}` reads {}{through}; an associated \
                     function reaches no state, no source, and no value an import or a run \
                     gives its module other than a `const` parameter's, since every copy of \
                     the module shares the type",
                    reached.describe(&what)
                ),
            ));
        }
    }
    // An instance belongs to the whole program, and a call it answers takes whichever copy of
    // its module's functions is in scope, so they reach what an associated function may
    // (`docs/chl-spec.md`, "Traits and instances across modules [Decided]").
    for block in &ctx.instance_blocks {
        let mut reaches = Vec::new();
        for (function, implementation) in &block.instance.functions {
            let crate::ccl::infer::solver::traits::Implementation::Binding(binding) =
                implementation
            else {
                continue;
            };
            let Some(TopLevel::Defined(typed, def)) = top.get(binding) else {
                continue;
            };
            let mut seen: HashSet<Name> = HashSet::new();
            let mut through: Vec<String> = Vec::new();
            let mut reach = AssociatedReach::default();
            reach.definition(typed, def);
            let found = first_reached(def, &top, &runs, ctx, &mut seen, &mut through, &mut reach);
            let head = block
                .instance
                .declared
                .as_ref()
                .map_or_else(|| block.trait_.to_string(), |d| d.head.clone());
            if let Some((what, reached)) = found {
                let through = match through.as_slice() {
                    [] => String::new(),
                    path => format!(", through `{}`", path.join("` → `")),
                };
                errors.push(LoweringError::unsupported(
                    block.span,
                    format!(
                        "the function `{function}` of `instance {head}` reads {}{through}; an \
                         instance's function reaches no state, no source, and no value an \
                         import or a run gives its module other than a `const` parameter's, \
                         since every copy of the module shares the instance",
                        reached.describe(&what)
                    ),
                ));
            }
            reaches.push(reach);
        }
        instances.push(reaches);
    }
    (
        errors,
        Reaches {
            associated,
            instances,
        },
    )
}

/// What [`associated_reach`] finds each function of the module's types and instances
/// reaches.
pub(super) struct Reaches {
    /// Each associated function's, under its binding, `Circle::area`.
    pub associated: HashMap<String, AssociatedReach>,
    /// Each instance's functions', one list per block of
    /// [`LoweringContext::instance_blocks`], in its order.
    pub instances: Vec<Vec<AssociatedReach>>,
}

/// One error per instance the module declares that reaches the module's type or `const`
/// parameters, through a type its head names or what its functions reach, read once
/// [`settle_implicit`] has recorded what each of the module's types reaches. Every copy of
/// the module shares one instance, whose head and functions would differ between copies,
/// so such an instance is a gap the compiler refuses (`docs/chl-spec.md`, "Traits and
/// instances across modules \[Decided\]").
pub(super) fn instances_reaching_parameters(
    reaches: &Reaches,
    ctx: &LoweringContext,
) -> Vec<LoweringError> {
    let module_params = module_type_params(ctx);
    let module_consts = module_const_params(ctx);
    if module_params.is_empty() && module_consts.is_empty() {
        return Vec::new();
    }
    let reaches_parameters = |ty: &Type| {
        let mut found = crate::ccl::subst::type_free_vars(ty)
            .iter()
            .any(|name| ctx.constants.param(name.base()).is_some());
        // A declaration reaches what its implicit arguments name, its own module's and
        // another's alike.
        each_param_and_decl(ty, &mut |at| match at {
            Found::Param(id) => found |= module_params.iter().any(|p| p.id == id),
            Found::Decl(decl) => {
                for arg in decl.implicit_args() {
                    each_param_and_decl(&arg, &mut |inner| {
                        if let Found::Param(id) = inner {
                            found |= module_params.iter().any(|p| p.id == id);
                        }
                    });
                }
                found |= decl.const_args().iter().any(|arg| {
                    arg.params()
                        .iter()
                        .any(|param| module_consts.iter().any(|c| c.id == param.id))
                });
            }
        });
        found
    };
    let mut errors = Vec::new();
    for (block, functions) in ctx.instance_blocks.iter().zip(&reaches.instances) {
        let head = block.instance.operands.iter().any(&reaches_parameters);
        let functions = functions
            .iter()
            .any(|reach| !reach.consts.is_empty() || reach.types.iter().any(&reaches_parameters));
        if head || functions {
            let what = if head {
                "names a type whose identity takes its module's parameters"
            } else {
                "has a function that reaches its module's parameters"
            };
            errors.push(LoweringError::internal(
                block.span,
                format!(
                    "this instance {what}; an instance that differs between the copies of its \
                     module is not supported yet"
                ),
            ));
        }
    }
    errors
}

/// What an associated function reaches through its definition and the definitions it
/// follows, which joins its type's identity ([`associated_reach`]).
#[derive(Default)]
pub(super) struct AssociatedReach {
    /// The types of each definition followed, the function's own included: a type parameter
    /// or a `const` parameter one names is reached.
    types: Vec<Type>,
    /// Each `const` parameter read, by id.
    consts: HashSet<TypeParamId>,
}

impl AssociatedReach {
    /// Record the types `binding`, bound to `def`, carries: its own and each type in `def`.
    fn definition(&mut self, binding: &TypedBinding, def: &Expr) {
        self.types.push(binding.ty.clone());
        self.types.extend(binding.annotation_ty().cloned());
        for_each_type_in(def, &mut |ty| self.types.push(ty.clone()));
    }

    /// Record a call of a function of `decl`, another module's type as this module reaches
    /// it: what the type's identity takes there is reached.
    fn other_type(&mut self, decl: Rc<NominalDecl>) {
        let params = decl
            .params()
            .iter()
            .map(|p| Type::Param(Rc::clone(p)))
            .collect();
        self.types.push(Type::Nominal(decl, params));
    }
}

/// A top-level binding, as [`associated_reach`] follows it.
enum TopLevel<'a> {
    /// A binding an associated function may not reach.
    Is(Forbidden<'a>),
    /// A `const` parameter, by id, which an associated function may reach.
    Const(TypeParamId),
    /// A value or a function whose definition is followed: its binding and its definition.
    Defined(&'a TypedBinding, &'a Expr),
}

/// What an associated function may not reach.
#[derive(Clone, Copy)]
enum Forbidden<'a> {
    State,
    Feed,
    Source,
    ValueParameter,
    /// A value member of the Module-typed parameter named.
    ModuleParameter(&'a str),
    /// A member of the run named, which the module declares.
    Run(&'a str),
}

impl Forbidden<'_> {
    /// How a diagnostic names `what`, which is one of these.
    fn describe(self, what: &str) -> String {
        match self {
            Forbidden::State => format!("`{what}`, a mutable variable of its module"),
            Forbidden::Feed => format!("`{what}`, a feed of its module"),
            Forbidden::Source => format!("the source `{what}`"),
            Forbidden::ValueParameter => {
                format!("`{what}`, a value parameter of its module without `const`")
            }
            Forbidden::ModuleParameter(p) => {
                format!("`{what}`, a member of the Module-typed parameter `{p}`")
            }
            Forbidden::Run(run) => format!("`{what}`, a member of the run `{run}`"),
        }
    }
}

/// The first thing `expr` reaches that an associated function may not, with how it is
/// spelled, following each top-level definition it reads once. `through` collects the
/// definitions followed on the way, and `reach` each definition's types and each `const`
/// parameter read.
fn first_reached<'a>(
    expr: &'a Expr,
    top: &'a HashMap<Name, TopLevel<'a>>,
    runs: &HashSet<&'a str>,
    ctx: &LoweringContext,
    seen: &mut HashSet<Name>,
    through: &mut Vec<String>,
    reach: &mut AssociatedReach,
) -> Option<(String, Forbidden<'a>)> {
    use crate::ccl::scope::{ScopedItem, for_each_scoped_item};
    if let TypedExprNode::Source(name, _) = &expr.node {
        return Some((name.clone(), Forbidden::Source));
    }
    let mut found = None;
    // Uniquification has removed lexical shadowing. Scope analysis enumerates the
    // declaration references, including a borrowed path's root.
    for_each_scoped_item(expr, &mut |item| {
        if found.is_some() {
            return;
        }
        let name = match item {
            ScopedItem::Child { expr: child, .. } => {
                found = first_reached(child, top, runs, ctx, seen, through, reach);
                return;
            }
            ScopedItem::VarRef(name) => name,
            _ => return,
        };
        if name.is_raw()
            && let Some((qualifier, _)) = name.base().split_once("::")
        {
            // A function of another module's type reaches what the type's identity takes.
            match ctx.qualified_type(name.base()) {
                Some(decl) => reach.other_type(decl),
                None => {
                    if let Some(run) = runs.get(qualifier) {
                        found = Some((name.base().to_string(), Forbidden::Run(run)));
                        return;
                    }
                }
            }
        }
        match top.get(name) {
            Some(TopLevel::Is(reached)) => {
                found = Some((name.base().to_string(), *reached));
            }
            Some(TopLevel::Const(id)) => {
                reach.consts.insert(*id);
            }
            Some(TopLevel::Defined(binding, def)) if seen.insert(name.clone()) => {
                through.push(name.base().to_string());
                reach.definition(binding, def);
                found = first_reached(def, top, runs, ctx, seen, through, reach);
                if found.is_none() {
                    through.pop();
                }
            }
            _ => {}
        }
    });
    found
}

/// The type parameters at the module's top level, in the order it declares them: each
/// `param T`, then the abstract type members of each Module-typed parameter.
fn module_type_params(ctx: &LoweringContext) -> Vec<Rc<TypeParam>> {
    let mut parameters: Vec<&super::modules::Parameter> = ctx.parameters.iter().collect();
    parameters.sort_by_key(|p| p.declared.start);
    let mut params: Vec<Rc<TypeParam>> = parameters
        .iter()
        .filter_map(|p| match &p.kind {
            super::modules::ParameterKind::Type { param, .. } => Some(Rc::clone(param)),
            _ => None,
        })
        .collect();
    let mut viewed: Vec<(String, Rc<TypeParam>)> = Vec::new();
    for qualifier in ctx.module.qualifiers.values() {
        if qualifier.kind != super::modules::QualifierKind::Parameter {
            continue;
        }
        if let Some(view) = &qualifier.view {
            collect_view_params(&qualifier.name.to_string(), view, &mut viewed);
        }
    }
    viewed.sort_by(|a, b| a.0.cmp(&b.0));
    for (_, param) in viewed {
        if !params.iter().any(|p| p.id == param.id) {
            params.push(param);
        }
    }
    params
}

/// Each abstract type member of `view`, at every depth, spelled under `prefix`.
fn collect_view_params(
    prefix: &str,
    view: &super::modules::ModuleView,
    out: &mut Vec<(String, Rc<TypeParam>)>,
) {
    for (name, ty) in &view.types {
        if let Type::Param(param) = ty {
            out.push((format!("{prefix}::{name}"), Rc::clone(param)));
        }
    }
    for (name, inner) in &view.modules {
        collect_view_params(&format!("{prefix}::{name}"), inner, out);
    }
}

/// What [`each_param_and_decl`] finds in a type.
enum Found<'a> {
    Param(TypeParamId),
    Decl(&'a NominalDecl),
}

/// Call `f` on each type parameter and each nominal declaration `ty` names, at any depth.
fn each_param_and_decl<'a>(ty: &'a Type, f: &mut dyn FnMut(Found<'a>)) {
    match ty {
        Type::Param(param) => f(Found::Param(param.id)),
        Type::Nominal(decl, _) => f(Found::Decl(decl)),
        _ => {}
    }
    ty.walk_children(|child| each_param_and_decl(child, f));
}

/// Call `f` on every type `expr` carries at any depth: its nodes' type slots and its
/// binders' types.
fn for_each_type_in(expr: &Expr, f: &mut dyn FnMut(&Type)) {
    expr.walk_type_slots(&mut *f);
    expr.walk_binders(|b| {
        f(&b.ty);
        if let Some(annotation) = b.annotation_ty() {
            f(annotation);
        }
    });
    expr.walk_children(|child| for_each_type_in(child, f));
}

/// Wrap `body` in the binding of each function the module's declarations declare: each
/// constructor that declares parameters, and the `extract` of a single-constructor form.
pub(super) fn bind_constructors(body: Expr, ctx: &mut LoweringContext) -> Expr {
    let decls = ctx.nominal_types.clone();
    // A declaration whose refinements read a `const` parameter has its functions bound
    // below the parameter's `let`, where the name is in scope.
    let (reading, closed): (Vec<_>, Vec<_>) = decls
        .iter()
        .map(|decl| (decl, const_params_read(decl, ctx)))
        .partition(|(_, read)| !read.is_empty());
    let read: HashSet<String> = reading
        .iter()
        .flat_map(|(_, read)| read.iter().cloned())
        .collect();
    let mut acc = body;
    if !read.is_empty() {
        acc = below_last_let(acc, &read, &mut |mut acc| {
            for (decl, _) in reading.iter().rev() {
                acc = bind_functions(decl, acc, ctx);
            }
            acc
        });
    }
    for (decl, _) in closed.iter().rev() {
        acc = bind_functions(decl, acc, ctx);
    }
    acc
}

/// `acc` in the binding of each function `decl` declares: each constructor that declares
/// parameters, and the `extract` of a single-constructor form.
fn bind_functions(decl: &Rc<NominalDecl>, mut acc: Expr, ctx: &mut LoweringContext) -> Expr {
    if decl.declares_extract {
        acc = bind_extract(decl, acc, ctx);
    }
    for ctor in decl.body().ctors.iter().rev() {
        if !ctor.params.is_empty() {
            acc = bind_constructor(decl, ctor, acc, ctx);
        }
    }
    acc
}

/// The `const` parameters of the module that `decl`'s constructors' refinements read.
fn const_params_read(decl: &NominalDecl, ctx: &LoweringContext) -> HashSet<String> {
    let mut read = HashSet::new();
    for ctor in &decl.body().ctors {
        for (_, ty) in &ctor.params {
            for name in crate::ccl::subst::type_free_vars(ty) {
                if ctx.constants.param(name.base()).is_some() {
                    read.insert(name.base().to_string());
                }
            }
        }
    }
    read
}

/// `chain` with the body of the last `let` on its spine that binds one of `names` replaced
/// by `wrap` of it, or all of `chain` by `wrap` of it when none does.
fn below_last_let(
    mut chain: Expr,
    names: &HashSet<String>,
    wrap: &mut dyn FnMut(Expr) -> Expr,
) -> Expr {
    // How many spine steps down the last such `let` stands.
    let mut last = None;
    let mut at = &chain;
    let mut depth = 0;
    loop {
        if let TypedExprNode::Let { binding, .. } = &at.node
            && names.contains(binding.name.base())
        {
            last = Some(depth);
        }
        match super::modules::spine_body(at) {
            Some(rest) => at = rest,
            None => break,
        }
        depth += 1;
    }
    let Some(last) = last else {
        return wrap(chain);
    };
    let mut at = &mut chain;
    for _ in 0..=last {
        at = super::modules::spine_body_mut(at).expect("the spine is as deep as walked");
    }
    let taken = std::mem::take(at);
    *at = wrap(taken);
    chain
}

/// `N::c`, the function a constructor that declares parameters is: of one,
/// `λ __ctor_arg : T → N::c(__ctor_arg)`, and of several, their list,
/// `λ (__ctor_arg_0 : T₀, …) → N::c((__ctor_arg_0, …))`, its payload the tuple of them
/// (`docs/chl-spec.md`, "Parameter lists"). The parameters' annotations discharge the payload's
/// refinements.
fn bind_constructor(
    decl: &Rc<NominalDecl>,
    ctor: &NominalCtor,
    acc: Expr,
    ctx: &mut LoweringContext,
) -> Expr {
    let label = "lower.nominal_ctor";
    let params: Vec<(String, Type)> = match ctor.params.as_slice() {
        [(_, ty)] => vec![("__ctor_arg".to_string(), ty.clone())],
        several => several
            .iter()
            .enumerate()
            .map(|(i, (_, ty))| (format!("__ctor_arg_{i}"), ty.clone()))
            .collect(),
    };
    let mut parts: Vec<Expr> = params
        .iter()
        .map(|(p, _)| ctx.tag_machinery(Expr::var(p.as_str()), ctor.span, label))
        .collect();
    let payload = if parts.len() == 1 {
        parts.pop().expect("one parameter")
    } else {
        ctx.tag_machinery(Expr::tuple(parts), ctor.span, label)
    };
    let value = ctx.tag_machinery(
        Expr::nominal_ctor(Rc::clone(decl), ctor.name.as_str(), payload),
        ctor.span,
        label,
    );
    let name = member_binding(decl, &ctor.name);
    // A constructor line writes its name at `ctor.span`. The single-constructor form's
    // `new` is written nowhere, and its span is the declaration's name.
    let binder = if decl.declares_extract {
        Occurrence::mint()
    } else {
        ctx.occurrence_at(ctor.span)
    };
    bind_function_of(
        decl, name, binder, params, value, acc, ctor.span, label, ctx,
    )
}

/// The method `Option::is_none`, which `std` declares with `Option`.
const IS_NONE: &str = "is_none";

/// The method `Option::value`, which `std` declares with `Option`.
const VALUE: &str = "value";

/// `x!`: the payload of `x`, an `Option` proven `some` (`docs/chl-spec.md`, "Subscript and
/// unwrap syntax \[Decided\]"), lowered in place to
/// `match x: case Option::some(v): v; case Option::none: unreachable`. The `unreachable` arm
/// requires of `x`'s type that `none` did not build it, the proof `x` owes
/// (`src/ccl/design/type-inference.md`, "Unreachable arms"). Written where `x` is,
/// the `match` lets a read through `x` continue into the payload, as a written `match` does. A
/// module that declares its own `Option` still unwraps `std`'s, the type its lookups answer.
pub(super) fn lower_unwrap(
    target: &Spanned<ChlExpr>,
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let target = super::lower_expr(target, ctx)?;
    if matches!(target.node, TypedExprNode::Error) {
        return Ok(target);
    }
    let decl = std_option_decl(span, ctx)?;
    let none = decl.tag(V_NONE.name());
    let label = "lower.unwrap";
    let payload = ctx.fresh_ignored_payload();
    let read = ctx.tag_machinery(Expr::var(payload.as_str()), span, label);
    let guard = ctx.tag_machinery(Expr::lit(Lit::Bool(true)), span, label);
    let mut case = Expr::match_expr(
        target,
        vec![crate::ccl::Branch {
            pattern: Some(Pattern {
                head: PatternHead::Constructor {
                    decl,
                    ctor: V_SOME.name().into(),
                },
                head_occurrence: Occurrence::mint(),
                binding: TypedBinding::new_unannotated(payload, Occurrence::mint()),
                empty_payload: false,
            }),
            guard,
            body: read,
        }],
    );
    let TypedExprNode::Case { refuted, .. } = &mut case.node else {
        unreachable!("`match_expr` builds a `Case`")
    };
    *refuted = crate::ccl::Refuted {
        tags: vec![none],
        by_unwrap: true,
    };
    Ok(ctx.tag_image(case, span))
}

/// `std`'s `Option`: the declaration in `std`, and elsewhere the one reached through the first
/// qualifier that reaches it, as a method call reaches a foreign candidate ([`foreign_methods`]).
fn std_option_decl(span: Span, ctx: &LoweringContext) -> Result<Rc<NominalDecl>, LoweringError> {
    if let Some(decl) = ctx.nominal_types.iter().find(|d| d.is_option()) {
        return Ok(Rc::clone(decl));
    }
    let mut qualifiers: Vec<&super::modules::Qualifier> = ctx
        .module
        .qualifiers
        .values()
        .filter(|q| q.view.is_none())
        .collect();
    qualifiers.sort_by_key(|q| (q.kind.sequential(), q.name.to_string()));
    qualifiers
        .into_iter()
        .find_map(|qualifier| {
            let option = qualifier
                .reachable()?
                .nominal
                .values()
                .find(|ty| ty.public && ty.decl.is_option())?;
            Some(Rc::clone(&option.decl))
        })
        .ok_or_else(|| {
            LoweringError::internal(
                span,
                "`x!` matches `std`'s `Option`, which no qualifier of this module reaches: a std \
                 module that writes `x!` imports `std`",
            )
        })
}

/// `Option`'s constructor `ctor`.
fn option_ctor(decl: &Rc<NominalDecl>, ctor: Label) -> crate::ccl::CtorRef {
    crate::ccl::CtorRef {
        decl: Rc::clone(decl),
        ctor: ctor.name().into(),
    }
}

/// The reading a refinement predicate gives `decl`'s method `method`, where the method is one of
/// `std`'s `Option`'s observers: `is_none` reads `ctor_is(Option::none)`, and `value` reads
/// `ctor_payload(Option::some)`. A method call (`_.is_none()`) and a path (`Option::is_none(_)`,
/// [`predicate_reference`]) read the same.
///
/// The method's function is what a call of it computes, and the refinement encoding reads
/// neither function. The reading is what the encoding reads (`src/ccl/infer/solver/smt.rs`,
/// "Nominal values"). It takes the candidate's place, so the call resolves by its receiver's
/// type as any method call does. Unlike `value`, `ctor_payload` has no domain refinement: it
/// states nothing of a `none`, and `_.value() == 3` is a predicate about any `Option`.
fn predicate_reading(decl: &Rc<NominalDecl>, method: &str) -> Option<crate::ccl::Builtin> {
    if !decl.is_option() {
        return None;
    }
    match method {
        IS_NONE => Some(crate::ccl::Builtin::CtorIs(option_ctor(decl, V_NONE))),
        VALUE => Some(crate::ccl::Builtin::CtorPayload(option_ctor(decl, V_SOME))),
        _ => None,
    }
}

/// `N::extract`, the function `λ n → match n: case N::new(r): r` that the
/// single-constructor form declares (`docs/chl-spec.md`, "The single-constructor form").
fn bind_extract(decl: &Rc<NominalDecl>, acc: Expr, ctx: &mut LoweringContext) -> Expr {
    let label = "lower.nominal_extract";
    let span = decl.span;
    let arg = "__extract_arg";
    let payload = ctx.fresh_ignored_payload();
    let scrutinee = ctx.tag_machinery(Expr::var(arg), span, label);
    let read = ctx.tag_machinery(Expr::var(payload.as_str()), span, label);
    let guard = ctx.tag_machinery(Expr::lit(Lit::Bool(true)), span, label);
    let [ctor] = decl.body().ctors.as_slice() else {
        unreachable!(
            "`{}` declares `extract`, so it is the single-constructor form, which declares one \
             constructor",
            decl.name
        )
    };
    let case = Expr::match_expr(
        scrutinee,
        vec![crate::ccl::Branch {
            pattern: Some(Pattern {
                head: PatternHead::Constructor {
                    decl: Rc::clone(decl),
                    ctor: ctor.name.clone(),
                },
                head_occurrence: Occurrence::mint(),
                binding: TypedBinding::new_unannotated(payload, Occurrence::mint()),
                empty_payload: false,
            }),
            guard,
            body: read,
        }],
    );
    let case = ctx.tag_machinery(case, span, label);
    let name = member_binding(decl, "extract");
    let self_ty = decl.applied_to_params(&mut Closed::default(), &mut |n, ty| {
        ctx.tag_machinery(Expr::var(n).with_ty(ty), span, label)
    });
    let binder = Occurrence::mint();
    bind_function(
        decl, name, binder, arg, self_ty, case, acc, span, label, ctx,
    )
}

/// `let name = λ arg : param_ty → value in acc`, polymorphic over the declaration's type
/// parameters when it has any, as a `def` with type parameters is. `binder` is the
/// occurrence of `name` in the binding.
#[allow(clippy::too_many_arguments)]
fn bind_function(
    decl: &NominalDecl,
    name: String,
    binder: Occurrence,
    arg: &str,
    param_ty: Type,
    value: Expr,
    acc: Expr,
    span: Span,
    label: crate::ccl::provenance::RewriteLabel,
    ctx: &mut LoweringContext,
) -> Expr {
    let params = vec![(arg.to_string(), param_ty)];
    bind_function_of(decl, name, binder, params, value, acc, span, label, ctx)
}

/// [`bind_function`] over a parameter list, each parameter of the type it is paired with.
#[expect(
    clippy::too_many_arguments,
    reason = "bind_function's parts, with its parameter list"
)]
fn bind_function_of(
    decl: &NominalDecl,
    name: String,
    binder: Occurrence,
    arguments: Vec<(String, Type)>,
    value: Expr,
    acc: Expr,
    span: Span,
    label: crate::ccl::provenance::RewriteLabel,
    ctx: &mut LoweringContext,
) -> Expr {
    // A constructor states the declaration's `requires` clause, so a call is checked
    // against it at its own types, and `extract` assumes it.
    let (params, requires) = match decl.requirements() {
        Some(r) => (r.params.clone(), r.requires.clone()),
        None => (
            decl.params()
                .iter()
                .map(|p| PolyParam {
                    param: Rc::clone(p),
                    kind: TypeKind::Type.into(),
                    bound_at: None,
                })
                .collect(),
            Vec::new(),
        ),
    };
    bind_function_over(
        params, requires, name, binder, arguments, value, acc, span, label, ctx,
    )
}

/// `let name = λ (arg : ty, …) → value in acc` over the parameter list `arguments`, polymorphic
/// over `params` under `requires` when there are any parameters. `binder` is the occurrence of
/// `name` in the binding.
#[allow(clippy::too_many_arguments)]
fn bind_function_over(
    params: Vec<PolyParam>,
    requires: Vec<Rc<crate::ccl::ty::TraitRequirement>>,
    name: String,
    binder: Occurrence,
    arguments: Vec<(String, Type)>,
    value: Expr,
    acc: Expr,
    span: Span,
    label: crate::ccl::provenance::RewriteLabel,
    ctx: &mut LoweringContext,
) -> Expr {
    // The function and its parameters are the compiler's own, so their occurrences record
    // where the function is tagged, as does `binder` unless the caller recorded it.
    let arguments = arguments
        .into_iter()
        .map(|(arg, ty)| {
            let mut param = TypedBinding::new_unannotated(arg.as_str(), Occurrence::mint());
            param.declare(Annotation::new(ty, Occurrence::mint()));
            param
        })
        .collect();
    let function = Expr::lambda_of(arguments, value);
    let function = ctx.tag_machinery(function, span, label);
    let binding = if params.is_empty() {
        Expr::let_bind(name, binder, function, acc)
    } else {
        let poly = Type::Poly(Rc::new(PolyType {
            params,
            requires,
            body: Type::Hole,
        }));
        Expr::let_bind_annotated(
            name,
            binder,
            function,
            acc,
            Annotation::new(poly, Occurrence::mint()),
        )
    };
    ctx.tag_machinery(binding, span, label)
}

/// A name in a nominal type's namespace, which its constructors, the single-constructor
/// form's `extract` and its associated functions share (`docs/chl-spec.md`, "Associated
/// functions and methods").
#[derive(Clone, Copy)]
enum Member {
    /// A constructor, with its number of parameters.
    Constructor { arity: usize },
    /// The `extract` of the single-constructor form.
    Extract,
    /// An associated function, with its number of value parameters.
    Associated { arity: usize },
}

impl Member {
    /// The number of arguments a call of the member passes.
    fn arity(self) -> usize {
        match self {
            Member::Constructor { arity } | Member::Associated { arity } => arity,
            Member::Extract => 1,
        }
    }
}

/// The member of `decl` named `name`, if it declares one, with the span that declares it.
fn member(decl: &NominalDecl, name: &str, ctx: &LoweringContext) -> Option<(Member, Span)> {
    if let Some(ctor) = decl.ctor(name) {
        let arity = ctor.params.len();
        return Some((Member::Constructor { arity }, ctor.span));
    }
    if decl.declares_extract && name == "extract" {
        return Some((Member::Extract, decl.span));
    }
    ctx.associated_functions
        .iter()
        .find(|f| *f.decl == *decl && f.name == name)
        .map(|f| (Member::Associated { arity: f.arity }, f.span))
}

/// A nominal type as the module being lowered names it.
pub(super) struct Named {
    pub decl: Rc<NominalDecl>,
    /// For another module's type: how this module spells the qualifier its members are
    /// reached through, `shop`, and its associated functions as that module's interface
    /// records them.
    foreign: Option<(
        crate::ccl::names::QualifiedName,
        HashMap<SmolStr, super::modules::AssociatedMember>,
    )>,
}

impl Named {
    /// The member named `name`, if the type declares one this module may name: another
    /// module's private associated function is an error.
    fn member(
        &self,
        name: &str,
        span: Span,
        ctx: &LoweringContext,
    ) -> Result<Member, LoweringError> {
        let decl = &self.decl;
        let found = match &self.foreign {
            None => member(decl, name, ctx).map(|(m, _)| m),
            Some((qualifier, functions)) => match functions.get(name) {
                Some(function) if !function.public => {
                    return Err(LoweringError::unsupported(
                        span,
                        format!(
                            "`{qualifier}::{}::{name}` is private to its module",
                            decl.name
                        ),
                    )
                    .with_related(function.declared, "declared here without `pub`"));
                }
                Some(function) => Some(Member::Associated {
                    arity: function.arity,
                }),
                None => {
                    self.check_member_visible(name, span)?;
                    member(decl, name, ctx)
                        .map(|(m, _)| m)
                        .filter(|m| !matches!(m, Member::Associated { .. }))
                }
            },
        };
        found.ok_or_else(|| {
            LoweringError::unsupported(
                span,
                format!(
                    "`{}` declares no constructor or function `{name}`",
                    decl.name
                ),
            )
        })
    }

    /// Refuse naming the constructor or `extract` called `name`, written at `at`, from another
    /// module than the type's when the type is `abstract`: another module neither builds nor
    /// matches its values (`docs/chl-spec.md`, "9.5 Visibility").
    fn check_member_visible(&self, name: &str, at: Span) -> Result<(), LoweringError> {
        let constructs =
            self.decl.ctor(name).is_some() || (name == "extract" && self.decl.declares_extract);
        if self.foreign.is_none() || !self.decl.is_abstract || !constructs {
            return Ok(());
        }
        Err(abstract_member_refusal(&self.decl, name, at))
    }

    /// The name a reference to the member `name` reads: the binding its module's chain
    /// binds, spelled through the qualifier for another module's type.
    fn reference(&self, name: &str) -> String {
        match &self.foreign {
            None => member_binding(&self.decl, name),
            Some((qualifier, _)) => {
                format!("{qualifier}::{}", member_binding(&self.decl, name))
            }
        }
    }
}

/// A public abstract type of single-constructor form that a qualifier of this module reaches:
/// one whose `extract` another module does not reach.
fn abstract_extract_owner(ctx: &LoweringContext) -> Option<Rc<NominalDecl>> {
    let mut qualifiers: Vec<&super::modules::Qualifier> = ctx
        .module
        .qualifiers
        .values()
        .filter(|q| q.view.is_none())
        .collect();
    qualifiers.sort_by_key(|q| (q.kind.sequential(), q.name.to_string()));
    qualifiers.into_iter().find_map(|qualifier| {
        let ty = qualifier
            .reachable()?
            .nominal
            .values()
            .find(|ty| ty.public && ty.decl.declares_extract && ty.decl.is_abstract)?;
        Some(Rc::clone(&ty.decl))
    })
}

/// The refusal of another module naming the constructor or `extract` called `name` of the
/// abstract type `decl`, written at `at`.
fn abstract_member_refusal(decl: &NominalDecl, name: &str, at: Span) -> LoweringError {
    let module = decl.module.join("::");
    LoweringError::unsupported(
        at,
        format!(
            "`{module}` exports `{}` as `pub abstract type`, so `{}::{name}` is private to \
             `{module}`",
            decl.name, decl.name,
        ),
    )
    .with_related(decl.span, "declared `abstract` here")
}

/// The nominal type `path` names, `Shape` or `shop::Shape`: one the module declares or a `use`
/// name reaches, or a public one of the module its qualifier names. `None` when that
/// module has errors of its own, which are reported where they stand.
pub(super) fn resolve_type(
    path: &[Spanned<SmolStr>],
    ctx: &LoweringContext,
) -> Result<Option<Named>, LoweringError> {
    let (ty, qualifier) = path.split_last().expect("a type path names its type");
    let Some(first) = qualifier.first() else {
        if let Some((at, member)) = ctx.unavailable_use(&ty.node, ty.span)? {
            assert!(
                at.member_unavailable(member),
                "an unavailable use has no usable declaration"
            );
            return Ok(None);
        }
        if !ctx.nominal_types.iter().any(|d| d.name == ty.node)
            && let Some((found, qualifier)) = ctx.used_nominal.get(&ty.node)
        {
            ctx.resolved_nominal(ty.span, &ty.node, &found.decl);
            return Ok(Some(Named {
                decl: Rc::clone(&found.decl),
                foreign: Some((qualifier.clone(), found.functions.clone())),
            }));
        }
        return match ctx.nominal_type(&ty.node) {
            Some(decl) => {
                ctx.resolved_nominal(ty.span, &ty.node, &decl);
                Ok(Some(Named {
                    decl,
                    foreign: None,
                }))
            }
            None => Err(LoweringError::unsupported(
                ty.span,
                format!("`{}` is not a nominal type this module declares", ty.node),
            )),
        };
    };
    let reached = ctx.qualifier_path(qualifier, first.span.join(ty.span))?;
    let spelled = crate::ccl::names::QualifiedName::of_segments(qualifier);
    Ok(reached
        .reach_nominal(&spelled, &ty.node, first.span.join(ty.span))?
        .map(|found| {
            ctx.resolved_nominal(ty.span, &ty.node, &found.decl);
            Named {
                decl: found.decl,
                foreign: Some((reached.name.clone(), found.functions)),
            }
        }))
}

/// Whether `q` is a name qualified by a type, `Shape::circle` or `shop::Shape::circle`: a
/// member of a nominal type rather than of a module. A module's name is lowercase, so the
/// type is the qualifier's last segment and the only capitalized one (`docs/chl-spec.md`,
/// "9.6 Qualified references").
pub(super) fn names_a_type_member(q: &QualifiedName) -> bool {
    matches!(
        q.qualifier.split_last(),
        Some((ty, modules))
            if chl_parser::ast::is_type_name(&ty.node)
                && !modules.iter().any(|m| chl_parser::ast::is_type_name(&m.node))
    )
}

/// The name an `impl` block's head writes, through its modules: `shapes::Circle`.
fn block_head(block: &ImplBlock) -> crate::ccl::names::QualifiedName {
    crate::ccl::names::QualifiedName::of_segments(&block.qualifier).child(block.ty.node.clone())
}

/// The type parameters an inherent `impl N(P…):` head binds: its arguments, each a name.
/// An associated type or a `requires` clause belongs to an instance of a trait.
pub(super) fn inherent_params(block: &ImplBlock) -> Result<Vec<Spanned<SmolStr>>, LoweringError> {
    let ty = &block.ty.node;
    if let Some(v) = block.vars.first() {
        return Err(LoweringError::unsupported(
            v.span,
            format!(
                "`impl {ty}(…)` declares functions of the type `{ty}`, whose head names its \
                 parameters; `forall` declares the type variables of an `instance` of a trait"
            ),
        ));
    }
    if let Some(a) = block.assoc.first() {
        return Err(LoweringError::unsupported(
            a.name_span,
            format!(
                "`impl {ty}(…)` declares functions of the type `{ty}`, and `{}=…` fixes an \
                 associated type, which only an instance of a trait does",
                a.name
            ),
        ));
    }
    if let Some(r) = block.requires.first() {
        return Err(LoweringError::unsupported(
            r.span,
            format!(
                "`impl {ty}(…)` declares functions of the type `{ty}`, and a `requires` clause \
                 on the block belongs to an instance of a trait"
            ),
        ));
    }
    block
        .args
        .iter()
        .map(|a| match &a.node {
            ChlExpr::Name(n) => Ok(Spanned::new(a.span, n.clone())),
            _ => Err(LoweringError::unsupported(
                a.span,
                format!(
                    "`impl {ty}(…)` binds the parameters of the type `{ty}`, each a name, as in \
                     `impl Option(T):`"
                ),
            )),
        })
        .collect()
}

/// The type and member `q` names, `Shape::circle`, or `None` when the type's module has
/// errors of its own.
fn resolve_member(
    q: &QualifiedName,
    span: Span,
    ctx: &LoweringContext,
) -> Result<Option<(Named, Member)>, LoweringError> {
    let Some(named) = resolve_type(&q.qualifier, ctx).map_err(|e| {
        if let [ty] = q.qualifier.as_slice()
            && ty.node == crate::ccl::nominal::REF
        {
            LoweringError::unsupported(
                ty.span,
                format!(
                    "`Ref::{}` names nothing: `Ref` is the compiler's type of a reference to a \
                     cell, which a program makes with `ref(x)`",
                    q.name.node
                ),
            )
        } else if q.qualifier.len() == 1 {
            let ty = &q.qualifier[0];
            LoweringError::unsupported(
                ty.span,
                format!(
                    "`{}` is not a nominal type this module declares, so `{}::{}` names nothing",
                    ty.node, ty.node, q.name.node
                ),
            )
        } else {
            e
        }
    })?
    else {
        return Ok(None);
    };
    let member = named.member(&q.name.node, span, ctx)?;
    Ok(Some((named, member)))
}

/// Lower a name qualified by a type, `Shape::circle`: the value a constructor without
/// parameters builds, or the function any other member is.
pub(super) fn lower_member(
    q: &QualifiedName,
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let Some((named, member)) = resolve_member(q, span, ctx)? else {
        return Ok(Expr::error());
    };
    match member {
        Member::Constructor { arity: 0 } => {
            let unit = ctx.tag_machinery(Expr::lit(Lit::Unit), span, "lower.nominal_ctor_unit");
            Ok(Expr::nominal_ctor(named.decl, q.name.node.as_str(), unit))
        }
        _ => Ok(predicate_reference(&named.decl, &q.name, ctx)
            .unwrap_or_else(|| Expr::var(named.reference(&q.name.node)))),
    }
}

/// The reading a refinement predicate gives a reference to `decl`'s member `name`, written
/// `Option::is_none` rather than as a method call: the same reading [`lower_method_call`] gives
/// `_.is_none()` ([`predicate_reading`]). `None` outside a predicate, and for a member with no
/// reading.
fn predicate_reference(
    decl: &Rc<NominalDecl>,
    name: &Spanned<SmolStr>,
    ctx: &mut LoweringContext,
) -> Option<Expr> {
    let reading = predicate_reading(decl, &name.node).filter(|_| ctx.in_refinement_predicate)?;
    Some(ctx.tag_image(Expr::builtin(reading), name.span))
}

/// Lower a call of a name qualified by a type, `Shape::circle(1)`.
pub(super) fn lower_member_call(
    q: &QualifiedName,
    span: Span,
    args: &[Spanned<ChlExpr>],
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let Some((named, member)) = resolve_member(q, span, ctx)? else {
        return Ok(Expr::error());
    };
    let decl = &named.decl;
    let name = &q.name.node;
    match member.arity() {
        0 if matches!(member, Member::Constructor { .. }) => Err(LoweringError::unsupported(
            span,
            format!(
                "`{0}::{name}` declares no parameters, so it is a value and not a function: \
                 write `{0}::{name}`",
                decl.name
            ),
        )),
        arity if arity != args.len() => Err(LoweringError::unsupported(
            span,
            format!(
                "`{}::{name}` takes {arity} argument{}, got {}",
                decl.name,
                if arity == 1 { "" } else { "s" },
                args.len()
            ),
        )),
        _ => match predicate_reference(decl, &q.name, ctx) {
            Some(reading) => {
                let [arg] = args else {
                    unreachable!("a member with a predicate reading takes one argument")
                };
                Ok(Expr::apply(super::lower_expr(arg, ctx)?, reading))
            }
            None => {
                let binding = named.reference(name);
                super::exprs::lower_application(Name::raw(&binding), span, args, ctx)
            }
        },
    }
}

/// Refuse a `type` declared anywhere but a module's top level.
pub(super) fn refuse_nested(span: Span, decl: &TypeDecl) -> LoweringError {
    LoweringError::unsupported(
        span,
        format!(
            "`type {}` is declared inside a block; a `type` is declared at a module's top \
             level",
            decl.name.node
        ),
    )
}

/// The nominal type a `match`'s constructor arms name, once each arm is checked against
/// it: every arm names a constructor of that one type and binds one name per declared
/// parameter (`docs/chl-spec.md`, "4.10 `match` — tag dispatch").
pub(super) fn constructor_arms_type(
    arms: &[MatchArm],
    ctx: &LoweringContext,
) -> Result<Rc<NominalDecl>, LoweringError> {
    let mut found: Option<Rc<NominalDecl>> = None;
    for arm in arms {
        let Some(ArmPattern::Constructor(pattern)) = &arm.pattern else {
            continue;
        };
        let decl = resolve_pattern_type(pattern, ctx)?;
        match &found {
            Some(first) if *first != decl => {
                return Err(LoweringError::unsupported(
                    pattern.type_path[0].span.join(pattern.ctor.span),
                    format!(
                        "`match` names constructors of `{}` and of `{}`; the arms of one `match` \
                         name constructors of one type",
                        first.name, decl.name
                    ),
                ));
            }
            Some(_) => {}
            None => found = Some(Rc::clone(&decl)),
        }
        check_binders(&decl, pattern)?;
    }
    // A constructor no arm names is checked by inference, which proves its arm unreachable
    // from what the scrutinee's type states (`src/ccl/design/type-inference.md`, "Unreachable
    // arms").
    let decl = found.expect("`constructor_arms_type` is called with a constructor arm");
    Ok(decl)
}

/// The declaration a constructor pattern's type path names, with the constructor it
/// names checked to exist.
fn resolve_pattern_type(
    pattern: &ConstructorPattern,
    ctx: &LoweringContext,
) -> Result<Rc<NominalDecl>, LoweringError> {
    let ty = pattern
        .type_path
        .last()
        .expect("a constructor pattern names its type");
    let Some(named) = resolve_type(&pattern.type_path, ctx)? else {
        return Err(LoweringError::unavailable_member(ty.span));
    };
    if named.decl.ctor(&pattern.ctor.node).is_none() {
        return Err(LoweringError::unsupported(
            ty.span.join(pattern.ctor.span),
            format!(
                "`{}` declares no constructor `{}`",
                named.decl.name, pattern.ctor.node
            ),
        ));
    }
    named.check_member_visible(&pattern.ctor.node, ty.span.join(pattern.ctor.span))?;
    Ok(named.decl)
}

/// A constructor pattern binds one name or `_` per declared parameter, and takes no
/// parentheses for a constructor that declares none.
fn check_binders(decl: &NominalDecl, pattern: &ConstructorPattern) -> Result<(), LoweringError> {
    let ctor = decl
        .ctor(&pattern.ctor.node)
        .expect("resolved by `resolve_pattern_type`");
    let span = pattern.type_path[0].span.join(pattern.ctor.span);
    match (&pattern.binders, ctor.params.len()) {
        (None, 0) => Ok(()),
        (Some(_), 0) => Err(LoweringError::unsupported(
            span,
            format!(
                "`{0}::{1}` declares no parameters, so its pattern takes no parentheses: \
                 `{0}::{1}`",
                decl.name, ctor.name
            ),
        )),
        // Each name binds one parameter: a repeated one would say two values are one name.
        (Some(binders), n) if binders.len() == n => {
            let mut seen: HashMap<&str, Span> = HashMap::new();
            for b in binders {
                let Some(name) = &b.node else { continue };
                if let Some(first) = seen.insert(name.as_str(), b.span) {
                    return Err(LoweringError::unsupported(
                        b.span,
                        format!(
                            "`{name}` is bound twice in the pattern `{}::{}(…)`; a pattern \
                             binds each name once",
                            decl.name, ctor.name
                        ),
                    )
                    .with_related(first, "first bound here"));
                }
            }
            Ok(())
        }
        (binders, n) => Err(LoweringError::unsupported(
            span,
            format!(
                "`{}::{}` declares {n} parameter{}, so its pattern binds {n}; this one binds {}",
                decl.name,
                ctor.name,
                if n == 1 { "" } else { "s" },
                binders.as_ref().map_or(0, Vec::len)
            ),
        )),
    }
}

/// The [`Pattern`] a checked constructor pattern lowers to, where the pattern writes the
/// payload's name (`None` when the name is minted), and the parameters to bind from its
/// payload by position.
///
/// The pattern binds the constructor's payload ([`NominalCtor::payload`]). For one
/// parameter that is the parameter, so the pattern binds it under the parameter's own
/// name. For several it is their tuple, which the pattern binds under a minted name, and
/// each named parameter is projected out of it: by [`bind_parameters`] in a `match` arm,
/// and by [`ConstructorAssignment::bindings`] in an assignment.
pub(super) fn constructor_arm_pattern(
    decl: &Rc<NominalDecl>,
    pattern: &ConstructorPattern,
    ctx: &mut LoweringContext,
) -> (Pattern, Option<Span>, Vec<ParameterBind>) {
    let binders = pattern.binders.as_deref().unwrap_or(&[]);
    let (payload, payload_span, binds) = match binders {
        [] => (ctx.fresh_ignored_payload(), None, Vec::new()),
        [only] => match &only.node {
            Some(name) => (name.to_string(), Some(only.span), Vec::new()),
            None => (ctx.fresh_ignored_payload(), None, Vec::new()),
        },
        many => {
            let binds = many
                .iter()
                .enumerate()
                .filter_map(|(index, b)| {
                    b.node.as_ref().map(|n| ParameterBind {
                        name: n.to_string(),
                        span: b.span,
                        index,
                    })
                })
                .collect();
            (ctx.fresh_ignored_payload(), None, binds)
        }
    };
    let occurrence = match payload_span {
        Some(span) => ctx.occurrence_at(span),
        None => Occurrence::mint(),
    };
    let pattern = Pattern {
        head: PatternHead::Constructor {
            decl: Rc::clone(decl),
            ctor: pattern.ctor.node.clone(),
        },
        head_occurrence: ctx.occurrence_at(pattern.ctor.span),
        binding: TypedBinding::new_unannotated(payload, occurrence),
        empty_payload: binders.is_empty(),
    };
    (pattern, payload_span, binds)
}

/// A named parameter of a constructor pattern of several: its name, where the pattern
/// writes it, and its position in the payload.
pub(super) struct ParameterBind {
    pub(super) name: String,
    pub(super) span: Span,
    pub(super) index: usize,
}

/// `body` with each of `binds` replaced by its position of the tuple `payload` names.
///
/// Substituted rather than bound: an arm whose body is a bare feed keeps that shape, which
/// the feed fan-out over a loop's `match` reads (`channelize`'s
/// `try_extract_fanout_feed`). The payload's name is minted, so no binder in `body` can
/// capture it.
pub(super) fn bind_parameters(
    payload: &Name,
    binds: Vec<ParameterBind>,
    body: Expr,
    ctx: &mut LoweringContext,
) -> Expr {
    // Tagged at the parameter's name in the pattern: the projection is what became of the
    // name, so each use's interior
    // resolves to where the pattern declares it (`src/ccl/design/ir.md`, "Source
    // locations on substituted parameter projections").
    let label = "lower.param_proj";
    binds.into_iter().fold(body, |acc, bind| {
        let read = ctx.tag_machinery(Expr::var(payload.clone()), bind.span, label);
        let proj = ctx.tag_machinery(Expr::proj_index(bind.index), bind.span, label);
        let field = ctx.tag_machinery(Expr::apply(read, proj), bind.span, label);
        super::functions::substitute_param_in_body(
            acc,
            &Name::raw(bind.name.as_str()),
            &field,
            label,
        )
    })
}

/// A constructor pattern checked for an assignment `N::c(𝑎…) = 𝑣`, ready to take a value
/// apart.
///
/// The assignment means plain bindings ([`bindings`](Self::bindings)), so each statement
/// site lowers it as it lowers `𝑥 = 𝑒`, once per binding. The payload binds to the one-arm
/// `Case` over `𝑣` that answers it, `𝑝 = match 𝑣 { c(𝑝) → 𝑝 }`, and each named parameter
/// of several binds to its projection of the payload, `𝑎ᵢ = 𝑝.𝑖`. `𝑝` is the parameter's
/// own name for a constructor of one parameter, and a minted name otherwise.
pub(super) struct ConstructorAssignment {
    pattern: Pattern,
    /// Where the pattern writes the payload's name, for a constructor of one parameter.
    payload_span: Option<Span>,
    binds: Vec<ParameterBind>,
}

impl ConstructorAssignment {
    /// The names the assignment binds, in binding order: the payload's first, then each
    /// named parameter's. For a constructor of several parameters the payload's name is
    /// minted ([`constructor_arm_pattern`]), so no program names it, and it is bound all the
    /// same, which a caller tracking the names in scope needs.
    pub(super) fn names(&self) -> Vec<String> {
        std::iter::once(self.pattern.binding.name.base().to_string())
            .chain(self.binds.iter().map(|bind| bind.name.clone()))
            .collect()
    }

    /// The bindings the assignment means, in order, each a name, where the pattern writes
    /// it (`None` for a payload's minted name), and its value.
    pub(super) fn bindings(
        self,
        value: Expr,
        span: Span,
        ctx: &mut LoweringContext,
    ) -> Vec<(String, Option<Span>, Expr)> {
        let label = "lower.constructor_assignment";
        let payload = self.pattern.binding.name.clone();
        let read = ctx.tag_machinery(Expr::var(payload.clone()), span, label);
        let guard = ctx.tag_machinery(Expr::lit(Lit::Bool(true)), span, "lower.match_guard");
        let case = Expr::match_expr(
            value,
            vec![crate::ccl::Branch {
                pattern: Some(self.pattern),
                guard,
                body: read,
            }],
        );
        let mut out = vec![(
            payload.base().to_string(),
            self.payload_span,
            ctx.tag_machinery(case, span, label),
        )];
        for bind in self.binds {
            let read = ctx.tag_machinery(Expr::var(payload.clone()), span, label);
            let proj = ctx.tag_machinery(Expr::proj_index(bind.index), span, label);
            out.push((
                bind.name,
                Some(bind.span),
                ctx.tag_machinery(Expr::apply(read, proj), span, label),
            ));
        }
        out
    }
}

/// Check that `pattern` can stand on the left of `=`: its type declares one constructor.
pub(super) fn check_constructor_assignment(
    pattern: &ConstructorPattern,
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<ConstructorAssignment, LoweringError> {
    let decl = resolve_pattern_type(pattern, ctx)?;
    check_binders(&decl, pattern)?;
    let ctors = decl.body().ctors.len();
    if ctors != 1 {
        return Err(LoweringError::unsupported(
            span,
            format!(
                "`{}` declares {ctors} constructors, so a pattern naming one of them can fail \
                 to match; take it apart with `match`",
                decl.name
            ),
        ));
    }
    let (pattern, payload_span, binds) = constructor_arm_pattern(&decl, pattern, ctx);
    Ok(ConstructorAssignment {
        pattern,
        payload_span,
        binds,
    })
}

/// An associated function a module declares: `def N::f`, or a `def` in `impl N:`
/// (`docs/chl-spec.md`, "Associated functions and methods").
#[derive(Clone)]
pub(crate) struct AssociatedFunction {
    pub decl: Rc<NominalDecl>,
    pub name: SmolStr,
    /// Its number of value parameters.
    pub arity: usize,
    /// Whether its first value parameter is `self`, which makes it a method.
    pub is_method: bool,
    /// The `def` that declares it.
    pub span: Span,
}

/// Record the associated functions among the module's top-level `stmts`, checking each
/// against the type it names: the type is declared here, the name is free in the type's
/// namespace, and the function declares a value parameter.
pub(super) fn declare_associated_functions(
    stmts: &[Spanned<ChlStmt>],
    ctx: &mut LoweringContext,
) -> Vec<LoweringError> {
    let mut errors = Vec::new();
    for stmt in stmts {
        match associated_defs(stmt, ctx) {
            Ok(defs) => errors.extend(defs.iter().filter_map(|def| declare_one(def, ctx).err())),
            Err(e) => errors.push(e),
        }
    }
    errors
}

fn declare_one(def: &AssociatedDef, ctx: &mut LoweringContext) -> Result<(), LoweringError> {
    let AssociatedDef {
        owner,
        name,
        params,
        block,
        span,
        ..
    } = *def;
    let name = &name.node;
    if let Some(other) = def.stray_owner {
        return Err(LoweringError::unsupported(
            other.span,
            format!(
                "a `def` in `impl {0}:` belongs to `{0}` and names no type of its own; write \
                 `def {name}(…)`",
                owner.node
            ),
        ));
    }
    // Whether another module may declare a type's associated functions is open
    // (`docs/chl-spec.md`, "Associated functions and methods"), so the owner is a type this
    // module declares, not one a `use` name reaches.
    let Some(decl) = ctx
        .nominal_types
        .iter()
        .find(|decl| decl.name == owner.node)
        .cloned()
    else {
        return Err(LoweringError::unsupported(
            owner.span,
            format!(
                "`{}` is not a nominal type{} this module declares, so `{}::{name}` has no \
                 type to belong to",
                owner.node,
                if block.is_some() { " or a trait" } else { "" },
                owner.node
            ),
        ));
    };
    // The declaring module writes every declared parameter, an anonymous one included.
    let arity = super::stmts::nominal_written_arity(&decl, ctx);
    if block.is_some() && !arity.contains(&def.block_params.len()) {
        return Err(LoweringError::unsupported(
            owner.span,
            format!(
                "`{}` takes {} type parameter{}, and `impl {}` names {}",
                decl.name,
                arity.end(),
                if *arity.end() == 1 { "" } else { "s" },
                decl.name,
                def.block_params.len()
            ),
        ));
    }
    if let Some((_, first)) = member(&decl, name, ctx) {
        return Err(LoweringError::unsupported(
            span,
            format!(
                "`{}::{name}` is already declared; a type's constructors and associated \
                 functions share one namespace",
                decl.name
            ),
        )
        .with_related(first, "first declared here"));
    }
    if let Some(p) = params.iter().skip(1).find(|p| p.name == "self") {
        return Err(LoweringError::unsupported(
            p.name_span,
            format!(
                "`self` of `{}::{name}` is not its first parameter; a method takes its \
                 receiver first",
                decl.name
            ),
        ));
    }
    let receiver = params.first().filter(|p| p.name == "self");
    let is_method = receiver.is_some();
    // `x.replacing(y)` and `x.appending(y)` call `std`'s traits' functions whatever `x`'s type,
    // so a method of either name could never be called (`docs/chl-spec.md`, "Replacing and
    // appending fields").
    if is_method && let Some(copy) = crate::ccl::infer::solver::traits::RecordCopy::of_method(name)
    {
        return Err(LoweringError::unsupported(
            span,
            format!(
                "`x.{0}(…)` calls `{1}::{0}`, a trait's function, whatever `x`'s type, so no type \
                 declares a method `{0}`; an instance of `{1}` gives `{2}` one",
                copy.function(),
                copy.trait_().name(),
                decl.name
            ),
        ));
    }
    if let Some(annotation) = receiver.and_then(|p| p.annotation.as_ref()) {
        check_self_annotation(&decl, &arity, name, annotation, def)?;
    }
    if let Some(first) = receiver
        && first.annotation.is_none()
        && *arity.end() > 0
        && block.is_none()
    {
        return Err(LoweringError::unsupported(
            first.name_span,
            format!(
                "`self` of `{0}::{name}` needs its type, since `{0}` takes type parameters: \
                 `self: {0}(…)` over the function's own, or declare it in `impl {0}(…):`",
                decl.name
            ),
        ));
    }
    ctx.associated_functions.push(AssociatedFunction {
        decl,
        name: name.clone(),
        arity: params.len(),
        is_method,
        span,
    });
    Ok(())
}

/// Check the annotation on the `self` of `decl`'s method `name` (`docs/chl-spec.md`, "Associated
/// functions and methods"). `self` is the declaration at type parameters: in an `impl` block the
/// block's, outside one the function's own, each named once, and for a type without parameters
/// the type itself. Outside a block a parameterised type's `self` is annotated with that type.
/// The receiver's value type may be refined. A `Mut` annotation states a borrowed receiver
/// and is checked at its content type against the same declaring type. `arity` is the number
/// of arguments the declaring module writes `decl` with ([`super::stmts::nominal_written_arity`]).
fn check_self_annotation(
    decl: &NominalDecl,
    arity: &std::ops::RangeInclusive<usize>,
    name: &str,
    annotation: &TypeAnnotation,
    def: &AssociatedDef,
) -> Result<(), LoweringError> {
    let qualified = format!("{}::{name}", decl.name);
    let borrowed = is_mut_annotation(annotation);
    let content = if borrowed {
        let ChlExpr::Call { args, .. } = &annotation.ty.node else {
            unreachable!("a Mut annotation is an application");
        };
        let Some(content) = args.first() else {
            // The ordinary parameter annotation checker diagnoses a malformed Mut.
            return Ok(());
        };
        content
    } else {
        &annotation.ty
    };
    let (base, refined) = match &content.node {
        ChlExpr::BraceRefinement { base, .. } => (&**base, true),
        _ => (content, false),
    };
    let exact = annotation.mode == AnnotationMode::Exact;
    // The parameter names `base` applies the declaration to, `Some([])` for the bare name.
    fn applied_to<'a>(decl: &NominalDecl, base: &'a Spanned<ChlExpr>) -> Option<Vec<&'a str>> {
        match &base.node {
            ChlExpr::Name(n) if *n == decl.name => Some(Vec::new()),
            ChlExpr::Call { func, args } if matches!(&func.node, ChlExpr::Name(n) if *n == decl.name) => {
                args.iter()
                    .map(|a| match &a.node {
                        ChlExpr::Name(n) => Some(n.as_str()),
                        _ => None,
                    })
                    .collect()
            }
            _ => None,
        }
    }
    if def.block.is_some() || *arity.end() == 0 {
        let params: Vec<&str> = def.block_params.iter().map(|p| p.node.as_str()).collect();
        let ty = if params.is_empty() {
            decl.name.to_string()
        } else {
            format!("{}({})", decl.name, params.join(", "))
        };
        if (refined || borrowed)
            && exact
            && applied_to(decl, base).is_some_and(|names| names == params)
        {
            return Ok(());
        }
        let what = if def.block.is_some() {
            format!("the `{ty}` the block declares functions of")
        } else {
            format!("a `{ty}`")
        };
        let message = if borrowed {
            format!("`self` of `{qualified}` borrows {what}; write `self: Mut({ty})`")
        } else {
            format!(
                "`self` of `{qualified}` is {what}, and an annotation only refines it: \
                 `self: {{{ty} where …}}`"
            )
        };
        return Err(LoweringError::unsupported(annotation.ty.span, message));
    }
    let own: Vec<&str> = def.type_params.iter().map(|p| p.name.as_str()).collect();
    let at_own_params = applied_to(decl, base).is_some_and(|names| {
        arity.contains(&names.len())
            && names.iter().all(|n| own.contains(n))
            && names.iter().collect::<HashSet<_>>().len() == names.len()
    });
    if !exact || !at_own_params {
        let params = decl.declared_params()[..*arity.end()]
            .iter()
            .map(|p| p.spelling.as_str())
            .collect::<Vec<_>>();
        let receiver = if borrowed {
            format!("Mut({}({}))", decl.name, params.join(", "))
        } else {
            format!("{}({})", decl.name, params.join(", "))
        };
        return Err(LoweringError::unsupported(
            annotation.ty.span,
            format!(
                "`self` of `{qualified}` is `{0}` at type parameters of the function's own, \
                 each named once: `self: {receiver}` for `def {0}::{name}({1}, self: …)`, or a \
                 refinement of it",
                decl.name,
                params.join(", ")
            ),
        ));
    }
    Ok(())
}

/// Lower the associated function `def N::name(params)` of `decl` to its binding's name and
/// value, as a `def` with type parameters is lowered: an `impl` block's parameters come
/// first. An unannotated `self` takes the declaring type at those parameters as its value
/// type; ordinary parameter lowering determines its borrow mode
/// (`docs/chl-spec.md`, "Associated functions and methods").
pub(super) fn lower_associated_def(
    decl: &Rc<NominalDecl>,
    def: &AssociatedDef,
    ctx: &mut LoweringContext,
) -> Result<(String, Expr, Option<Type>), LoweringError> {
    let impl_params = def.block_params.as_slice();
    let AssociatedDef {
        name,
        type_params,
        params,
        output,
        requires,
        causes,
        body,
        span,
        ..
    } = *def;
    let name = name.node.as_str();
    let mut all_type_params: Vec<ChlTypeParam> = impl_params
        .iter()
        .map(|p| ChlTypeParam {
            name: p.node.clone(),
            name_span: p.span,
            annotation: None,
            except: Vec::new(),
        })
        .collect();
    all_type_params.extend(type_params.iter().cloned());
    let implicit_receiver = if params
        .first()
        .is_some_and(|first| first.name == "self" && first.annotation.is_none())
    {
        let head = Spanned::new(def.owner.span, ChlExpr::Name(decl.name.clone()));
        let ty = if impl_params.is_empty() {
            head
        } else {
            let args = impl_params
                .iter()
                .map(|p| Spanned::new(p.span, ChlExpr::Name(p.node.clone())))
                .collect();
            Spanned::new(
                def.owner.span,
                ChlExpr::Call {
                    func: Box::new(head),
                    args,
                },
            )
        };
        Some(ty)
    } else {
        None
    };
    let (func, annotation) = super::functions::lower_def(
        span,
        &all_type_params,
        super::functions::ParameterList {
            written: params,
            implicit_receiver: implicit_receiver.as_ref(),
        },
        output,
        requires,
        causes,
        super::functions::DefBody::Written(body),
        ctx,
    )?;
    Ok((member_binding(decl, name), func, annotation))
}

type QualifiedNameOf = crate::ccl::names::QualifiedName;

/// Each public type of another module, reached through a qualifier of the module being
/// lowered, that declares the public method `method`: its declaration, the parameters the
/// method takes after `self`, and how this module spells the qualifier. An import's
/// qualifier comes before a run's, since a run's name is in scope only below its statement,
/// and each declaration is reached once.
fn foreign_methods(
    method: &str,
    ctx: &LoweringContext,
) -> Vec<(Rc<NominalDecl>, usize, QualifiedNameOf)> {
    let mut qualifiers: Vec<&super::modules::Qualifier> = ctx
        .module
        .qualifiers
        .values()
        .filter(|q| q.view.is_none())
        .collect();
    qualifiers.sort_by_key(|q| (q.kind.sequential(), q.name.to_string()));
    let mut found: Vec<(Rc<NominalDecl>, usize, QualifiedNameOf)> = Vec::new();
    for qualifier in qualifiers {
        let Some(interface) = qualifier.reachable() else {
            continue;
        };
        let mut types: Vec<&super::modules::NominalMember> =
            interface.nominal.values().filter(|ty| ty.public).collect();
        types.sort_by(|a, b| a.decl.name.cmp(&b.decl.name));
        for ty in types {
            let params = match ty.functions.get(method) {
                Some(function) if function.public && function.is_method => function.arity - 1,
                Some(_) => continue,
                None if method == "extract" && ty.decl.exports_extract() => 0,
                None => continue,
            };
            let decl = qualifier.instance(&ty.decl);
            if !found.iter().any(|(owner, _, _)| *owner == decl) {
                found.push((decl, params, qualifier.name.clone()));
            }
        }
    }
    found
}

/// Lower a method call `receiver.method(args)`: the application of a [`TypedExprNode::Method`]
/// placeholder over every type that declares the method, to the receiver and the arguments
/// (`src/ccl/design/nominal-types.md`, "Method calls").
pub(super) fn lower_method_call(
    receiver: &Spanned<ChlExpr>,
    method: &Spanned<SmolStr>,
    args: &[Spanned<ChlExpr>],
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    // A position is spelled as digits, which no method's name is.
    if method.node.bytes().all(|b| b.is_ascii_digit()) {
        return Err(LoweringError::unsupported(
            method.span,
            format!(
                "`.{0}(…)` calls a method, and `{0}` is a position, which names no method; the \
                 function element {0} holds is called as `(t.{0})(…)`",
                method.node
            ),
        ));
    }
    // The receiver lowers first, so an error in it is reported rather than a method no type
    // in reach declares.
    let receiver = super::exprs::lower_call_arg(receiver, ctx)?;
    // A receiver read from a module with errors of its own lowers to an error, which those
    // errors account for, so the call reports nothing more.
    if matches!(receiver.node, TypedExprNode::Error) {
        return Ok(receiver);
    }
    if let Some(copy) = crate::ccl::infer::solver::traits::RecordCopy::of_method(&method.node) {
        return lower_record_copy(receiver, copy, method, args, span, ctx);
    }
    // Each type declaring the method, with the parameters the method takes after `self`, and
    // the qualifier its binding is spelled through when another module declares it.
    let mut owners: Vec<(Rc<NominalDecl>, usize, Option<QualifiedNameOf>)> = ctx
        .associated_functions
        .iter()
        .filter(|f| f.is_method && f.name == method.node)
        .map(|f| (Rc::clone(&f.decl), f.arity - 1, None))
        .collect();
    if method.node == "extract" {
        owners.extend(
            ctx.nominal_types
                .iter()
                .filter(|d| d.declares_extract)
                .map(|d| (Rc::clone(d), 0, None)),
        );
    }
    for (decl, params, qualifier) in foreign_methods(&method.node, ctx) {
        if !owners.iter().any(|(owner, _, _)| *owner == decl) {
            owners.push((decl, params, Some(qualifier)));
        }
    }
    // A type another module declares that no qualifier reaches has its method found by
    // inference, from the copies linking adds (`modules::add_method_copies`).
    if owners.is_empty() && !ctx.reached_methods.contains(&method.node) {
        // `extract` of an abstract type a qualifier reaches is its module's alone.
        if method.node == "extract"
            && let Some(decl) = abstract_extract_owner(ctx)
        {
            return Err(abstract_member_refusal(&decl, "extract", method.span));
        }
        return Err(LoweringError::unsupported(
            method.span,
            format!(
                "no type this module declares or reaches has a method `{0}`; the function a \
                 field holds is called as `(r.{0})(…)`",
                method.node
            ),
        ));
    }
    let candidates = owners
        .into_iter()
        .map(|(decl, params, qualifier)| {
            let reading = ctx
                .in_refinement_predicate
                .then(|| predicate_reading(&decl, &method.node))
                .flatten();
            if let Some(reading) = reading {
                let function = ctx.tag_image(Expr::builtin(reading), method.span);
                return MethodCandidate {
                    decl,
                    params,
                    function,
                    copy: false,
                };
            }
            let binding = match qualifier {
                None => member_binding(&decl, &method.node),
                Some(qualifier) => {
                    format!("{qualifier}::{}", member_binding(&decl, &method.node))
                }
            };
            let reference = Expr::var(binding);
            let function = ctx.tag_image(reference, method.span);
            MethodCandidate {
                decl,
                params,
                function,
                copy: false,
            }
        })
        .collect();
    let mut placeholder = ctx.tag_image(
        Expr::new(TypedExprNode::Method {
            name: method.node.to_string(),
            args: args.len(),
            candidates,
            obligation: crate::ccl::expr::CallObligation::default(),
        }),
        method.span,
    );
    placeholder.site = Some(ctx.places.site(method.span));
    let argument = if args.is_empty() {
        receiver
    } else {
        let mut parts = vec![receiver];
        for a in args {
            parts.push(super::exprs::lower_call_arg(a, ctx)?);
        }
        ctx.tag_machinery(Expr::arguments(parts), span, "lower.call_tuple")
    };
    Ok(Expr::apply(argument, placeholder))
}

/// Lower `receiver.replacing(arg)` or `receiver.appending(arg)` to the call of `std`'s trait's
/// function, `(receiver, arg) ▷ summon(Replaces(_, _))::replacing`, as an operator lowers to
/// its trait's (`docs/chl-spec.md`, "Replacing and appending fields"). The call is no method
/// call, so it needs no receiver's type to resolve, and generic code states its requirement.
fn lower_record_copy(
    receiver: Expr,
    copy: crate::ccl::infer::solver::traits::RecordCopy,
    method: &Spanned<SmolStr>,
    args: &[Spanned<ChlExpr>],
    span: Span,
    ctx: &mut LoweringContext,
) -> Result<Expr, LoweringError> {
    let [arg] = args else {
        return Err(LoweringError::unsupported(
            method.span,
            format!(
                "`.{}(…)` takes one record, and this call passes {} argument{}",
                copy.function(),
                args.len(),
                if args.len() == 1 { "" } else { "s" }
            ),
        ));
    };
    let trait_ = ctx.instances.std_trait(copy.trait_());
    let function = ctx.tag_image(
        Expr::new(TypedExprNode::TraitFn {
            operands: (0..trait_.arity()).map(|_| Type::Hole).collect(),
            assoc: Vec::new(),
            trait_,
            function: copy.function().into(),
            obligation: crate::ccl::expr::CallObligation::default(),
        }),
        method.span,
    );
    let argument = super::exprs::lower_call_arg(arg, ctx)?;
    let arguments = ctx.tag_machinery(
        Expr::arguments(vec![receiver, argument]),
        span,
        "lower.call_tuple",
    );
    Ok(Expr::apply(arguments, function))
}

#[cfg(test)]
mod anonymous_parameter_tests {
    use super::*;

    #[test]
    fn omitted_nominal_arguments_are_distinct_parameters() {
        let declared = TypeParam::anonymous("_1");
        let decl = NominalDecl::declared_in(
            Vec::new(),
            "Opaque".into(),
            vec![declared],
            Span::new(chl_parser::FileId::ROOT, 0, 0),
            false,
        );
        decl.set_anonymous_params(Vec::new());
        assert!(decl.written_params().is_empty());
        let application = Type::Nominal(decl, Vec::new());
        let mut ty = Type::Tuple(vec![application.clone(), application]);
        let mut introduced = Vec::new();
        complete_omitted_arguments(&mut ty, &mut |_| {
            let param = TypeParam::anonymous(format!("_{}", introduced.len() + 1));
            introduced.push(param.clone());
            Type::Param(param)
        });
        assert_eq!(introduced.len(), 2);
        assert_ne!(introduced[0].id, introduced[1].id);
        let Type::Tuple(parts) = ty else {
            unreachable!()
        };
        for (part, expected) in parts.iter().zip(introduced) {
            let Type::Nominal(_, args) = part else {
                unreachable!()
            };
            assert_eq!(args, &[Type::Param(expected)]);
        }
    }
}
