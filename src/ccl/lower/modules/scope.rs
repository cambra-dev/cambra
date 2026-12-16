//! What a module's names reach while it lowers: the names that denote a module,
//! `use` names, and labels (`docs/chl-spec.md`, "9.6 Qualified references").

use super::*;
use crate::ccl::ProjKey;

/// The module being lowered: whose labels its unqualified ones are, the
/// modules its names reach, and the members its `use` names reach.
#[derive(Debug, Clone, Default)]
pub(crate) struct ModuleScope {
    /// The module an unqualified label belongs to, or `None` for the root's
    /// namespace ([`Label`]).
    pub labels: Option<ModulePath>,
    /// The names in scope that denote a module (`docs/chl-spec.md`, "9.6
    /// Qualified references").
    pub qualifiers: HashMap<SmolStr, Qualifier>,
    /// The names `use` clauses bind to values and types. An import's are in
    /// scope throughout the module beneath every local binder (`docs/modules.md`,
    /// "`use` names are environment entries, not bindings"), and a run's from its
    /// statement down.
    pub uses: HashMap<SmolStr, Use>,
}

/// What a `use` name reaches.
#[derive(Debug, Clone)]
pub(crate) struct Use {
    pub reached: Reached,
    /// The `use` item that binds the name.
    pub item: Span,
    /// The run whose `use` clause binds the name, or `None` for an import's.
    pub run: Option<SmolStr>,
}

/// The member a `use` item names, with its declaration category when known.
#[derive(Debug, Clone)]
pub(crate) enum Reached {
    /// A member whose declaration category is unknown because its module has errors.
    Unavailable {
        qualifier: Box<Qualifier>,
        member: SmolStr,
    },
    /// A member bound to a module, recorded in the module's qualifier map.
    Module,
    /// The member, as a reference through its qualifier.
    Value(Option<Reference>),
    /// The type or Module type the alias names, spelled through its qualifier
    /// ([`reroot`]), and where its module writes the alias's name, which a use of
    /// the `use` name resolves to. A type member of a Module type is declared in
    /// no module, so its `name_span` is `None`.
    Type {
        ty: Option<AliasType>,
        name_span: Option<Span>,
    },
    /// A nominal type, as the instance the qualifier reaches, with how the module
    /// spells that qualifier, which its members' bindings are reached through.
    Nominal(Option<(NominalMember, QualifiedName)>),
    /// A trait (`docs/chl-spec.md`, "Traits and instances across modules \[Decided\]").
    Trait(Option<crate::ccl::infer::solver::traits::Trait>),
}

/// What a name that denotes a module reaches: an import name, a run name, a
/// Module-typed parameter, a member bound to one, or a `use` name of a member
/// bound to one (`docs/chl-spec.md`, "9.6 Qualified references").
#[derive(Debug, Clone)]
pub(crate) struct Qualifier {
    /// The module whose members it reaches, whose labels it qualifies.
    pub module: ModulePath,
    /// The module's file, or `None` when loading found none.
    pub file: Option<FileId>,
    /// For an import name, the shared import it reaches, or `None` when its
    /// arguments are in error.
    pub shared: Option<SharedImport>,
    /// The statement that binds the name.
    pub statement: Span,
    /// What the module declares. `None` when the module has no file or has
    /// no usable lowering, whose errors are reported where they stand, and for a
    /// Module-typed parameter, which reaches what its view names.
    pub interface: Option<Rc<Interface>>,
    pub kind: QualifierKind,
    /// How this module spells a member reached through the name: `eu::f`
    /// through `eu`, and `shop::a::f` through a binding `shop::audit = a`.
    pub name: QualifiedName,
    /// For a Module-typed parameter, or a module reached through one: what its
    /// Module type names, each spelled under `view_base`.
    pub view: Option<Rc<ModuleView>>,
    /// The spelling the view's spellings are under: empty for this module's own
    /// parameter, and `shop` for one `shop`'s module declares.
    pub view_base: QualifiedName,
    /// The types the run or shared import it reaches gives its module's type
    /// parameters, as this module writes them, which a type member reached
    /// through it takes ([`Qualifier::reach_type`]).
    pub types: ReachedArguments,
}

/// How a [`Qualifier`]'s name is bound.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum QualifierKind {
    Import,
    Run,
    Parameter,
    /// A top-level member bound to a module, `audit = a`.
    Binding,
    /// A `use` name of a member bound to a module: an import's, in scope
    /// throughout its module, or a run's, from its statement down.
    Use {
        run: bool,
    },
}

impl QualifierKind {
    /// Whether the name is in scope from its statement down, as an evaluation
    /// is, rather than throughout its module.
    pub(crate) fn sequential(self) -> bool {
        matches!(
            self,
            QualifierKind::Run | QualifierKind::Binding | QualifierKind::Use { run: true }
        )
    }

    /// The name's kind, as a diagnostic says it.
    pub(crate) fn describe(self) -> &'static str {
        match self {
            QualifierKind::Import => "an import name",
            QualifierKind::Run => "a run name",
            QualifierKind::Parameter => "a parameter of Module type",
            QualifierKind::Binding => "a member bound to a module",
            QualifierKind::Use { .. } => "a `use` name of a module",
        }
    }
}

impl LoweringContext {
    pub(in crate::ccl::lower) fn unavailable_use(
        &self,
        name: &str,
        span: Span,
    ) -> Result<Option<(&Qualifier, &str)>, LoweringError> {
        let Some(Use {
            reached: Reached::Unavailable { qualifier, member },
            ..
        }) = self.module.uses.get(name)
        else {
            return Ok(None);
        };
        qualifier.in_scope_at(name, span, span)?;
        Ok(Some((qualifier, member)))
    }

    /// Start lowering a module in `scope`, clearing the block state the module
    /// before it left: each module lowers with fresh block state
    /// (`docs/modules.md`, "The module interface").
    pub(crate) fn begin_module(&mut self, scope: ModuleScope) {
        self.type_aliases.clear();
        self.used_nominal.clear();
        self.nominal_types.clear();
        self.associated_functions.clear();
        self.declared_sinks.clear();
        self.parameters.clear();
        self.constants = Default::default();
        self.run_type_arguments.clear();
        self.run_const_arguments.clear();
        self.run_type_checks.clear();
        // A `use` type name is in scope throughout its module. One whose module
        // has no usable lowering names no type, and stands for any.
        for (name, used) in &scope.uses {
            match &used.reached {
                Reached::Type { ty, name_span } => {
                    let ty = ty.clone().unwrap_or(AliasType::Type(Type::Hole));
                    match used.run {
                        None => self.declare_type_throughout(name.as_str(), *name_span, ty),
                        Some(_) => {
                            self.declare_type_alias(name.as_str(), used.item, *name_span, ty)
                        }
                    }
                }
                Reached::Unavailable { .. }
                | Reached::Module
                | Reached::Value(_)
                | Reached::Nominal(None)
                | Reached::Trait(_) => {}
                Reached::Nominal(Some(found)) => {
                    self.used_nominal.insert(name.clone(), found.clone());
                }
            }
        }
        self.module = scope;
        self.root_cells.clear();
        self.unreadable.clear();
        self.unreadable_module = false;
        self.in_tx_body = false;
        self.type_params_in_scope.clear();
        self.shadow_depth.clear();
        // A trait is a member of its module, so a module names its own and those its `use`
        // names and qualifiers reach. An instance belongs to the whole program, so the table
        // keeps every module's (`docs/chl-spec.md`, "Traits and instances across modules [Decided]").
        self.traits.clear();
        self.instances_declared = false;
        self.pending_requirements.clear();
        self.instance_blocks.clear();
    }

    /// The Module type `annotation` names, if it names one: written, or through
    /// an alias or a type member. A name that is not a type reports nothing
    /// here, since the parameter's `let` lowers its annotation as a value's type.
    pub(super) fn module_annotation(
        &mut self,
        annotation: &Spanned<ChlExpr>,
    ) -> Result<Option<Rc<ModuleType>>, LoweringError> {
        let named = match &annotation.node {
            ChlExpr::ModuleType(_) => crate::ccl::lower::stmts::lower_alias_type(annotation, self)?,
            ChlExpr::Name(id) => match self.type_alias(id, annotation.span) {
                AliasAt::InScope(ty) => ty.clone(),
                AliasAt::Below | AliasAt::Undeclared => return Ok(None),
            },
            ChlExpr::Qualified(q) if chl_parser::ast::is_type_name(&q.name.node) => {
                match self.type_member(q, annotation.span) {
                    Ok(Some(ty)) => ty,
                    Ok(None) | Err(_) => return Ok(None),
                }
            }
            _ => return Ok(None),
        };
        Ok(match named {
            AliasType::Module(module) => Some(module),
            AliasType::Type(_) => None,
        })
    }

    /// The module `expr` names, if it is written as one: a name of this module
    /// that denotes a module, or a path through public members bound to one,
    /// `shop::audit`. `None` when `expr` is any other expression, a path to a
    /// value member among them.
    pub(in crate::ccl::lower) fn module_named(
        &self,
        expr: &Spanned<ChlExpr>,
    ) -> Option<Result<Qualifier, LoweringError>> {
        Some(
            self.module_path(expr)?
                .and_then(|segments| self.qualifier_path(&segments, expr.span)),
        )
    }

    /// The segments of `expr`, if it is written as a path that names a module,
    /// or the error that makes its qualifier name nothing. Its qualifier is
    /// resolved regardless of scope, so a path written above the statement that
    /// binds its first segment names what it names below it.
    pub(super) fn module_path(
        &self,
        expr: &Spanned<ChlExpr>,
    ) -> Option<Result<Vec<Spanned<SmolStr>>, LoweringError>> {
        let segments: Vec<Spanned<SmolStr>> = match &expr.node {
            ChlExpr::Name(name) => vec![Spanned::new(expr.span, name.clone())],
            ChlExpr::Qualified(q) => q
                .qualifier
                .iter()
                .cloned()
                .chain([q.name.clone()])
                .collect(),
            _ => return None,
        };
        let first = self
            .module
            .qualifiers
            .get(segments.first()?.node.as_str())?;
        // A path ending at a value member names a value.
        let (last, rest) = segments.split_last()?;
        if !rest.is_empty() {
            match member_path(first.clone(), rest) {
                Ok(at) if !at.has_module_member(&last.node) => return None,
                Ok(_) => {}
                Err(error) => return Some(Err(error)),
            }
        }
        Some(Ok(segments))
    }

    /// A reference to `name`, written at `span`. A reference to a name a run's
    /// `use` clause binds is recorded, for [`Self::uses_above_their_runs`].
    pub(in crate::ccl::lower) fn reference(&mut self, name: Name, span: Span) -> Expr {
        let expr = Expr::var(name);
        if let TypedExprNode::Var(Name::Raw(spelling)) = &expr.node
            && self
                .module
                .uses
                .get(spelling.as_str())
                .is_some_and(|used| used.run.is_some())
        {
            self.run_use_reads.insert(expr.node_id(), span);
        }
        expr
    }

    /// One error per reference in `chain`, the module's lowered tree, to a name
    /// a run's `use` clause binds that no binder of `chain` binds there. A run's
    /// `use` name is a `let` at its `run` statement, in scope from the statement
    /// down ([`Self::take_run`]), so such a reference stands above the statement.
    /// A local spelled like the name binds it, and its references are not these.
    pub(in crate::ccl::lower) fn uses_above_their_runs(&self, chain: &Expr) -> Vec<LoweringError> {
        fn walk(
            expr: &Expr,
            ctx: &LoweringContext,
            bound: &mut Vec<Name>,
            out: &mut Vec<LoweringError>,
        ) {
            crate::ccl::scope::for_each_scoped_item(expr, &mut |item| {
                let crate::ccl::scope::ScopedItem::Child { expr, binders } = item else {
                    return;
                };
                if let TypedExprNode::Var(name) = &expr.node
                    && let Some(span) = ctx.run_use_reads.get(&expr.node_id())
                    && !bound.contains(name)
                {
                    let used = &ctx.module.uses[name.base()];
                    out.push(
                        LoweringError::unsupported(
                            *span,
                            format!(
                                "`{name}` is declared below this use: a name a run's `use` \
                                 clause binds is in scope from its statement to the end of its \
                                 module"
                            ),
                        )
                        .with_related(used.item, "declared here"),
                    );
                }
                let depth = bound.len();
                bound.extend(binders.names().cloned());
                walk(expr, ctx, bound, out);
                bound.truncate(depth);
            });
        }
        let mut out = Vec::new();
        if !self.run_use_reads.is_empty() {
            walk(chain, self, &mut Vec::new(), &mut out);
        }
        out
    }

    /// Whether `name` is one of this module's names that denote a module.
    pub(in crate::ccl::lower) fn names_a_module(&self, name: &str) -> bool {
        self.module.qualifiers.contains_key(name)
    }

    /// Whether `statement`, binding `name`, binds a module rather than a value.
    pub(in crate::ccl::lower) fn binds_module(&self, name: &str, statement: Span) -> bool {
        self.module
            .qualifiers
            .get(name)
            .is_some_and(|q| q.kind == QualifierKind::Binding && q.statement == statement)
    }

    /// The label `name`, qualified by `qualifier`, written in this module.
    ///
    /// Unqualified or qualified by `this`, it is this module's label. Qualified
    /// by a name that denotes a module, it is the label of that module.
    pub(in crate::ccl::lower) fn label(
        &self,
        qualifier: &[Spanned<SmolStr>],
        name: &str,
        span: Span,
    ) -> Result<Label, LoweringError> {
        let module = match qualifier {
            [] => self.module.labels.as_ref(),
            [this] if this.node == "this" => self.module.labels.as_ref(),
            _ => {
                let at = self.qualifier_path(qualifier, span)?;
                // Which module a parameter's argument is is not known where the
                // module lowers, since it lowers once for every run of it.
                if at.view.is_some() {
                    return Err(LoweringError::unsupported(
                        span,
                        "a label through a parameter of Module type is not supported yet",
                    ));
                }
                return Ok(Label::in_module(at.module, name));
            }
        };
        Ok(match module {
            Some(module) => Label::in_module(module.clone(), name),
            None => Label::new(name),
        })
    }

    /// The projection key `.attr` names, qualified by `qualifier`.
    ///
    /// Digits are a tuple position and anything else a record field name. The two are
    /// disjoint because an identifier cannot begin with a digit, so a leading digit is the
    /// discriminator.
    pub(in crate::ccl::lower) fn projection_key(
        &self,
        qualifier: &[Spanned<SmolStr>],
        attr: &str,
        span: Span,
    ) -> Result<ProjKey, LoweringError> {
        if !attr.starts_with(|c: char| c.is_ascii_digit()) {
            return Ok(ProjKey::Field(self.label(qualifier, attr, span)?));
        }
        // Only magnitude can fail here: the parser admits an integer literal, so the digits
        // are a non-negative number, but not necessarily one a `usize` position can hold.
        attr.parse().map(ProjKey::Index).map_err(|_| {
            LoweringError::unsupported(
                span,
                format!("tuple position `.{attr}` is too large to be an index"),
            )
        })
    }

    /// The member the value reference `q` names, or `None` when `q`'s module has
    /// no usable lowering or the member's declaration was not parsed.
    pub(in crate::ccl::lower) fn member(
        &self,
        q: &ParserQualifiedName,
        span: Span,
    ) -> Result<Option<Reference>, LoweringError> {
        self.qualifier_of(q, span, "value")?.reach(
            &QualifiedName::of_segments(&q.qualifier),
            &q.name.node,
            span,
        )
    }

    /// The type or Module type the type reference `q` names, or `None` when
    /// `q`'s module has no usable lowering or the member's declaration was not parsed.
    pub(in crate::ccl::lower) fn type_member(
        &self,
        q: &ParserQualifiedName,
        span: Span,
    ) -> Result<Option<AliasType>, LoweringError> {
        self.qualifier_of(q, span, "type")?.reach_type(
            &QualifiedName::of_segments(&q.qualifier),
            &q.name.node,
            span,
        )
    }

    /// The module `q`'s qualifier names, for a reference to a `what` at `span`.
    pub(in crate::ccl::lower) fn qualifier_of(
        &self,
        q: &ParserQualifiedName,
        span: Span,
        what: &str,
    ) -> Result<Qualifier, LoweringError> {
        match q.qualifier.as_slice() {
            [this] if this.node == "this" => Err(LoweringError::unsupported(
                span,
                format!("`this` qualifies a label or a tag, not a {what}"),
            )),
            segments => self.qualifier_path(segments, span),
        }
    }

    /// The nominal type of another module, as the import or run this module reaches it
    /// through gives it, whose function or constructor the raw name `raw` spells,
    /// `Circle` for `s::Circle::extract`. Its implicit arguments are what the import's or
    /// run's arguments give, so what calling it reaches of this module's parameters is
    /// read off them (`docs/chl-spec.md`, "Associated functions and methods").
    pub(in crate::ccl::lower) fn qualified_type(
        &self,
        raw: &str,
    ) -> Option<Rc<crate::ccl::nominal::NominalDecl>> {
        let segments: Vec<&str> = raw.split("::").collect();
        let [first, modules @ .., ty, _] = segments.as_slice() else {
            return None;
        };
        let mut at = self.module.qualifiers.get(*first)?.clone();
        let mut spelled = QualifiedName::new(*first);
        for segment in modules {
            let member = Spanned::new(at.statement, SmolStr::from(*segment));
            at = at.module_member(&spelled, &member).ok()?;
            spelled = spelled.child(*segment);
        }
        if !at.declares_nominal(ty) {
            return None;
        }
        let found = at.reach_nominal(&spelled, ty, at.statement).ok()??;
        Some(found.decl)
    }

    /// The module the qualifier `segments` names, written in a reference at
    /// `span`. Its first segment is a name of this module that denotes a
    /// module, and each later one is a public member of the module before it
    /// that is bound to a module: `shop::audit` in `shop::audit::events`.
    pub(in crate::ccl::lower) fn qualifier_path(
        &self,
        segments: &[Spanned<SmolStr>],
        span: Span,
    ) -> Result<Qualifier, LoweringError> {
        let first = segments.first().expect("a qualifier has a segment");
        member_path(self.qualifier(first, span)?.clone(), segments)
    }

    /// The name `name` of this module that denotes a module, written in a
    /// reference at `span`. A run name, a binding, and a run's `use` name are in
    /// scope from their statement to the end of their module.
    pub(super) fn qualifier(
        &self,
        name: &Spanned<SmolStr>,
        span: Span,
    ) -> Result<&Qualifier, LoweringError> {
        let Some(qualifier) = self.module.qualifiers.get(name.node.as_str()) else {
            if self.unavailable_use(&name.node, span)?.is_some() {
                return Err(LoweringError::unavailable_member(name.span));
            }
            // A module name a statement the parser could not read binds, or may: its parse
            // error reports it.
            if self.unreadable_module || self.unreadable.contains(name.node.as_str()) {
                return Err(LoweringError::parse_hole(name.span));
            }
            return Err(LoweringError::unsupported(
                name.span,
                format!(
                    "`{}` does not name a module here: it is not an import name, a run name, a \
                     parameter of Module type, or a top-level member bound to a module",
                    name.node
                ),
            ));
        };
        qualifier.in_scope_at(&name.node, name.span, span)?;
        // A module is declared by its file, so the name resolves to the file's start.
        if let Some(file) = qualifier.file {
            self.resolved(name.span, &name.node, Span::new(file, 0, 0));
        }
        Ok(qualifier)
    }
}

/// One error per member the Module type `ty` names that the module `value`,
/// passed at `span` to the parameter `declared`, does not reach publicly
/// (`docs/chl-spec.md`, "9.8 Module types").
pub(super) fn uncovered(
    value: &Qualifier,
    ty: &ModuleType,
    span: Span,
    declared: Span,
) -> Vec<LoweringError> {
    let missing = match (&value.view, value.reachable()) {
        (Some(view), _) => view
            .missing(&QualifiedName::default(), ty)
            .into_iter()
            .map(|member| {
                format!(
                    "the Module type of `{}` does not name `{member}`",
                    value.name
                )
            })
            .collect(),
        (None, Some(interface)) => interface.missing(ty),
        // A module with no usable lowering reaches nothing, as its references do.
        (None, None) => Vec::new(),
    };
    missing
        .into_iter()
        .map(|why| {
            LoweringError::unsupported(
                span,
                format!("this module does not fit the parameter's Module type: {why}"),
            )
            .with_related(declared, "the parameter")
        })
        .collect()
}

/// The name the `run` statement with `path` and `alias` binds, or `None` when
/// the parser refused a segment of the path.
pub(in crate::ccl::lower) fn run_name(
    path: &WrittenPath,
    alias: Option<&Spanned<SmolStr>>,
) -> Option<SmolStr> {
    let module = path.to_path()?;
    Some(bound_name(&module, alias))
}

impl Qualifier {
    /// Whether this, bound to `name`, is in scope at `span`, where `at` writes
    /// the name: a run name, a binding, and a run's `use` name are in scope from
    /// their statement to the end of their module, and the others throughout it.
    pub(super) fn in_scope_at(
        &self,
        name: &str,
        at: Span,
        span: Span,
    ) -> Result<(), LoweringError> {
        if !self.kind.sequential() || span.start >= self.statement.end {
            return Ok(());
        }
        let what = match self.kind {
            QualifierKind::Run => format!("the run `{name}`"),
            _ => format!("`{name}`"),
        };
        Err(LoweringError::unsupported(
            at,
            format!(
                "{what} is declared below this use: {} is in scope from its statement to the \
                 end of its module",
                self.kind.describe()
            ),
        )
        .with_related(self.statement, "declared here"))
    }

    /// The public member `member`, reached through the qualifier `name` at
    /// `span`, spelled through it, or `None` when the module has errors of its
    /// own or is not importable, each of which is reported where it stands.
    /// Through a Module-typed parameter it is the `let` the parameter binds,
    /// and only a member its Module type names is reached.
    pub(super) fn reach(
        &self,
        name: &QualifiedName,
        member: &str,
        span: Span,
    ) -> Result<Option<Reference>, LoweringError> {
        if chl_parser::ast::is_type_name(member) {
            return Err(LoweringError::unsupported(
                span,
                format!("`{name}::{member}` is a type, not a value"),
            ));
        }
        let is_module = |name: &QualifiedName, member: &str| {
            LoweringError::unsupported(
                span,
                format!(
                    "`{name}::{member}` is a module, which is a value only as an argument or a \
                     binding: reach its members as `{name}::{member}::…`"
                ),
            )
        };
        if let Some(view) = &self.view {
            return match view.values.get(member) {
                Some(spelling) => Ok(Some(Reference {
                    name: self.view_base.then(spelling),
                })),
                None if view.modules.contains_key(member) => Err(is_module(name, member)),
                None => Err(LoweringError::unsupported(
                    span,
                    format!("the Module type of `{name}` has no member `{member}`"),
                )
                .with_related(self.statement, "declared here")),
            };
        }
        let Some(interface) = self.reachable() else {
            return Ok(None);
        };
        let module = &interface.module;
        if interface.modules.contains_key(member) {
            return Err(is_module(name, member));
        }
        let Some(found) = interface.members.get(member) else {
            if interface.may_be_unparsed(member) {
                return Ok(None);
            }
            return Err(LoweringError::unsupported(
                span,
                format!("module `{module}` has no member `{member}`"),
            ));
        };
        if !found.public {
            return Err(LoweringError::unsupported(
                span,
                format!("`{member}` is private to module `{module}`"),
            )
            .with_related(found.declared, "declared here without `pub`"));
        }
        Ok(Some(Reference {
            name: self.name.child(member),
        }))
    }

    /// The type or Module type of the public type alias `member`, reached
    /// through the qualifier `name` at `span` and spelled through it
    /// ([`reroot`]), or `None` as for [`Qualifier::reach`].
    pub(super) fn reach_type(
        &self,
        name: &QualifiedName,
        member: &str,
        span: Span,
    ) -> Result<Option<AliasType>, LoweringError> {
        if !chl_parser::ast::is_type_name(member) {
            return Err(LoweringError::unsupported(
                span,
                format!("`{name}::{member}` is a value, not a type"),
            ));
        }
        if let Some(view) = &self.view {
            let Some(ty) = view.types.get(member) else {
                return Err(LoweringError::unsupported(
                    span,
                    format!("the Module type of `{name}` has no type member `{member}`"),
                )
                .with_related(self.statement, "declared here"));
            };
            let mut ty = match self.view_base.is_empty() {
                true => ty.clone(),
                false => reroot(ty, &self.view_base),
            };
            substitute(&mut ty, &self.types);
            return Ok(Some(AliasType::Type(ty)));
        }
        let Some(interface) = self.reachable() else {
            return Ok(None);
        };
        let module = &interface.module;
        // A nominal type is a type member too, which a Module type's entry takes as the type
        // it is (`docs/chl-spec.md`, "9.6 Qualified references").
        if interface.nominal.contains_key(member)
            && let Some(nominal) = self.reach_nominal(name, member, span)?
        {
            if !nominal.decl.written_params().is_empty() {
                return Err(LoweringError::unsupported(
                    span,
                    format!(
                        "`{name}::{member}` takes type arguments, so it names no type on its own"
                    ),
                ));
            }
            return Ok(Some(AliasType::Type(Type::Nominal(
                nominal.decl,
                Vec::new(),
            ))));
        }
        let Some(found) = interface.types.get(member) else {
            if interface.may_be_unparsed(member) {
                return Ok(None);
            }
            return Err(LoweringError::unsupported(
                span,
                format!("module `{module}` has no type member `{member}`"),
            ));
        };
        if !found.public {
            return Err(LoweringError::unsupported(
                span,
                format!("`{member}` is private to module `{module}`"),
            )
            .with_related(found.declared, "declared here without `pub`"));
        }
        let mut ty = reroot_alias(&found.ty, &self.name);
        let qualifier = self.name.to_string();
        let sources = interface.source_renames(&self.types.consts, &qualifier);
        ty.walk_types_mut(&mut |ty| {
            substitute(ty, &self.types);
            super::super::http::rename_source_type(ty, &sources);
        });
        // A direct alias of the domain is written through this public member, even where
        // its underlying source is declared by a private nested run.
        if let AliasType::Type(Type::DataSource(source)) = &mut ty {
            source.set_spelling(self.name.child(member).to_string());
        }
        Ok(Some(ty))
    }

    /// Where the module this reaches writes the name of its type alias `member`, or
    /// `None` when it has none to reach: through a Module type, whose type members
    /// no module declares, or when the module has no usable lowering.
    pub(super) fn type_member_span(&self, member: &str) -> Option<Span> {
        if self.view.is_some() {
            return None;
        }
        Some(self.reachable()?.types.get(member)?.name_span)
    }

    /// The type this module, passed at `span` as the argument for `parameter`,
    /// gives `member`, an abstract type member of the parameter's Module type
    /// spelled under it: `payments::Receipt` takes this module's `Receipt`.
    /// `None` when this module has no usable lowering. A member this module
    /// lacks, or has as a Module type, is an error.
    pub(super) fn argument_type_member(
        &self,
        parameter: &QualifiedName,
        member: &QualifiedName,
        span: Span,
    ) -> Result<Option<Type>, LoweringError> {
        let path = member
            .strip_prefix(parameter)
            .expect("a member is spelled under its parameter");
        match self.reach_type_path(&self.name, &path, span)? {
            Some(AliasType::Type(ty)) => Ok(Some(ty)),
            Some(AliasType::Module(_)) => Err(LoweringError::unsupported(
                span,
                format!(
                    "`{}::{path}` is a Module type, and the parameter's Module type names a type \
                     member `{path}`",
                    self.name
                ),
            )),
            None => Ok(None),
        }
    }

    /// Whether the module this reaches declares a trait `member`. A module reached through a
    /// Module type declares none.
    pub(in crate::ccl::lower) fn declares_trait(&self, member: &str) -> bool {
        self.view.is_none()
            && self
                .reachable()
                .is_some_and(|interface| interface.traits.contains_key(member))
    }

    /// The public trait `member` of the module this reaches through the qualifier `name`, or
    /// `None` when the module has no usable lowering, whose errors are reported where they stand.
    pub(in crate::ccl::lower) fn reach_trait(
        &self,
        name: &QualifiedName,
        member: &str,
        span: Span,
    ) -> Result<Option<crate::ccl::infer::solver::traits::Trait>, LoweringError> {
        if self.view.is_some() {
            return Err(LoweringError::unsupported(
                span,
                format!(
                    "`{name}` is a parameter of Module type, and a Module type names no trait; \
                     reach `{member}` through an import of its module"
                ),
            ));
        }
        let Some(interface) = self.reachable() else {
            return Ok(None);
        };
        let Some(found) = interface.traits.get(member) else {
            if interface.may_be_unparsed(member) {
                return Ok(None);
            }
            return Err(LoweringError::unsupported(
                span,
                format!("module `{}` declares no trait `{member}`", interface.module),
            ));
        };
        if !found.public {
            return Err(LoweringError::unsupported(
                span,
                format!("`{member}` is private to module `{}`", interface.module),
            )
            .with_related(found.declared, "declared here without `pub`"));
        }
        Ok(Some(found.trait_.clone()))
    }

    /// Whether the module this reaches declares a nominal type `member`. A module reached
    /// through a Module type declares none: its type members are abstract.
    pub(in crate::ccl::lower) fn declares_nominal(&self, member: &str) -> bool {
        self.view.is_none()
            && self
                .reachable()
                .is_some_and(|interface| interface.nominal.contains_key(member))
    }

    /// The public nominal type `member` of the module this reaches through the qualifier
    /// `name`, or `None` when the module has no usable lowering, whose errors are reported
    /// where they stand.
    pub(in crate::ccl::lower) fn reach_nominal(
        &self,
        name: &QualifiedName,
        member: &str,
        span: Span,
    ) -> Result<Option<NominalMember>, LoweringError> {
        if self.view.is_some() {
            return Err(LoweringError::unsupported(
                span,
                format!(
                    "`{name}::{member}` is a type member of a Module type, which declares no \
                     constructors or functions"
                ),
            ));
        }
        let Some(interface) = self.reachable() else {
            return Ok(None);
        };
        let Some(found) = interface.nominal.get(member) else {
            if interface.may_be_unparsed(member) {
                return Ok(None);
            }
            return Err(LoweringError::unsupported(
                span,
                format!(
                    "module `{}` declares no nominal type `{member}`",
                    interface.module
                ),
            ));
        };
        if !found.public {
            return Err(LoweringError::unsupported(
                span,
                format!("`{member}` is private to module `{}`", interface.module),
            )
            .with_related(found.declared, "declared here without `pub`"));
        }
        let mut found = found.clone();
        found.decl = self.instance(&found.decl);
        Ok(Some(found))
    }

    /// `decl`, a nominal type of the module this reaches, as the instance this
    /// reaches: its implicit arguments are the types the run or shared import gives
    /// its module's type parameters ([`NominalDecl::substituted`](crate::ccl::nominal::NominalDecl::substituted)).
    pub(in crate::ccl::lower) fn instance(
        &self,
        decl: &Rc<crate::ccl::nominal::NominalDecl>,
    ) -> Rc<crate::ccl::nominal::NominalDecl> {
        let mut decl = Rc::clone(decl);
        substitute_decl(&mut decl, &self.types);
        decl
    }

    /// The type member at `path` below the module this reaches, through the
    /// qualifier `name`: `Receipt`, or `audit::Event` through a member bound to
    /// a module.
    pub(super) fn reach_type_path(
        &self,
        name: &QualifiedName,
        path: &QualifiedName,
        span: Span,
    ) -> Result<Option<AliasType>, LoweringError> {
        let (last, init) = path.segments().split_last().expect("a path has a segment");
        let mut at = self.clone();
        let mut spelled = name.clone();
        for segment in init {
            at = at.module_member(&spelled, &Spanned::new(span, segment.clone()))?;
            spelled = spelled.child(segment.clone());
        }
        at.reach_type(&spelled, last, span)
    }

    /// Whether `member` is a member of this module bound to a module.
    pub(super) fn has_module_member(&self, member: &str) -> bool {
        match &self.view {
            Some(view) => view.modules.contains_key(member),
            None => self
                .reachable()
                .is_some_and(|interface| interface.modules.contains_key(member)),
        }
    }

    /// The public member `segment` bound to a module, reached through the
    /// qualifier `name`: `audit` in `shop::audit::events`. Through a module
    /// without usable lowering, or for an unparsed member, it has no interface.
    pub(super) fn module_member(
        &self,
        name: &QualifiedName,
        segment: &Spanned<SmolStr>,
    ) -> Result<Qualifier, LoweringError> {
        let member = segment.node.as_str();
        if let Some(view) = &self.view {
            let Some(inner) = view.modules.get(member) else {
                return Err(LoweringError::unsupported(
                    segment.span,
                    format!(
                        "the Module type of `{name}` has no member `{member}` that is a module"
                    ),
                )
                .with_related(self.statement, "declared here"));
            };
            return Ok(Qualifier {
                name: self.name.child(member),
                view: Some(Rc::clone(inner)),
                ..self.clone()
            });
        }
        let Some(interface) = self.reachable() else {
            return Ok(Qualifier {
                interface: None,
                ..self.clone()
            });
        };
        let module = &interface.module;
        let Some(found) = interface.modules.get(member) else {
            if interface.may_be_unparsed(member) {
                return Ok(Qualifier {
                    interface: None,
                    ..self.clone()
                });
            }
            return Err(LoweringError::unsupported(
                segment.span,
                format!("module `{module}` has no member `{member}` bound to a module"),
            ));
        };
        if !found.public {
            return Err(LoweringError::unsupported(
                segment.span,
                format!("`{member}` is private to module `{module}`"),
            )
            .with_related(found.declared, "declared here without `pub`"));
        }
        let types = found
            .types
            .types
            .iter()
            .map(|(param, ty)| {
                let mut ty = reroot(ty, &self.name);
                substitute(&mut ty, &self.types);
                (*param, ty)
            })
            .collect();
        // A term with no value is reported where the run that passes it is created.
        let consts = found
            .types
            .consts
            .iter()
            .map(|(param, term)| {
                let term = term
                    .substituted(&self.types.consts)
                    .unwrap_or_else(|_| term.clone());
                (*param, term)
            })
            .collect();
        Ok(Qualifier {
            module: found.module.clone(),
            interface: found.interface.clone(),
            name: self.name.then(&found.name),
            view: found.view.clone(),
            view_base: self.name.clone(),
            types: Rc::new(Arguments { types, consts }),
            ..self.clone()
        })
    }

    /// The public member `member` bound to a module, for a `use` item that names
    /// it, or `None` when `member` is not one, so the item names a value.
    pub(super) fn used_module(&self, member: &str) -> Option<Result<Qualifier, LoweringError>> {
        if !self.has_module_member(member) {
            return None;
        }
        let segment = Spanned::new(self.statement, SmolStr::from(member));
        Some(self.module_member(&self.name, &segment))
    }

    /// The interface whose members a reference reaches, or `None` when the module
    /// has no usable lowering.
    pub(in crate::ccl::lower) fn reachable(&self) -> Option<&Interface> {
        self.interface.as_deref()
    }

    pub(in crate::ccl::lower) fn member_unavailable(&self, member: &str) -> bool {
        self.view.is_none()
            && self
                .reachable()
                .is_none_or(|interface| interface.may_be_unparsed(member))
    }
}

/// The module `segments` names, whose first segment names `first`: each later
/// segment is a public member of the module before it that is bound to a module.
pub(super) fn member_path(
    first: Qualifier,
    segments: &[Spanned<SmolStr>],
) -> Result<Qualifier, LoweringError> {
    let mut at = first;
    for (i, segment) in segments.iter().enumerate().skip(1) {
        at = at.module_member(&QualifiedName::of_segments(&segments[..i]), segment)?;
    }
    Ok(at)
}

/// The import name `stmt` binds, if it is an `import` whose path the parser
/// accepted. A prelude import binds a name no module can spell ([`prelude_qualifier`]).
pub(super) fn import_name(program: &LoadedProgram, stmt: &Spanned<ChlStmt>) -> Option<SmolStr> {
    let ChlStmt::Import { path, alias, .. } = &stmt.node else {
        return None;
    };
    let module = path.to_path()?;
    Some(if program.in_prelude(stmt.span) {
        prelude_qualifier(&module)
    } else {
        bound_name(&module, alias.as_ref())
    })
}

/// The name a prelude import binds its module under, `<prelude>::std` for `std`. A module
/// spells a qualifier with one identifier, so no module names it, and the module's own names,
/// an `import std` included, are free to take the module's (`docs/chl-spec.md`, "9.16 The std
/// root").
pub(super) fn prelude_qualifier(module: &ModulePath) -> SmolStr {
    SmolStr::from(format!("<prelude>::{module}"))
}

/// One error per argument in `args`, of a `run` or an `import` of `module`,
/// whose parameters are `parameters`, that names no parameter of it or one an
/// earlier argument already gives a value, each at the argument.
pub(super) fn misused_arguments(
    args: &[KeywordArg],
    module: &ModulePath,
    parameters: &HashSet<&str>,
) -> Vec<LoweringError> {
    let mut errors = Vec::new();
    let mut supplied = HashSet::new();
    for arg in args {
        let name = &arg.name.node;
        if !parameters.contains(name.as_str()) {
            errors.push(LoweringError::unsupported(
                arg.name.span,
                format!("module `{module}` has no parameter `{name}`"),
            ));
        } else if !supplied.insert(name) {
            errors.push(LoweringError::unsupported(
                arg.name.span,
                format!("the parameter `{name}` already has an argument"),
            ));
        }
    }
    errors
}

/// The name an `import` or a `run` of `module` binds: its alias, or else the
/// module path's last segment.
pub(super) fn bound_name(module: &ModulePath, alias: Option<&Spanned<SmolStr>>) -> SmolStr {
    alias.map_or_else(
        || {
            module
                .segments()
                .last()
                .expect("a module path has a segment")
                .clone()
        },
        |alias| alias.node.clone(),
    )
}

/// The scope `module` lowers in: `labels` as the module of its unqualified
/// labels, a [`Qualifier`] per `import` and per `run`, each reaching the
/// interface `interfaces` holds for its statement, and a [`Use`] per `use` item.
/// An import name reaches what `imports` holds for its statement. A run's type
/// arguments are lowered with the module ([`LoweringContext::declare_run_types`]).
///
/// A second import or run binding one name is an error at the statement. A `use` item
/// is an error when its member is not one the module reaches, or when its name
/// is an import name, a run name, another `use` name, a builtin's, or a
/// built-in type's.
pub(super) fn module_scope(
    file: FileId,
    labels: Option<ModulePath>,
    program: &LoadedProgram,
    interfaces: &HashMap<Span, Option<Rc<Interface>>>,
    imports: &HashMap<Span, Imported>,
    ctx: &LoweringContext,
    errors: &mut Vec<LoweringError>,
) -> ModuleScope {
    let module = program
        .ast(file)
        .expect("a module whose scope is built has a tree");
    let prelude = program.prelude_for(file);
    let mut qualifiers: HashMap<SmolStr, Qualifier> = HashMap::new();
    let mut use_items = Vec::new();
    let mut prelude_items = Vec::new();
    for stmt in prelude.iter().chain(&module.body) {
        let (name, qualifier, uses) = match &stmt.node {
            ChlStmt::Import { path, uses, .. } => {
                // A segment the parser refused names no module.
                let Some(module) = path.to_path() else {
                    continue;
                };
                let Some(name) = import_name(program, stmt) else {
                    continue;
                };
                let file = program.file_of(&module);
                let interface = interfaces.get(&stmt.span).cloned().flatten();
                let qualifier = Qualifier {
                    module,
                    file,
                    shared: imports
                        .get(&stmt.span)
                        .map(|imported| imported.shared.clone()),
                    statement: stmt.span,
                    interface,
                    kind: QualifierKind::Import,
                    name: QualifiedName::new(name.clone()),
                    view: None,
                    view_base: QualifiedName::default(),
                    types: imports
                        .get(&stmt.span)
                        .map(|reaches| Rc::clone(&reaches.types))
                        .unwrap_or_default(),
                };
                (name, qualifier, uses)
            }
            ChlStmt::Run {
                path,
                alias,
                uses,
                args,
                ..
            } => {
                // A segment the parser refused names no module.
                let Some(module) = path.to_path() else {
                    continue;
                };
                if let Some(Some(interface)) = interfaces.get(&stmt.span) {
                    let parameters = interface
                        .parameters
                        .iter()
                        .map(|parameter| parameter.name.as_str())
                        .collect();
                    errors.extend(misused_arguments(args, &module, &parameters));
                }
                let name = bound_name(&module, alias.as_ref());
                let qualifier = Qualifier {
                    file: program.file_of(&module),
                    shared: None,
                    module,
                    statement: stmt.span,
                    interface: interfaces.get(&stmt.span).cloned().flatten(),
                    kind: QualifierKind::Run,
                    name: QualifiedName::new(name.clone()),
                    view: None,
                    view_base: QualifiedName::default(),
                    types: ReachedArguments::default(),
                };
                (name, qualifier, uses)
            }
            _ => continue,
        };
        if let Some(earlier) = qualifiers.get(&name) {
            errors.push(
                LoweringError::unsupported(
                    stmt.span,
                    format!("`{name}` is already {}", earlier.kind.describe()),
                )
                .with_related(earlier.statement, "bound here first"),
            );
            continue;
        }
        let run = (qualifier.kind == QualifierKind::Run).then(|| name.clone());
        let items = uses.iter().map(|item| (name.clone(), run.clone(), item));
        if program.in_prelude(stmt.span) {
            prelude_items.extend(items);
        } else {
            use_items.extend(items);
        }
        qualifiers.insert(name, qualifier);
    }

    // A prelude name the module binds itself, by a member, a parameter, an import, a run or a
    // `use` item, is the module's: the prelude's `use` item binds nothing there.
    let declared: HashSet<SmolStr> = top_level_bindings(&module.body)
        .into_iter()
        .chain(top_level_aliases(&module.body))
        .chain(top_level_nominal_types(&module.body))
        .chain(top_level_traits(&module.body))
        .map(|binding| binding.name)
        .chain(module.body.iter().filter_map(|stmt| match &stmt.node {
            ChlStmt::Param { name, .. } => Some(name.node.clone()),
            _ => None,
        }))
        .collect();
    let own_names: HashSet<SmolStr> = use_items
        .iter()
        .map(|(_, _, item)| item.alias.as_ref().unwrap_or(&item.name).node.clone())
        .chain(qualifiers.keys().cloned())
        .collect();
    prelude_items.retain(|(_, _, item)| {
        let bound = &item.alias.as_ref().unwrap_or(&item.name).node;
        !declared.contains(bound) && !own_names.contains(bound)
    });

    let mut uses: HashMap<SmolStr, Use> = HashMap::new();
    let mut module_uses: HashMap<SmolStr, Qualifier> = HashMap::new();
    for (qualifier_name, run, item) in use_items.into_iter().chain(prelude_items) {
        let bound = item.alias.as_ref().unwrap_or(&item.name);
        let qualifier = &qualifiers[&qualifier_name];
        // A member bound to a module makes its `use` name a name of that module.
        let module = if chl_parser::ast::is_type_name(&item.name.node) {
            None
        } else {
            qualifier.used_module(&item.name.node)
        };
        let reached = if module.is_some() {
            Ok(Reached::Module)
        } else if qualifier.member_unavailable(&item.name.node) {
            Ok(Reached::Unavailable {
                qualifier: Box::new(qualifier.clone()),
                member: item.name.node.clone(),
            })
        } else if qualifier.declares_trait(&item.name.node) {
            qualifier
                .reach_trait(
                    &QualifiedName::new(qualifier_name.clone()),
                    &item.name.node,
                    item.name.span,
                )
                .map(Reached::Trait)
        } else if qualifier.declares_nominal(&item.name.node) {
            qualifier
                .reach_nominal(
                    &QualifiedName::new(qualifier_name.clone()),
                    &item.name.node,
                    item.name.span,
                )
                .map(|found| Reached::Nominal(found.map(|found| (found, qualifier.name.clone()))))
        } else if chl_parser::ast::is_type_name(&item.name.node) {
            qualifier
                .reach_type(
                    &QualifiedName::new(qualifier_name.clone()),
                    &item.name.node,
                    item.name.span,
                )
                .map(|ty| Reached::Type {
                    ty,
                    name_span: qualifier.type_member_span(&item.name.node),
                })
        } else {
            qualifier
                .reach(
                    &QualifiedName::new(qualifier_name.clone()),
                    &item.name.node,
                    item.name.span,
                )
                .map(Reached::Value)
        };
        // A builtin and a source resolve by their spelling before scope is consulted, so a
        // `use` name spelled like one would never reach its member.
        let reserved = if SurfaceBuiltin::from_name(&bound.node).is_some() {
            Some("a builtin")
        } else if ctx.named_sources.contains(bound.node.as_str()) {
            Some("a registered source")
        } else {
            None
        };
        let refusal = if let Some(named) = qualifiers.get(&bound.node) {
            Some(
                LoweringError::unsupported(
                    bound.span,
                    format!(
                        "`{}` is {}, so no binder in its module takes it",
                        bound.node,
                        named.kind.describe()
                    ),
                )
                .with_related(named.statement, "bound here"),
            )
        } else if let Some(earlier) = module_uses.get(&bound.node) {
            Some(
                LoweringError::unsupported(
                    bound.span,
                    format!("`{}` is already a `use` name", bound.node),
                )
                .with_related(earlier.statement, "bound by `use` here first"),
            )
        } else if let Some(earlier) = uses.get(&bound.node) {
            Some(
                LoweringError::unsupported(
                    bound.span,
                    format!("`{}` is already a `use` name", bound.node),
                )
                .with_related(earlier.item, "bound by `use` here first"),
            )
        } else if let Some(reserved) = reserved {
            Some(LoweringError::unsupported(
                bound.span,
                format!(
                    "`{}` is {reserved}, so a `use` name cannot take it: bind the member under \
                     another name, `use {} as …`",
                    bound.node, item.name.node
                ),
            ))
        } else if crate::ccl::lower::is_builtin_type_name(&bound.node) {
            Some(LoweringError::unsupported(
                bound.span,
                format!(
                    "`{}` is a built-in type, so a `use` name cannot take it: bind the alias \
                     under another name, `use {} as …`",
                    bound.node, item.name.node
                ),
            ))
        } else {
            match &module {
                Some(Err(error)) => Some(error.clone()),
                _ => reached.as_ref().err().cloned(),
            }
        };
        if let Some(refusal) = refusal {
            errors.push(refusal);
            continue;
        }
        if let Some(Ok(module)) = module {
            module_uses.insert(
                bound.node.clone(),
                Qualifier {
                    statement: bound.span,
                    kind: QualifierKind::Use { run: run.is_some() },
                    ..module
                },
            );
        }
        uses.insert(
            bound.node.clone(),
            Use {
                reached: reached.expect("an unrefused `use` item reaches its member"),
                item: bound.span,
                run,
            },
        );
    }
    qualifiers.extend(module_uses);
    ModuleScope {
        labels,
        qualifiers,
        uses,
    }
}
