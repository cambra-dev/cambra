//! What a module declares, for the modules that reach it: its [`Interface`],
//! its members, and its parameters (`docs/modules.md`, "The module interface").

use super::*;
use crate::ccl::constant::{ConstParam, ConstTerm};
use crate::ccl::infer::Contract;
use crate::ccl::infer::solver::Closed;
use crate::ccl::lower::constants::Refused;

/// What a module declares, for the modules that reach it (`docs/modules.md`,
/// "The module interface").
#[derive(Debug)]
pub(crate) struct Interface {
    pub(super) routes: Vec<super::super::http::HttpRoute>,
    pub module: ModulePath,
    /// Parsing omitted declarations, so a missing entry does not establish absence.
    pub(super) incomplete: bool,
    /// Every top-level binding, by spelling, public and private alike, so that a
    /// reference to a private member can say so.
    pub(super) members: HashMap<SmolStr, Member>,
    /// Every top-level type alias, by spelling, public and private alike.
    pub(super) types: HashMap<SmolStr, TypeMember>,
    /// Every nominal type the module declares, by name, public and private alike.
    pub(in crate::ccl::lower) nominal: HashMap<SmolStr, NominalMember>,
    /// Every trait the module declares, by name, public and private alike.
    pub(in crate::ccl::lower) traits: HashMap<SmolStr, TraitMember>,
    /// Every top-level member bound to a module, by spelling, public and
    /// private alike.
    pub(super) modules: HashMap<SmolStr, ModuleBinding>,
    /// Each parameter, in the order declared.
    pub(super) parameters: Vec<Parameter>,
    /// What each public `=` binding is as a constant (`docs/chl-spec.md`, "9.19 Constants"):
    /// its term, over the module's `const` parameters, or why its definition is not one,
    /// which a module reading it where a constant is required reports.
    pub(in crate::ccl::lower) constants: HashMap<SmolStr, Result<ConstTerm, Refused>>,
    /// What each public `def` is as a function a constant may call (`docs/chl-spec.md`, "9.19
    /// Constants"): its term, or why it may not be called in one. Whether it also requires and
    /// causes nothing is what the module's check infers.
    pub(in crate::ccl::lower) const_functions:
        HashMap<SmolStr, Result<crate::ccl::constant::ConstFunction, Refused>>,
    /// The functions each public constant's term calls, which the module's check confirms
    /// require and cause nothing.
    pub(in crate::ccl) constant_calls:
        HashMap<SmolStr, Vec<crate::ccl::lower::constants::ConstCall>>,
    /// Each read in the module where the language requires a constant.
    pub(in crate::ccl) required_constants: Vec<crate::ccl::lower::constants::RequiredConstant>,
}

/// One parameter of a module.
#[derive(Debug, Clone)]
pub(crate) struct Parameter {
    pub name: SmolStr,
    /// The `param` statement.
    pub declared: Span,
    /// Whether it has a default, which a run that passes no argument takes.
    pub default: bool,
    pub kind: ParameterKind,
}

/// What a module's parameter takes (`docs/chl-spec.md`, "9.4 Parameters").
#[derive(Debug, Clone)]
pub(crate) enum ParameterKind {
    /// A value, with its annotated type as its module lowered it, if it has one.
    Value {
        ty: Option<Type>,
        /// For a `const param`, what makes it one (`docs/chl-spec.md`, "9.19 Constants").
        constant: Option<ConstParameter>,
    },
    /// A module of its Module type.
    Module {
        ty: Rc<ModuleType>,
        /// Its default, the module it names as its module spells it.
        default: Option<QualifiedName>,
        /// With a default, the type each abstract type member of its Module
        /// type takes from the default, as its module writes it, by the
        /// member's spelling, `payments::Receipt`.
        default_types: HashMap<QualifiedName, Type>,
    },
    /// A type, `param T <: B = D`: the [`Type::Param`] its module lowers `T`
    /// to, and its bound and default as its module lowered them.
    Type {
        param: Rc<TypeParam>,
        /// The bound, which the declaring module's check compares each argument
        /// with (`docs/modules.md`, "Checking a module on its own").
        bound: Option<Type>,
        default: Option<Type>,
    },
}

/// A `const param`: the parameter as the nominal types that reach it record it, and its
/// default, if it has one, as a term over the parameters above it.
#[derive(Debug, Clone)]
pub(crate) struct ConstParameter {
    pub param: ConstParam,
    pub default: Option<ConstTerm>,
}

/// What a run or a shared import gives its module's parameters, as the module that reaches it
/// writes them: the type each type parameter takes, and the term each `const` parameter
/// takes (`docs/chl-spec.md`, "Nominal type identity"). Each is by parameter.
#[derive(Debug, Clone, Default)]
pub(crate) struct Arguments {
    pub types: HashMap<TypeParamId, Type>,
    pub consts: HashMap<TypeParamId, ConstTerm>,
}

impl Arguments {
    /// The arguments `types` alone, for a site that gives no `const` parameter one.
    pub(crate) fn of_types(types: HashMap<TypeParamId, Type>) -> Arguments {
        Arguments {
            types,
            consts: HashMap::new(),
        }
    }

    /// Whether it gives no parameter anything.
    pub(crate) fn is_empty(&self) -> bool {
        self.types.is_empty() && self.consts.is_empty()
    }
}

/// [`Arguments`], shared by each qualifier that reaches the one run.
pub(crate) type ReachedArguments = Rc<Arguments>;

impl Parameter {
    /// The type the abstract type member `member` of its Module type takes
    /// from its default, by the member's spelling, if it has one.
    pub(crate) fn default_type(&self, member: &QualifiedName) -> Option<&Type> {
        match &self.kind {
            ParameterKind::Module { default_types, .. } => default_types.get(member),
            ParameterKind::Value { .. } | ParameterKind::Type { .. } => None,
        }
    }

    /// The `const` parameter it is, if it is one.
    pub(crate) fn constant(&self) -> Option<&ConstParameter> {
        match &self.kind {
            ParameterKind::Value { constant, .. } => constant.as_ref(),
            ParameterKind::Module { .. } | ParameterKind::Type { .. } => None,
        }
    }

    /// Whether it takes a type.
    pub(crate) fn is_type(&self) -> bool {
        matches!(self.kind, ParameterKind::Type { .. })
    }

    /// Its annotated type, if it takes a value and has one.
    pub(crate) fn annotation(&self) -> Option<&Type> {
        match &self.kind {
            ParameterKind::Value { ty, .. } => ty.as_ref(),
            ParameterKind::Module { .. } | ParameterKind::Type { .. } => None,
        }
    }

    /// Its Module type, if it takes a module.
    pub(crate) fn module(&self) -> Option<&Rc<ModuleType>> {
        match &self.kind {
            ParameterKind::Module { ty, .. } => Some(ty),
            ParameterKind::Value { .. } | ParameterKind::Type { .. } => None,
        }
    }

    /// Its default, if it takes a module and has one: the module it names, as
    /// its module spells it.
    pub(crate) fn module_default(&self) -> Option<&QualifiedName> {
        match &self.kind {
            ParameterKind::Module { default, .. } => default.as_ref(),
            ParameterKind::Value { .. } | ParameterKind::Type { .. } => None,
        }
    }

    /// The spelling and type of each `let` a Module-typed parameter binds, one
    /// per value its Module type names, or none for another parameter.
    pub(in crate::ccl::lower) fn entry_lets(&self) -> Vec<(QualifiedName, Type)> {
        let mut lets = Vec::new();
        if let Some(ty) = self.module() {
            ModuleView::of(&QualifiedName::new(self.name.clone()), ty, &mut lets);
        }
        lets
    }

    /// The error for an argument at `span`, a module when `module`, that does
    /// not match this parameter: a module for a parameter of no Module type, or
    /// another argument for one of Module type. `modules` says what a module
    /// argument is written as where this one is: [`RUN_MODULE`] or
    /// [`IMPORT_MODULE`].
    pub(super) fn mismatched(
        &self,
        module: bool,
        span: Span,
        modules: &str,
    ) -> Option<LoweringError> {
        let why = match (self.module().is_some(), module) {
            (true, false) => format!(
                "the parameter `{}` is of Module type, and its argument is not a module: pass \
                 {modules}",
                self.name
            ),
            (false, true) => format!(
                "this argument is a module, and the parameter `{}` is not annotated with a \
                 Module type",
                self.name
            ),
            _ => return None,
        };
        Some(LoweringError::unsupported(span, why).with_related(self.declared, "the parameter"))
    }
}

/// A top-level member bound to a module, `pub audit = a`
/// (`docs/chl-spec.md`, "9.3 Runs").
#[derive(Debug, Clone)]
pub(crate) struct ModuleBinding {
    pub public: bool,
    /// The statement that binds it.
    pub declared: Span,
    /// The module it is bound to.
    pub module: ModulePath,
    /// What that module declares, or `None` when it has no usable lowering.
    pub interface: Option<Rc<Interface>>,
    /// How its declaring module spells the module it is bound to: `a`, or
    /// `shop::audit`.
    pub name: QualifiedName,
    /// What it reaches when it is bound to a Module-typed parameter, spelled
    /// in its declaring module.
    pub view: Option<Rc<ModuleView>>,
    /// The types the run it is bound to gives its module's type parameters, as
    /// its declaring module writes them.
    pub types: ReachedArguments,
}

/// What a Module-typed parameter reaches of the module it takes: each member
/// its Module type names, a value as the spelling of the `let` the parameter
/// binds for it, `audit::count`, a module as its own view, and a type member as
/// the type its module writes for it.
#[derive(Debug, Clone, Default)]
pub(crate) struct ModuleView {
    pub values: HashMap<SmolStr, QualifiedName>,
    pub modules: HashMap<SmolStr, Rc<ModuleView>>,
    pub types: HashMap<SmolStr, Type>,
}

impl ModuleView {
    /// The view of a Module-typed parameter spelled `prefix` with the Module
    /// type `ty`, pushing the spelling and type of the `let` each value entry
    /// binds onto `lets`. A module entry's values bind `let`s spelled under it,
    /// `shop::audit::events`.
    pub(super) fn of(
        prefix: &QualifiedName,
        ty: &ModuleType,
        lets: &mut Vec<(QualifiedName, Type)>,
    ) -> ModuleView {
        let mut view = ModuleView::default();
        for entry in &ty.types {
            view.types.insert(entry.name.clone(), entry.written());
        }
        for entry in &ty.entries {
            let spelling = prefix.child(entry.name.clone());
            match &entry.ty {
                AliasType::Type(ty) => {
                    lets.push((spelling.clone(), ty.clone()));
                    view.values.insert(entry.name.clone(), spelling);
                }
                AliasType::Module(ty) => {
                    let inner = ModuleView::of(&spelling, ty, lets);
                    view.modules.insert(entry.name.clone(), Rc::new(inner));
                }
            }
        }
        view
    }

    /// Each member `ty` names that this view does not reach, at any depth,
    /// spelled under `prefix`.
    pub(super) fn missing(&self, prefix: &QualifiedName, ty: &ModuleType) -> Vec<QualifiedName> {
        let mut missing: Vec<QualifiedName> = ty
            .types
            .iter()
            .filter(|entry| !self.types.contains_key(&entry.name))
            .map(|entry| prefix.child(entry.name.clone()))
            .collect();
        for entry in &ty.entries {
            let spelled = prefix.child(entry.name.clone());
            match (&entry.ty, self.modules.get(&entry.name)) {
                (AliasType::Type(_), _) if self.values.contains_key(&entry.name) => {}
                (AliasType::Module(ty), Some(module)) => {
                    missing.extend(module.missing(&spelled, ty));
                }
                _ => missing.push(spelled),
            }
        }
        missing
    }
}

/// What a module argument to a `run` statement is written as.
pub(super) const RUN_MODULE: &str = "an import name or a run name";

/// What a module argument to an `import` is written as: a run is not one, since
/// a shared import stands outside every run.
pub(super) const IMPORT_MODULE: &str = "an import name";

/// One member of a module: a binding at its top level.
#[derive(Debug, Clone)]
pub(crate) struct Member {
    pub public: bool,
    /// The statement that binds it.
    pub declared: Span,
}

/// One top-level type alias of a module.
#[derive(Debug, Clone)]
pub(crate) struct TypeMember {
    /// The type it names, as its module lowered it: a name its predicates read
    /// is spelled as the module spells it (`docs/modules.md`, "Imported aliases
    /// are closed over their module").
    pub ty: AliasType,
    pub public: bool,
    /// The statement that declares it.
    pub declared: Span,
    /// Where that statement writes the alias's name, which a use of a `use` name
    /// for it resolves to.
    pub name_span: Span,
}

/// One nominal type a module declares (`docs/chl-spec.md`, "9.5 Visibility"). Its
/// constructors, and the `new` and `extract` of the single-constructor form, are public
/// when the type is.
#[derive(Debug, Clone)]
pub(crate) struct NominalMember {
    pub decl: Rc<crate::ccl::nominal::NominalDecl>,
    pub public: bool,
    /// The `type` statement.
    pub declared: Span,
    /// Its associated functions, by name.
    pub functions: HashMap<SmolStr, AssociatedMember>,
}

impl NominalMember {
    /// The declaration as `cambra check` prints it: written as its module writes it, its
    /// anonymous parameters after its written ones past a `;`, with the variance of each type
    /// parameter, which is part of the type's interface
    /// (`docs/chl-spec.md`, "6.8 Nominal types and methods"), and the type
    /// parameters of its module whose arguments tell its instances apart
    /// (`docs/chl-spec.md`, "Nominal type identity").
    fn written(&self) -> String {
        use crate::ccl::nominal::Variance;
        let decl = &self.decl;
        let chl_type = |ty: &Type| crate::ccl::chl_print::chl_type_in(ty, &decl.module);
        let body = decl.body();
        // A family parameter is written with its kind, `V: K => Type`, and a family over
        // several values with a tuple domain, `V: {A, B} => Type`.
        let params: Vec<String> = decl
            .written_params()
            .iter()
            .enumerate()
            .map(|(i, p)| match decl.family_domains(i) {
                [] => p.spelling.to_string(),
                [domain] => format!("{}: {} => Type", p.spelling, chl_type(domain)),
                domains => {
                    let domains: Vec<String> = domains.iter().map(chl_type).collect();
                    format!("{}: {{{}}} => Type", p.spelling, domains.join(", "))
                }
            })
            .collect();
        // The anonymous parameters follow the written ones past a `;`, as a nominal type's
        // anonymous arguments do in the interface's types (`chl_print::chl_type_in`).
        let anonymous: Vec<&str> = decl.params()[decl.written_params().len()..]
            .iter()
            .map(|p| p.spelling.as_str())
            .collect();
        let head = match (params.as_slice(), anonymous.as_slice()) {
            ([], []) => decl.name.to_string(),
            (params, []) => format!("{}({})", decl.name, params.join(", ")),
            (params, anonymous) => format!(
                "{}({}; {})",
                decl.name,
                params.join(", "),
                anonymous.join(", ")
            ),
        };
        let mut notes: Vec<String> = decl
            .params()
            .iter()
            .zip(&body.variances)
            .map(|(p, v)| {
                let v = match v {
                    Variance::Covariant => "covariant",
                    Variance::Contravariant => "contravariant",
                    Variance::Bipolar | Variance::Invariant => "invariant",
                };
                format!("{v} in {}", p.spelling)
            })
            .collect();
        let implicit: Vec<&str> = decl
            .implicit()
            .iter()
            .map(|p| p.spelling.as_str())
            .chain(decl.implicit_consts().iter().map(|p| p.spelling.as_str()))
            .collect();
        if !implicit.is_empty() {
            notes.push(format!("one type per argument of {}", implicit.join(", ")));
        }
        let note = match notes.as_slice() {
            [] => String::new(),
            notes => format!("  # {}", notes.join("; ")),
        };
        // An abstract type's constructors are its module's alone, so the interface states its
        // head and no constructor.
        if decl.is_abstract {
            return format!("pub abstract type {head}{note}");
        }
        if decl.declares_extract {
            let [ctor] = body.ctors.as_slice() else {
                unreachable!("the single-constructor form declares one constructor")
            };
            return format!("pub type {head} = {}{note}", chl_type(&ctor.payload()));
        }
        let mut lines = vec![format!("pub type {head}:{note}")];
        for ctor in &body.ctors {
            let params: Vec<String> = ctor
                .params
                .iter()
                .map(|(name, ty)| match name {
                    Some(name) => format!("{name}: {}", chl_type(ty)),
                    None => chl_type(ty),
                })
                .collect();
            lines.push(match params.as_slice() {
                [] => format!("    {}", ctor.name),
                params => format!("    {}({})", ctor.name, params.join(", ")),
            });
        }
        lines.join("\n")
    }
}

/// One trait a module declares (`docs/chl-spec.md`, "Traits and instances across modules \[Decided\]").
#[derive(Debug, Clone)]
pub(crate) struct TraitMember {
    pub trait_: crate::ccl::infer::solver::traits::Trait,
    pub public: bool,
    /// The `trait` statement.
    pub declared: Span,
}

impl TraitMember {
    /// The trait as `cambra check` prints it, as the module at `home` writes it: its head
    /// and what it requires, each associated type with its bound, each associated effect type
    /// with its, and each function's type with its clauses.
    fn written(&self, home: &[SmolStr]) -> String {
        let trait_ = &self.trait_;
        let ty = |ty: &Type| crate::ccl::chl_print::chl_type_in(ty, home);
        let requirement = |r: &crate::ccl::ty::TraitRequirement| {
            let args: Vec<String> = r.args.iter().map(ty).collect();
            format!("{}({})", r.trait_, args.join(", "))
        };
        let operands: Vec<&str> = trait_
            .operands
            .iter()
            .map(|p| p.spelling.as_str())
            .collect();
        let mut head = format!("pub trait {}({})", trait_.name(), operands.join(", "));
        if !trait_.requires.is_empty() {
            // A name the clause gives is the trait's to show: its instances' functions read
            // the requirement by it.
            let requires: Vec<String> = trait_
                .requires
                .iter()
                .map(
                    |r| match trait_.named.iter().find(|(_, named)| **named == **r) {
                        Some((name, _)) => format!("{name}: {}", requirement(r)),
                        None => requirement(r),
                    },
                )
                .collect();
            head.push_str(&format!(" requires {}", requires.join(", ")));
        }
        let mut lines = vec![format!("{head}:")];
        for (assoc, _) in &trait_.assocs {
            match trait_.assoc_bounds.iter().find(|(a, _)| a == assoc) {
                Some((_, bound)) => lines.push(format!("    {assoc} <: {}", ty(bound))),
                None => lines.push(format!("    {assoc}")),
            }
        }
        for assoc in &trait_.effect_assocs {
            let top = if assoc.of_causes { "Effect" } else { "Context" };
            lines.push(format!(
                "    {} <: {top}{}",
                assoc.param.spelling,
                crate::ccl::capabilities::except_text(
                    &mut Closed::default(),
                    &assoc.param.clause_except
                )
            ));
        }
        for function in &trait_.functions {
            let signature = &function.signature;
            let forall = match signature.params.as_slice() {
                [] => String::new(),
                params => {
                    let params: Vec<&str> = params.iter().map(|p| p.spelling.as_str()).collect();
                    format!("forall ({}) ", params.join(", "))
                }
            };
            let mut line = format!(
                "    {}: {forall}{}",
                function.name,
                ty(&crate::ccl::infer::solver::traits::function_over(
                    &signature.inputs,
                    signature.output.clone()
                ))
            );
            let requires: Vec<String> = signature.requires.iter().map(|r| requirement(r)).collect();
            line.push_str(&crate::ccl::capabilities::clauses(
                &mut Closed::default(),
                requires,
                &signature.capabilities,
            ));
            lines.push(line);
        }
        lines.join("\n")
    }
}

/// One associated function of a [`NominalMember`].
#[derive(Debug, Clone)]
pub(crate) struct AssociatedMember {
    pub public: bool,
    /// The `def`.
    pub declared: Span,
    /// Its number of value parameters, `self` included.
    pub arity: usize,
    /// Whether its first value parameter is `self`.
    pub is_method: bool,
}

/// A reference to another module's member, spelled through its qualifier.
#[derive(Debug, Clone)]
pub(crate) struct Reference {
    pub name: QualifiedName,
}

impl Interface {
    /// The names and spellings the sources of this module take where `consts` gives its
    /// constant parameters, reached through the run or qualifier `run`.
    pub(super) fn source_renames<'a>(
        &self,
        consts: &HashMap<TypeParamId, ConstTerm>,
        run: &'a str,
    ) -> crate::ccl::lower::http::SourceRenames<'a> {
        let mut names: HashMap<String, crate::ccl::SourceName> = self
            .routes
            .iter()
            .map(|route| match route.at(consts) {
                Some(Ok((at, from))) => (from, at.source_name().into()),
                _ => (route.source_name().to_string(), route.source_name().into()),
            })
            .collect();
        let mut aliases: Vec<_> = self
            .types
            .iter()
            .filter(|(_, member)| member.public)
            .collect();
        aliases.sort_by_key(|(name, _)| *name);
        let mut spelled = HashSet::new();
        for (alias, member) in aliases {
            if let AliasType::Type(Type::DataSource(source)) = &member.ty
                && spelled.insert(source.as_str())
            {
                names
                    .entry(source.as_str().to_string())
                    .or_insert_with(|| source.clone())
                    .set_spelling(format!("{run}::{alias}"));
            }
        }
        crate::ccl::lower::http::SourceRenames {
            names,
            run: Some(run),
        }
    }

    /// The value parameters whose annotation leaves part of their type to `_`, whose types
    /// a check infers from the module's uses.
    pub(crate) fn inferred_parameters(&self) -> impl Iterator<Item = &SmolStr> {
        self.parameters
            .iter()
            .filter(|p| match &p.kind {
                ParameterKind::Value { ty, .. } => ty
                    .as_ref()
                    .is_none_or(|ty| ty.holds_type(&|ty| matches!(ty, Type::Hole))),
                _ => false,
            })
            .map(|p| &p.name)
    }

    /// Whether `parameter` is one of [`Self::inferred_parameters`].
    pub(super) fn infers(&self, parameter: &str) -> bool {
        self.inferred_parameters().any(|p| p == parameter)
    }

    /// Whether parsing may have omitted `name`, which no known declaration names.
    pub(super) fn may_be_unparsed(&self, name: &str) -> bool {
        self.incomplete
            && !self.members.contains_key(name)
            && !self.types.contains_key(name)
            && !self.nominal.contains_key(name)
            && !self.traits.contains_key(name)
            && !self.modules.contains_key(name)
    }

    /// Whether `name` is a public value member.
    pub(crate) fn is_public(&self, name: &str) -> bool {
        self.members.get(name).is_some_and(|member| member.public)
    }

    /// The statement of the public member or public associated function `binding`, if it is
    /// one.
    pub(crate) fn public_declaration(&self, binding: &str) -> Option<Span> {
        if let Some(member) = self.members.get(binding).filter(|m| m.public) {
            return Some(member.declared);
        }
        let (ty, function) = binding.split_once("::")?;
        let member = self.nominal.get(ty).filter(|m| m.public)?;
        member
            .functions
            .get(function)
            .filter(|f| f.public)
            .map(|f| f.declared)
    }

    /// Whether the module declares the trait `name` without `pub`.
    pub(crate) fn is_private_trait(&self, name: &str) -> bool {
        self.traits.get(name).is_some_and(|t| !t.public)
    }

    /// The statement declaring the trait `name`, which the module declares.
    pub(crate) fn trait_declared(&self, name: &str) -> Span {
        self.traits[name].declared
    }

    /// The name of each public method of each public nominal type the module declares, the
    /// single-constructor form's `extract` included.
    pub(in crate::ccl::lower) fn public_methods(&self) -> impl Iterator<Item = SmolStr> + '_ {
        self.nominal
            .values()
            .filter(|member| member.public)
            .flat_map(|member| {
                let extract = member
                    .decl
                    .exports_extract()
                    .then(|| SmolStr::new_static("extract"));
                member
                    .functions
                    .iter()
                    .filter(|(_, f)| f.public && f.is_method)
                    .map(|(name, _)| name.clone())
                    .chain(extract)
            })
    }

    /// Whether `binding`, `Price::discounted`, is a public associated function of a public
    /// nominal type the module declares.
    pub(crate) fn is_public_function(&self, binding: &str) -> bool {
        let Some((ty, function)) = binding.split_once("::") else {
            return false;
        };
        self.nominal.get(ty).is_some_and(|member| {
            member.public && member.functions.get(function).is_some_and(|f| f.public)
        })
    }

    /// `contract` as the interface writes it. Another module names none of this module's
    /// private state, nor any state of a run it declares, so the contract writes it
    /// `Module::*`: in the module's check tree that is a private member's, which has no home,
    /// or one of those runs', which has its own. A Module-typed parameter's entry, `p::stock`,
    /// is the state of the run the parameter takes, which the interface names through it.
    /// `cells` names the cell each allocation site of the check tree declares, so a reference
    /// over those cells alone is written the same way.
    fn written_contract(&self, contract: &Contract, cells: &HashMap<Label, Name>) -> String {
        contract
            .map_type(|ty| {
                crate::ccl::capabilities::own_state_as_module(
                    &mut Closed::default(),
                    ty,
                    &|x| {
                        x.home().is_some() || !(self.is_public(x.base()) || x.base().contains("::"))
                    },
                    cells,
                )
            })
            .written(self.module.segments())
    }

    /// The interface as `cambra check` prints it (`docs/chl-spec.md`, "9.14
    /// Checking a module on its own"): each parameter, then each public member
    /// in the order declared, a value with its contract from `contracts`, by
    /// spelling, and then, when the module is run, what makes it one, `run_because`
    /// (`docs/chl-spec.md`, "Shareable modules"). `cells` names the cell each allocation site
    /// of the module's check tree declares.
    ///
    /// # Panics
    ///
    /// If `contracts` lacks a public value member's or associated function's: every
    /// one is a binder of the module's check tree.
    pub(crate) fn written(
        &self,
        contracts: &HashMap<SmolStr, Contract>,
        cells: &HashMap<Label, Name>,
        run_because: Option<&str>,
    ) -> String {
        self.write_contracts(contracts, cells, false, run_because)
    }

    /// The public `def`s whose bodies a constant may compute, which may be called in one when
    /// they also require and cause nothing.
    pub(in crate::ccl) fn computable_functions(&self) -> impl Iterator<Item = &SmolStr> {
        self.const_functions
            .iter()
            .filter(|(_, function)| function.is_ok())
            .map(|(name, _)| name)
    }

    /// Write a failed check's interface, omitting values with no established contract.
    pub(crate) fn written_established(
        &self,
        contracts: &HashMap<SmolStr, Contract>,
        cells: &HashMap<Label, Name>,
    ) -> String {
        self.write_contracts(contracts, cells, true, None)
    }

    fn write_contracts(
        &self,
        contracts: &HashMap<SmolStr, Contract>,
        cells: &HashMap<Label, Name>,
        partial: bool,
        run_because: Option<&str>,
    ) -> String {
        let mut lines = vec![format!("module {}", self.module)];
        for parameter in &self.parameters {
            let stated = match &parameter.kind {
                ParameterKind::Module { ty, .. } => format!(": {ty}"),
                ParameterKind::Type {
                    bound: Some(bound), ..
                } => format!(" <: {}", crate::ccl::chl_print::chl_type(bound)),
                ParameterKind::Value { ty: Some(ty), .. } => {
                    format!(": {}", crate::ccl::chl_print::chl_type(ty))
                }
                ParameterKind::Type { bound: None, .. } | ParameterKind::Value { ty: None, .. } => {
                    String::new()
                }
            };
            let default = if parameter.default { " = …" } else { "" };
            let constant = if parameter.constant().is_some() {
                "const "
            } else {
                ""
            };
            lines.push(format!(
                "{constant}param {}{stated}{default}",
                parameter.name
            ));
        }
        let mut members: Vec<(Span, String)> = Vec::new();
        for (name, member) in &self.members {
            if member.public {
                let Some(contract) = contracts.get(name) else {
                    assert!(
                        partial,
                        "module `{}`'s check found the public member `{name}`",
                        self.module
                    );
                    continue;
                };
                let written = self.written_contract(contract, cells);
                members.push((member.declared, format!("pub {name}: {written}")));
            }
        }
        for (name, member) in &self.types {
            if member.public {
                members.push((member.declared, format!("pub {name} = {}", member.ty)));
            }
        }
        for (name, member) in &self.modules {
            if member.public {
                let line = format!("pub {name} = {}", member.module);
                members.push((member.declared, line));
            }
        }
        for (name, member) in &self.nominal {
            if !member.public {
                continue;
            }
            members.push((member.declared, member.written()));
            for (function_name, function) in &member.functions {
                if function.public {
                    let binding = format!("{name}::{function_name}");
                    let Some(contract) = contracts.get(binding.as_str()) else {
                        assert!(
                            partial,
                            "module `{}`'s check found the public `{binding}`",
                            self.module
                        );
                        continue;
                    };
                    let line = format!("pub {binding}: {}", self.written_contract(contract, cells));
                    members.push((function.declared, line));
                }
            }
        }
        for member in self.traits.values() {
            if member.public {
                members.push((member.declared, member.written(self.module.segments())));
            }
        }
        members.sort_by_key(|(span, _)| span.start);
        lines.extend(members.into_iter().map(|(_, line)| line));
        lines.extend(run_because.map(|why| format!("run, since {why}")));
        lines.join("\n") + "\n"
    }

    /// The interface of the module `module`, lowered to `chain`, with the
    /// parameters `parameters` its lowering recorded.
    pub(super) fn of_lowered(
        module: ModulePath,
        ast: &ChlModule,
        chain: &Expr,
        mut parameters: Vec<Parameter>,
        sinks: &[DeclaredSink],
        ctx: &LoweringContext,
    ) -> Self {
        let bindings = &top_level_bindings(&ast.body);
        let aliases = &top_level_aliases(&ast.body);
        // Lowering runs from a module's last statement to its first.
        parameters.sort_by_key(|parameter| parameter.declared.start);
        let mut members = HashMap::new();
        let mut modules = HashMap::new();
        for binding in bindings {
            if let Some(bound) = ctx
                .module
                .qualifiers
                .get(binding.name.as_str())
                .filter(|q| q.kind == QualifierKind::Binding)
            {
                modules.insert(
                    binding.name.clone(),
                    ModuleBinding {
                        public: binding.public,
                        declared: binding.span,
                        module: bound.module.clone(),
                        interface: bound.interface.clone(),
                        name: bound.name.clone(),
                        view: bound.view.clone(),
                        types: Rc::clone(&bound.types),
                    },
                );
                continue;
            }
            members.insert(
                binding.name.clone(),
                Member {
                    public: binding.public,
                    declared: binding.span,
                },
            );
        }
        let declared = top_level_types(chain);
        let types = aliases
            .iter()
            .map(|alias| {
                let ty = declared.get(alias.name.as_str()).unwrap_or_else(|| {
                    panic!(
                        "module `{module}`'s chain declares its alias `{}`",
                        alias.name
                    )
                });
                (
                    alias.name.clone(),
                    TypeMember {
                        ty: (*ty).clone(),
                        public: alias.public,
                        declared: alias.span,
                        name_span: alias.name_span,
                    },
                )
            })
            .collect();
        let mut routes = Vec::new();
        for sink in sinks {
            match sink {
                DeclaredSink::Http { route, .. } => routes.push((**route).clone()),
                DeclaredSink::Stdout { .. } => {}
                #[cfg(test)]
                DeclaredSink::Test { .. } => {}
            }
        }
        for qualifier in ctx.module.qualifiers.values() {
            if let Some(interface) = &qualifier.interface {
                for route in &interface.routes {
                    let at = match route.at(&qualifier.types.consts) {
                        Some(Ok((at, _))) => at,
                        None => route.clone(),
                        // Creating the run reports an invalid address. Retain its template
                        // so forwarding the module does not erase that declaration.
                        Some(Err(_)) => route.clone(),
                    };
                    if !routes.iter().any(|r| r.source_name() == at.source_name()) {
                        routes.push(at);
                    }
                }
            }
        }
        Interface {
            routes,
            module,
            incomplete: false,
            members,
            types,
            nominal: nominal_members(ast, ctx),
            traits: trait_members(ast, ctx),
            modules,
            parameters,
            constants: bindings
                .iter()
                .filter(|binding| binding.public)
                .filter_map(|binding| {
                    let settled = ctx.constants.settled(&binding.name)?;
                    Some((binding.name.clone(), settled))
                })
                .collect(),
            const_functions: bindings
                .iter()
                .filter(|binding| binding.public)
                .filter_map(|binding| {
                    let settled = ctx.constants.settled_function(&binding.name)?;
                    Some((binding.name.clone(), settled))
                })
                .collect(),
            constant_calls: bindings
                .iter()
                .filter(|binding| binding.public)
                .filter(|binding| matches!(ctx.constants.settled(&binding.name), Some(Ok(_))))
                .map(|binding| {
                    let calls = ctx.constants.settled_calls(&binding.name);
                    (binding.name.clone(), calls)
                })
                .collect(),
            required_constants: ctx.constants.required().to_vec(),
        }
    }
}

/// The nominal types `ast`, a module whose lowering left `ctx`, declares, with their
/// associated functions. Lowering reads statements with `pub` taken off, so whether each is
/// public is read off `ast`.
fn nominal_members(ast: &ChlModule, ctx: &LoweringContext) -> HashMap<SmolStr, NominalMember> {
    let public_types: HashMap<SmolStr, (bool, Span)> = top_level_nominal_types(&ast.body)
        .into_iter()
        .map(|ty| (ty.name, (ty.public, ty.span)))
        .collect();
    let public_functions = public_associated_functions(&ast.body);
    let mut nominal: HashMap<SmolStr, NominalMember> = ctx
        .nominal_types
        .iter()
        .map(|decl| {
            let (public, declared) = public_types[&decl.name];
            (
                decl.name.clone(),
                NominalMember {
                    decl: Rc::clone(decl),
                    public,
                    declared,
                    functions: HashMap::new(),
                },
            )
        })
        .collect();
    for function in &ctx.associated_functions {
        let owner = nominal
            .get_mut(&function.decl.name)
            .expect("an associated function's type is one its module declares");
        owner.functions.insert(
            function.name.clone(),
            AssociatedMember {
                public: public_functions.contains(&function.span),
                declared: function.span,
                arity: function.arity,
                is_method: function.is_method,
            },
        );
    }
    nominal
}

/// The traits `ast`, a module whose lowering left `ctx`, declares, with whether each is
/// public, which is read off `ast`.
fn trait_members(ast: &ChlModule, ctx: &LoweringContext) -> HashMap<SmolStr, TraitMember> {
    top_level_traits(&ast.body)
        .into_iter()
        .filter_map(|declared| {
            let trait_ = ctx
                .traits
                .iter()
                .find(|t| t.name() == declared.name)?
                .clone();
            Some((
                declared.name,
                TraitMember {
                    trait_,
                    public: declared.public,
                    declared: declared.span,
                },
            ))
        })
        .collect()
}

/// The `def` of each public associated function among `stmts`, a module's top level: a
/// `pub def N::f`, and each `pub def` of an `impl` block.
fn public_associated_functions(stmts: &[Spanned<ChlStmt>]) -> HashSet<Span> {
    let mut public = HashSet::new();
    for stmt in stmts {
        match &stmt.node {
            ChlStmt::Pub { stmt: def, .. }
                if matches!(def.node, ChlStmt::FunctionDef { owner: Some(_), .. }) =>
            {
                public.insert(def.span);
            }
            ChlStmt::Impl(block) => {
                for def in &block.defs {
                    if let ChlStmt::Pub { stmt: inner, .. } = &def.node {
                        public.insert(inner.span);
                    }
                }
            }
            _ => {}
        }
    }
    public
}

/// The type each top-level `LetType` on `chain`'s spine declares, by spelling.
pub(super) fn top_level_types(chain: &Expr) -> HashMap<&str, &AliasType> {
    let mut types = HashMap::new();
    let mut at = chain;
    while let Some(body) = spine_body(at) {
        if let TypedExprNode::LetType { name, ty, .. } = &at.node {
            types.insert(name.as_str(), ty);
        }
        at = body;
    }
    types
}

/// One binding at a module's top level, as the source writes it.
#[derive(Debug, Clone)]
pub(crate) struct TopLevelBinding {
    pub name: SmolStr,
    /// The statement that binds the name.
    pub span: Span,
    /// Where the statement writes the name.
    pub name_span: Span,
    pub public: bool,
}

/// The value bindings of `stmts`, a module's top level, in order. A type alias
/// is a type member rather than a value, so it is not one.
pub(crate) fn top_level_bindings(stmts: &[Spanned<ChlStmt>]) -> Vec<TopLevelBinding> {
    fn names(target: &Spanned<AssignTarget>, out: &mut Vec<(SmolStr, Span)>) {
        match &target.node {
            AssignTarget::Name(n) => out.push((n.clone(), target.span)),
            AssignTarget::Tuple(targets) => {
                for t in targets {
                    names(t, out);
                }
            }
            AssignTarget::Constructor(pattern) => out.extend(
                pattern
                    .binders
                    .iter()
                    .flatten()
                    .filter_map(|b| Some((b.node.clone()?, b.span))),
            ),
            AssignTarget::Projected(_) | AssignTarget::Qualified(_) => {}
        }
    }
    let mut out = Vec::new();
    for stmt in stmts {
        let (inner, public) = match &stmt.node {
            ChlStmt::Pub { stmt, .. } => (&stmt.node, true),
            other => (other, false),
        };
        let mut bound = Vec::new();
        match inner {
            ChlStmt::Assign { target, .. }
            | ChlStmt::AnnAssign { target, .. }
            | ChlStmt::MutAssign { target, .. }
            | ChlStmt::Declare { target, .. }
            | ChlStmt::LoadFrom { target, .. } => names(target, &mut bound),
            ChlStmt::FunctionDef {
                owner: None, name, ..
            } => bound.push((name.node.clone(), name.span)),
            ChlStmt::Error { binds, .. } => {
                bound.extend(binds.iter().map(|name| (name.clone(), stmt.span)))
            }
            _ => {}
        }
        for (name, name_span) in bound {
            if chl_parser::ast::is_type_name(&name) {
                continue;
            }
            out.push(TopLevelBinding {
                name,
                span: stmt.span,
                name_span,
                public,
            });
        }
    }
    out
}

/// The type aliases `stmts`, a module's top level, declares, in order.
pub(crate) fn top_level_aliases(stmts: &[Spanned<ChlStmt>]) -> Vec<TopLevelBinding> {
    stmts
        .iter()
        .filter_map(|stmt| {
            let (inner, public) = match &stmt.node {
                ChlStmt::Pub { stmt, .. } => (&stmt.node, true),
                other => (other, false),
            };
            let (name, name_span) = match inner {
                ChlStmt::Assign { target, value, .. } => (
                    crate::ccl::lower::stmts::type_alias_decl(target, value)?.0,
                    target.span,
                ),
                // A `@Builtin type` is an alias of the type the compiler supplies.
                ChlStmt::BuiltinType { name, .. } => (name.node.as_str(), name.span),
                _ => return None,
            };
            Some(TopLevelBinding {
                name: name.into(),
                span: stmt.span,
                name_span,
                public,
            })
        })
        .collect()
}

/// The nominal types `stmts`, a module's top level, declares, in order.
pub(crate) fn top_level_nominal_types(stmts: &[Spanned<ChlStmt>]) -> Vec<TopLevelBinding> {
    stmts
        .iter()
        .filter_map(|stmt| {
            let (inner, public) = match &stmt.node {
                ChlStmt::Pub { stmt, .. } => (&stmt.node, true),
                other => (other, false),
            };
            let ChlStmt::TypeDecl(decl) = inner else {
                return None;
            };
            Some(TopLevelBinding {
                name: decl.name.node.clone(),
                span: stmt.span,
                name_span: decl.name.span,
                public,
            })
        })
        .collect()
}

/// The traits `stmts`, a module's top level, declares, in order.
pub(crate) fn top_level_traits(stmts: &[Spanned<ChlStmt>]) -> Vec<TopLevelBinding> {
    stmts
        .iter()
        .filter_map(|stmt| {
            let (inner, public) = match &stmt.node {
                ChlStmt::Pub { stmt, .. } => (&stmt.node, true),
                other => (other, false),
            };
            let ChlStmt::TraitDecl(decl) = inner else {
                return None;
            };
            Some(TopLevelBinding {
                name: decl.name.node.clone(),
                span: stmt.span,
                name_span: decl.name.span,
                public,
            })
        })
        .collect()
}

/// The errors of a public name bound more than once at a module's top level
/// (`docs/chl-spec.md`, "9.5 Visibility"), one at each later binding.
pub(crate) fn public_names_bound_twice(bindings: &[TopLevelBinding]) -> Vec<LoweringError> {
    let mut errors = Vec::new();
    for (i, later) in bindings.iter().enumerate() {
        let Some(earlier) = bindings[..i].iter().find(|b| b.name == later.name) else {
            continue;
        };
        if earlier.public || later.public {
            errors.push(
                LoweringError::unsupported(
                    later.span,
                    format!(
                        "`{}` is public, so it is bound exactly once at its module's top level",
                        later.name
                    ),
                )
                .with_related(earlier.span, "first bound here"),
            );
        }
    }
    errors
}

impl Interface {
    /// What the Module type `ty` names that this module does not declare as
    /// public members of the right kind, each as a diagnostic says it.
    pub(super) fn missing(&self, ty: &ModuleType) -> Vec<String> {
        let module = &self.module;
        let mut missing = Vec::new();
        for entry in &ty.types {
            let name = &entry.name;
            // A nominal type is a type member, as an alias is.
            if let Some(nominal) = self.nominal.get(name) {
                if !nominal.public {
                    missing.push(format!("`{name}` is private to module `{module}`"));
                } else if !nominal.decl.written_params().is_empty() {
                    missing.push(format!(
                        "`{name}` in module `{module}` takes type arguments, and the entry names \
                         a type"
                    ));
                }
                continue;
            }
            match self.types.get(name) {
                Some(member) if !member.public => {
                    missing.push(format!("`{name}` is private to module `{module}`"));
                }
                Some(TypeMember {
                    ty: AliasType::Type(_),
                    ..
                }) => {}
                Some(_) => missing.push(format!(
                    "`{name}` is a Module type in module `{module}`, and the entry names a type"
                )),
                None if self.may_be_unparsed(name) => {}
                None => missing.push(format!("module `{module}` has no type member `{name}`")),
            }
        }
        for entry in &ty.entries {
            let name = &entry.name;
            match &entry.ty {
                AliasType::Type(_) => match self.members.get(name) {
                    Some(member) if !member.public => {
                        missing.push(format!("`{name}` is private to module `{module}`"));
                    }
                    Some(_) => {}
                    None if self.may_be_unparsed(name) => {}
                    None => missing.push(format!("module `{module}` has no member `{name}`")),
                },
                AliasType::Module(inner) => match self.modules.get(name) {
                    Some(member) if !member.public => {
                        missing.push(format!("`{name}` is private to module `{module}`"));
                    }
                    Some(member) => match (&member.view, &member.interface) {
                        (Some(view), _) => missing.extend(
                            view.missing(&QualifiedName::new(name.clone()), inner)
                                .into_iter()
                                .map(|m| format!("its Module type does not name `{m}`")),
                        ),
                        (None, Some(interface)) => missing.extend(interface.missing(inner)),
                        (None, None) => {}
                    },
                    None if self.may_be_unparsed(name) => {}
                    None => missing.push(format!(
                        "module `{module}` has no member `{name}` bound to a module"
                    )),
                },
            }
        }
        missing
    }
}
